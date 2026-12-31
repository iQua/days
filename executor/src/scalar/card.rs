//! The network card of a host serves its waiting senders in turn.
//!
//! A RoCE sender builds a frame only when the card is free and it is the sender's turn. Until then
//! it waits at the card. Each sender of a host has a place, its position in the list of generators.
//! The queue of the host, which holds the TCP packets and the packets of plain sources, takes part
//! like one more sender: its place is after all others, and its class is that of its first packet
//! that may leave. ACKs and NACKs are not part of the round: the card sends them first.
//!
//! The order is that of `RdmaEgressQueue::GetNextQindex` in the simulator of the HPCC authors: the
//! first waiting sender after the one served last whose class is not paused, or else the first of
//! all.

use super::*;
use crate::{FlowGeneratorState, HostPfcState};
use pfc::order::any_paused;

#[cfg(test)]
mod tests;

/// Whom the card chooses.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Choice {
    /// The queue, with its first packet that may leave.
    Queue { position: usize, payload: PayloadId },
    /// The waiting sender at `place`, which builds its next frame.
    Sender { place: usize, class: usize },
}

/// The first place of a set from `from` on.
#[inline(always)]
#[allow(clippy::manual_map)]
fn first_in(set: &std::collections::BTreeSet<usize>, from: usize) -> Option<usize> {
    match set.range(from..).next() {
        Some(place) => Some(*place),
        None => None,
    }
}

/// The earlier one of `best` and the place found in `class`, if any.
#[inline(always)]
fn earlier(
    best: Option<(usize, usize)>,
    found: Option<usize>,
    class: usize,
) -> Option<(usize, usize)> {
    match (best, found) {
        (Some((other, of)), Some(place)) => {
            if place < other {
                Some((place, class))
            } else {
                Some((other, of))
            }
        }
        (None, Some(place)) => Some((place, class)),
        (best, None) => best,
    }
}

/// The first waiting place from `from` on whose class is not paused, with its class.
#[allow(clippy::len_zero)] // The proofs model the length of a set.
fn first_from(link: &HostPfcState, from: usize) -> Option<(usize, usize)> {
    let mut best: Option<(usize, usize)> = None;
    let mut class = 0;
    while class < 8 {
        if link.waiting[class].len() != 0 && !link.is_paused(class) {
            best = earlier(best, first_in(&link.waiting[class], from), class);
        }
        class += 1;
    }
    best
}

/// The first packet of the queue that may leave. With credits this is the head, because a credit
/// link pauses no class.
#[inline(always)]
fn head(
    queue: (&[PayloadId], &[PayloadId]),
    link: &HostPfcState,
    packet: &impl Fn(PayloadId) -> Result<PacketDescriptor, ExecutionError>,
    class: &impl Fn(FlowId, PacketKind) -> Result<usize, ExecutionError>,
) -> Result<Option<(usize, PayloadId)>, ExecutionError> {
    let (left, right) = queue;
    if !any_paused(&link.paused_by_controller) {
        return Ok(first_packet(left, right));
    }
    let paused = pfc::reception::mask(&link.paused_by_controller);
    let (first, _) = pfc::scan(left, right, &paused, |id| {
        let packet = packet(id)?;
        class(packet.flow, packet.kind)
    })?;
    Ok(first)
}

#[inline(always)]
fn first_packet(left: &[PayloadId], right: &[PayloadId]) -> Option<(usize, PayloadId)> {
    if left.is_empty() && right.is_empty() {
        None
    } else {
        Some((0, pfc::at(left, right, 0)))
    }
}

/// **Whom the card chooses.** A control packet goes first. Otherwise it is the first place from
/// `next` on, or else the first of all, among the places whose class is not paused. The queue has
/// the place after all senders.
#[inline(always)]
pub(crate) fn choose(
    queue: (&[PayloadId], &[PayloadId]),
    link: &Option<Box<HostPfcState>>,
    packet: &impl Fn(PayloadId) -> Result<PacketDescriptor, ExecutionError>,
    class: &impl Fn(FlowId, PacketKind) -> Result<usize, ExecutionError>,
) -> Result<Option<Choice>, ExecutionError> {
    let Some(link) = link else {
        return Ok(queued(first_packet(queue.0, queue.1)));
    };
    let first = head(queue, link, packet, class)?;
    let sender = match (first_from(link, link.next), first) {
        (None, Some(_)) => return Ok(queued(first)),
        (None, None) => first_from(link, 0),
        (Some(_), Some((_, payload))) if packet(payload)?.kind.is_roce_control() => {
            return Ok(queued(first));
        }
        (sender, _) => sender,
    };
    match sender {
        Some((place, class)) => Ok(Some(Choice::Sender { place, class })),
        None => Ok(None),
    }
}

#[inline(always)]
#[allow(clippy::manual_map)]
fn queued(first: Option<(usize, PayloadId)>) -> Option<Choice> {
    match first {
        Some((position, payload)) => Some(Choice::Queue { position, payload }),
        None => None,
    }
}

/// Who may send now: the chosen one, if the credit of the link suffices for its packet. Otherwise
/// the card waits for credit. It does not take another sender.
#[inline(always)]
pub(crate) fn sends(
    node: NodeId,
    host: &HostState,
    packet: impl Fn(PayloadId) -> Result<PacketDescriptor, ExecutionError>,
    class: impl Fn(FlowId, PacketKind) -> Result<usize, ExecutionError>,
) -> Result<Option<Choice>, ExecutionError> {
    let Some(choice) = choose(host.queue.as_slices(), &host.pfc, &packet, &class)? else {
        return Ok(None);
    };
    let Some(link) = &host.pfc else {
        return Ok(Some(choice));
    };
    let Some(&credit) = link.credit_state() else {
        return Ok(Some(choice));
    };
    let units = match choice {
        Choice::Queue { payload, .. } => credit.packet_units(packet(payload)?.size_bytes),
        Choice::Sender { place, .. } => {
            credit::next_units(node, credit, &host.generators[place], &host.roce_selective)?
        }
    };
    if units <= credit.available_credits {
        Ok(Some(choice))
    } else {
        Ok(None)
    }
}

/// Asks for a `TxReady` if the card is idle, none is pending and somebody may send now. Returns
/// who that is.
#[inline(always)]
pub(super) fn ask(
    node: NodeId,
    host: &mut HostState,
    packet: impl Fn(PayloadId) -> Result<PacketDescriptor, ExecutionError>,
    class: impl Fn(FlowId, PacketKind) -> Result<usize, ExecutionError>,
) -> Result<Option<Choice>, ExecutionError> {
    if host.in_service.is_some() || host.tx_ready_pending {
        return Ok(None);
    }
    let choice = sends(node, host, packet, class)?;
    if choice.is_some() {
        host.tx_ready_pending = true;
    }
    Ok(choice)
}

/// What the `TxReady` for a choice names: the packet of the queue, or the token of the sender.
#[inline(always)]
pub(super) fn named(
    choice: Option<Choice>,
    generators: &[FlowGeneratorState],
) -> Option<PayloadId> {
    match choice {
        Some(Choice::Queue { payload, .. }) => Some(payload),
        Some(Choice::Sender { place, .. }) => token(&generators[place]),
        None => None,
    }
}

/// The sender at `place` was served: the round goes on after it.
#[inline(always)]
pub(super) fn served(link: &mut Option<Box<HostPfcState>>, place: usize) {
    if let Some(link) = link {
        link.next = place + 1;
    }
}

/// The token of a RoCE sender's events.
#[inline(always)]
pub(crate) fn token(generator: &FlowGeneratorState) -> Option<PayloadId> {
    match &generator.kind {
        FlowGeneratorKind::Roce(sender) => Some(sender.pacing_timer_payload),
        FlowGeneratorKind::Hpcc(sender) => Some(sender.pacing_timer_payload),
        FlowGeneratorKind::Swift(sender) => Some(sender.pacing_timer_payload),
        FlowGeneratorKind::Falcon(sender) => Some(sender.pacing_timer_payload),
        _ => None,
    }
}

/// The place `place` begins to wait in the class `class`, or waits there no longer.
#[inline(always)]
pub(super) fn seat(
    node: NodeId,
    link: &mut Option<Box<HostPfcState>>,
    class: u8,
    place: usize,
    waits: bool,
) -> Result<(), ExecutionError> {
    let Some(link) = link else {
        return Err(ExecutionError::InvalidSchedulerState(node));
    };
    let waiting = &mut link.waiting[usize::from(class)];
    if waits {
        waiting.insert(place);
    } else {
        waiting.remove(&place);
    }
    Ok(())
}

/// What a sender could do if it were its turn.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Need {
    /// Every byte is acknowledged.
    Finished,
    /// The retries are used up.
    Exhausted,
    /// It has nothing left to send, or its window is closed. Only its own reply or timeout changes
    /// that.
    Rest,
    /// It has a frame, and its window is open.
    Send,
}

/// Whether a sender waits at the card: it is scheduled, but has no tick.
#[inline(always)]
pub(crate) fn waits(generator: &FlowGeneratorState) -> bool {
    let armed = match &generator.kind {
        FlowGeneratorKind::Roce(sender) => sender.pacer_armed,
        FlowGeneratorKind::Hpcc(sender) => sender.pacer_armed,
        FlowGeneratorKind::Swift(sender) => sender.pacer_armed,
        FlowGeneratorKind::Falcon(sender) => sender.pacer_armed,
        _ => return false,
    };
    !armed && generator.next_emission.status == GeneratorStatus::Scheduled
}

/// The sender leaves the card, or its tick is over. [`decide`] says what comes next.
#[inline(always)]
pub(super) fn release(next: &mut crate::ScheduledEmission, armed: &mut bool) {
    *armed = false;
    next.status = GeneratorStatus::Blocked;
}

/// **What a sender does after its frame, its tick, a reply or a timeout.** If its next turn comes
/// at `by_ns` or before, it waits at the card. Otherwise it gets one tick at its turn, or at
/// `latest_ns` if that is earlier. Without a frame to send it rests. Returns the tick.
///
/// A sender that has a tick or waits already keeps it: its turn is not looked at again before the
/// tick, or before its next frame has left. A turn after the stop time stops the sender for good.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(super) fn decide(
    flow: FlowId,
    next: &mut crate::ScheduledEmission,
    armed: &mut bool,
    need: Need,
    turn_ns: impl FnOnce() -> Option<u64>,
    latest_ns: u64,
    by_ns: u64,
    stop_ns: u64,
) -> Result<Option<u64>, ExecutionError> {
    match need {
        Need::Finished => {
            next.status = GeneratorStatus::Finished;
            return Ok(None);
        }
        Need::Exhausted => {
            next.status = GeneratorStatus::Stopped;
            return Ok(None);
        }
        Need::Rest => {
            if !*armed && next.status != GeneratorStatus::Stopped {
                next.status = GeneratorStatus::Blocked;
            }
            return Ok(None);
        }
        Need::Send => {}
    }
    if next.status != GeneratorStatus::Blocked {
        return Ok(None);
    }
    let Some(turn_ns) = turn_ns() else {
        return Err(ExecutionError::GeneratorTimeOverflow(flow));
    };
    if turn_ns <= by_ns {
        next.status = GeneratorStatus::Scheduled;
        return Ok(None);
    }
    let tick_ns = turn_ns.min(latest_ns);
    next.departure_time_ns = tick_ns;
    if tick_ns > stop_ns {
        next.status = GeneratorStatus::Stopped;
        return Ok(None);
    }
    *armed = true;
    next.status = GeneratorStatus::Scheduled;
    Ok(Some(tick_ns))
}
