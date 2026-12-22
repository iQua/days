//! Hop-by-hop flow control. A ready event reserves one scheduling
//! opportunity. Only service spends credits and releases input space.
//! Each step is inlined into its cold handler, so a credited run executes
//! one body per event, as before the steps were extracted.

use super::*;
use crate::{
    CreditEgressState, CreditIngressState, CreditReturnHeader, FlowGeneratorState, RemoteChannel,
};

/// Apply the return before reconsidering either the queue or the pacers.
#[inline(always)]
pub(super) fn refund(
    node: NodeId,
    link: LinkId,
    egress: &mut CreditEgressState,
    header: CreditReturnHeader,
) -> Result<(), ExecutionError> {
    if header.credits == 0 || link != header.controlled_link {
        return Err(ExecutionError::InvalidSchedulerState(node));
    }
    let updated = egress
        .available_credits
        .checked_add(header.credits)
        .ok_or(ExecutionError::InvalidSchedulerState(node))?;
    if updated > egress.initial_credits {
        return Err(ExecutionError::InvalidSchedulerState(node));
    }
    egress.available_credits = updated;
    Ok(())
}

#[inline(always)]
pub(super) fn claim(
    candidate: Option<PayloadId>,
    busy: Option<PayloadId>,
    pending: &mut bool,
) -> Option<PayloadId> {
    if busy.is_some() || *pending || candidate.is_none() {
        return None;
    }
    *pending = true;
    candidate
}

/// Every parked pair with its class.
pub(super) fn parked(sets: &[std::collections::BTreeSet<usize>; 8]) -> Vec<(usize, usize)> {
    let mut pairs = Vec::new();
    let mut class = 0;
    while class < 8 {
        list(&sets[class], class, &mut pairs);
        class += 1;
    }
    pairs
}

fn list(set: &std::collections::BTreeSet<usize>, class: usize, pairs: &mut Vec<(usize, usize)>) {
    for &position in set {
        pairs.push((position, class));
    }
}

/// Select independently against the post-return balance. Restart order
/// is by generator position across all classes, never by packet size.
#[inline(always)]
pub(super) fn wakeups(
    node: NodeId,
    credit: CreditEgressState,
    parked: &[(usize, usize)],
    generators: ProbedTable<'_, FlowGeneratorState>,
    pairs: &Option<Box<crate::HostSelectiveRoceState>>,
) -> Result<Vec<(usize, usize)>, ExecutionError> {
    let mut eligible = Vec::new();
    let mut i = 0;
    while i < parked.len() {
        let (position, class) = parked[i];
        let needed = next_units(node, credit, &generators[position], pairs)?;
        if credit.available_credits >= needed {
            eligible.push((position, class));
        }
        i += 1;
    }
    Ok(eligible)
}

/// The credits that a pair's next packet needs, or zero if it has none to send.
#[inline(always)]
fn next_units(
    node: NodeId,
    credit: CreditEgressState,
    generator: &FlowGeneratorState,
    pairs: &Option<Box<crate::HostSelectiveRoceState>>,
) -> Result<u64, ExecutionError> {
    match generator.kind {
        FlowGeneratorKind::Roce(sender) => Ok(roce_units(credit, &sender, generator.flow, pairs)),
        FlowGeneratorKind::Hpcc(sender) => {
            if sender.next_psn < sender.pacer.total_bytes {
                let wire = hpcc::packet_wire_bytes(&sender, sender.next_psn).unwrap_or(u64::MAX);
                Ok(credit.packet_units(wire))
            } else {
                Ok(0)
            }
        }
        _ => Err(ExecutionError::InvalidSchedulerState(node)),
    }
}

fn roce_units(
    credit: CreditEgressState,
    sender: &crate::RoceGenerator,
    flow: FlowId,
    pairs: &Option<Box<crate::HostSelectiveRoceState>>,
) -> u64 {
    match selective::find_sender(pairs, flow) {
        Some(pair) => selective_units(credit, sender, pair),
        None => {
            if sender.next_psn < sender.pacer.total_bytes {
                credit.packet_units(crate::roce::packet_size(sender, sender.next_psn))
            } else {
                0
            }
        }
    }
}

/// The credits of the packet that a pair with selective recovery sends next.
fn selective_units(
    credit: CreditEgressState,
    sender: &crate::RoceGenerator,
    pair: &crate::RoceSelectiveSenderState,
) -> u64 {
    match crate::roce_selective::next_ordinal(sender, pair) {
        Some(ordinal) => credit.packet_units(crate::roce_selective::size_of_ord(
            sender.pacer.mtu_bytes,
            sender.pacer.total_bytes,
            ordinal,
        )),
        None => 0,
    }
}

#[inline(always)]
pub(super) fn take(
    (position, class): (usize, usize),
    sets: &mut [impl pfc::reception::Parked; 8],
) -> usize {
    sets[class].remove(position);
    position
}

/// Takes the selected pairs out of their parked sets, and returns their positions in order.
pub(super) fn take_all(
    selected: &[(usize, usize)],
    sets: &mut [std::collections::BTreeSet<usize>; 8],
) -> Vec<usize> {
    let mut positions = Vec::with_capacity(selected.len());
    let mut i = 0;
    while i < selected.len() {
        positions.push(take(selected[i], sets));
        i += 1;
    }
    positions
}

/// A switch previews the ordinary discipline with no bypass on shortage.
/// Uncredited outputs only need a label for their ready token.
#[inline(always)]
pub(crate) fn next<Fair>(
    head: Option<PayloadId>,
    egress: Option<CreditEgressState>,
    scheduler: &SchedulerKind<Fair>,
    packet: impl FnOnce(PayloadId) -> Result<PacketDescriptor, ExecutionError>,
    trial: impl FnOnce() -> Result<Option<PacketDescriptor>, ExecutionError>,
) -> Result<Option<PayloadId>, ExecutionError> {
    let Some(id) = head else {
        return Ok(None);
    };
    let Some(credit) = egress else {
        return Ok(Some(id));
    };
    if credit.available_credits == 0 {
        return Ok(None);
    }
    let winner = if scheduler_serves_head(scheduler) {
        packet(id)?
    } else {
        let Some(winner) = trial()? else {
            return Ok(None);
        };
        winner
    };
    Ok((credit.available_credits >= credit.packet_units(winner.size_bytes)).then_some(winner.id))
}

fn locate(ingresses: &[CreditIngressState], link: LinkId) -> Option<usize> {
    let mut i = 0;
    while i < ingresses.len() {
        if ingresses[i].controlled_link.0 == link.0 {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn monitor(
    ingresses: &mut [CreditIngressState],
    incoming: Option<LinkId>,
) -> Option<&mut CreditIngressState> {
    let position = match incoming {
        Some(link) => locate(ingresses, link),
        None => None,
    };
    match position {
        Some(i) => Some(&mut ingresses[i]),
        None => None,
    }
}

pub(super) enum Wake {
    None,
    Direct,
    Select,
}

pub(super) struct Admission {
    pub kept: bool,
    pub mark: bool,
    pub wake: Wake,
}

/// The queue policy has already decided. Insertion follows the configured
/// discipline and reports whether this packet is the only waiter.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(super) fn arrive(
    parent: Event,
    packet: PacketDescriptor,
    action: QueueAdmissionAction,
    incoming: Option<LinkId>,
    ingresses: &mut [CreditIngressState],
    egress: Option<CreditEgressState>,
    attached: bool,
    busy: Option<PayloadId>,
    pending: &mut bool,
    dropped: &mut u64,
    depth: &mut u64,
    insert: &mut impl FnMut() -> Result<bool, ExecutionError>,
) -> Result<Admission, ExecutionError> {
    let mark = match action {
        QueueAdmissionAction::Drop => {
            *dropped = dropped
                .checked_add(1)
                .ok_or(ExecutionError::CounterOverflow(parent.target))?;
            return Ok(Admission {
                kept: false,
                mark: false,
                wake: Wake::None,
            });
        }
        QueueAdmissionAction::Mark => true,
        QueueAdmissionAction::Enqueue => false,
    };
    let single = insert()?;
    let bytes = packet.size_bytes;
    if let Some(ingress) = monitor(ingresses, incoming) {
        ingress.occupancy_units = ingress
            .occupancy_units
            .checked_add(ingress.packet_units(bytes))
            .ok_or(ExecutionError::CounterOverflow(parent.target))?;
    }
    let wake = if !attached || busy.is_some() || *pending {
        Wake::None
    } else {
        match egress {
            Some(_) if !single => Wake::Select,
            Some(credit) if credit.available_credits < credit.packet_units(bytes) => Wake::None,
            _ => {
                *pending = true;
                Wake::Direct
            }
        }
    };
    *depth = depth
        .checked_add(bytes)
        .ok_or(ExecutionError::CounterOverflow(parent.target))?;
    Ok(Admission {
        kept: true,
        mark,
        wake,
    })
}

/// Release the input reservation on service, including any rounding
/// slack. Flush either a complete batch or the remainder on a drain.
#[inline(always)]
fn release(
    node: NodeId,
    ingress: Option<&mut CreditIngressState>,
    packet: PacketDescriptor,
) -> Result<Option<CreditReturnPlan>, ExecutionError> {
    let Some(ingress) = ingress else {
        return Ok(None);
    };
    let units = ingress.packet_units(packet.size_bytes);
    ingress.occupancy_units = ingress
        .occupancy_units
        .checked_sub(units)
        .ok_or(ExecutionError::CounterOverflow(node))?;
    ingress.pending_return_units = ingress
        .pending_return_units
        .checked_add(units)
        .ok_or(ExecutionError::CounterOverflow(node))?;
    if ingress.pending_return_units >= ingress.coalesce_units || ingress.occupancy_units == 0 {
        let credits = ingress.pending_return_units;
        ingress.pending_return_units = 0;
        return Ok(Some(CreditReturnPlan {
            channel_index: ingress.control_channel_index,
            flow: packet.flow,
            header: CreditReturnHeader {
                controlled_link: ingress.controlled_link,
                credits,
            },
        }));
    }
    Ok(None)
}

/// Debit only the selected packet. On a miss the physical queue and the
/// entire trial scheduler stay untouched. On success commit the choice
/// before releasing space in the incoming pool.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(super) fn start<Q: pfc::host::Queue>(
    node: NodeId,
    position: usize,
    packet: PacketDescriptor,
    incoming: Option<LinkId>,
    pending: &mut bool,
    egress: Option<&mut CreditEgressState>,
    ingresses: &mut [CreditIngressState],
    waiting: &mut Q,
    busy: &mut Option<PayloadId>,
    depth: &mut u64,
    discipline: &mut impl FnMut(&Q, PayloadId) -> Result<(), ExecutionError>,
) -> Result<Option<(PayloadId, Option<CreditReturnPlan>)>, ExecutionError> {
    *pending = false;
    if let Some(credit) = egress {
        let needed = credit.packet_units(packet.size_bytes);
        if credit.available_credits < needed {
            return Ok(None);
        }
        credit.available_credits -= needed;
    }
    let id = waiting
        .remove(position)
        .ok_or(ExecutionError::InvalidSchedulerState(node))?;
    discipline(waiting, id)?;
    *busy = Some(id);
    let plan = release(node, monitor(ingresses, incoming), packet)?;
    *depth = depth
        .checked_sub(packet.size_bytes)
        .ok_or(ExecutionError::CounterOverflow(node))?;
    Ok(Some((id, plan)))
}

/// Publish the return before the completion and the forward arrival.
/// Use the parent's own cursor for both payload identity and event order.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(super) fn publish(
    parent: Event,
    plan: Option<CreditReturnPlan>,
    suffix: pfc::egress::Suffix,
    channels: &[RemoteChannel],
    nodes: u64,
    cursor: &mut u64,
    insert: &mut impl FnMut(PacketDescriptor, u64) -> Result<(), ExecutionError>,
    children: &mut Vec<Event>,
) -> Result<(), ExecutionError> {
    if let Some(plan) = plan {
        let index = plan.channel_index as usize;
        if index >= channels.len() {
            return Err(ExecutionError::UnknownLink(plan.header.controlled_link));
        }
        let channel = channels[index];
        let origin = parent.target;
        let payload = PayloadId::from_node_sequence(origin, nodes, *cursor)
            .ok_or(ExecutionError::PayloadSequenceOverflow(origin))?;
        insert(
            PacketDescriptor {
                id: payload,
                flow: plan.flow,
                size_bytes: crate::CREDIT_RETURN_FRAME_BYTES,
                ecn_marked: false,
                kind: PacketKind::CreditReturn(plan.header),
            },
            parent.key.time_ns,
        )?;
        let time_ns = parent
            .key
            .time_ns
            .checked_add(channel.min_delay_ns)
            .ok_or(ExecutionError::Time(TimeError::ArrivalOverflow))?;
        ChildEmission {
            target: channel.target,
            kind: EventKind::RemoteArrival,
            payload,
            time_ns,
        }
        .emit(origin, cursor, parent, children)?;
    }
    suffix.emit(parent, cursor, children)
}
