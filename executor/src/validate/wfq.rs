//! Evidence of historical bypass at a monitored WFQ egress.
//! Structural validation has checked the inventory, order, positive
//! weights, nonzero denominators, class bounds and descriptor references.

use crate::scalar::wfq::{Arithmetic, Tags};
use crate::{ExactRational as Q, FlowId, PacketDescriptor, PayloadId, WfqSchedulerState};
use num_bigint::BigUint;

pub(super) enum BypassRefusal {
    Uncontrolled(usize),
    Departures(u64),
}

/// A last tag in service can explain earlier waiters, but only after
/// checking that those priorities really could have been paused.
fn resident<A: Arithmetic>(
    state: &WfqSchedulerState<impl Tags<A::Fraction>, A::Fraction>,
    id: PayloadId,
    read: &impl Fn(PayloadId) -> (PacketDescriptor, u8),
) -> (usize, u8, bool) {
    let (packet, priority) = read(id);
    let class = (packet.flow.0 % state.weights.len() as u64) as usize;
    let tag = state
        .packet_finish_times
        .read(id)
        .expect("validated finish tag");
    (class, priority, A::less(tag, &state.finish_times[class]))
}

fn waiting<A: Arithmetic>(
    state: &WfqSchedulerState<impl Tags<A::Fraction>, A::Fraction>,
    block: &[PayloadId],
    read: &impl Fn(PayloadId) -> (PacketDescriptor, u8),
    skipped: &mut [u8],
) {
    let mut i = 0;
    while i < block.len() {
        let (class, priority, older) = resident::<A>(state, block[i], read);
        if older {
            skipped[class] |= 1 << priority;
        } else {
            // Tags are ordered. A waiting maximum explains all earlier
            // packets in the class, including a packet in service.
            skipped[class] = 0;
        }
        i += 1;
    }
}

fn allowed(mask: u8, controlled: &impl Fn(u8) -> bool) -> bool {
    let mut priority = 0;
    while priority < 8 {
        if mask & (1 << priority) != 0 && !controlled(priority) {
            return false;
        }
        priority += 1;
    }
    true
}

fn check(
    mut skipped: Vec<u8>,
    latest_in_service: Option<usize>,
    controlled: impl Fn(u8) -> bool,
    departures: u64,
) -> Result<Option<Vec<u8>>, BypassRefusal> {
    let mut departed = 0;
    let mut class = 0;
    while class < skipped.len() {
        let mask = skipped[class];
        if mask != 0 {
            if !allowed(mask, &controlled) {
                return Err(BypassRefusal::Uncontrolled(class));
            }
            if matches!(latest_in_service, Some(c) if c == class) {
                skipped[class] = 0;
            } else {
                departed += 1;
            }
        }
        class += 1;
    }
    if departed > departures {
        return Err(BypassRefusal::Departures(departed));
    }
    Ok((departed != 0).then_some(skipped))
}

pub(super) fn bypassed_priorities<A: Arithmetic>(
    state: &WfqSchedulerState<impl Tags<A::Fraction>, A::Fraction>,
    serving: Option<PayloadId>,
    queue: (&[PayloadId], &[PayloadId]),
    read: impl Fn(PayloadId) -> (PacketDescriptor, u8),
    controlled: impl Fn(u8) -> bool,
    departures: u64,
) -> Result<Option<Vec<u8>>, BypassRefusal> {
    let mut skipped = vec![0; state.weights.len()];
    let mut latest = None;
    if let Some(id) = serving {
        let (class, priority, older) = resident::<A>(state, id, &read);
        if older {
            skipped[class] = 1 << priority;
        } else {
            latest = Some(class);
        }
    }
    waiting::<A>(state, queue.0, &read, &mut skipped);
    waiting::<A>(state, queue.1, &read, &mut skipped);
    check(skipped, latest, controlled, departures)
}

/// A route explains a gap only at a priority outside the bypassed set.
pub(super) fn route(masks: &mut [u8], flow: FlowId, priorities: u8) {
    let class = (flow.0 % masks.len() as u64) as usize;
    if priorities & !masks[class] != 0 {
        masks[class] = 0;
    }
}

pub(super) enum ClassRefusal {
    Empty,
    Weight(usize),
    Lengths,
}

/// Every class has a positive weight, a finish time and an active count.
pub(super) fn classes<T, Q>(state: &WfqSchedulerState<T, Q>) -> Result<(), ClassRefusal> {
    if state.weights.is_empty() {
        return Err(ClassRefusal::Empty);
    }
    let mut class = 0;
    while class < state.weights.len() {
        if state.weights[class] == 0 {
            return Err(ClassRefusal::Weight(class));
        }
        class += 1;
    }
    if state.finish_times.len() != state.weights.len()
        || state.active_packets.len() != state.weights.len()
    {
        return Err(ClassRefusal::Lengths);
    }
    Ok(())
}

/// Counts `block` in the classes of its flows. `flow` reads the flow of a held packet.
/// The error is the class whose count overflows.
pub(super) fn count(
    counts: &mut [u64],
    block: &[PayloadId],
    flow: &impl Fn(PayloadId) -> FlowId,
) -> Result<(), usize> {
    let mut i = 0;
    while i < block.len() {
        let class = (flow(block[i]).0 % counts.len() as u64) as usize;
        let Some(next) = counts[class].checked_add(1) else {
            return Err(class);
        };
        counts[class] = next;
        i += 1;
    }
    Ok(())
}

/// The counts of the port are those of its packets.
pub(super) fn agrees(counts: &[u64], found: &[u64]) -> bool {
    if counts.len() != found.len() {
        return false;
    }
    let mut class = 0;
    while class < counts.len() {
        if counts[class] != found[class] {
            return false;
        }
        class += 1;
    }
    true
}

/// Whether the fraction has a value: `Ratio::new_raw` also makes one with a zero denominator.
pub(super) fn defined(fraction: &Q) -> bool {
    *fraction.denom() != BigUint::from(0_u64)
}

/// Whether each packet of the block has a finish tag.
pub(super) fn tagged<F>(state: &WfqSchedulerState<impl Tags<F>, F>, block: &[PayloadId]) -> bool {
    let mut i = 0;
    while i < block.len() {
        if state.packet_finish_times.read(block[i]).is_none() {
            return false;
        }
        i += 1;
    }
    true
}

/// The time of the first pending event, if the clock of the port is ahead of it.
pub(super) fn overtaken<T, F>(state: &WfqSchedulerState<T, F>, first: Option<u64>) -> Option<u64> {
    match first {
        Some(first) if state.last_updated_ns > first => Some(first),
        _ => None,
    }
}

/// The packets wait in the order of their finish tags: `finish` is not below the tag before it.
pub(super) fn follows<A: Arithmetic>(previous: Option<&A::Fraction>, finish: &A::Fraction) -> bool {
    match previous {
        Some(previous) => !A::less(finish, previous),
        None => true,
    }
}
