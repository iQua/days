//! Exact weighted fair queueing at one switch egress.
//!
//! The virtual clock measures fluid service in bits. Physical service
//! can get ahead of it, or lag behind while a priority is paused.

use super::{ExecutionError, NodeId, PacketDescriptor, PayloadId, pfc, queue, scheduler_class};
use crate::{ExactRational as Q, WfqSchedulerState};
use num_bigint::BigUint;
use std::collections::BTreeMap;

/// Operations supplied by num-bigint and num-rational. The caller chooses
/// the units, comparisons, nonzero divisors and bounds on subtraction.
pub(crate) trait Arithmetic {
    type Fraction;
    type Natural;

    fn zero() -> Self::Fraction;
    fn copy(x: &Self::Fraction) -> Self::Fraction;
    fn repeated(x: Self::Fraction, count: usize) -> Vec<Self::Fraction>;
    fn fill(xs: &mut [Self::Fraction], x: Self::Fraction);
    fn copy_slice(xs: &[Self::Fraction]) -> Vec<Self::Fraction>;
    fn fraction(a: u64, b: u64, divisor: u64) -> Self::Fraction;
    fn less(x: &Self::Fraction, y: &Self::Fraction) -> bool;
    fn equal(x: &Self::Fraction, y: &Self::Fraction) -> bool;
    fn add(x: &Self::Fraction, y: Self::Fraction) -> Self::Fraction;
    fn sub(x: &Self::Fraction, y: &Self::Fraction) -> Self::Fraction;
    fn mul(x: Self::Fraction, n: &Self::Natural) -> Self::Fraction;
    fn div(x: Self::Fraction, n: Self::Natural) -> Self::Fraction;
    fn natural(n: u64) -> Self::Natural;
    fn increase(n: &mut Self::Natural, w: u64);
}

pub(crate) struct Exact;

impl Arithmetic for Exact {
    type Fraction = Q;
    type Natural = BigUint;

    #[inline]
    fn zero() -> Q {
        Q::from_integer(0_u8.into())
    }
    #[inline]
    fn copy(x: &Q) -> Q {
        x.clone()
    }
    #[inline]
    fn repeated(x: Q, count: usize) -> Vec<Q> {
        vec![x; count]
    }
    #[inline]
    fn fill(xs: &mut [Q], x: Q) {
        xs.fill(x);
    }
    #[inline]
    fn copy_slice(xs: &[Q]) -> Vec<Q> {
        xs.to_vec()
    }
    #[inline]
    fn fraction(a: u64, b: u64, divisor: u64) -> Q {
        Q::new(BigUint::from(a) * BigUint::from(b), BigUint::from(divisor))
    }
    #[inline]
    fn less(x: &Q, y: &Q) -> bool {
        x < y
    }
    #[inline]
    fn equal(x: &Q, y: &Q) -> bool {
        x == y
    }
    #[inline]
    fn add(x: &Q, y: Q) -> Q {
        x + y
    }
    #[inline]
    fn sub(x: &Q, y: &Q) -> Q {
        x - y
    }
    #[inline]
    fn mul(x: Q, n: &BigUint) -> Q {
        x * n
    }
    #[inline]
    fn div(x: Q, n: BigUint) -> Q {
        x / n
    }
    #[inline]
    fn natural(n: u64) -> BigUint {
        n.into()
    }
    #[inline]
    fn increase(n: &mut BigUint, w: u64) {
        *n += w;
    }
}

/// Finish tags stay keyed by payload from admission through completion.
pub(crate) trait Tags<Fraction = Q> {
    fn empty() -> Self;
    fn read(&self, id: PayloadId) -> Option<&Fraction>;
    fn store(&mut self, id: PayloadId, finish: Fraction) -> Option<Fraction>;
    fn erase(&mut self, id: PayloadId) -> Option<Fraction>;
}

impl Tags for BTreeMap<PayloadId, Q> {
    fn empty() -> Self {
        Self::new()
    }
    #[inline]
    fn read(&self, id: PayloadId) -> Option<&Q> {
        self.get(&id)
    }
    #[inline]
    fn store(&mut self, id: PayloadId, finish: Q) -> Option<Q> {
        self.insert(id, finish)
    }
    #[inline]
    fn erase(&mut self, id: PayloadId) -> Option<Q> {
        self.remove(&id)
    }
}

pub(crate) fn initial<A: Arithmetic, T: Tags<A::Fraction>>(
    weights: Vec<u64>,
) -> WfqSchedulerState<T, A::Fraction> {
    WfqSchedulerState {
        finish_times: A::repeated(A::zero(), weights.len()),
        active_packets: vec![0; weights.len()],
        weights,
        virtual_time: A::zero(),
        last_updated_ns: 0,
        packet_finish_times: T::empty(),
    }
}

#[inline(always)]
fn idle(counts: &[u64]) -> bool {
    let mut i = 0;
    while i < counts.len() {
        if counts[i] != 0 {
            return false;
        }
        i += 1;
    }
    true
}

/// Sum the weights of the fluid backlog and locate its next departure.
/// A class can still contribute after its last physical packet departed.
#[inline(always)]
fn frontier<A: Arithmetic>(
    weights: &[u64],
    finishes: &[A::Fraction],
    time: &A::Fraction,
) -> (A::Natural, Option<usize>) {
    let mut weight = A::natural(0);
    let mut next: Option<usize> = None;
    let mut i = 0;
    while i < finishes.len() {
        if A::less(time, &finishes[i]) {
            A::increase(&mut weight, weights[i]);
            match next {
                Some(j) if !A::less(&finishes[i], &finishes[j]) => {}
                _ => next = Some(i),
            }
        }
        i += 1;
    }
    (weight, next)
}

#[inline(always)]
fn advance<A: Arithmetic>(
    weights: &[u64],
    finishes: &[A::Fraction],
    time: &mut A::Fraction,
    previous_ns: u64,
    now: u64,
    rate: u64,
    node: NodeId,
) -> Result<(), ExecutionError> {
    let elapsed = now
        .checked_sub(previous_ns)
        .ok_or(ExecutionError::NonMonotoneWfqTime {
            node,
            previous_ns,
            current_ns: now,
        })?;
    if elapsed == 0 {
        return Ok(());
    }
    let mut work = A::fraction(elapsed, rate, 1_000_000_000);
    loop {
        let (weight, next) = frontier::<A>(weights, finishes, time);
        let Some(i) = next else {
            // There is no fluid work left. Never bank an idle interval.
            break;
        };
        let cost = A::mul(A::sub(&finishes[i], time), &weight);
        if A::less(&work, &cost) {
            *time = A::add(time, A::div(work, weight));
            break;
        }
        *time = A::copy(&finishes[i]);
        if A::equal(&work, &cost) {
            break;
        }
        work = A::sub(&work, &cost);
    }
    Ok(())
}

#[inline(always)]
fn stamp<A: Arithmetic>(
    time: &A::Fraction,
    previous: &A::Fraction,
    bytes: u64,
    weight: u64,
) -> A::Fraction {
    let service = A::fraction(bytes, 8, weight);
    if A::less(time, previous) {
        A::add(previous, service)
    } else {
        A::add(time, service)
    }
}

/// Bisect the sorted tags for the first strictly larger one, retaining arrival order on ties.
/// An unchecked missing tag matters only if the search reads it.
#[inline(always)]
fn rank<A: Arithmetic>(
    tags: &impl Tags<A::Fraction>,
    block: &[PayloadId],
    finish: &A::Fraction,
    node: NodeId,
) -> Result<usize, ExecutionError> {
    let mut lo = 0;
    let mut hi = block.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let payload = block[mid];
        let tag = tags
            .read(payload)
            .ok_or(ExecutionError::MissingWfqFinishTag { node, payload })?;
        if A::less(finish, tag) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    Ok(lo)
}

#[inline(always)]
fn place<A: Arithmetic>(
    tags: &mut impl Tags<A::Fraction>,
    queue: &mut (impl pfc::host::Queue + queue::Waiting),
    id: PayloadId,
    finish: A::Fraction,
    node: NodeId,
) -> Result<(), ExecutionError> {
    let (left, right) = queue.slices();
    let mut position = rank::<A>(tags, left, &finish, node)?;
    if position == left.len() {
        position += rank::<A>(tags, right, &finish, node)?;
    }
    if tags.store(id, finish).is_some() {
        return Err(ExecutionError::InvalidSchedulerState(node));
    }
    queue.put(position, id);
    Ok(())
}

#[inline(always)]
pub(super) fn enqueue<A: Arithmetic>(
    state: &mut WfqSchedulerState<impl Tags<A::Fraction>, A::Fraction>,
    waiting: &mut (impl pfc::host::Queue + queue::Waiting),
    packet: PacketDescriptor,
    now: u64,
    rate: u64,
    node: NodeId,
) -> Result<(), ExecutionError> {
    let class = scheduler_class(packet.flow, state.weights.len())
        .ok_or(ExecutionError::InvalidSchedulerState(node))?;
    if state.weights[class] == 0
        || state.finish_times.len() != state.weights.len()
        || state.active_packets.len() != state.weights.len()
    {
        return Err(ExecutionError::InvalidSchedulerState(node));
    }
    if now < state.last_updated_ns {
        return Err(ExecutionError::NonMonotoneWfqTime {
            node,
            previous_ns: state.last_updated_ns,
            current_ns: now,
        });
    }
    if idle(&state.active_packets) {
        state.virtual_time = A::zero();
        A::fill(&mut state.finish_times, A::zero());
    } else {
        advance::<A>(
            &state.weights,
            &state.finish_times,
            &mut state.virtual_time,
            state.last_updated_ns,
            now,
            rate,
            node,
        )?;
    }
    let finish = stamp::<A>(
        &state.virtual_time,
        &state.finish_times[class],
        packet.size_bytes,
        state.weights[class],
    );
    state.finish_times[class] = A::copy(&finish);
    place::<A>(
        &mut state.packet_finish_times,
        waiting,
        packet.id,
        finish,
        node,
    )?;
    state.active_packets[class] = state.active_packets[class]
        .checked_add(1)
        .ok_or(ExecutionError::CounterOverflow(node))?;
    state.last_updated_ns = now;
    Ok(())
}

#[inline(always)]
pub(super) fn selected<Fraction>(
    tags: &impl Tags<Fraction>,
    payload: PayloadId,
    node: NodeId,
) -> Result<(), ExecutionError> {
    tags.read(payload)
        .ok_or(ExecutionError::MissingWfqFinishTag { node, payload })?;
    Ok(())
}

#[inline(always)]
pub(super) fn complete<A: Arithmetic>(
    state: &mut WfqSchedulerState<impl Tags<A::Fraction>, A::Fraction>,
    packet: PacketDescriptor,
    now: u64,
    rate: u64,
    node: NodeId,
) -> Result<(), ExecutionError> {
    let class = scheduler_class(packet.flow, state.weights.len())
        .ok_or(ExecutionError::InvalidSchedulerState(node))?;
    if state.weights[class] == 0
        || state.finish_times.len() != state.weights.len()
        || state.active_packets.len() != state.weights.len()
        || state.active_packets[class] == 0
    {
        return Err(ExecutionError::InvalidSchedulerState(node));
    }
    advance::<A>(
        &state.weights,
        &state.finish_times,
        &mut state.virtual_time,
        state.last_updated_ns,
        now,
        rate,
        node,
    )?;
    state
        .packet_finish_times
        .erase(packet.id)
        .ok_or(ExecutionError::MissingWfqFinishTag {
            node,
            payload: packet.id,
        })?;
    state.active_packets[class] -= 1;
    if idle(&state.active_packets) {
        state.virtual_time = A::zero();
        state.finish_times[class] = A::zero();
    }
    state.last_updated_ns = now;
    Ok(())
}

/// Snapshot after an arrival, selection or completion, or at a cut.
#[inline(always)]
pub(crate) fn snapshot<A: Arithmetic>(
    state: &WfqSchedulerState<impl Tags<A::Fraction>, A::Fraction>,
) -> crate::WfqReplayState<A::Fraction> {
    crate::WfqReplayState {
        virtual_time: A::copy(&state.virtual_time),
        last_updated_ns: state.last_updated_ns,
        finish_times: A::copy_slice(&state.finish_times),
        active_packets: state.active_packets.clone(),
    }
}

fn tag<A: Arithmetic>(
    tags: &impl Tags<A::Fraction>,
    id: PayloadId,
    node: NodeId,
) -> Result<A::Fraction, ExecutionError> {
    let tag = tags
        .read(id)
        .ok_or(ExecutionError::MissingWfqFinishTag { node, payload: id })?;
    Ok(A::copy(tag))
}

pub(crate) fn listed<A: Arithmetic>(
    tags: &impl Tags<A::Fraction>,
    packet: PacketDescriptor,
    priority: u8,
    node: NodeId,
) -> Result<crate::WfqQueuedPacket<A::Fraction>, ExecutionError> {
    Ok(crate::WfqQueuedPacket {
        packet: super::scheduler_packet(packet),
        pfc_priority: priority,
        finish: tag::<A>(tags, packet.id, node)?,
    })
}

fn append<A: Arithmetic>(
    tags: &impl Tags<A::Fraction>,
    node: NodeId,
    block: &[PayloadId],
    read: &impl Fn(PayloadId) -> Result<(PacketDescriptor, u8), ExecutionError>,
    result: &mut Vec<crate::WfqQueuedPacket<A::Fraction>>,
) -> Result<(), ExecutionError> {
    let mut i = 0;
    while i < block.len() {
        let (packet, priority) = read(block[i])?;
        result.push(listed::<A>(tags, packet, priority, node)?);
        i += 1;
    }
    Ok(())
}

/// At selection the winner comes first, followed by the physical queue.
/// At a checkpoint service is reported separately.
pub(crate) fn listing<A: Arithmetic>(
    tags: &impl Tags<A::Fraction>,
    node: NodeId,
    selected: Option<(PacketDescriptor, u8)>,
    waiting: (&[PayloadId], &[PayloadId]),
    read: impl Fn(PayloadId) -> Result<(PacketDescriptor, u8), ExecutionError>,
) -> Result<Vec<crate::WfqQueuedPacket<A::Fraction>>, ExecutionError> {
    let (left, right) = waiting;
    let mut result = Vec::with_capacity(left.len() + right.len() + usize::from(selected.is_some()));
    if let Some((packet, priority)) = selected {
        result.push(listed::<A>(tags, packet, priority, node)?);
    }
    append::<A>(tags, node, left, &read, &mut result)?;
    append::<A>(tags, node, right, &read, &mut result)?;
    Ok(result)
}

/// Lookup for an imported queue. In particular, a flow need not be
/// present in the local image when its priority is not required.
pub(crate) fn lookup(
    packets: &[PacketDescriptor],
    flows: &[crate::FlowDescriptor],
    monitored: bool,
    id: PayloadId,
) -> Result<(PacketDescriptor, u8), ExecutionError> {
    let mut i = 0;
    while i < packets.len() && packets[i].id.0 != id.0 {
        i += 1;
    }
    if i == packets.len() {
        return Err(ExecutionError::UnknownPacket(id));
    }
    let packet = packets[i];
    if !monitored {
        return Ok((packet, 0));
    }
    let mut j = 0;
    while j < flows.len() {
        let flow = &flows[j];
        if flow.id.0 == packet.flow.0 {
            return Ok((packet, flow.packet_priority(packet.kind)));
        }
        j += 1;
    }
    Err(ExecutionError::UnknownFlow(packet.flow))
}

/// Full observation from the state after this transition. A completion
/// carries no tag. The CSV pairs it with its service by payload.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(super) fn record<A: Arithmetic>(
    kind: crate::WfqTransitionKind,
    key: super::EventKey,
    node: NodeId,
    queue_slot: usize,
    rate_bps: u64,
    state: &WfqSchedulerState<impl Tags<A::Fraction>, A::Fraction>,
    packet: PacketDescriptor,
    pfc_priority: u8,
    queued_packets: Vec<crate::WfqQueuedPacket<A::Fraction>>,
    paused_priorities: Vec<u8>,
) -> Result<crate::WfqTransitionRecord<A::Fraction>, ExecutionError> {
    use crate::WfqTransitionKind;
    let (virtual_start, finish) = match kind {
        WfqTransitionKind::Enqueue => {
            let finish = tag::<A>(&state.packet_finish_times, packet.id, node)?;
            let class = scheduler_class(packet.flow, state.weights.len())
                .ok_or(ExecutionError::InvalidSchedulerState(node))?;
            let service = A::fraction(packet.size_bytes, 8, state.weights[class]);
            (Some(A::sub(&finish, &service)), Some(finish))
        }
        WfqTransitionKind::Select => (
            None,
            Some(tag::<A>(&state.packet_finish_times, packet.id, node)?),
        ),
        WfqTransitionKind::Complete => (None, None),
    };
    Ok(crate::WfqTransitionRecord {
        key,
        node,
        queue_id: queue_slot as u64,
        kind,
        rate_bps,
        weights: state.weights.clone(),
        packet: super::scheduler_packet(packet),
        virtual_start,
        finish,
        after: snapshot::<A>(state),
        queued_packets,
        paused_priorities,
        pfc_priority,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every sorted run of up to eight tags over three finishes, the middle one unreduced.
    #[test]
    fn rank_follows_equal_finishes() {
        let ratio = |a: u8, b: u8| Q::new_raw(a.into(), b.into());
        let finishes = [ratio(1, 3), ratio(2, 4), ratio(5, 7)];
        for n in 0..=8_u64 {
            for a in 0..=n {
                for b in a..=n {
                    let finish = |i| &finishes[usize::from(i >= a) + usize::from(i >= b)];
                    let block: Vec<_> = (0..n).map(PayloadId).collect();
                    let tags: BTreeMap<_, _> =
                        block.iter().map(|&id| (id, finish(id.0).clone())).collect();
                    for (finish, ahead) in [
                        (ratio(0, 1), 0),
                        (ratio(1, 3), a),
                        (ratio(1, 2), b),
                        (ratio(5, 7), n),
                    ] {
                        let got = rank::<Exact>(&tags, &block, &finish, NodeId(2));
                        assert_eq!(got, Ok(ahead as usize));
                    }
                }
            }
        }
    }

    #[test]
    fn rank_refuses_a_missing_tag_it_reads() {
        let (node, payload) = (NodeId(2), PayloadId(5));
        assert_eq!(
            rank::<Exact>(&BTreeMap::new(), &[payload], &Exact::zero(), node),
            Err(ExecutionError::MissingWfqFinishTag { node, payload })
        );
    }
}
