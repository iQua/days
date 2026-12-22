//! Round-robin service at one egress. Selection uses eligible ranks. Only the
//! post-removal check for a drained DRR class inspects paused waiters.

use super::pfc::{egress, host, order, threshold};
use super::*;
use crate::{DrrSchedulerState, MechanismTransitionRecord, WrrSchedulerState};

fn valid(shares: &[u64], counters: usize, cursor: u64) -> bool {
    if cursor >= shares.len() as u64 || counters != shares.len() {
        return false;
    }
    let mut i = 0;
    while i < shares.len() {
        if shares[i] == 0 {
            return false;
        }
        i += 1;
    }
    true
}

#[inline]
fn head(packets: &[PacketDescriptor], count: usize, class: usize) -> Option<usize> {
    let mut i = 0;
    while i < packets.len() {
        if let Some(found) = scheduler_class(packets[i].flow, count) {
            if found == class {
                return Some(i);
            }
        }
        i += 1;
    }
    None
}

/// A paused class keeps its balance. Even after a resume, spend a
/// sufficient balance before granting more bytes.
fn refill(
    state: &mut DrrSchedulerState,
    packets: &[PacketDescriptor],
    node: NodeId,
) -> Result<(), ExecutionError> {
    let count = state.quanta_bytes.len();
    let mut class = 0;
    while class < count {
        if let Some(position) = head(packets, count, class) {
            let deficit = state.deficits_bytes[class];
            if deficit < packets[position].size_bytes {
                state.deficits_bytes[class] = deficit
                    .checked_add(state.quanta_bytes[class])
                    .ok_or(ExecutionError::InvalidSchedulerState(node))?;
            }
        }
        class += 1;
    }
    Ok(())
}

pub(super) fn drr(
    state: &mut DrrSchedulerState,
    packets: &[PacketDescriptor],
    node: NodeId,
) -> Result<Option<(usize, u128)>, ExecutionError> {
    if !valid(
        &state.quanta_bytes,
        state.deficits_bytes.len(),
        state.current_class,
    ) {
        return Err(ExecutionError::InvalidSchedulerState(node));
    }
    let count = state.quanta_bytes.len();
    let mut current = state.current_class as usize;
    let mut steps = 0_u128;
    loop {
        if let Some(position) = head(packets, count, current) {
            let size = packets[position].size_bytes;
            if size <= state.deficits_bytes[current] {
                state.deficits_bytes[current] -= size;
                state.current_class = current as u64;
                return Ok(Some((position, steps)));
            }
        }
        current += 1;
        steps += 1;
        if current == count {
            refill(state, packets, node)?;
            current = 0;
        }
    }
}

pub(super) fn wrr(
    state: &mut WrrSchedulerState,
    packets: &[PacketDescriptor],
    node: NodeId,
) -> Result<Option<(usize, u128)>, ExecutionError> {
    if !valid(
        &state.weights,
        state.packets_sent_in_round.len(),
        state.current_class,
    ) {
        return Err(ExecutionError::InvalidSchedulerState(node));
    }
    let count = state.weights.len();
    let mut current = state.current_class as usize;
    loop {
        if state.packets_sent_in_round[current] < state.weights[current] {
            if let Some(position) = head(packets, count, current) {
                state.packets_sent_in_round[current] += 1;
                state.current_class = current as u64;
                return Ok(Some((position, 0)));
            }
        }
        state.packets_sent_in_round[current] = 0;
        current = (current + 1) % count;
    }
}

pub(super) fn drain<Fair>(
    scheduler: &mut SchedulerKind<Fair>,
    remaining: &impl host::Queue,
    flow: impl Fn(PayloadId) -> Option<FlowId>,
) {
    let SchedulerKind::DeficitRoundRobin(state) = scheduler else {
        return;
    };
    let class = state.current_class as usize;
    if state.deficits_bytes[class] == 0 {
        return;
    }
    let (left, right) = remaining.slices();
    let mut i = 0;
    while i < left.len() + right.len() {
        if let Some(id) = flow(pfc::at(left, right, i)) {
            if let Some(found) = scheduler_class(id, state.quanta_bytes.len()) {
                if found == class {
                    return;
                }
            }
        }
        i += 1;
    }
    state.deficits_bytes[class] = 0;
}

/// Only the cursor and counters can change. The record copies the fixed
/// parameters from the committed state.
pub(super) struct Before {
    cursor: u64,
    counters: Vec<u64>,
}

#[inline(always)]
pub(super) fn snapshot<Fair>(scheduler: &SchedulerKind<Fair>, full: bool) -> Option<Before> {
    if !full {
        return None;
    }
    match scheduler {
        SchedulerKind::DeficitRoundRobin(state) => Some(Before {
            cursor: state.current_class,
            counters: state.deficits_bytes.clone(),
        }),
        SchedulerKind::WeightedRoundRobin(state) => Some(Before {
            cursor: state.current_class,
            counters: state.packets_sent_in_round.clone(),
        }),
        _ => None,
    }
}

fn scheduler_packets(packets: &[PacketDescriptor]) -> Vec<crate::SchedulerPacket> {
    let mut rows = Vec::with_capacity(packets.len());
    let mut i = 0;
    while i < packets.len() {
        rows.push(scheduler_packet(packets[i]));
        i += 1;
    }
    rows
}

#[inline(always)]
pub(super) fn record<Fair>(
    parent: Event,
    queue_id: u64,
    before: Option<Before>,
    scheduler: &SchedulerKind<Fair>,
    packets: &[PacketDescriptor],
    selected_payload: PayloadId,
    scan_steps: u128,
) -> Option<MechanismTransitionRecord> {
    match (before, scheduler) {
        (Some(before), SchedulerKind::DeficitRoundRobin(after)) => {
            Some(MechanismTransitionRecord::Drr(crate::DrrTransitionRecord {
                key: parent.key,
                node: parent.target,
                queue_id,
                class_count: after.quanta_bytes.len() as u64,
                quanta_bytes: after.quanta_bytes.clone(),
                before_deficits_bytes: before.counters,
                before_current_class: before.cursor,
                scan_steps,
                eligible_packets: scheduler_packets(packets),
                selected_payload,
                after_deficits_bytes: after.deficits_bytes.clone(),
                after_current_class: after.current_class,
            }))
        }
        (Some(before), SchedulerKind::WeightedRoundRobin(after)) => {
            Some(MechanismTransitionRecord::Wrr(crate::WrrTransitionRecord {
                key: parent.key,
                node: parent.target,
                queue_id,
                class_count: after.weights.len() as u64,
                weights: after.weights.clone(),
                before_packets_sent: before.counters,
                before_current_class: before.cursor,
                eligible_packets: scheduler_packets(packets),
                selected_payload,
                after_packets_sent: after.packets_sent_in_round.clone(),
                after_current_class: after.current_class,
            }))
        }
        _ => None,
    }
}

/// The scheduler's selection among the eligible packets, with what its record needs.
pub(super) struct Choice {
    pub rank: usize,
    steps: u128,
    before: Option<Before>,
}

#[inline(always)]
pub(super) fn choose<Fair>(
    scheduler: &mut SchedulerKind<Fair>,
    packets: &[PacketDescriptor],
    node: NodeId,
    full: bool,
) -> Result<Option<Choice>, ExecutionError> {
    let before = snapshot(scheduler, full);
    let Some((rank, steps)) = scheduler_select_position(scheduler, packets, node)? else {
        return Ok(None);
    };
    Ok(Some(Choice {
        rank,
        steps,
        before,
    }))
}

pub(super) struct Service {
    pub payload: PayloadId,
    pub packet: PacketDescriptor,
    pub update: threshold::Update,
    pub row: Option<MechanismTransitionRecord>,
}

/// Commits the choice to service. `incoming` is the link that the winner came by.
#[allow(clippy::too_many_arguments)]
#[inline(never)]
pub(super) fn serve<Fair, K: order::Lane, Q: host::Queue>(
    parent: Event,
    queue_id: u64,
    scheduler: &mut SchedulerKind<Fair>,
    eligible: &order::Eligible,
    choice: Choice,
    incoming: Option<LinkId>,
    buffer: egress::Buffer<'_, K>,
    queue: &mut Q,
    busy: &mut Option<PayloadId>,
    flow: impl Fn(PayloadId) -> Option<FlowId>,
) -> Result<Service, ExecutionError> {
    let selected = eligible.winner(choice.rank, incoming);
    let started = egress::start(
        parent,
        queue_id,
        selected,
        buffer,
        queue,
        busy,
        #[inline(always)]
        |_, _| Ok(()),
    );
    // Claim established an idle port. A reservation proves removal, even
    // if a subsequent PFC or waiting-byte check rejects the step.
    if busy.is_some() {
        drain(scheduler, queue, flow);
    }
    let (payload, update) = started?;
    Ok(Service {
        payload,
        packet: selected.packet,
        update,
        row: record(
            parent,
            queue_id,
            choice.before,
            scheduler,
            &eligible.packets,
            payload,
            choice.steps,
        ),
    })
}
