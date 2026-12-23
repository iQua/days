//! HPCC host and switch transition helpers for Scalar and CPU execution.
//!
//! Kept out-of-line (`#[cold] #[inline(never)]` at dispatch call sites) so non-HPCC
//! scenarios incur zero branch or code-layout cost.

use super::*;
use crate::hpcc::{self, HpccDataHeader, HpccGenerator, HpccIntHop, HpccPacketInt, SwitchIntState};
use crate::{
    FlowGeneratorState, RoceAckHeader, RoceEmission, RoceReceiverAction, RoceReceiverState,
};

/// An HPCC INT prefix emitted across an LP boundary on `TxReady` (collected by CPU
/// round outboxes, or delivered immediately in Scalar).
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct OutboundHpccInt {
    pub target: NodeId,
    pub packet: PacketDescriptor,
    pub record: HpccPacketInt,
}

/// Whether a host has HPCC state or an HPCC sender.
pub(super) fn hosts_have_hpcc(hosts: &[HostState]) -> bool {
    let mut host = 0;
    while host < hosts.len() {
        if hosts[host].hpcc_state().is_some() || sends_hpcc(&hosts[host].generators) {
            return true;
        }
        host += 1;
    }
    false
}

fn sends_hpcc(generators: &[FlowGeneratorState]) -> bool {
    let mut sender = 0;
    while sender < generators.len() {
        if matches!(generators[sender].kind, FlowGeneratorKind::Hpcc(_)) {
            return true;
        }
        sender += 1;
    }
    false
}

/// Wire size of packet `psn` (`min(mtu, total - psn) + int_wire_bytes`).
#[inline(always)]
pub(crate) fn packet_wire_bytes(sender: &HpccGenerator, psn: u64) -> Option<u64> {
    let payload = hpcc::packet_payload_bytes(sender.pacer.mtu_bytes, sender.pacer.total_bytes, psn);
    payload.checked_add(sender.int_wire_bytes)
}

/// Credit quanta cost of a packet with wire size `wire_bytes`.
#[inline(always)]
const fn packet_cost(wire_bytes: u64) -> u128 {
    (wire_bytes as u128) * (hpcc::BITS_PER_BYTE_NS as u128)
}

/// Status of an armed HPCC pacer's pending tick.
pub(crate) fn armed_status(sender: &HpccGenerator) -> GeneratorStatus {
    if sender.next_psn >= sender.pacer.total_bytes
        || hpcc::window_bound(sender.next_psn, sender.snd_una, sender.window_bytes)
    {
        return GeneratorStatus::Blocked;
    }
    let Some(wire_bytes) = packet_wire_bytes(sender, sender.next_psn) else {
        return GeneratorStatus::Blocked;
    };
    let tick = u128::from(sender.current_rate_bps) * u128::from(sender.pacer.pacing_interval_ns);
    let covered = sender
        .pacer
        .credit_quanta
        .checked_add(tick)
        .is_some_and(|credit| credit >= packet_cost(wire_bytes));
    if covered {
        GeneratorStatus::Scheduled
    } else {
        GeneratorStatus::Blocked
    }
}

/// Settled generator status after a transition.
pub(crate) fn settled_status(
    sender: &HpccGenerator,
    parked_status: GeneratorStatus,
) -> GeneratorStatus {
    if sender.snd_una >= sender.pacer.total_bytes {
        GeneratorStatus::Finished
    } else if sender.pacer_armed {
        armed_status(sender)
    } else {
        parked_status
    }
}

/// Mirror settled status and outstanding payload bytes into the generator envelope.
pub(crate) fn settle_sender(
    generator: &mut FlowGeneratorState,
    sender: &HpccGenerator,
    parked_status: GeneratorStatus,
) {
    generator.next_emission.status = settled_status(sender, parked_status);
    let outstanding = generator.bytes_emitted - sender.snd_una;
    generator.feedback.outstanding_bytes = outstanding;
    generator.feedback.unacknowledged_bytes = outstanding;
}

/// First pacing grid point strictly after `now_ns`, or `None` on overflow.
pub(crate) fn restart_time_ns(sender: &HpccGenerator, now_ns: u64) -> Option<u64> {
    let first = sender.pacer.first_pacing_time_ns;
    let interval = sender.pacer.pacing_interval_ns;
    if now_ns < first {
        return Some(first);
    }
    let elapsed_ticks = (now_ns - first) / interval;
    elapsed_ticks
        .checked_add(1)
        .and_then(|ticks| ticks.checked_mul(interval))
        .and_then(|offset| first.checked_add(offset))
}

/// Pacing credit of a sender whose window opens `waited_ns` after its floor. Pacing runs on while
/// the window is closed, so the wait adds credit at the current rate, but the tick that follows at
/// once never has more than the next packet costs.
fn released_credit(sender: &HpccGenerator, waited_ns: u64) -> u128 {
    let credit = sender.pacer.credit_quanta;
    let Some(wire_bytes) = packet_wire_bytes(sender, sender.next_psn) else {
        return credit;
    };
    let rate = u128::from(sender.current_rate_bps);
    let tick = rate * u128::from(sender.pacer.pacing_interval_ns);
    let missing = packet_cost(wire_bytes)
        .saturating_sub(tick)
        .saturating_sub(credit);
    let waited = rate * u128::from(waited_ns);
    credit + waited.min(missing)
}

/// Floor-aware restart for a parked HPCC pacer.
pub(crate) fn restart_pacer(
    generator: &mut FlowGeneratorState,
    sender: &mut HpccGenerator,
    now_ns: u64,
    stop_time_ns: u64,
    feedback: bool,
) -> Result<Option<u64>, ExecutionError> {
    let was_window_parked = sender.window_parked;
    sender.window_parked = false;
    if sender.pacer_armed
        || sender.next_psn >= sender.pacer.total_bytes
        || sender.snd_una >= sender.pacer.total_bytes
    {
        return Ok(None);
    }
    if feedback && was_window_parked {
        if hpcc::window_bound(sender.next_psn, sender.snd_una, sender.window_bytes) {
            sender.window_parked = true;
            return Ok(None);
        }
        let floor = generator.next_emission.departure_time_ns;
        if now_ns <= floor {
            if floor <= stop_time_ns {
                sender.pacer_armed = true;
                return Ok(Some(floor));
            }
            generator.next_emission.status = GeneratorStatus::Stopped;
            return Ok(None);
        }
        // Strictly after the floor: start immediately and anchor a fresh grid at `now_ns`.
        sender.pacer.credit_quanta = released_credit(sender, now_ns - floor);
        sender.pacer.first_pacing_time_ns = now_ns;
        generator.next_emission.departure_time_ns = now_ns;
        if now_ns <= stop_time_ns {
            sender.pacer_armed = true;
            return Ok(Some(now_ns));
        }
        generator.next_emission.status = GeneratorStatus::Stopped;
        return Ok(None);
    }
    let time_ns = restart_time_ns(sender, now_ns)
        .ok_or(ExecutionError::GeneratorTimeOverflow(generator.flow))?;
    generator.next_emission.departure_time_ns = time_ns;
    if time_ns <= stop_time_ns {
        sender.pacer_armed = true;
        Ok(Some(time_ns))
    } else {
        generator.next_emission.status = GeneratorStatus::Stopped;
        Ok(None)
    }
}

/// Allocate a fresh payload ID on `node`.
fn allocate(
    node: NodeId,
    count: u64,
    next: &mut u64,
    sourced: &mut u64,
) -> Result<PayloadId, ExecutionError> {
    let exhausted = ExecutionError::PayloadSequenceOverflow(node);
    let id = allocate_payload_id(node, count, *next).ok_or(exhausted)?;
    *next = next.checked_add(1).ok_or(exhausted)?;
    *sourced = sourced
        .checked_add(1)
        .ok_or(ExecutionError::CounterOverflow(node))?;
    Ok(id)
}

/// Parks a queue pair whose host link is paused for its class or out of credit. Returns whether it
/// did.
#[allow(clippy::len_zero)] // The proofs model the length of a set.
#[inline(always)]
pub(super) fn gate_tick(
    position: usize,
    network: &SimulationImage,
    flow: FlowId,
    generator: &mut FlowGeneratorState,
    sender: &HpccGenerator,
    link: &mut Option<Box<crate::HostPfcState>>,
) -> Result<bool, ExecutionError> {
    let Some(link) = link else {
        return Ok(false);
    };
    let Some((controllers, parked, credit)) = link.link_tick_parts_mut::<true>() else {
        return Ok(false);
    };
    let class = usize::from(image_flow_priority(network, flow)?);
    let unsent = sender.next_psn < sender.pacer.total_bytes;
    let blocked = match credit {
        Some(credit) => {
            let needed = if unsent {
                let wire = packet_wire_bytes(sender, sender.next_psn).unwrap_or(u64::MAX);
                credit.packet_units(wire)
            } else {
                0
            };
            credit.available_credits < needed
        }
        None => controllers[class].len() != 0,
    };
    if !blocked {
        return Ok(false);
    }
    if unsent && sender.snd_una < sender.pacer.total_bytes {
        parked[class].insert(position);
    }
    settle_sender(generator, sender, GeneratorStatus::Blocked);
    generator.kind = FlowGeneratorKind::Hpcc(*sender);
    Ok(true)
}

pub(super) struct TickOutcome {
    pub emission: Option<(RoceEmission, u64)>,
    pub tick_ns: Option<u64>,
    pub timer_ns: Option<u64>,
}

#[allow(clippy::too_many_arguments, clippy::type_complexity)]
fn pace_emit(
    generator: &mut FlowGeneratorState,
    sender: &mut HpccGenerator,
    next: &mut u64,
    sourced: &mut u64,
    node: NodeId,
    count: u64,
    now: u64,
    flow: FlowId,
) -> Result<(Option<(RoceEmission, u64)>, Option<u64>), ExecutionError> {
    if sender.next_psn >= sender.pacer.total_bytes {
        return Ok((None, None));
    }
    let overflow = ExecutionError::CounterOverflow(node);
    let tick = pacing_tick_credit(sender.current_rate_bps, sender.pacer.pacing_interval_ns)
        .ok_or(overflow)?;
    sender.pacer.credit_quanta = sender
        .pacer
        .credit_quanta
        .checked_add(tick)
        .ok_or(overflow)?;
    let psn = sender.next_psn;
    let payload_bytes =
        hpcc::packet_payload_bytes(sender.pacer.mtu_bytes, sender.pacer.total_bytes, psn);
    let wire_bytes = payload_bytes
        .checked_add(sender.int_wire_bytes)
        .ok_or(overflow)?;
    let cost = packet_cost(wire_bytes);
    if sender.pacer.credit_quanta < cost {
        return Ok((None, None));
    }
    sender.pacer.credit_quanta -= cost;
    let retransmission = psn < generator.bytes_emitted;
    let outstanding_before = sender.snd_una < generator.bytes_emitted;
    let payload = allocate(node, count, next, sourced)?;
    sender.next_psn = psn + payload_bytes;
    if !retransmission {
        generator.bytes_emitted = sender.next_psn;
        generator.packets_emitted = generator.packets_emitted.checked_add(1).ok_or(overflow)?;
    }
    let timer = if sender.rto_ns != 0 && !outstanding_before {
        let deadline = now
            .checked_add(sender.rto_ns)
            .ok_or(ExecutionError::GeneratorTimeOverflow(flow))?;
        sender.rto_deadline_ns = deadline;
        Some(deadline)
    } else {
        None
    };
    Ok((
        Some((
            RoceEmission {
                psn,
                bytes: payload_bytes,
                retransmission,
                payload,
            },
            wire_bytes,
        )),
        timer,
    ))
}

fn pace_reschedule(
    generator: &mut FlowGeneratorState,
    sender: &mut HpccGenerator,
    emitted: bool,
    now: u64,
    flow: FlowId,
    stop: u64,
) -> Result<(GeneratorStatus, Option<u64>), ExecutionError> {
    if sender.next_psn >= sender.pacer.total_bytes {
        return Ok((GeneratorStatus::Blocked, None));
    }
    let next_tick = now
        .checked_add(sender.pacer.pacing_interval_ns)
        .ok_or(ExecutionError::GeneratorTimeOverflow(flow))?;
    generator.next_emission.departure_time_ns = next_tick;
    if next_tick > stop {
        return Ok((GeneratorStatus::Stopped, None));
    }
    if emitted
        && hpcc::window_bound(sender.next_psn, sender.snd_una, sender.window_bytes)
        && !(sender.rto_ns != 0 && sender.rto_deadline_ns == next_tick)
    {
        sender.window_parked = true;
        return Ok((GeneratorStatus::Blocked, None));
    }
    sender.pacer_armed = true;
    Ok((GeneratorStatus::Blocked, Some(next_tick)))
}

/// Advance one HPCC pacing tick after verifying the host link gate is open.
#[allow(clippy::too_many_arguments)]
pub(super) fn pace(
    generator: &mut FlowGeneratorState,
    sender: &mut HpccGenerator,
    next: &mut u64,
    sourced: &mut u64,
    node: NodeId,
    count: u64,
    parent: Event,
    flow: FlowId,
    stop: u64,
) -> Result<TickOutcome, ExecutionError> {
    if sender.next_psn < sender.pacer.total_bytes
        && hpcc::window_bound(sender.next_psn, sender.snd_una, sender.window_bytes)
    {
        sender.window_parked = true;
        settle_sender(generator, sender, GeneratorStatus::Blocked);
        generator.kind = FlowGeneratorKind::Hpcc(*sender);
        return Ok(TickOutcome {
            emission: None,
            tick_ns: None,
            timer_ns: None,
        });
    }

    let now = parent.key.time_ns;
    let (emission, timer_ns) = pace_emit(generator, sender, next, sourced, node, count, now, flow)?;
    let (parked_status, tick_ns) =
        pace_reschedule(generator, sender, emission.is_some(), now, flow, stop)?;
    settle_sender(generator, sender, parked_status);
    generator.kind = FlowGeneratorKind::Hpcc(*sender);
    Ok(TickOutcome {
        emission,
        tick_ns,
        timer_ns,
    })
}

/// Build an `HpccData` packet descriptor with `size_bytes = wire_bytes`.
pub(super) fn data_packet(
    flow: FlowId,
    now: u64,
    emission: RoceEmission,
    wire_bytes: u64,
) -> Result<PacketDescriptor, ExecutionError> {
    if emission.bytes > u64::from(u32::MAX) {
        return Err(ExecutionError::InconsistentRocePacket {
            flow,
            payload: emission.payload,
        });
    }
    let payload_bytes = emission.bytes as u32;
    Ok(PacketDescriptor {
        id: emission.payload,
        flow,
        size_bytes: wire_bytes,
        ecn_marked: false,
        kind: PacketKind::HpccData(HpccDataHeader {
            psn: emission.psn,
            sent_time_ns: now,
            payload_bytes,
            retransmission: emission.retransmission,
        }),
    })
}

pub(super) struct ReceiverStep {
    pub advance: u64,
    pub feedback: Option<PacketDescriptor>,
    pub ready: bool,
}

/// Apply Go-Back-N receiver arrival to an `HpccData` packet (advancing by `header.payload_bytes`).
#[allow(clippy::too_many_arguments)]
pub(super) fn receive_data(
    node: NodeId,
    count: u64,
    receiver: &mut RoceReceiverState,
    packet: PacketDescriptor,
    header: HpccDataHeader,
    now: u64,
    received: &mut u64,
    next: &mut u64,
    sourced: &mut u64,
    idle: bool,
    pending: &mut bool,
) -> Result<ReceiverStep, ExecutionError> {
    let payload_bytes = u64::from(header.payload_bytes);
    if payload_bytes == 0
        || packet.size_bytes < payload_bytes
        || header
            .psn
            .checked_add(payload_bytes)
            .is_none_or(|end| end > receiver.total_bytes)
    {
        return Err(ExecutionError::InconsistentRocePacket {
            flow: packet.flow,
            payload: packet.id,
        });
    }
    let before_expected = receiver.expected_psn;
    let action = crate::roce::receive(receiver, header.psn, payload_bytes, now);
    let advance = receiver.expected_psn - before_expected;
    *received = received
        .checked_add(1)
        .ok_or(ExecutionError::CounterOverflow(node))?;

    if !action.sends_feedback() {
        return Ok(ReceiverStep {
            advance,
            feedback: None,
            ready: false,
        });
    }

    let feedback_id = allocate(node, count, next, sourced)?;
    let ready = idle && !*pending;
    if ready {
        *pending = true;
    }
    let ce = packet.ecn_codepoint() == crate::EcnCodepoint::Ce;
    let ack_header = RoceAckHeader {
        acknowledgment: receiver.expected_psn,
        echoed_sent_time_ns: header.sent_time_ns,
        acknowledged_bytes: header.payload_bytes,
        ce_echo: ce,
    };
    let kind = if action == RoceReceiverAction::Nack {
        PacketKind::HpccNack(ack_header)
    } else {
        PacketKind::HpccAck(ack_header)
    };
    let feedback = PacketDescriptor {
        id: feedback_id,
        flow: packet.flow,
        size_bytes: receiver.ack_size_bytes,
        ecn_marked: false,
        kind,
    };
    Ok(ReceiverStep {
        advance,
        feedback: Some(feedback),
        ready,
    })
}

pub(super) struct FeedbackTimers {
    pub superseded_ns: Option<u64>,
    pub timer_ns: Option<u64>,
    pub tick_ns: Option<u64>,
    pub snd_una_before: u64,
}

fn feedback_advance(
    bytes_emitted: u64,
    hpcc_gen: &mut HpccGenerator,
    flow: FlowId,
    acknowledgment: u64,
    nack: bool,
    now: u64,
) -> Result<(bool, Option<u64>, Option<u64>), ExecutionError> {
    let frontier_moved =
        acknowledgment > hpcc_gen.snd_una || (nack && acknowledgment == hpcc_gen.snd_una);
    if !frontier_moved {
        return Ok((false, None, None));
    }
    let outstanding_before = hpcc_gen.snd_una < bytes_emitted;
    hpcc_gen.snd_una = hpcc_gen.snd_una.max(acknowledgment);
    hpcc_gen.next_psn = hpcc_gen.next_psn.max(hpcc_gen.snd_una);
    if nack {
        hpcc_gen.next_psn = hpcc_gen.snd_una;
    }
    if hpcc_gen.rto_ns == 0 {
        return Ok((true, None, None));
    }
    let superseded_ns = if outstanding_before {
        Some(hpcc_gen.rto_deadline_ns)
    } else {
        None
    };
    let timer_ns = if hpcc_gen.snd_una < bytes_emitted {
        let deadline = now
            .checked_add(hpcc_gen.rto_ns)
            .ok_or(ExecutionError::GeneratorTimeOverflow(flow))?;
        hpcc_gen.rto_deadline_ns = deadline;
        Some(deadline)
    } else {
        hpcc_gen.rto_deadline_ns = 0;
        None
    };
    Ok((true, superseded_ns, timer_ns))
}

#[allow(clippy::too_many_arguments)]
fn feedback_control(
    hpcc_gen: &mut HpccGenerator,
    history: &mut Vec<hpcc::HpccHistoryEntry>,
    switch_links: &[(LinkId, u64)],
    hops: &[HpccIntHop],
    packet: PacketDescriptor,
    acknowledgment: u64,
    snd_una_before: u64,
) -> Result<(), ExecutionError> {
    let total = hpcc_gen.pacer.total_bytes;
    if snd_una_before >= total || hpcc_gen.snd_una >= total {
        return Ok(());
    }
    let samples = hpcc::reconstruct_samples(switch_links, hops).ok_or(
        ExecutionError::InconsistentRocePacket {
            flow: packet.flow,
            payload: packet.id,
        },
    )?;
    let updated = hpcc::on_ack(
        hpcc_gen.config,
        hpcc_gen.control_state(),
        history,
        acknowledgment,
        hpcc_gen.next_psn,
        &samples,
    )
    .ok_or(ExecutionError::InconsistentRocePacket {
        flow: packet.flow,
        payload: packet.id,
    })?;
    hpcc_gen.apply_control_state(updated);
    Ok(())
}

fn feedback_resume(
    generator: &mut FlowGeneratorState,
    hpcc_gen: &mut HpccGenerator,
    frontier_moved: bool,
    now: u64,
    stop_time_ns: u64,
) -> Result<Option<u64>, ExecutionError> {
    if hpcc_gen.pacer_armed {
        return Ok(None);
    }
    let total = hpcc_gen.pacer.total_bytes;
    if hpcc_gen.next_psn >= total || hpcc_gen.snd_una >= total {
        hpcc_gen.window_parked = false;
        return Ok(None);
    }
    let can_unpark = frontier_moved
        || (hpcc_gen.window_parked
            && !hpcc::window_bound(hpcc_gen.next_psn, hpcc_gen.snd_una, hpcc_gen.window_bytes));
    if can_unpark {
        restart_pacer(generator, hpcc_gen, now, stop_time_ns, true)
    } else {
        Ok(None)
    }
}

/// Apply an arriving `HpccAck` or `HpccNack` and its echoed INT vector to the sender.
#[allow(clippy::too_many_arguments)]
pub(super) fn feedback(
    generator: &mut FlowGeneratorState,
    hpcc_gen: &mut HpccGenerator,
    history: &mut Vec<hpcc::HpccHistoryEntry>,
    switch_links: &[(LinkId, u64)],
    hops: &[HpccIntHop],
    packet: PacketDescriptor,
    header: RoceAckHeader,
    nack: bool,
    now: u64,
    stop_time_ns: u64,
) -> Result<FeedbackTimers, ExecutionError> {
    if header.acknowledgment > generator.bytes_emitted {
        return Err(ExecutionError::InconsistentRocePacket {
            flow: packet.flow,
            payload: packet.id,
        });
    }
    let snd_una_before = hpcc_gen.snd_una;
    let (frontier_moved, superseded_ns, timer_ns) = feedback_advance(
        generator.bytes_emitted,
        hpcc_gen,
        packet.flow,
        header.acknowledgment,
        nack,
        now,
    )?;
    feedback_control(
        hpcc_gen,
        history,
        switch_links,
        hops,
        packet,
        header.acknowledgment,
        snd_una_before,
    )?;
    let tick_ns = feedback_resume(generator, hpcc_gen, frontier_moved, now, stop_time_ns)?;
    settle_sender(generator, hpcc_gen, generator.next_emission.status);
    generator.kind = FlowGeneratorKind::Hpcc(*hpcc_gen);
    Ok(FeedbackTimers {
        superseded_ns,
        timer_ns,
        tick_ns,
        snd_una_before,
    })
}

/// Only a matching deadline with outstanding bytes triggers HPCC timeout recovery.
pub(super) fn live_timeout(
    generator: &FlowGeneratorState,
    sender: &HpccGenerator,
    parent: Event,
) -> bool {
    sender.rto_ns != 0
        && sender.snd_una < generator.bytes_emitted
        && sender.rto_deadline_ns == parent.key.time_ns
        && sender.pacing_timer_payload == parent.payload
}

/// Fixed-RTO Go-Back-N rewind without timeout-driven window reduction.
pub(super) fn timeout(
    generator: &mut FlowGeneratorState,
    sender: &mut HpccGenerator,
    flow: FlowId,
    now: u64,
    stop: u64,
) -> Result<(u64, Option<u64>), ExecutionError> {
    sender.next_psn = sender.snd_una;
    let deadline = now
        .checked_add(sender.rto_ns)
        .ok_or(ExecutionError::GeneratorTimeOverflow(flow))?;
    sender.rto_deadline_ns = deadline;
    let tick = restart_pacer(generator, sender, now, stop, false)?;
    settle_sender(generator, sender, generator.next_emission.status);
    generator.kind = FlowGeneratorKind::Hpcc(*sender);
    Ok((deadline, tick))
}

/// Retire a dropped packet's live INT prefix on a switch egress if one was present.
pub(super) fn switch_int_drop(
    int: &mut SwitchIntState,
    packet: PacketDescriptor,
    is_first_switch_hop: bool,
) -> Result<(), ExecutionError> {
    match packet.kind {
        PacketKind::HpccData(_) if !is_first_switch_hop => {
            if hpcc::live_int_remove(&mut int.live_int, packet.id).is_none() {
                return Err(ExecutionError::InconsistentRocePacket {
                    flow: packet.flow,
                    payload: packet.id,
                });
            }
        }
        PacketKind::HpccAck(_) | PacketKind::HpccNack(_)
            if hpcc::live_int_remove(&mut int.live_int, packet.id).is_none() =>
        {
            return Err(ExecutionError::InconsistentRocePacket {
                flow: packet.flow,
                payload: packet.id,
            });
        }
        _ => {}
    }
    Ok(())
}

/// Perform switch egress dequeue INT accounting and stamping.
///
/// Returns `Some(HpccPacketInt)` when the departing packet transfers an INT prefix
/// to the downstream LP (any stamped `HpccData` or forwarded `HpccAck`/`HpccNack`).
pub(super) fn switch_int_dequeue(
    node: NodeId,
    int: &mut SwitchIntState,
    packet: PacketDescriptor,
    waiting_after_dequeue: u64,
    now_ns: u64,
    is_first_switch_hop: bool,
) -> Result<Option<HpccPacketInt>, ExecutionError> {
    let tx_before = int.tx_bytes;
    match packet.kind {
        PacketKind::HpccData(_) => {
            if !int.stamps {
                return Err(ExecutionError::InconsistentRocePacket {
                    flow: packet.flow,
                    payload: packet.id,
                });
            }
            let mut hops = if is_first_switch_hop {
                Vec::with_capacity(1)
            } else {
                hpcc::live_int_remove(&mut int.live_int, packet.id)
                    .ok_or(ExecutionError::InconsistentRocePacket {
                        flow: packet.flow,
                        payload: packet.id,
                    })?
                    .hops
            };
            let next_tx = hpcc::stamp_dequeue(
                true,
                true,
                waiting_after_dequeue,
                now_ns,
                tx_before,
                packet.size_bytes,
                &mut hops,
            )
            .ok_or(ExecutionError::CounterOverflow(node))?;
            int.tx_bytes = next_tx;
            Ok(Some(HpccPacketInt {
                payload: packet.id,
                hops,
            }))
        }
        PacketKind::HpccAck(_) | PacketKind::HpccNack(_) => {
            if int.stamps {
                int.tx_bytes = tx_before
                    .checked_add(packet.size_bytes)
                    .ok_or(ExecutionError::CounterOverflow(node))?;
            }
            let carried = hpcc::live_int_remove(&mut int.live_int, packet.id).ok_or(
                ExecutionError::InconsistentRocePacket {
                    flow: packet.flow,
                    payload: packet.id,
                },
            )?;
            Ok(Some(carried))
        }
        _ => {
            if int.stamps {
                int.tx_bytes = tx_before
                    .checked_add(packet.size_bytes)
                    .ok_or(ExecutionError::CounterOverflow(node))?;
            }
            Ok(None)
        }
    }
}
