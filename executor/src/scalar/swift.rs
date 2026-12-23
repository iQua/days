//! Host transition steps for Swift queue pairs, shared by Scalar and CPU.

use super::*;
use crate::swift::{
    SwiftFeedbackKind, SwiftRefusal, SwiftScaleTable, SwiftTransitionKind, SwiftTransitionRecord,
    ack_meta_level,
};
use crate::{
    FlowGeneratorState, PacketDescriptor, PacketKind, SwiftAckHeader, SwiftDataHeader,
    SwiftGenerator, SwiftReceiverState,
};

#[inline(always)]
pub(super) fn refusal_error(
    refusal: SwiftRefusal,
    node: NodeId,
    flow: FlowId,
    payload: PayloadId,
) -> ExecutionError {
    match refusal {
        SwiftRefusal::TimeOverflow => ExecutionError::GeneratorTimeOverflow(flow),
        SwiftRefusal::CounterOverflow => ExecutionError::CounterOverflow(node),
        SwiftRefusal::NonMonotoneTimestamp
        | SwiftRefusal::UnstampedPacket
        | SwiftRefusal::DoubleStampedPacket
        | SwiftRefusal::InconsistentPacket
        | SwiftRefusal::InvalidState => ExecutionError::InconsistentRocePacket { flow, payload },
    }
}

#[inline(always)]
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

/// Stamp wire departure timestamp `T1` or `T3` on a Swift packet at host `TxReady`.
#[inline(always)]
pub(super) fn stamp_tx_ready(
    packet: &mut PacketDescriptor,
    node: NodeId,
    now_ns: u64,
) -> Result<(), ExecutionError> {
    match packet.kind {
        PacketKind::SwiftData(header) => {
            let stamped = crate::swift::stamp_data_departure(header, now_ns)
                .map_err(|r| refusal_error(r, node, packet.flow, packet.id))?;
            packet.kind = PacketKind::SwiftData(stamped);
        }
        PacketKind::SwiftAck(header) => {
            let stamped = crate::swift::stamp_feedback_departure(header, now_ns)
                .map_err(|r| refusal_error(r, node, packet.flow, packet.id))?;
            packet.kind = PacketKind::SwiftAck(stamped);
        }
        PacketKind::SwiftNack(header) => {
            let stamped = crate::swift::stamp_feedback_departure(header, now_ns)
                .map_err(|r| refusal_error(r, node, packet.flow, packet.id))?;
            packet.kind = PacketKind::SwiftNack(stamped);
        }
        PacketKind::SwiftResourceNack(header) => {
            let stamped = crate::swift::stamp_feedback_departure(header, now_ns)
                .map_err(|r| refusal_error(r, node, packet.flow, packet.id))?;
            packet.kind = PacketKind::SwiftResourceNack(stamped);
        }
        _ => {}
    }
    Ok(())
}

/// Builds a `PacketDescriptor` for one emitted Swift data packet.
#[inline(always)]
pub(super) fn data_packet(
    payload: PayloadId,
    flow: FlowId,
    now_ns: u64,
    emission: crate::swift::SwiftEmission,
) -> PacketDescriptor {
    PacketDescriptor {
        id: payload,
        flow,
        size_bytes: emission.bytes,
        ecn_marked: false,
        kind: PacketKind::SwiftData(SwiftDataHeader {
            psn: emission.psn,
            t1_ns: now_ns,
            retransmission: emission.retransmission,
            departed: false,
        }),
    }
}

/// Builds a `PacketDescriptor` for one emitted Swift feedback packet.
#[inline(always)]
pub(super) fn feedback_packet(
    payload: PayloadId,
    flow: FlowId,
    ack_size_bytes: u64,
    kind: SwiftFeedbackKind,
    header: SwiftAckHeader,
) -> PacketDescriptor {
    PacketDescriptor {
        id: payload,
        flow,
        size_bytes: ack_size_bytes,
        ecn_marked: false,
        kind: match kind {
            SwiftFeedbackKind::Ack => PacketKind::SwiftAck(header),
            SwiftFeedbackKind::Nack => PacketKind::SwiftNack(header),
            SwiftFeedbackKind::ResourceNack => PacketKind::SwiftResourceNack(header),
        },
    }
}

/// Whether the host link is paused for the sender's class or has no credit for its next packet.
#[inline(always)]
pub(super) fn link_blocked(
    network: &SimulationImage,
    flow: FlowId,
    sender: &SwiftGenerator,
    link: &Option<Box<crate::HostPfcState>>,
) -> Result<bool, ExecutionError> {
    let Some(link) = link else {
        return Ok(false);
    };
    match link.credit_state() {
        Some(credit) => {
            let needed = if sender.next_psn < sender.total_bytes {
                credit.packet_units(crate::swift::packet_size(
                    sender.mtu_bytes,
                    sender.total_bytes,
                    sender.next_psn,
                ))
            } else {
                0
            };
            Ok(credit.available_credits < needed)
        }
        None => Ok(link.is_paused(usize::from(image_flow_priority(network, flow)?))),
    }
}

pub(super) struct PaceOut {
    pub data: Option<PacketDescriptor>,
    pub pace_timer_ns: Option<u64>,
    pub rto_timer_ns: Option<u64>,
    pub record: Option<crate::MechanismTransitionRecord>,
}

/// Applies one Swift pacing tick at `now_ns` on `generator`.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(super) fn pace(
    node: NodeId,
    node_count: u64,
    parent: Event,
    flow: FlowId,
    stop_time_ns: u64,
    full: bool,
    link_blocked: bool,
    generator: &mut FlowGeneratorState,
    sender: &mut SwiftGenerator,
    next_payload_seq: &mut u64,
    sourced_packets: &mut u64,
) -> Result<PaceOut, ExecutionError> {
    let now_ns = parent.key.time_ns;
    let fcwnd_before = sender.fcwnd_q16;
    let ncwnd_before = sender.ncwnd_q16;
    let mut bytes_emitted = generator.bytes_emitted;
    let mut packets_emitted = generator.packets_emitted;
    let mut next_tick_ns = generator.next_emission.departure_time_ns;
    let mut status = generator.next_emission.status;
    let step = crate::swift::on_pace(
        sender,
        &mut bytes_emitted,
        &mut packets_emitted,
        &mut next_tick_ns,
        &mut status,
        stop_time_ns,
        now_ns,
        link_blocked,
    )
    .map_err(|r| refusal_error(r, node, flow, parent.payload))?;

    let data = match step.emitted {
        Some(emission) => {
            let id = allocate(node, node_count, next_payload_seq, sourced_packets)?;
            Some(data_packet(id, flow, now_ns, emission))
        }
        None => None,
    };
    generator.bytes_emitted = bytes_emitted;
    generator.packets_emitted = packets_emitted;
    generator.next_emission.departure_time_ns = next_tick_ns;
    generator.next_emission.status = status;
    let outstanding = bytes_emitted - sender.snd_una;
    generator.feedback.outstanding_bytes = outstanding;
    generator.feedback.unacknowledged_bytes = outstanding;
    generator.kind = FlowGeneratorKind::Swift(*sender);

    let record = if full {
        Some(crate::MechanismTransitionRecord::Swift(Box::new(
            SwiftTransitionRecord {
                key: parent.key,
                node,
                flow,
                kind: SwiftTransitionKind::Pace,
                fcwnd_before_q16: fcwnd_before,
                fcwnd_after_q16: sender.fcwnd_q16,
                ncwnd_before_q16: ncwnd_before,
                ncwnd_after_q16: sender.ncwnd_q16,
                rtt_ns: None,
                fabric_delay_ns: None,
                smoothed_rtt_ns: sender.smoothed_rtt_ns,
                smoothed_delay_ns: sender.smoothed_delay_ns,
                inter_packet_gap_ns: sender.inter_packet_gap_ns,
                rx_buffer_level: 0,
                used_packets: 0,
                used_bytes: 0,
                payload: data.map(|p| p.id),
            },
        )))
    } else {
        None
    };

    Ok(PaceOut {
        data,
        pace_timer_ns: step.pace_timer_ns,
        rto_timer_ns: step.rto_timer_ns,
        record,
    })
}

pub(super) struct FeedbackOut {
    pub superseded_rto_ns: Option<u64>,
    pub new_rto_ns: Option<u64>,
    pub pace_timer_ns: Option<u64>,
    pub record: Option<crate::MechanismTransitionRecord>,
}

/// Applies one Swift ACK, NACK, or Resource NACK arrival at `now_ns = T4`.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(super) fn feedback(
    node: NodeId,
    event: Event,
    packet: PacketDescriptor,
    kind: SwiftFeedbackKind,
    header: SwiftAckHeader,
    stop_time_ns: u64,
    full: bool,
    table: &SwiftScaleTable,
    generator: &mut FlowGeneratorState,
    sender: &mut SwiftGenerator,
) -> Result<FeedbackOut, ExecutionError> {
    generator.feedback.arrivals = generator
        .feedback
        .arrivals
        .checked_add(1)
        .ok_or(ExecutionError::CounterOverflow(node))?;
    let fcwnd_before = sender.fcwnd_q16;
    let ncwnd_before = sender.ncwnd_q16;
    let mut next_tick_ns = generator.next_emission.departure_time_ns;
    let mut status = generator.next_emission.status;
    let step = crate::swift::on_feedback(
        sender,
        generator.bytes_emitted,
        &mut next_tick_ns,
        &mut status,
        table,
        kind,
        header,
        stop_time_ns,
        event.key.time_ns,
    )
    .map_err(|r| refusal_error(r, node, packet.flow, packet.id))?;

    generator.next_emission.departure_time_ns = next_tick_ns;
    generator.next_emission.status = status;
    let outstanding = generator.bytes_emitted - sender.snd_una;
    generator.feedback.outstanding_bytes = outstanding;
    generator.feedback.unacknowledged_bytes = outstanding;
    generator.kind = FlowGeneratorKind::Swift(*sender);

    let record = if full {
        Some(crate::MechanismTransitionRecord::Swift(Box::new(
            SwiftTransitionRecord {
                key: event.key,
                node,
                flow: packet.flow,
                kind: match kind {
                    SwiftFeedbackKind::Ack => SwiftTransitionKind::Ack,
                    SwiftFeedbackKind::Nack => SwiftTransitionKind::Nack,
                    SwiftFeedbackKind::ResourceNack => SwiftTransitionKind::ResourceNack,
                },
                fcwnd_before_q16: fcwnd_before,
                fcwnd_after_q16: sender.fcwnd_q16,
                ncwnd_before_q16: ncwnd_before,
                ncwnd_after_q16: sender.ncwnd_q16,
                rtt_ns: step.rtt_ns,
                fabric_delay_ns: step.fabric_delay_ns,
                smoothed_rtt_ns: sender.smoothed_rtt_ns,
                smoothed_delay_ns: sender.smoothed_delay_ns,
                inter_packet_gap_ns: sender.inter_packet_gap_ns,
                rx_buffer_level: ack_meta_level(header.meta),
                used_packets: 0,
                used_bytes: 0,
                payload: Some(packet.id),
            },
        )))
    } else {
        None
    };

    Ok(FeedbackOut {
        superseded_rto_ns: step.superseded_rto_ns,
        new_rto_ns: step.new_rto_ns,
        pace_timer_ns: step.pace_timer_ns,
        record,
    })
}

pub(super) struct TimeoutOut {
    pub new_rto_ns: u64,
    pub pace_timer_ns: Option<u64>,
    pub record: Option<crate::MechanismTransitionRecord>,
}

/// Applies one live Swift retransmission timeout at `now_ns`.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(super) fn timeout(
    node: NodeId,
    parent: Event,
    flow: FlowId,
    stop_time_ns: u64,
    full: bool,
    generator: &mut FlowGeneratorState,
    sender: &mut SwiftGenerator,
) -> Result<TimeoutOut, ExecutionError> {
    let fcwnd_before = sender.fcwnd_q16;
    let ncwnd_before = sender.ncwnd_q16;
    let mut next_tick_ns = generator.next_emission.departure_time_ns;
    let mut status = generator.next_emission.status;
    let step = crate::swift::on_timeout(
        sender,
        generator.bytes_emitted,
        &mut next_tick_ns,
        &mut status,
        stop_time_ns,
        parent.key.time_ns,
    )
    .map_err(|r| refusal_error(r, node, flow, parent.payload))?;
    generator.next_emission.departure_time_ns = next_tick_ns;
    generator.next_emission.status = status;
    generator.kind = FlowGeneratorKind::Swift(*sender);

    let record = if full {
        Some(crate::MechanismTransitionRecord::Swift(Box::new(
            SwiftTransitionRecord {
                key: parent.key,
                node,
                flow,
                kind: SwiftTransitionKind::Timeout,
                fcwnd_before_q16: fcwnd_before,
                fcwnd_after_q16: sender.fcwnd_q16,
                ncwnd_before_q16: ncwnd_before,
                ncwnd_after_q16: sender.ncwnd_q16,
                rtt_ns: None,
                fabric_delay_ns: None,
                smoothed_rtt_ns: sender.smoothed_rtt_ns,
                smoothed_delay_ns: sender.smoothed_delay_ns,
                inter_packet_gap_ns: sender.inter_packet_gap_ns,
                rx_buffer_level: 0,
                used_packets: 0,
                used_bytes: 0,
                payload: Some(parent.payload),
            },
        )))
    } else {
        None
    };

    Ok(TimeoutOut {
        new_rto_ns: step.new_rto_ns,
        pace_timer_ns: step.pace_timer_ns,
        record,
    })
}

/// Restarts one parked pair. Returns its tick, if it may send again.
#[inline(always)]
fn resume(
    node: NodeId,
    parent: Event,
    stop_time_ns: u64,
    full: bool,
    generator: &mut FlowGeneratorState,
    sender: &mut SwiftGenerator,
    records: &mut Vec<crate::MechanismTransitionRecord>,
) -> Result<Option<u64>, ExecutionError> {
    let fcwnd_before = sender.fcwnd_q16;
    let ncwnd_before = sender.ncwnd_q16;
    let mut next_tick_ns = generator.next_emission.departure_time_ns;
    let mut status = generator.next_emission.status;
    let tick = crate::swift::on_resume(
        sender,
        &mut next_tick_ns,
        &mut status,
        stop_time_ns,
        parent.key.time_ns,
    )
    .map_err(|r| refusal_error(r, node, generator.flow, parent.payload))?;
    generator.next_emission.departure_time_ns = next_tick_ns;
    generator.next_emission.status = status;
    generator.kind = FlowGeneratorKind::Swift(*sender);
    if full {
        records.push(crate::MechanismTransitionRecord::Swift(Box::new(
            SwiftTransitionRecord {
                key: parent.key,
                node,
                flow: generator.flow,
                kind: SwiftTransitionKind::Resume,
                fcwnd_before_q16: fcwnd_before,
                fcwnd_after_q16: sender.fcwnd_q16,
                ncwnd_before_q16: ncwnd_before,
                ncwnd_after_q16: sender.ncwnd_q16,
                rtt_ns: None,
                fabric_delay_ns: None,
                smoothed_rtt_ns: sender.smoothed_rtt_ns,
                smoothed_delay_ns: sender.smoothed_delay_ns,
                inter_packet_gap_ns: sender.inter_packet_gap_ns,
                rx_buffer_level: 0,
                used_packets: 0,
                used_bytes: 0,
                payload: Some(sender.pacing_timer_payload),
            },
        )));
    }
    Ok(tick)
}

/// Restarts the parked pairs at `positions` that are `released`, in this order.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(super) fn resume_all(
    node: NodeId,
    parent: Event,
    stop_time_ns: u64,
    full: bool,
    mut generators: ProbedTable<'_, FlowGeneratorState>,
    positions: &[usize],
    released: impl Fn(FlowId, &SwiftGenerator) -> Result<bool, ExecutionError>,
    records: &mut Vec<crate::MechanismTransitionRecord>,
    timers: &mut Vec<(PayloadId, u64)>,
) -> Result<(), ExecutionError> {
    let mut i = 0;
    while i < positions.len() {
        let position = positions[i];
        let mut generator = generators[position];
        i += 1;
        if let FlowGeneratorKind::Swift(mut sender) = generator.kind {
            if sender.pause_parked && released(generator.flow, &sender)? {
                let token = sender.pacing_timer_payload;
                let tick = resume(
                    node,
                    parent,
                    stop_time_ns,
                    full,
                    &mut generator,
                    &mut sender,
                    records,
                )?;
                generators.set(position, generator);
                if let Some(time_ns) = tick {
                    timers.push((token, time_ns));
                }
            }
        }
    }
    Ok(())
}

pub(super) struct DataOut {
    pub reply: Option<PacketDescriptor>,
    pub schedule_ready: bool,
    pub drain_timer_ns: Option<u64>,
    pub drain_token: PayloadId,
    pub record: Option<crate::MechanismTransitionRecord>,
}

/// Applies one Swift data arrival at `now_ns = T2` on `receiver`.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(super) fn receive_data(
    node: NodeId,
    node_count: u64,
    event: Event,
    packet: PacketDescriptor,
    header: SwiftDataHeader,
    stop_time_ns: u64,
    full: bool,
    receiver: &mut SwiftReceiverState,
    received_packets: &mut u64,
    next_payload_seq: &mut u64,
    sourced_packets: &mut u64,
    idle: bool,
    tx_ready_pending: &mut bool,
) -> Result<DataOut, ExecutionError> {
    let step = crate::swift::on_data(
        receiver,
        stop_time_ns,
        event.key.time_ns,
        packet.size_bytes,
        header,
    )
    .map_err(|r| refusal_error(r, node, packet.flow, packet.id))?;
    *received_packets = received_packets
        .checked_add(1)
        .ok_or(ExecutionError::CounterOverflow(node))?;
    let (reply, schedule_ready) = match step.feedback {
        Some(fb) => {
            let id = allocate(node, node_count, next_payload_seq, sourced_packets)?;
            let reply =
                feedback_packet(id, packet.flow, receiver.ack_size_bytes, fb.kind, fb.header);
            (Some(reply), idle && !*tx_ready_pending)
        }
        None => (None, false),
    };
    if schedule_ready {
        *tx_ready_pending = true;
    }
    let level = crate::swift::rx_buffer_level(receiver);
    let record = if full {
        Some(crate::MechanismTransitionRecord::Swift(Box::new(
            SwiftTransitionRecord {
                key: event.key,
                node,
                flow: packet.flow,
                kind: SwiftTransitionKind::Data,
                fcwnd_before_q16: 0,
                fcwnd_after_q16: 0,
                ncwnd_before_q16: 0,
                ncwnd_after_q16: 0,
                rtt_ns: None,
                fabric_delay_ns: None,
                smoothed_rtt_ns: 0,
                smoothed_delay_ns: 0,
                inter_packet_gap_ns: 0,
                rx_buffer_level: level,
                used_packets: receiver.used_packets,
                used_bytes: receiver.used_bytes,
                payload: reply.map(|p| p.id),
            },
        )))
    } else {
        None
    };
    Ok(DataOut {
        reply,
        schedule_ready,
        drain_timer_ns: step.drain_timer_ns,
        drain_token: receiver.drain_timer_payload,
        record,
    })
}

/// Applies one Swift receiver pool drain event at `now_ns`.
#[inline(always)]
pub(super) fn drain(
    node: NodeId,
    parent: Event,
    flow: FlowId,
    stop_time_ns: u64,
    full: bool,
    receiver: &mut SwiftReceiverState,
) -> Result<(Option<u64>, Option<crate::MechanismTransitionRecord>), ExecutionError> {
    let next = crate::swift::on_drain(receiver, stop_time_ns, parent.key.time_ns)
        .map_err(|r| refusal_error(r, node, flow, parent.payload))?;
    let level = crate::swift::rx_buffer_level(receiver);
    let record = if full {
        Some(crate::MechanismTransitionRecord::Swift(Box::new(
            SwiftTransitionRecord {
                key: parent.key,
                node,
                flow,
                kind: SwiftTransitionKind::Drain,
                fcwnd_before_q16: 0,
                fcwnd_after_q16: 0,
                ncwnd_before_q16: 0,
                ncwnd_after_q16: 0,
                rtt_ns: None,
                fabric_delay_ns: None,
                smoothed_rtt_ns: 0,
                smoothed_delay_ns: 0,
                inter_packet_gap_ns: 0,
                rx_buffer_level: level,
                used_packets: receiver.used_packets,
                used_bytes: receiver.used_bytes,
                payload: Some(parent.payload),
            },
        )))
    } else {
        None
    };
    Ok((next, record))
}

/// Whether `image` contains any Swift generator, receiver, or packet.
/// Checked once per run so non-Swift runs specialize to the zero-cost `HAS_SWIFT = false` loop.
pub(crate) fn image_has_swift(image: &SimulationImage) -> bool {
    hosts_have_swift(&image.host_states) || packets_have_swift(&image.initial_packets)
}

fn hosts_have_swift(hosts: &[HostState]) -> bool {
    let mut host = 0;
    while host < hosts.len() {
        if host_has_swift(&hosts[host]) {
            return true;
        }
        host += 1;
    }
    false
}

fn packets_have_swift(packets: &[PacketDescriptor]) -> bool {
    let mut packet = 0;
    while packet < packets.len() {
        if matches!(
            packets[packet].kind,
            PacketKind::SwiftData(_)
                | PacketKind::SwiftAck(_)
                | PacketKind::SwiftNack(_)
                | PacketKind::SwiftResourceNack(_)
                | PacketKind::SwiftPacingTimer
                | PacketKind::SwiftDrainTimer
        ) {
            return true;
        }
        packet += 1;
    }
    false
}

/// Whether a single host state owns any Swift generator or Swift receiver.
pub(super) fn host_has_swift(state: &HostState) -> bool {
    if state.swift_receivers.is_some() {
        return true;
    }
    let mut pos = 0;
    while pos < state.generators.len() {
        if matches!(state.generators[pos].kind, FlowGeneratorKind::Swift(_)) {
            return true;
        }
        pos += 1;
    }
    false
}

/// Config-time Swift scaling tables for one host's generators, computed once at construction.
pub(super) fn build_host_swift_tables(state: &HostState) -> Vec<Option<SwiftScaleTable>> {
    let mut tables = Vec::with_capacity(state.generators.len());
    let mut pos = 0;
    while pos < state.generators.len() {
        tables.push(match state.generators[pos].kind {
            FlowGeneratorKind::Swift(sender) => Some(crate::swift::build_scale_table(
                sender.min_cwnd_q16,
                sender.max_cwnd_packets * crate::swift::SWIFT_Q16,
                sender.flow_scale_ns,
            )),
            _ => None,
        });
        pos += 1;
    }
    tables
}

/// Generator positions of Swift senders on one host, computed once at construction.
pub(super) fn host_swift_positions(state: &HostState) -> Vec<usize> {
    let mut positions = Vec::new();
    let mut pos = 0;
    while pos < state.generators.len() {
        if matches!(state.generators[pos].kind, FlowGeneratorKind::Swift(_)) {
            positions.push(pos);
        }
        pos += 1;
    }
    positions
}
