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
pub(super) fn allocate(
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
        PacketKind::FalconAck(header) => {
            let stamped = crate::swift::stamp_feedback_departure(header, now_ns)
                .map_err(|r| refusal_error(r, node, packet.flow, packet.id))?;
            packet.kind = PacketKind::FalconAck(stamped);
        }
        PacketKind::FalconExtendedAck(header) => {
            let stamped = crate::swift::stamp_feedback_departure(header, now_ns)
                .map_err(|r| refusal_error(r, node, packet.flow, packet.id))?;
            packet.kind = PacketKind::FalconExtendedAck(stamped);
        }
        PacketKind::FalconNack(header) => {
            let stamped = crate::swift::stamp_feedback_departure(header, now_ns)
                .map_err(|r| refusal_error(r, node, packet.flow, packet.id))?;
            packet.kind = PacketKind::FalconNack(stamped);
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

/// Decides what the sender does next, see [`card::decide`], and installs it. Returns its tick.
#[inline(always)]
pub(super) fn settle(
    generator: &mut FlowGeneratorState,
    sender: &mut SwiftGenerator,
    by_ns: u64,
    stop_ns: u64,
) -> Result<Option<u64>, ExecutionError> {
    let need = crate::swift::need(sender);
    let turn_ns = crate::swift::turn_ns(sender);
    let tick = card::decide(
        generator.flow,
        &mut generator.next_emission,
        &mut sender.pacer_armed,
        need,
        || turn_ns,
        u64::MAX,
        by_ns,
        stop_ns,
    )?;
    let outstanding = generator.bytes_emitted - sender.snd_una;
    generator.feedback.outstanding_bytes = outstanding;
    generator.feedback.unacknowledged_bytes = outstanding;
    generator.kind = FlowGeneratorKind::Swift(*sender);
    Ok(tick)
}

/// A row of a sender's step that measured nothing. `before` is the sender before the step.
pub(super) fn sender_row(
    key: EventKey,
    node: NodeId,
    flow: FlowId,
    kind: SwiftTransitionKind,
    before: &SwiftGenerator,
    after: &SwiftGenerator,
    payload: Option<PayloadId>,
) -> crate::MechanismTransitionRecord {
    crate::MechanismTransitionRecord::Swift(Box::new(SwiftTransitionRecord {
        key,
        node,
        flow,
        kind,
        fcwnd_before_q16: before.fcwnd_q16,
        fcwnd_after_q16: after.fcwnd_q16,
        ncwnd_before_q16: before.ncwnd_q16,
        ncwnd_after_q16: after.ncwnd_q16,
        rtt_ns: None,
        fabric_delay_ns: None,
        smoothed_rtt_ns: after.smoothed_rtt_ns,
        smoothed_delay_ns: after.smoothed_delay_ns,
        inter_packet_gap_ns: after.inter_packet_gap_ns,
        rx_buffer_level: 0,
        used_packets: 0,
        used_bytes: 0,
        payload,
    }))
}

/// Builds the next packet of the sender that the card has chosen. Returns it, and the deadline of a
/// timeout that it arms.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(super) fn frame(
    generator: &mut FlowGeneratorState,
    sender: &mut SwiftGenerator,
    next: &mut u64,
    sourced: &mut u64,
    node: NodeId,
    count: u64,
    parent: Event,
    flow: FlowId,
) -> Result<(PacketDescriptor, Option<u64>), ExecutionError> {
    let now_ns = parent.key.time_ns;
    let (emission, timer_ns) = match crate::swift::emit(
        sender,
        &mut generator.bytes_emitted,
        &mut generator.packets_emitted,
        now_ns,
    ) {
        Ok(sent) => sent,
        Err(refusal) => return Err(refusal_error(refusal, node, flow, parent.payload)),
    };
    let id = allocate(node, count, next, sourced)?;
    Ok((data_packet(id, flow, now_ns, emission), timer_ns))
}

pub(super) struct FeedbackOut {
    pub superseded_rto_ns: Option<u64>,
    pub new_rto_ns: Option<u64>,
    pub tick_ns: Option<u64>,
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
    let now_ns = event.key.time_ns;
    let step =
        crate::swift::on_feedback(sender, generator.bytes_emitted, table, kind, header, now_ns)
            .map_err(|r| refusal_error(r, node, packet.flow, packet.id))?;
    let tick_ns = settle(generator, sender, now_ns, stop_time_ns)?;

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
        tick_ns,
        record,
    })
}

/// Applies one live Swift retransmission timeout at `now_ns`. Returns the tick.
#[inline(always)]
pub(super) fn timeout(
    node: NodeId,
    parent: Event,
    flow: FlowId,
    stop_time_ns: u64,
    generator: &mut FlowGeneratorState,
    sender: &mut SwiftGenerator,
) -> Result<Option<u64>, ExecutionError> {
    let now_ns = parent.key.time_ns;
    if let Err(refusal) = crate::swift::on_timeout(sender, now_ns) {
        return Err(refusal_error(refusal, node, flow, parent.payload));
    }
    settle(generator, sender, now_ns, stop_time_ns)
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

/// The controller of a Swift or Falcon sender. Aeneas needs a type for a borrow that leaves a
/// match, and the type of a function gives it.
#[allow(clippy::manual_map)]
pub(crate) fn control<'a>(
    host: &'a HostState,
    generator: &'a FlowGeneratorState,
) -> Option<&'a SwiftGenerator> {
    match &generator.kind {
        FlowGeneratorKind::Swift(sender) => Some(sender),
        FlowGeneratorKind::Falcon(_) => match host.falcon() {
            Some(ends) => match ends.senders.get(&generator.flow) {
                Some(sender) => Some(&sender.control),
                None => None,
            },
            None => None,
        },
        _ => None,
    }
}

/// The table of a Swift or Falcon sender. No borrow of the state leaves this function, so its caller
/// can use it in a loop that Aeneas translates.
#[allow(clippy::manual_map)]
fn sender_table(host: &HostState, generator: &FlowGeneratorState) -> Option<SwiftScaleTable> {
    match control(host, generator) {
        Some(sender) => Some(crate::swift::build_scale_table(
            sender.min_cwnd_q16,
            sender.max_cwnd_packets * crate::swift::SWIFT_Q16,
            sender.flow_scale_ns,
        )),
        None => None,
    }
}

/// Config-time Swift scaling tables for one host's generators, computed once at construction.
pub(super) fn build_host_swift_tables(state: &HostState) -> Vec<Option<SwiftScaleTable>> {
    let mut tables = Vec::with_capacity(state.generators.len());
    let mut pos = 0;
    while pos < state.generators.len() {
        tables.push(sender_table(state, &state.generators[pos]));
        pos += 1;
    }
    tables
}
