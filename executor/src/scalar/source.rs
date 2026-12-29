//! The constant source and the order of packets in the host queue.
//!
//! The handlers in `host.rs` look up the generator and the host state, and enqueue, record and
//! emit what these steps decide.

use super::*;

/// The emission of a constant source's scheduled packet at its departure, the parent's time.
/// Returns the next packet with its departure when one is due by the stop time. A next packet
/// beyond the stop time leaves the generator `Stopped` there; once the bound is reached it is
/// `Finished` and keeps the time of this emission.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(in crate::scalar) fn constant(
    node: NodeId,
    node_count: u64,
    stop_time_ns: u64,
    parent: Event,
    packet: PacketDescriptor,
    generator: &mut crate::FlowGeneratorState,
    next_payload_seq: &mut u64,
) -> Result<Option<(PacketDescriptor, u64)>, ExecutionError> {
    if generator.next_emission.status != GeneratorStatus::Scheduled
        || generator.next_emission.departure_time_ns != parent.key.time_ns
        || generator.next_emission.payload != parent.payload
    {
        return Err(ExecutionError::UnexpectedGeneratorEmission {
            node,
            flow: packet.flow,
            payload: parent.payload,
        });
    }
    generator.packets_emitted = generator
        .packets_emitted
        .checked_add(1)
        .ok_or(ExecutionError::CounterOverflow(node))?;
    generator.bytes_emitted = generator
        .bytes_emitted
        .checked_add(packet.size_bytes)
        .ok_or(ExecutionError::CounterOverflow(node))?;
    let FlowGeneratorKind::Constant(constant) = generator.kind else {
        unreachable!("TCP emissions use the closed-loop transition")
    };
    let now = parent.key.time_ns;
    let candidate = match constant.termination {
        GeneratorTermination::Bytes(bytes) if generator.bytes_emitted < bytes => Some(
            now.checked_add(constant.interval_ns)
                .ok_or(ExecutionError::GeneratorTimeOverflow(packet.flow))?,
        ),
        GeneratorTermination::Bytes(_) => None,
        GeneratorTermination::DurationNs(duration_ns) => {
            let end_time_ns = constant
                .first_departure_ns
                .checked_add(duration_ns)
                .ok_or(ExecutionError::GeneratorTimeOverflow(packet.flow))?;
            if constant.interval_ns < end_time_ns.saturating_sub(now) {
                Some(now + constant.interval_ns)
            } else {
                None
            }
        }
    };
    match candidate {
        Some(next) if next <= stop_time_ns => {
            let payload = allocate_payload_id(node, node_count, *next_payload_seq)
                .ok_or(ExecutionError::PayloadSequenceOverflow(node))?;
            *next_payload_seq = next_payload_seq
                .checked_add(1)
                .ok_or(ExecutionError::PayloadSequenceOverflow(node))?;
            generator.next_emission = crate::ScheduledEmission {
                status: GeneratorStatus::Scheduled,
                departure_time_ns: next,
                payload,
            };
            Ok(Some((
                PacketDescriptor {
                    id: payload,
                    flow: packet.flow,
                    size_bytes: constant.packet_size_bytes,
                    ecn_marked: false,
                    kind: PacketKind::Data,
                },
                next,
            )))
        }
        Some(next) => {
            generator.next_emission.status = GeneratorStatus::Stopped;
            generator.next_emission.departure_time_ns = next;
            Ok(None)
        }
        None => {
            generator.next_emission.status = GeneratorStatus::Finished;
            Ok(None)
        }
    }
}

/// Claim the transmitter for a `TxReady` at this instant when nothing is in service and no
/// `TxReady` is pending.
#[inline(always)]
pub(in crate::scalar) fn claim(in_service: Option<PayloadId>, tx_ready_pending: &mut bool) -> bool {
    if in_service.is_none() && !*tx_ready_pending {
        *tx_ready_pending = true;
        true
    } else {
        false
    }
}

/// Refuse a packet that is not the next one of its flow: `packet_size_bytes`, or the bytes that
/// are left. The validator admits no other packet, and each step prepares the next one.
#[inline(always)]
pub(in crate::scalar) fn next_packet(
    packet: PacketDescriptor,
    packet_size_bytes: u64,
    total_bytes: u64,
    bytes_emitted: u64,
) -> Result<(), ExecutionError> {
    let left = total_bytes.saturating_sub(bytes_emitted);
    if packet.size_bytes != packet_size_bytes.min(left) {
        return Err(ExecutionError::InconsistentSourcePacket {
            flow: packet.flow,
            payload: packet.id,
        });
    }
    Ok(())
}

/// Whether a queued packet's key `(has source time, source time, flow, id)` is at most that of a
/// packet sourced at `time_ns`, which has a source time. A restored packet has no source time and
/// so precedes every sourced one.
#[inline(always)]
fn not_after(queued: &ResidentPacket, time_ns: u64, flow: FlowId, id: PayloadId) -> bool {
    match queued.source_time_ns {
        None => true,
        Some(queued_time) => {
            queued_time < time_ns
                || queued_time == time_ns
                    && (queued.descriptor.flow.0 < flow.0
                        || queued.descriptor.flow.0 == flow.0 && queued.descriptor.id.0 <= id.0)
        }
    }
}

/// A queued control packet whose key is not greater: a sourced control packet goes behind it.
#[inline(always)]
fn control_before(
    packets: &PacketStore<ResidentPacket>,
    queued: PayloadId,
    time_ns: u64,
    flow: FlowId,
    id: PayloadId,
) -> bool {
    match packets.get(&queued) {
        Some(resident) => {
            resident.descriptor.kind.is_roce_control() && not_after(resident, time_ns, flow, id)
        }
        None => false,
    }
}

/// A queued packet a sourced data packet goes behind: a control packet, which ranks first, or a
/// packet whose key is not greater.
#[inline(always)]
fn data_before(
    packets: &PacketStore<ResidentPacket>,
    queued: PayloadId,
    time_ns: u64,
    flow: FlowId,
    id: PayloadId,
) -> bool {
    match packets.get(&queued) {
        Some(resident) => {
            resident.descriptor.kind.is_roce_control() || not_after(resident, time_ns, flow, id)
        }
        None => false,
    }
}

/// The queue entry at `index` of the two slices in logical order.
#[inline(always)]
fn at(front: &[PayloadId], back: &[PayloadId], index: usize) -> PayloadId {
    if index < front.len() {
        front[index]
    } else {
        back[index - front.len()]
    }
}

/// Where a packet sourced at `time_ns` joins the host queue, given in logical order as two
/// slices. The queue key is `(rank, has_source_time, source_time_ns, flow, id)`: RoCE ACKs, RoCE
/// NACKs have rank 0, all other packets rank 1, so control packets go first without
/// preempting the packet already in service. A restored packet has no source time.
///
/// A control packet goes after the leading run of control packets whose key is not greater,
/// counted from the head; the scan costs the queued control packets (usually none or one), never
/// the data behind them. A data packet goes after the last packet, from the tail, whose key is not
/// greater; a queued control packet ranks first, so the scan stops at it. The tail itself is that
/// packet unless packets were sourced at this instant with greater keys, so it is tested first.
/// Every backend counts the same run (the device kernels' `source_queue_insert`).
#[inline(always)]
pub(in crate::scalar) fn position(
    queue: (&[PayloadId], &[PayloadId]),
    packets: &PacketStore<ResidentPacket>,
    packet: &PacketDescriptor,
    time_ns: u64,
) -> usize {
    let (front, back) = queue;
    let length = front.len() + back.len();
    let (flow, id) = (packet.flow, packet.id);
    if packet.kind.is_roce_control() {
        #[cfg(feature = "planner-test-hooks")]
        let mut inspected = 0_u64;
        let mut position = 0;
        while position < length {
            #[cfg(feature = "planner-test-hooks")]
            {
                inspected += 1;
            }
            if !control_before(packets, at(front, back, position), time_ns, flow, id) {
                break;
            }
            position += 1;
        }
        #[cfg(feature = "planner-test-hooks")]
        note_control_insert(inspected, length);
        position
    } else {
        // The tail first: it is the packet to follow unless packets were sourced at this instant
        // with greater keys.
        if length == 0 || data_before(packets, at(front, back, length - 1), time_ns, flow, id) {
            return length;
        }
        let mut position = length;
        while position > 0 {
            if data_before(packets, at(front, back, position - 1), time_ns, flow, id) {
                break;
            }
            position -= 1;
        }
        position
    }
}

#[cfg(test)]
mod tests;
