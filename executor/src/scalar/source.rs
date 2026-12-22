//! The open-loop sources of one host: the constant source, the exact rational rate source, and
//! where a sourced packet joins the host queue.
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

/// Count a sourced packet, then claim the transmitter if it is idle.
#[inline(always)]
pub(in crate::scalar) fn inject(
    node: NodeId,
    sourced: &mut u64,
    in_service: Option<PayloadId>,
    tx_ready_pending: &mut bool,
) -> Result<bool, ExecutionError> {
    *sourced = sourced
        .checked_add(1)
        .ok_or(ExecutionError::CounterOverflow(node))?;
    Ok(claim(in_service, tx_ready_pending))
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

/// What one pacing tick of a rate source did.
#[derive(Clone, Copy)]
pub(in crate::scalar) struct Tick {
    /// The tick's token packet left.
    pub(in crate::scalar) emitted: bool,
    /// The next tick's token and time, when one is due by the stop time.
    pub(in crate::scalar) next: Option<(PayloadId, u64)>,
    /// The next tick's fresh token, when this tick emitted its own.
    pub(in crate::scalar) fresh: Option<PacketDescriptor>,
    /// The token neither left nor carries a next tick.
    pub(in crate::scalar) terminal: bool,
    pub(in crate::scalar) record: crate::RateTransitionRecord,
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

/// The tick's credit and the emission decision: one tick adds `tick_credit` quanta, and a packet
/// of `size_bytes` leaves when the credit then covers its cost at `scale` quanta per bit.
#[inline(always)]
pub(in crate::scalar) fn spend(
    node: NodeId,
    credit_quanta: &mut u128,
    tick_credit: u128,
    scale: u128,
    size_bytes: u64,
) -> Result<bool, ExecutionError> {
    let packet_cost =
        paced_packet_cost(size_bytes, scale).ok_or(ExecutionError::CounterOverflow(node))?;
    *credit_quanta = credit_quanta
        .checked_add(tick_credit)
        .ok_or(ExecutionError::CounterOverflow(node))?;
    if *credit_quanta >= packet_cost {
        *credit_quanta -= packet_cost;
        Ok(true)
    } else {
        Ok(false)
    }
}

/// Count an emitted packet in its generator and the host's sourced packets.
#[inline(always)]
pub(in crate::scalar) fn count(
    node: NodeId,
    generator: &mut crate::FlowGeneratorState,
    size_bytes: u64,
    sourced: &mut u64,
) -> Result<(), ExecutionError> {
    generator.packets_emitted = generator
        .packets_emitted
        .checked_add(1)
        .ok_or(ExecutionError::CounterOverflow(node))?;
    generator.bytes_emitted = generator
        .bytes_emitted
        .checked_add(size_bytes)
        .ok_or(ExecutionError::CounterOverflow(node))?;
    *sourced = sourced
        .checked_add(1)
        .ok_or(ExecutionError::CounterOverflow(node))?;
    Ok(())
}

/// The next tick a rate source's tick leaves behind.
#[derive(Clone, Copy)]
pub(in crate::scalar) struct Successor {
    pub(in crate::scalar) next: Option<(PayloadId, u64)>,
    pub(in crate::scalar) fresh: Option<PacketDescriptor>,
    pub(in crate::scalar) terminal: bool,
}

/// The tick after a rate source's tick at the parent's time: none once every byte is sent or past
/// the stop time, otherwise one interval later with the token packet this tick did not send or a
/// fresh one for the next packet. A pending tick is `Scheduled` when its credit will cover its
/// packet and `Blocked` otherwise.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(in crate::scalar) fn successor(
    node: NodeId,
    node_count: u64,
    stop_time_ns: u64,
    parent: Event,
    packet: PacketDescriptor,
    generator: &mut crate::FlowGeneratorState,
    rate: &crate::RateGenerator,
    scale: u128,
    tick_credit: u128,
    emitted: bool,
    next_payload_seq: &mut u64,
) -> Result<Successor, ExecutionError> {
    let finished = generator.bytes_emitted >= rate.total_bytes;
    let candidate = if finished {
        None
    } else {
        Some(
            parent
                .key
                .time_ns
                .checked_add(rate.pacing_interval_ns)
                .ok_or(ExecutionError::GeneratorTimeOverflow(packet.flow))?,
        )
    };
    match candidate {
        Some(next_time) if next_time <= stop_time_ns => {
            let (payload, size_bytes) = if emitted {
                let payload = allocate_payload_id(node, node_count, *next_payload_seq)
                    .ok_or(ExecutionError::PayloadSequenceOverflow(node))?;
                *next_payload_seq = next_payload_seq
                    .checked_add(1)
                    .ok_or(ExecutionError::PayloadSequenceOverflow(node))?;
                let remaining = rate.total_bytes - generator.bytes_emitted;
                (payload, rate.packet_size_bytes.min(remaining))
            } else {
                (packet.id, packet.size_bytes)
            };
            let next_cost = paced_packet_cost(size_bytes, scale)
                .ok_or(ExecutionError::CounterOverflow(node))?;
            generator.next_emission = crate::ScheduledEmission {
                status: if rate
                    .credit_quanta
                    .checked_add(tick_credit)
                    .is_some_and(|credit| credit >= next_cost)
                {
                    GeneratorStatus::Scheduled
                } else {
                    GeneratorStatus::Blocked
                },
                departure_time_ns: next_time,
                payload,
            };
            let fresh = if emitted {
                Some(PacketDescriptor {
                    id: payload,
                    flow: packet.flow,
                    size_bytes,
                    ecn_marked: false,
                    kind: PacketKind::Data,
                })
            } else {
                None
            };
            Ok(Successor {
                next: Some((payload, next_time)),
                fresh,
                terminal: false,
            })
        }
        _ => {
            generator.next_emission.status = if finished {
                GeneratorStatus::Finished
            } else {
                GeneratorStatus::Stopped
            };
            if let Some(candidate_time) = candidate {
                generator.next_emission.departure_time_ns = candidate_time;
            }
            Ok(Successor {
                next: None,
                fresh: None,
                terminal: !emitted,
            })
        }
    }
}

/// One pacing tick of an exact rational rate source at the parent's time. The tick adds one
/// interval's credit; the token packet leaves when the credit covers it. An error if the event is
/// not the source's next tick: the generator is not a rate source, is not pending, or is due at
/// another payload or time.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(in crate::scalar) fn rate(
    node: NodeId,
    node_count: u64,
    stop_time_ns: u64,
    parent: Event,
    packet: PacketDescriptor,
    generator: &mut crate::FlowGeneratorState,
    next_payload_seq: &mut u64,
    sourced: &mut u64,
) -> Result<Tick, ExecutionError> {
    let unexpected = ExecutionError::UnexpectedGeneratorEmission {
        node,
        flow: packet.flow,
        payload: parent.payload,
    };
    let FlowGeneratorKind::Rate(mut rate) = generator.kind else {
        return Err(unexpected);
    };
    let status = generator.next_emission.status;
    if status != GeneratorStatus::Scheduled && status != GeneratorStatus::Blocked
        || generator.next_emission.payload != parent.payload
        || generator.next_emission.departure_time_ns != parent.key.time_ns
    {
        return Err(unexpected);
    }
    next_packet(
        packet,
        rate.packet_size_bytes,
        rate.total_bytes,
        generator.bytes_emitted,
    )?;

    let config = crate::RateReplayConfig {
        pacing_interval_ns: rate.pacing_interval_ns,
        packet_size_bytes: rate.packet_size_bytes,
        total_bytes: rate.total_bytes,
        rate_numerator_bits_per_second: rate.rate_numerator_bits_per_second,
        rate_denominator: rate.rate_denominator,
    };
    let before = crate::RateReplayState {
        packets_emitted: generator.packets_emitted,
        bytes_emitted: generator.bytes_emitted,
        credit_quanta: rate.credit_quanta,
        status: generator.next_emission.status,
        next_time_ns: generator.next_emission.departure_time_ns,
    };

    let scale =
        pacing_credit_scale(rate.rate_denominator).ok_or(ExecutionError::CounterOverflow(node))?;
    let tick_credit =
        pacing_tick_credit(rate.rate_numerator_bits_per_second, rate.pacing_interval_ns)
            .ok_or(ExecutionError::CounterOverflow(node))?;
    let emitted = spend(
        node,
        &mut rate.credit_quanta,
        tick_credit,
        scale,
        packet.size_bytes,
    )?;
    if emitted {
        count(node, generator, packet.size_bytes, sourced)?;
    }
    let Successor {
        next,
        fresh,
        terminal,
    } = successor(
        node,
        node_count,
        stop_time_ns,
        parent,
        packet,
        generator,
        &rate,
        scale,
        tick_credit,
        emitted,
        next_payload_seq,
    )?;
    generator.kind = FlowGeneratorKind::Rate(rate);
    Ok(Tick {
        emitted,
        next,
        fresh,
        terminal,
        record: crate::RateTransitionRecord {
            key: parent.key,
            node,
            flow: packet.flow,
            payload: packet.id,
            stop_time_ns,
            current_packet_size_bytes: packet.size_bytes,
            config,
            before,
            after: crate::RateReplayState {
                packets_emitted: generator.packets_emitted,
                bytes_emitted: generator.bytes_emitted,
                credit_quanta: rate.credit_quanta,
                status: generator.next_emission.status,
                next_time_ns: generator.next_emission.departure_time_ns,
            },
        },
    })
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
/// NACKs and DCQCN CNPs have rank 0, all other packets rank 1, so control packets go first without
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
