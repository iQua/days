//! RoCE queue-pair transitions. The host binds one generator or receiver,
//! reports stage progress and delivers the resulting packets and timers.

use super::*;
use crate::{RoceDataHeader, RoceReceiverAction, RoceReceiverState, RoceReceiverView};

/// Both data and replies consume a fresh payload from the sending host.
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

pub(super) struct Arrival {
    before: RoceReceiverView,
    action: RoceReceiverAction,
    pub advance: u64,
}

/// The receiver of a queue pair whose data arrives at this host.
#[inline(always)]
pub(super) fn receiver_mut(
    receivers: &mut Option<Box<[RoceReceiverState]>>,
    flow: FlowId,
) -> Option<&mut RoceReceiverState> {
    let Some(receivers) = receivers else {
        return None;
    };
    match flow_position(receivers, flow) {
        Some(position) => Some(&mut receivers[position]),
        None => None,
    }
}

/// Only the increase in the contiguous prefix counts toward a dependency.
#[inline(always)]
pub(super) fn arrive(
    receiver: &mut RoceReceiverState,
    packet: PacketDescriptor,
    header: RoceDataHeader,
    now: u64,
) -> Result<Arrival, ExecutionError> {
    if header
        .psn
        .checked_add(packet.size_bytes)
        .is_none_or(|end| end > receiver.total_bytes)
    {
        return Err(ExecutionError::InconsistentRocePacket {
            flow: packet.flow,
            payload: packet.id,
        });
    }
    let before = RoceReceiverView::of(receiver);
    let action = crate::roce::receive(receiver, header.psn, packet.size_bytes, now);
    Ok(Arrival {
        before,
        action,
        advance: receiver.expected_psn - before.expected_psn,
    })
}

pub(super) struct Feedback {
    payload: PayloadId,
    bytes: u64,
    nack: bool,
    frontier: u64,
    echo: bool,
}

/// Count the arrival after the dependency update. A silent response leaves
/// both the payload sequence and the host's pending-ready flag alone.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(super) fn answer(
    node: NodeId,
    count: u64,
    key: EventKey,
    packet: PacketDescriptor,
    header: RoceDataHeader,
    receiver: &RoceReceiverState,
    arrival: Arrival,
    received: &mut u64,
    next: &mut u64,
    sourced: &mut u64,
    idle: bool,
    pending: &mut bool,
) -> Result<(Option<Feedback>, bool, crate::MechanismTransitionRecord), ExecutionError> {
    *received = received
        .checked_add(1)
        .ok_or(ExecutionError::CounterOverflow(node))?;
    let action = arrival.action;
    let ce = packet.ecn_codepoint() == crate::EcnCodepoint::Ce;
    let send = action.sends_feedback();
    let payload = if send {
        Some(allocate(node, count, next, sourced)?)
    } else {
        None
    };
    let ready = send && idle && !*pending;
    if ready {
        *pending = true;
    }
    let record = crate::RoceReceiverRecord {
        key,
        node,
        flow: packet.flow,
        total_bytes: receiver.total_bytes,
        ack_every_packets: receiver.ack_every_packets,
        nack_interval_ns: receiver.nack_interval_ns,
        duplicate_ack: receiver.duplicate_ack,
        ack_size_bytes: receiver.ack_size_bytes,
        packet_psn: header.psn,
        packet_bytes: packet.size_bytes,
        packet_sent_time_ns: header.sent_time_ns,
        packet_retransmission: header.retransmission,
        packet_ce: ce,
        action,
        feedback_acknowledgment: payload.map(|_| receiver.expected_psn),
        feedback_payload: payload,
        feedback_ce_echo: payload.map(|_| ce),
        before: arrival.before,
        after: RoceReceiverView::of(receiver),
    };
    let feedback = payload.map(|id| Feedback {
        payload: id,
        bytes: receiver.ack_size_bytes,
        nack: action == RoceReceiverAction::Nack,
        frontier: receiver.expected_psn,
        echo: ce,
    });
    Ok((
        feedback,
        ready,
        crate::MechanismTransitionRecord::Roce(crate::RoceTransitionRecord::Receiver(record)),
    ))
}

/// Echo the triggering send time, packet size and CE even for a gap or duplicate.
#[inline(always)]
pub(super) fn reply(
    packet: PacketDescriptor,
    data: RoceDataHeader,
    feedback: Feedback,
) -> Result<PacketDescriptor, ExecutionError> {
    let header = crate::RoceAckHeader {
        acknowledgment: feedback.frontier,
        echoed_sent_time_ns: data.sent_time_ns,
        acknowledged_bytes: u32::try_from(packet.size_bytes).map_err(|_| {
            ExecutionError::InconsistentRocePacket {
                flow: packet.flow,
                payload: packet.id,
            }
        })?,
        ce_echo: feedback.echo,
    };
    Ok(PacketDescriptor {
        id: feedback.payload,
        flow: packet.flow,
        size_bytes: feedback.bytes,
        ecn_marked: false,
        kind: if feedback.nack {
            PacketKind::RoceNack(header)
        } else {
            PacketKind::RoceAck(header)
        },
    })
}

use crate::{FlowGeneratorState, RoceEmission, RoceGenerator};

/// Decides what the sender does next, see [`card::decide`], and installs it. Returns its tick.
#[inline(always)]
pub(super) fn settle(
    generator: &mut FlowGeneratorState,
    sender: &mut RoceGenerator,
    by_ns: u64,
    stop_ns: u64,
) -> Result<Option<u64>, ExecutionError> {
    let need = crate::roce::need(sender);
    let tick = decide(generator, sender, need, by_ns, stop_ns)?;
    install(generator, sender);
    Ok(tick)
}

/// [`card::decide`] for a sender with Go-back-N or selective recovery. A tick is set for the turn
/// at the present rate. If the rate has changed when it comes, the sender decides again.
#[inline(always)]
pub(super) fn decide(
    generator: &mut FlowGeneratorState,
    sender: &mut RoceGenerator,
    need: card::Need,
    by_ns: u64,
    stop_ns: u64,
) -> Result<Option<u64>, ExecutionError> {
    let has_sent = generator.bytes_emitted != 0;
    let (pacer, rate_bps) = (sender.pacer, sender.controller.current_rate_bps);
    card::decide(
        generator.flow,
        &mut generator.next_emission,
        &mut sender.pacer_armed,
        need,
        || crate::roce::turn_ns(&pacer, has_sent, pacer.mtu_bytes, rate_bps),
        u64::MAX,
        by_ns,
        stop_ns,
    )
}

/// Installs the sender, and the bytes on their way.
#[inline(always)]
pub(super) fn install(generator: &mut FlowGeneratorState, sender: &RoceGenerator) {
    let outstanding = generator.bytes_emitted - sender.snd_una;
    generator.feedback.outstanding_bytes = outstanding;
    generator.feedback.unacknowledged_bytes = outstanding;
    generator.kind = FlowGeneratorKind::Roce(*sender);
}

/// Builds the next packet. The card has chosen the sender, so neither the turn nor the window is
/// looked at. Replays use fresh payload IDs but change neither the byte high-water mark nor the
/// first-send count. Returns the deadline of a timeout that the packet arms.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
pub(super) fn emit(
    generator: &mut FlowGeneratorState,
    sender: &mut RoceGenerator,
    next: &mut u64,
    sourced: &mut u64,
    node: NodeId,
    count: u64,
    now: u64,
    flow: FlowId,
) -> Result<(RoceEmission, Option<u64>), ExecutionError> {
    let overflow = ExecutionError::CounterOverflow(node);
    let psn = sender.next_psn;
    let size = crate::roce::packet_size(sender, psn);
    let retransmission = psn < generator.bytes_emitted;
    let outstanding_before = sender.snd_una < generator.bytes_emitted;
    let payload = allocate(node, count, next, sourced)?;
    sender.pacer.first_pacing_time_ns = now;
    sender.next_psn = psn + size;
    if !retransmission {
        generator.bytes_emitted = sender.next_psn;
        generator.packets_emitted = generator.packets_emitted.checked_add(1).ok_or(overflow)?;
    }
    let mut timer = None;
    if sender.rto_ns != 0 && !outstanding_before {
        let deadline = now
            .checked_add(sender.rto_ns)
            .ok_or(ExecutionError::GeneratorTimeOverflow(flow))?;
        sender.rto_deadline_ns = deadline;
        timer = Some(deadline);
    }
    Ok((
        RoceEmission {
            psn,
            bytes: size,
            retransmission,
            payload,
        },
        timer,
    ))
}

#[inline(always)]
pub(super) fn data(flow: FlowId, now: u64, emission: RoceEmission) -> PacketDescriptor {
    PacketDescriptor {
        id: emission.payload,
        flow,
        size_bytes: emission.bytes,
        ecn_marked: false,
        kind: PacketKind::RoceData(RoceDataHeader {
            psn: emission.psn,
            sent_time_ns: now,
            retransmission: emission.retransmission,
        }),
    }
}

/// Preserve child allocation order even for coincident timers.
#[inline(always)]
pub(super) fn timers(
    node: NodeId,
    parent: Event,
    token: PayloadId,
    tick: Option<u64>,
    deadline: Option<u64>,
    cursor: &mut u64,
    children: &mut Vec<Event>,
) -> Result<(), ExecutionError> {
    if let Some(time_ns) = tick {
        let tick = ChildEmission {
            target: node,
            kind: EventKind::PacingTimer,
            payload: token,
            time_ns,
        };
        tick.emit(node, cursor, parent, children)?;
    }
    if let Some(time_ns) = deadline {
        let timeout = ChildEmission {
            target: node,
            kind: EventKind::RetransmissionTimeout,
            payload: token,
            time_ns,
        };
        timeout.emit(node, cursor, parent, children)?;
    }
    Ok(())
}

/// Count stale replies too. Snapshot only after this checked update.
#[inline(always)]
pub(super) fn note_feedback(
    generator: &mut FlowGeneratorState,
    node: NodeId,
) -> Result<(), ExecutionError> {
    generator.feedback.arrivals = generator
        .feedback
        .arrivals
        .checked_add(1)
        .ok_or(ExecutionError::CounterOverflow(node))?;

    Ok(())
}

pub(super) struct Timers {
    pub superseded_ns: Option<u64>,
    pub timer_ns: Option<u64>,
    pub tick_ns: Option<u64>,
}

/// The ACK at UNA is stale. A NACK at the same byte still requests replay. Returns the deadline of
/// the timer that the reply replaces, and the new one.
#[inline(always)]
fn acknowledge(
    generator: &mut FlowGeneratorState,
    roce: &mut RoceGenerator,
    packet: PacketDescriptor,
    acknowledgment: u64,
    nack: bool,
    now: u64,
) -> Result<(Option<u64>, Option<u64>), ExecutionError> {
    if acknowledgment > generator.bytes_emitted {
        return Err(ExecutionError::InconsistentRocePacket {
            flow: packet.flow,
            payload: packet.id,
        });
    }
    let mut superseded_ns = None;
    let mut timer_ns = None;
    if acknowledgment > roce.snd_una || (nack && acknowledgment == roce.snd_una) {
        let outstanding_before = roce.snd_una < generator.bytes_emitted;
        roce.snd_una = roce.snd_una.max(acknowledgment);
        // After a spurious timeout an older copy can advance the acknowledgment past
        // the rewound next PSN.
        roce.next_psn = roce.next_psn.max(roce.snd_una);
        if nack {
            roce.next_psn = roce.snd_una;
        }
        if roce.rto_ns != 0 {
            if outstanding_before {
                superseded_ns = Some(roce.rto_deadline_ns);
            }
            if roce.snd_una < generator.bytes_emitted {
                let deadline = now
                    .checked_add(roce.rto_ns)
                    .ok_or(ExecutionError::GeneratorTimeOverflow(packet.flow))?;
                roce.rto_deadline_ns = deadline;
                timer_ns = Some(deadline);
            } else {
                roce.rto_deadline_ns = 0;
            }
        }
    }

    Ok((superseded_ns, timer_ns))
}

/// Arrivals precede same-time timers. Apply only earlier controller
/// instants, then update the frontier, handle completion or CE, and decide what comes next.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(super) fn feedback(
    generator: &mut FlowGeneratorState,
    roce: &mut RoceGenerator,
    node: NodeId,
    parent: Event,
    packet: PacketDescriptor,
    header: crate::RoceAckHeader,
    nack: bool,
    stop_time_ns: u64,
    full: bool,
) -> Result<(Timers, Option<crate::DcqcnTransitionRecord>, u64), ExecutionError> {
    let now = parent.key.time_ns;
    let total = roce.pacer.total_bytes;
    let controller_before = roce.controller;
    let snd_una_before = roce.snd_una;
    let mut advance = match dcqcn_materialize(&mut roce.controller, snd_una_before >= total, now) {
        None => crate::DcqcnAdvance::default(),
        Some((_, applied)) => applied,
    };
    let (superseded_ns, timer_ns) =
        acknowledge(generator, roce, packet, header.acknowledgment, nack, now)?;
    // A pair without congestion control has no controller to freeze or feed: its
    // inert controller is never armed, and its sender ignores the ECN echo, so neither
    // transition runs and no DCQCN record is written. The mode is tested last, so a DCQCN
    // pair pays for it only at its completion and on an echoing ACK or NACK.
    let froze = snd_una_before < total
        && roce.snd_una >= total
        && roce.congestion_control == crate::RoceCongestionControl::Dcqcn;
    if froze {
        let settled = roce.controller.settle(now);
        advance.alpha_ticks += settled.alpha_ticks;
        advance.increase_fires += settled.increase_fires;
        advance.decrease_cuts += settled.decrease_cuts;
    }
    // The ECN echo is the pair's congestion feedback, ignored once the pair is
    // complete, as HPCC's `QpComplete` precedes `cnp_received_mlx`.
    let feedback = header.ce_echo
        && roce.snd_una < total
        && roce.congestion_control == crate::RoceCongestionControl::Dcqcn;
    if feedback {
        let fed = roce.controller.on_feedback(now);
        advance.alpha_ticks += fed.alpha_ticks;
        advance.increase_fires += fed.increase_fires;
        advance.decrease_cuts += fed.decrease_cuts;
    }
    let timers = Timers {
        superseded_ns,
        timer_ns,
        tick_ns: settle(generator, roce, now, stop_time_ns)?,
    };

    let record = if full && (feedback || froze || advance.applied_rate_change()) {
        Some(dcqcn_record(
            parent.key,
            node,
            packet.flow,
            if feedback {
                crate::DcqcnTransitionKind::Feedback
            } else {
                crate::DcqcnTransitionKind::Advance
            },
            now,
            advance,
            froze,
            controller_before,
            roce.controller,
        ))
    } else {
        None
    };
    Ok((timers, record, snd_una_before))
}

/// Only a matching deadline with outstanding bytes can rewind the sender.
#[inline(always)]
pub(super) fn live_timeout(
    generator: &FlowGeneratorState,
    sender: &RoceGenerator,
    parent: Event,
) -> bool {
    sender.rto_ns != 0
        && sender.snd_una < generator.bytes_emitted
        && sender.rto_deadline_ns == parent.key.time_ns
        && sender.pacing_timer_payload == parent.payload
}

/// The controller has advanced through the timer instant. Go back to the first byte that is not
/// acknowledged, and renew the deadline.
#[inline(always)]
pub(super) fn timeout(
    generator: &mut FlowGeneratorState,
    sender: &mut RoceGenerator,
    flow: FlowId,
    now: u64,
    stop: u64,
) -> Result<(u64, Option<u64>), ExecutionError> {
    sender.next_psn = sender.snd_una;
    let deadline = now
        .checked_add(sender.rto_ns)
        .ok_or(ExecutionError::GeneratorTimeOverflow(flow))?;
    sender.rto_deadline_ns = deadline;
    let tick = settle(generator, sender, now, stop)?;
    Ok((deadline, tick))
}
