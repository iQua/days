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

use crate::{FlowGeneratorState, RoceEmission, RoceGenerator, RoceSenderView};

/// A pacing opportunity funds at most one packet. Replays use fresh payload
/// IDs but change neither the byte high-water mark nor the first-send count.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn send(
    generator: &mut FlowGeneratorState,
    sender: &mut RoceGenerator,
    next: &mut u64,
    sourced: &mut u64,
    node: NodeId,
    count: u64,
    now: u64,
    flow: FlowId,
) -> Result<(Option<RoceEmission>, Option<u64>), ExecutionError> {
    let overflow = ExecutionError::CounterOverflow(node);
    let scale = pacing_credit_scale(1).ok_or(overflow)?;
    let tick = pacing_tick_credit(
        sender.controller.current_rate_bps,
        sender.pacer.pacing_interval_ns,
    )
    .ok_or(overflow)?;
    sender.pacer.credit_quanta = sender
        .pacer
        .credit_quanta
        .checked_add(tick)
        .ok_or(overflow)?;
    let psn = sender.next_psn;
    let size = crate::roce::packet_size(sender, psn);
    let cost = paced_packet_cost(size, scale).ok_or(overflow)?;
    if sender.pacer.credit_quanta < cost {
        return Ok((None, None));
    }
    sender.pacer.credit_quanta -= cost;
    let retransmission = psn < generator.bytes_emitted;
    let outstanding_before = sender.snd_una < generator.bytes_emitted;
    let payload = allocate(node, count, next, sourced)?;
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
        Some(RoceEmission {
            psn,
            bytes: size,
            retransmission,
            payload,
        }),
        timer,
    ))
}

/// A closing send can leave the next grid point as a restart floor. Keep
/// the tick when a variable window can change by then or the timeout
/// coincides with it, including a timeout armed by this send.
#[inline(always)]
fn reschedule(
    generator: &mut FlowGeneratorState,
    sender: &mut RoceGenerator,
    flow: FlowId,
    emission: Option<RoceEmission>,
    now: u64,
    stop: u64,
) -> Result<(GeneratorStatus, Option<u64>), ExecutionError> {
    if sender.next_psn >= sender.pacer.total_bytes {
        return Ok((GeneratorStatus::Blocked, None));
    }
    let next = now
        .checked_add(sender.pacer.pacing_interval_ns)
        .ok_or(ExecutionError::GeneratorTimeOverflow(flow))?;
    generator.next_emission.departure_time_ns = next;
    if next > stop {
        return Ok((GeneratorStatus::Stopped, None));
    }
    if sender.window_bytes != 0
        && emission.is_some()
        && (sender.variable_window
            || sender.next_psn.saturating_sub(sender.snd_una) >= sender.window_bytes)
        && closing_send_should_park(sender, next)
    {
        sender.window_parked = true;
        Ok((GeneratorStatus::Blocked, None))
    } else {
        sender.pacer_armed = true;
        Ok((GeneratorStatus::Blocked, Some(next)))
    }
}

pub(super) struct Tick {
    pub emission: Option<RoceEmission>,
    pub tick_ns: Option<u64>,
    pub timer_ns: Option<u64>,
    rate: Option<u64>,
    blocked_class: Option<u8>,
}

/// The host link is open and the phase-one rate has been applied. Check
/// the window before earning any credit. Keep the sender on the caller's
/// stack until pacing arithmetic succeeds.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
pub(super) fn pace(
    generator: &mut FlowGeneratorState,
    sender: &mut RoceGenerator,
    next: &mut u64,
    sourced: &mut u64,
    node: NodeId,
    count: u64,
    parent: Event,
    flow: FlowId,
    stop: u64,
    priority: impl FnOnce() -> Result<u8, ExecutionError>,
) -> Result<Tick, ExecutionError> {
    if sender.window_bytes != 0
        && sender.next_psn < sender.pacer.total_bytes
        && crate::roce::window_bound(sender)
    {
        sender.window_parked = true;
        let class = priority()?;
        settle_roce_sender(generator, sender, GeneratorStatus::Blocked);
        generator.kind = FlowGeneratorKind::Roce(*sender);
        return Ok(Tick {
            emission: None,
            tick_ns: None,
            timer_ns: None,
            rate: None,
            blocked_class: Some(class),
        });
    }
    let now = parent.key.time_ns;
    let (rate, emission, timer_ns) = if sender.next_psn < sender.pacer.total_bytes {
        let rate = sender.controller.current_rate_bps;
        let (emission, timer) = send(generator, sender, next, sourced, node, count, now, flow)?;
        (Some(rate), emission, timer)
    } else {
        (None, None, None)
    };
    let (parked_status, tick_ns) = reschedule(generator, sender, flow, emission, now, stop)?;
    settle_roce_sender(generator, sender, parked_status);
    let FlowGeneratorKind::Roce(live) = &mut generator.kind else {
        return Err(ExecutionError::UnexpectedGeneratorEmission {
            node,
            flow,
            payload: parent.payload,
        });
    };
    *live = *sender;
    Ok(Tick {
        emission,
        tick_ns,
        timer_ns,
        rate,
        blocked_class: None,
    })
}

impl Tick {
    /// Full observation only. A window block has already looked up the class.
    #[inline(always)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn record(
        &self,
        parent: Event,
        node: NodeId,
        flow: FlowId,
        generator: &FlowGeneratorState,
        sender: &RoceGenerator,
        before: RoceSenderView,
        priority: impl FnOnce() -> Result<u8, ExecutionError>,
    ) -> Result<crate::MechanismTransitionRecord, ExecutionError> {
        let (park, class) = match self.blocked_class {
            Some(class) => (Some(crate::roce::TickPark::WindowBlocked), class),
            None => (None, priority()?),
        };
        Ok(roce_sender_record(
            parent.key,
            node,
            flow,
            crate::RoceSenderKind::Tick,
            park,
            class,
            sender,
            self.rate,
            None,
            self.emission,
            before,
            RoceSenderView::of(generator, sender),
        ))
    }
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

/// The ACK at UNA is stale. A NACK at the same byte still requests replay.
#[inline(always)]
fn acknowledge(
    generator: &mut FlowGeneratorState,
    roce: &mut RoceGenerator,
    packet: PacketDescriptor,
    acknowledgment: u64,
    nack: bool,
    now: u64,
    stop_time_ns: u64,
) -> Result<Timers, ExecutionError> {
    let total = roce.pacer.total_bytes;
    if acknowledgment > generator.bytes_emitted {
        return Err(ExecutionError::InconsistentRocePacket {
            flow: packet.flow,
            payload: packet.id,
        });
    }
    let mut superseded_ns = None;
    let mut timer_ns = None;
    let mut tick_ns = None;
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
        // Skip `restart_roce_pacer` when the pacer is already armed (`pacer_armed`
        // implies `!window_parked`, pinned in `validate.rs`) or has no packets left to
        // send (clearing `window_parked` inline on rewind-then-complete ACKs), so armed
        // windowless ACKs pay no call or register-save overhead.
        if !roce.pacer_armed {
            if roce.next_psn < total && roce.snd_una < total {
                tick_ns = restart_roce_pacer(generator, roce, now, stop_time_ns, true)?;
            } else {
                roce.window_parked = false;
            }
        }
    }

    Ok(Timers {
        superseded_ns,
        timer_ns,
        tick_ns,
    })
}

/// Arrivals precede same-time timers. Apply only earlier controller
/// instants, then update the frontier and finally handle completion or CE.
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
    let mut timers = acknowledge(
        generator,
        roce,
        packet,
        header.acknowledgment,
        nack,
        now,
        stop_time_ns,
    )?;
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
        // Feedback can schedule a rate decrease by the parked pacer's floor. Re-arm the
        // tick there to apply that change and recheck the variable window.
        if roce.variable_window && roce.window_parked {
            debug_assert!(timers.tick_ns.is_none());
            timers.tick_ns = recheck_window_park_due(generator, roce, now, stop_time_ns);
        }
    }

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

/// The controller has advanced through the timer instant. Renew the
/// deadline and restart on the ordinary grid, even from a window park.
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
    let tick = restart_roce_pacer(generator, sender, now, stop, false)?;
    Ok((deadline, tick))
}
