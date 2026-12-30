//! Selective-recovery RoCE queue-pair transitions (R25).
//!
//! Mirrors `scalar/qp.rs` while keeping all selective state in `HostState::roce_selective`
//! so Go-Back-N queue pairs pay zero per-event overhead.

// Explicit `Option` matches avoid closures that Charon/Aeneas cannot extract directly.
#![allow(
    clippy::manual_map,
    clippy::manual_unwrap_or,
    clippy::manual_unwrap_or_default,
    clippy::single_match
)]

use super::*;
use crate::nscc::{NsccSender, count_received, waiting_bytes};
use crate::roce_selective::{
    RoceSelectiveAckHeader, RoceSelectiveReceiverAction, RoceSelectiveReceiverRecord,
    RoceSelectiveReceiverState, RoceSelectiveReceiverView, RoceSelectiveSenderKind,
    RoceSelectiveSenderRecord, RoceSelectiveSenderState, RoceSelectiveSenderView,
    RoceSelectiveTransitionRecord, SelectiveNackUpdate, SelectiveReceiveOutcome,
    apply_selective_ack, apply_selective_nack, apply_selective_timeout, frontier_bytes,
    is_complete, live_selective_timeout, next_ordinal, psn_of_ord, receive_selective, ring_clear,
    size_of_ord,
};
use crate::{
    DcqcnAdvance, DcqcnTransitionKind, DcqcnTransitionRecord, FlowGeneratorState,
    RoceCongestionControl, RoceDataHeader, RoceEmission, RoceGenerator, RoceSelectiveNackHeader,
};

// The next three functions hand the controller back. Aeneas needs a type for a borrow that
// leaves a match, and the type of a function gives it.

/// The controller of the pair after a frame. A pair without NSCC has none.
#[inline(always)]
pub(super) fn framed<'a>(
    control: Option<&'a mut NsccSender>,
    mtu_bytes: u64,
    emission: &RoceEmission,
) -> Option<&'a mut NsccSender> {
    match control {
        Some(c) => {
            let ord = emission.psn / mtu_bytes;
            c.frame(ord, emission.bytes, emission.retransmission);
            Some(c)
        }
        None => None,
    }
}

/// The controller of the pair after a NACK. Only a NACK that schedules a repair is a loss.
#[inline(always)]
fn nacked<'a>(
    control: Option<&'a mut NsccSender>,
    total_bytes: u64,
    update: &SelectiveNackUpdate,
    header: RoceSelectiveNackHeader,
    now: u64,
) -> Option<&'a mut NsccSender> {
    match control {
        Some(c) => {
            if update.scheduled_repair {
                c.nack(
                    total_bytes,
                    update.target_ord,
                    header.echoed_sent_time_ns,
                    header.retransmission,
                    now,
                );
            }
            Some(c)
        }
        None => None,
    }
}

/// The controller of the pair after a live timeout.
#[inline(always)]
fn timed_out<'a>(
    control: Option<&'a mut NsccSender>,
    total_bytes: u64,
    selective: &RoceSelectiveSenderState,
    waiting_before: u64,
) -> Option<&'a mut NsccSender> {
    match control {
        Some(c) => {
            c.timeout(total_bytes, selective, waiting_before);
            Some(c)
        }
        None => None,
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

#[inline(always)]
pub(super) fn find_sender_mut(
    selective: &mut Option<Box<crate::HostSelectiveRoceState>>,
    flow: FlowId,
) -> Option<(&mut RoceSelectiveSenderState, Option<&mut NsccSender>)> {
    let Some(state) = selective else {
        return None;
    };
    let (rows, control) = state.sender_parts(flow);
    match flow_position(&rows.senders, flow) {
        Some(position) => Some((&mut rows.senders[position], control)),
        None => None,
    }
}

#[inline(always)]
pub(crate) fn find_sender(
    selective: &Option<Box<crate::HostSelectiveRoceState>>,
    flow: FlowId,
) -> Option<&RoceSelectiveSenderState> {
    let Some(state) = selective else {
        return None;
    };
    match flow_position(&state.senders, flow) {
        Some(position) => Some(&state.senders[position]),
        None => None,
    }
}

#[inline(always)]
pub(super) fn find_receiver_mut(
    selective: &mut Option<Box<crate::HostSelectiveRoceState>>,
    flow: FlowId,
) -> Option<(&mut RoceSelectiveReceiverState, Option<&mut u64>)> {
    let Some(state) = selective else {
        return None;
    };
    let (rows, received) = state.receiver_parts(flow);
    match flow_position(&rows.receivers, flow) {
        Some(position) => Some((&mut rows.receivers[position], received)),
        None => None,
    }
}

/// A header leaves the receiver window unchanged. Allocate an answer only for a live PSN.
pub(super) fn trimmed_reply(
    state: &mut HostState,
    node: NodeId,
    count: u64,
    packet: &PacketDescriptor,
    header: crate::RoceTrimmedHeader,
) -> Result<Option<(PacketDescriptor, bool)>, ExecutionError> {
    use crate::trim::{TrimmedAnswer, answer_trimmed};
    let invalid = ExecutionError::InconsistentRocePacket {
        flow: packet.flow,
        payload: packet.id,
    };
    let Some(rows) = &state.roce_selective else {
        return Err(invalid);
    };
    let Some(position) = flow_position(&rows.receivers, packet.flow) else {
        return Err(invalid);
    };
    let receiver = &rows.receivers[position];
    let size_bytes = receiver.ack_size_bytes;
    Ok(match answer_trimmed(receiver, header, packet.ecn_marked) {
        TrimmedAnswer::Invalid => return Err(invalid),
        TrimmedAnswer::Silent => None,
        TrimmedAnswer::Nack(nack) => {
            let id = allocate(
                node,
                count,
                &mut state.next_payload_seq,
                &mut state.sourced_packets,
            )?;
            let ready = state.in_service.is_none() && !state.tx_ready_pending;
            if ready {
                state.tx_ready_pending = true;
            }
            Some((
                PacketDescriptor {
                    id,
                    flow: packet.flow,
                    size_bytes,
                    kind: PacketKind::RoceSelectiveNack(nack),
                    ecn_marked: false,
                },
                ready,
            ))
        }
    })
}

/// Decides what the sender does next, see [`card::decide`], and installs it. Returns its tick.
#[inline(always)]
pub(super) fn settle(
    generator: &mut FlowGeneratorState,
    sender: &mut RoceGenerator,
    selective: &RoceSelectiveSenderState,
    control: Option<&mut NsccSender>,
    by_ns: u64,
    stop_ns: u64,
) -> Result<Option<u64>, ExecutionError> {
    let need = match control {
        Some(c) => crate::nscc::need(sender, selective, c),
        None => crate::roce_selective::need(sender, selective),
    };
    let tick = qp::decide(generator, sender, need, by_ns, stop_ns)?;
    qp::install(generator, sender);
    Ok(tick)
}

/// Capture pre-transition sender projection only under full observation.
#[inline(always)]
pub(super) fn snapshot(
    full: bool,
    generator: &FlowGeneratorState,
    sender: &RoceGenerator,
    selective: &RoceSelectiveSenderState,
) -> Option<RoceSelectiveSenderView> {
    if full {
        Some(RoceSelectiveSenderView::of(generator, sender, selective))
    } else {
        None
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn sender_record(
    key: EventKey,
    node: NodeId,
    flow: FlowId,
    kind: RoceSelectiveSenderKind,
    data_class: u8,
    sender: &RoceGenerator,
    selective: &RoceSelectiveSenderState,
    end_ns: Option<u64>,
    input_ack: Option<RoceSelectiveAckHeader>,
    input_nack_psn: Option<u64>,
    input_ce_echo: Option<bool>,
    emitted: Option<RoceEmission>,
    before: RoceSelectiveSenderView,
    after: RoceSelectiveSenderView,
) -> crate::MechanismTransitionRecord {
    crate::MechanismTransitionRecord::RoceSelective(Box::new(
        RoceSelectiveTransitionRecord::Sender(RoceSelectiveSenderRecord {
            key,
            node,
            flow,
            kind,
            data_class,
            mtu_bytes: sender.pacer.mtu_bytes,
            total_bytes: sender.pacer.total_bytes,
            reorder_packets: selective.reorder_packets,
            retry_limit: selective.retry_limit,
            rto_ns: sender.rto_ns,
            window_bytes: sender.window_bytes,
            variable_window: sender.variable_window,
            maximum_rate_bps: sender.controller.config.maximum_rate_bps,
            initial_rate_bps: sender.controller.config.initial_rate_bps,
            congestion_control: sender.congestion_control,
            rate_bps: sender.controller.current_rate_bps,
            input_ack,
            input_nack_psn,
            input_ce_echo,
            emitted,
            end_ns,
            before,
            after,
        }),
    ))
}

/* =========================================================================
 * Receiver path
 * ========================================================================= */

pub(super) struct SelectiveArrival {
    pub before: RoceSelectiveReceiverView,
    pub outcome: SelectiveReceiveOutcome,
}

#[inline(always)]
pub(super) fn arrive(
    receiver: &mut RoceSelectiveReceiverState,
    packet: PacketDescriptor,
    header: RoceDataHeader,
) -> Result<SelectiveArrival, ExecutionError> {
    let before = RoceSelectiveReceiverView::of(receiver);
    let ce = packet.ecn_codepoint() == crate::EcnCodepoint::Ce;
    let outcome = receive_selective(receiver, header.psn, packet.size_bytes, ce).ok_or(
        ExecutionError::InconsistentRocePacket {
            flow: packet.flow,
            payload: packet.id,
        },
    )?;
    Ok(SelectiveArrival { before, outcome })
}

pub(super) struct SelectiveFeedback {
    pub payload: PayloadId,
    pub bytes: u64,
    pub kind: PacketKind,
}

#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(super) fn answer(
    node: NodeId,
    count: u64,
    key: EventKey,
    packet: PacketDescriptor,
    header: RoceDataHeader,
    receiver: &RoceSelectiveReceiverState,
    arrival: SelectiveArrival,
    counted: Option<&mut u64>,
    received: &mut u64,
    next: &mut u64,
    sourced: &mut u64,
    idle: bool,
    pending: &mut bool,
    full: bool,
) -> Result<
    (
        Option<SelectiveFeedback>,
        bool,
        Option<crate::MechanismTransitionRecord>,
    ),
    ExecutionError,
> {
    *received = received
        .checked_add(1)
        .ok_or(ExecutionError::CounterOverflow(node))?;
    let ce = packet.ecn_codepoint() == crate::EcnCodepoint::Ce;
    let (feedback, payload, ready) = match arrival.outcome.reply {
        Some(ack_header) => {
            let id = allocate(node, count, next, sourced)?;
            let ready = idle && !*pending;
            if ready {
                *pending = true;
            }
            (
                Some(SelectiveFeedback {
                    payload: id,
                    bytes: receiver.ack_size_bytes,
                    kind: match counted {
                        None => PacketKind::RoceSelectiveAck(ack_header),
                        Some(bytes) => {
                            *bytes =
                                count_received(*bytes, packet.size_bytes, arrival.outcome.action);
                            PacketKind::RoceNsccAck(crate::RoceNsccAckHeader::new(
                                &ack_header,
                                receiver.expected_ord,
                                *bytes,
                                key.time_ns - header.sent_time_ns,
                                header.retransmission,
                            ))
                        }
                    },
                }),
                Some(id),
                ready,
            )
        }
        None => (None, None, false),
    };
    let record = if full {
        Some(crate::MechanismTransitionRecord::RoceSelective(Box::new(
            RoceSelectiveTransitionRecord::Receiver(RoceSelectiveReceiverRecord {
                key,
                node,
                flow: packet.flow,
                total_bytes: receiver.total_bytes,
                mtu_bytes: receiver.mtu_bytes,
                reorder_packets: receiver.reorder_packets,
                ack_size_bytes: receiver.ack_size_bytes,
                packet_psn: header.psn,
                packet_bytes: packet.size_bytes,
                packet_sent_time_ns: header.sent_time_ns,
                packet_retransmission: header.retransmission,
                packet_ce: ce,
                action: arrival.outcome.action,
                frontier_advance: arrival.outcome.frontier_advance,
                feedback_payload: payload,
                feedback_ack: arrival.outcome.reply,
                before: arrival.before,
                after: RoceSelectiveReceiverView::of(receiver),
            }),
        )))
    } else {
        None
    };
    Ok((feedback, ready, record))
}

#[inline(always)]
pub(super) fn reply(packet: PacketDescriptor, feedback: SelectiveFeedback) -> PacketDescriptor {
    PacketDescriptor {
        id: feedback.payload,
        flow: packet.flow,
        size_bytes: feedback.bytes,
        ecn_marked: false,
        kind: feedback.kind,
    }
}

/// Ensure action enum stays referenced cleanly.
#[allow(dead_code)]
pub(super) const fn action_sends_ack(action: RoceSelectiveReceiverAction) -> bool {
    action.sends_ack()
}

/* =========================================================================
 * Sender: frame, feedback and timeout
 * ========================================================================= */

/// Builds the next packet, a repair or a new one. The card has chosen the sender, so neither the turn
/// nor the window is looked at. Returns the deadline of a timeout that the packet arms.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
pub(super) fn emit(
    generator: &mut FlowGeneratorState,
    sender: &mut RoceGenerator,
    selective: &mut RoceSelectiveSenderState,
    next: &mut u64,
    sourced: &mut u64,
    node: NodeId,
    count: u64,
    now: u64,
    flow: FlowId,
) -> Result<(RoceEmission, Option<u64>), ExecutionError> {
    let Some(ord) = next_ordinal(sender, selective) else {
        return Err(ExecutionError::InvalidSchedulerState(node));
    };
    let overflow = ExecutionError::CounterOverflow(node);
    let mtu = sender.pacer.mtu_bytes;
    let total = sender.pacer.total_bytes;
    let size = size_of_ord(mtu, total, ord);
    let payload = allocate(node, count, next, sourced)?;
    sender.pacer.first_pacing_time_ns = now;
    let is_repair = selective.pending_repair_count > 0;
    let mut timer = None;
    if is_repair {
        let _ = ring_clear(&mut selective.pending_repairs, ord);
        selective.pending_repair_count -= 1;
        selective.repair_cursor = if selective.pending_repair_count == 0 {
            selective.una_ord
        } else {
            ord + 1
        };
    } else {
        let had_outstanding = selective.una_ord < selective.high_ord;
        selective.high_ord += 1;
        let new_bytes = frontier_bytes(mtu, total, selective.high_ord);
        sender.next_psn = new_bytes;
        generator.bytes_emitted = new_bytes;
        generator.packets_emitted = generator.packets_emitted.checked_add(1).ok_or(overflow)?;
        if selective.first_send_time_ns.is_none() {
            selective.first_send_time_ns = Some(now);
        }
        if !had_outstanding {
            selective.timer_generation = selective
                .timer_generation
                .checked_add(1)
                .ok_or(ExecutionError::GeneratorTimeOverflow(flow))?;
            let deadline = now
                .checked_add(sender.rto_ns)
                .ok_or(ExecutionError::GeneratorTimeOverflow(flow))?;
            sender.rto_deadline_ns = deadline;
            selective.active_timer_generation = selective.timer_generation;
            timer = Some(deadline);
        }
    }
    Ok((
        RoceEmission {
            psn: psn_of_ord(mtu, ord),
            bytes: size,
            retransmission: is_repair,
            payload,
        },
        timer,
    ))
}

pub(super) struct SelectiveFeedbackResult {
    pub timers: qp::Timers,
    pub dcqcn: Option<DcqcnTransitionRecord>,
    pub record: Option<crate::MechanismTransitionRecord>,
    pub completed_stage: Option<(u64, u64, u64)>,
}

/// Apply one selective ACK at the sender host.
#[allow(clippy::too_many_arguments)]
pub(super) fn feedback_ack(
    generator: &mut FlowGeneratorState,
    sender: &mut RoceGenerator,
    selective: &mut RoceSelectiveSenderState,
    mut control: Option<&mut NsccSender>,
    node: NodeId,
    parent: Event,
    packet: PacketDescriptor,
    data_class: u8,
    stop_time_ns: u64,
    is_stage: bool,
    full: bool,
) -> Result<SelectiveFeedbackResult, ExecutionError> {
    qp::note_feedback(generator, node)?;
    let before = snapshot(full, generator, sender, selective);
    let now = parent.key.time_ns;
    let total = sender.pacer.total_bytes;
    let controller_before = sender.controller;
    let frozen_before = is_complete(sender, selective) || selective.exhausted;
    let mut advance = match dcqcn_materialize(&mut sender.controller, frozen_before, now) {
        None => DcqcnAdvance::default(),
        Some((_, applied)) => applied,
    };
    let (header, saved) = match (packet.kind, &control) {
        (PacketKind::RoceSelectiveAck(h), None) => (h, None),
        (PacketKind::RoceNsccAck(h), Some(c)) => (
            h.selective(sender.pacer.mtu_bytes, total),
            Some((h, c.before_ack(total, selective, h))),
        ),
        _ => {
            return Err(ExecutionError::InconsistentRocePacket {
                flow: packet.flow,
                payload: packet.id,
            });
        }
    };
    let update = match apply_selective_ack(sender, selective, header, now) {
        Ok(Some(u)) => u,
        Ok(None) => {
            return Err(ExecutionError::InconsistentRocePacket {
                flow: packet.flow,
                payload: packet.id,
            });
        }
        Err(()) => return Err(ExecutionError::GeneratorTimeOverflow(packet.flow)),
    };
    if let (Some(c), Some((h, prior))) = (&mut control, saved) {
        c.ack(total, selective, prior, h, now);
    }
    let froze = update.old_snd_una < total
        && sender.snd_una >= total
        && sender.congestion_control == RoceCongestionControl::Dcqcn;
    if froze {
        let settled = sender.controller.settle(now);
        advance.alpha_ticks += settled.alpha_ticks;
        advance.increase_fires += settled.increase_fires;
        advance.decrease_cuts += settled.decrease_cuts;
    }
    let cc_feedback = header.ce_echo
        && !is_complete(sender, selective)
        && !selective.exhausted
        && sender.congestion_control == RoceCongestionControl::Dcqcn;
    if cc_feedback {
        let fed = sender.controller.on_feedback(now);
        advance.alpha_ticks += fed.alpha_ticks;
        advance.increase_fires += fed.increase_fires;
        advance.decrease_cuts += fed.decrease_cuts;
    }
    let dcqcn_transition = if full && (cc_feedback || froze || advance.applied_rate_change()) {
        Some(dcqcn_record(
            parent.key,
            node,
            packet.flow,
            if cc_feedback {
                DcqcnTransitionKind::Feedback
            } else {
                DcqcnTransitionKind::Advance
            },
            now,
            advance,
            froze,
            controller_before,
            sender.controller,
        ))
    } else {
        None
    };
    let tick_ns = settle(generator, sender, selective, control, now, stop_time_ns)?;
    let completed_stage = if update.old_snd_una < total && sender.snd_una >= total && is_stage {
        let trigger_bytes = size_of_ord(
            sender.pacer.mtu_bytes,
            sender.pacer.total_bytes,
            update.trigger_ord,
        );
        let origin_ns = match selective.first_send_time_ns {
            Some(t) => t,
            None => 0,
        };
        Some((sender.snd_una, origin_ns, trigger_bytes))
    } else {
        None
    };
    let record = match before {
        Some(before) => Some(sender_record(
            parent.key,
            node,
            packet.flow,
            RoceSelectiveSenderKind::Ack,
            data_class,
            sender,
            selective,
            None,
            Some(header),
            None,
            Some(header.ce_echo),
            None,
            before,
            RoceSelectiveSenderView::of(generator, sender, selective),
        )),
        None => None,
    };
    Ok(SelectiveFeedbackResult {
        timers: qp::Timers {
            superseded_ns: update.superseded_deadline_ns,
            timer_ns: update.armed_deadline_ns,
            tick_ns,
        },
        dcqcn: dcqcn_transition,
        record,
        completed_stage,
    })
}

/// Apply one targeted selective NACK at the sender host.
#[allow(clippy::too_many_arguments)]
pub(super) fn feedback_nack(
    generator: &mut FlowGeneratorState,
    sender: &mut RoceGenerator,
    selective: &mut RoceSelectiveSenderState,
    control: Option<&mut NsccSender>,
    node: NodeId,
    parent: Event,
    packet: PacketDescriptor,
    header: RoceSelectiveNackHeader,
    data_class: u8,
    stop_time_ns: u64,
    full: bool,
) -> Result<SelectiveFeedbackResult, ExecutionError> {
    qp::note_feedback(generator, node)?;
    let before = snapshot(full, generator, sender, selective);
    let now = parent.key.time_ns;
    let controller_before = sender.controller;
    let frozen_before = is_complete(sender, selective) || selective.exhausted;
    let mut advance = match dcqcn_materialize(&mut sender.controller, frozen_before, now) {
        None => DcqcnAdvance::default(),
        Some((_, applied)) => applied,
    };
    let update = match apply_selective_nack(sender, selective, header.acknowledgment, now) {
        Ok(Some(u)) => u,
        Ok(None) => {
            return Err(ExecutionError::InconsistentRocePacket {
                flow: packet.flow,
                payload: packet.id,
            });
        }
        Err(()) => return Err(ExecutionError::GeneratorTimeOverflow(packet.flow)),
    };
    let control = nacked(control, sender.pacer.total_bytes, &update, header, now);
    let mut froze = false;
    if update.exhausted_now && sender.congestion_control == RoceCongestionControl::Dcqcn {
        froze = true;
        let settled = sender.controller.settle(now);
        advance.alpha_ticks += settled.alpha_ticks;
        advance.increase_fires += settled.increase_fires;
        advance.decrease_cuts += settled.decrease_cuts;
    }
    let cc_feedback = header.ce_echo
        && !is_complete(sender, selective)
        && !selective.exhausted
        && sender.congestion_control == RoceCongestionControl::Dcqcn;
    if cc_feedback {
        let fed = sender.controller.on_feedback(now);
        advance.alpha_ticks += fed.alpha_ticks;
        advance.increase_fires += fed.increase_fires;
        advance.decrease_cuts += fed.decrease_cuts;
    }
    let dcqcn_transition = if full && (cc_feedback || froze || advance.applied_rate_change()) {
        Some(dcqcn_record(
            parent.key,
            node,
            packet.flow,
            if cc_feedback {
                DcqcnTransitionKind::Feedback
            } else {
                DcqcnTransitionKind::Advance
            },
            now,
            advance,
            froze,
            controller_before,
            sender.controller,
        ))
    } else {
        None
    };
    let tick_ns = settle(generator, sender, selective, control, now, stop_time_ns)?;
    let record = match before {
        Some(before) => Some(sender_record(
            parent.key,
            node,
            packet.flow,
            RoceSelectiveSenderKind::Nack,
            data_class,
            sender,
            selective,
            None,
            None,
            Some(header.acknowledgment),
            Some(header.ce_echo),
            None,
            before,
            RoceSelectiveSenderView::of(generator, sender, selective),
        )),
        None => None,
    };
    Ok(SelectiveFeedbackResult {
        timers: qp::Timers {
            superseded_ns: update.superseded_deadline_ns,
            timer_ns: update.armed_deadline_ns,
            tick_ns,
        },
        dcqcn: dcqcn_transition,
        record,
        completed_stage: None,
    })
}

pub(super) struct SelectiveTimeoutResult {
    pub timer_ns: Option<u64>,
    pub tick_ns: Option<u64>,
    pub dcqcn: Option<DcqcnTransitionRecord>,
    pub record: Option<crate::MechanismTransitionRecord>,
}

/// Apply one selective QP retransmission timeout (returns `Ok(None)` when stale).
#[allow(clippy::too_many_arguments)]
pub(super) fn timeout(
    generator: &mut FlowGeneratorState,
    sender: &mut RoceGenerator,
    selective: &mut RoceSelectiveSenderState,
    control: Option<&mut NsccSender>,
    node: NodeId,
    parent: Event,
    flow: FlowId,
    data_class: u8,
    stop_time_ns: u64,
    full: bool,
) -> Result<Option<SelectiveTimeoutResult>, ExecutionError> {
    let now = parent.key.time_ns;
    if !live_selective_timeout(sender, selective, parent.payload, now) {
        return Ok(None);
    }
    let before = snapshot(full, generator, sender, selective);
    let controller_before = sender.controller;
    let bound = now.saturating_add(1);
    let mut advance = match dcqcn_materialize(&mut sender.controller, false, bound) {
        None => DcqcnAdvance::default(),
        Some((_, applied)) => applied,
    };
    let waiting = if control.is_some() {
        waiting_bytes(sender.pacer.mtu_bytes, sender.pacer.total_bytes, selective)
    } else {
        0
    };
    let update = match apply_selective_timeout(sender, selective, now) {
        Ok(u) => u,
        Err(()) => return Err(ExecutionError::GeneratorTimeOverflow(flow)),
    };
    let control = timed_out(control, sender.pacer.total_bytes, selective, waiting);
    let mut froze = false;
    if update.exhausted_now && sender.congestion_control == RoceCongestionControl::Dcqcn {
        froze = true;
        let settled = sender.controller.settle(bound);
        advance.alpha_ticks += settled.alpha_ticks;
        advance.increase_fires += settled.increase_fires;
        advance.decrease_cuts += settled.decrease_cuts;
    }
    let dcqcn_transition = if full && (froze || advance.applied_rate_change()) {
        Some(dcqcn_record(
            parent.key,
            node,
            flow,
            DcqcnTransitionKind::Advance,
            bound,
            advance,
            froze,
            controller_before,
            sender.controller,
        ))
    } else {
        None
    };
    let tick_ns = settle(generator, sender, selective, control, now, stop_time_ns)?;
    let record = match before {
        Some(before) => Some(sender_record(
            parent.key,
            node,
            flow,
            RoceSelectiveSenderKind::Timeout,
            data_class,
            sender,
            selective,
            None,
            None,
            None,
            None,
            None,
            before,
            RoceSelectiveSenderView::of(generator, sender, selective),
        )),
        None => None,
    };
    Ok(Some(SelectiveTimeoutResult {
        timer_ns: update.armed_deadline_ns,
        tick_ns,
        dcqcn: dcqcn_transition,
        record,
    }))
}
