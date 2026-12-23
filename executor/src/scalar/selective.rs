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
use crate::roce_selective::{
    RoceSelectiveAckHeader, RoceSelectiveReceiverAction, RoceSelectiveReceiverRecord,
    RoceSelectiveReceiverState, RoceSelectiveReceiverView, RoceSelectiveSenderKind,
    RoceSelectiveSenderRecord, RoceSelectiveSenderState, RoceSelectiveSenderView,
    RoceSelectiveTransitionRecord, SelectiveReceiveOutcome, apply_selective_ack,
    apply_selective_nack, apply_selective_timeout, frontier_bytes, has_send_work, is_complete,
    live_selective_timeout, next_ordinal, psn_of_ord, receive_selective, ring_clear,
    selective_window_bound, settled_selective_status, size_of_ord,
};
use crate::{
    DcqcnAdvance, DcqcnTransitionKind, DcqcnTransitionRecord, FlowGeneratorState, RoceAckHeader,
    RoceCongestionControl, RoceDataHeader, RoceEmission, RoceGenerator,
};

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

#[inline(always)]
pub(super) fn find_sender_mut(
    selective: &mut Option<Box<crate::HostSelectiveRoceState>>,
    flow: FlowId,
) -> Option<&mut RoceSelectiveSenderState> {
    let Some(state) = selective else {
        return None;
    };
    match flow_position(&state.senders, flow) {
        Some(position) => Some(&mut state.senders[position]),
        None => None,
    }
}

#[inline(always)]
pub(super) fn find_sender(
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
) -> Option<&mut RoceSelectiveReceiverState> {
    let Some(state) = selective else {
        return None;
    };
    match flow_position(&state.receivers, flow) {
        Some(position) => Some(&mut state.receivers[position]),
        None => None,
    }
}

/// Settle status and mirror outstanding bytes into generator feedback counters.
#[inline(always)]
pub(super) fn settle_selective_sender(
    generator: &mut FlowGeneratorState,
    sender: &RoceGenerator,
    selective: &RoceSelectiveSenderState,
    parked_status: GeneratorStatus,
) {
    generator.next_emission.status = settled_selective_status(sender, selective, parked_status);
    let outstanding = generator.bytes_emitted - sender.snd_una;
    generator.feedback.outstanding_bytes = outstanding;
    generator.feedback.unacknowledged_bytes = outstanding;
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
fn sender_record(
    key: EventKey,
    node: NodeId,
    flow: FlowId,
    kind: RoceSelectiveSenderKind,
    class_paused: bool,
    window_blocked: bool,
    data_class: u8,
    sender: &RoceGenerator,
    selective: &RoceSelectiveSenderState,
    rate_bps: Option<u64>,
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
            class_paused,
            window_blocked,
            data_class,
            mtu_bytes: sender.pacer.mtu_bytes,
            total_bytes: sender.pacer.total_bytes,
            reorder_packets: selective.reorder_packets,
            retry_limit: selective.retry_limit,
            pacing_interval_ns: sender.pacer.pacing_interval_ns,
            rto_ns: sender.rto_ns,
            window_bytes: sender.window_bytes,
            variable_window: sender.variable_window,
            maximum_rate_bps: sender.controller.config.maximum_rate_bps,
            initial_rate_bps: sender.controller.config.initial_rate_bps,
            congestion_control: sender.congestion_control,
            rate_bps,
            input_ack,
            input_nack_psn,
            input_ce_echo,
            emitted,
            before,
            after,
            controller_due_ns: sender.controller.due_ns(),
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
    pub header: RoceSelectiveAckHeader,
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
                    header: ack_header,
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
        kind: PacketKind::RoceSelectiveAck(feedback.header),
    }
}

/// Ensure action enum stays referenced cleanly.
#[allow(dead_code)]
pub(super) const fn action_sends_ack(action: RoceSelectiveReceiverAction) -> bool {
    action.sends_ack()
}

/* =========================================================================
 * Sender pacing, restart, feedback, timeout, and resume paths
 * ========================================================================= */

/// Parks a selective sender whose host link is paused for its class or out of credit. Returns the
/// parked tick.
#[allow(clippy::len_zero)] // The proofs model the length of a set.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn gate_tick(
    parent: Event,
    flow: FlowId,
    position: usize,
    generator: &mut FlowGeneratorState,
    sender: &RoceGenerator,
    selective: &RoceSelectiveSenderState,
    link: &mut Option<Box<crate::HostPfcState>>,
    network: &crate::SimulationImage,
    before: Option<RoceSelectiveSenderView>,
) -> Result<Option<SelectiveTick>, ExecutionError> {
    let Some(link) = link else {
        return Ok(None);
    };
    let Some((controllers, parked, credit)) = link.link_tick_parts_mut::<false>() else {
        return Ok(None);
    };
    let class = image_flow_priority(network, flow)?;
    let blocked = match credit {
        Some(credit) => {
            let needed = match next_ordinal(sender, selective) {
                Some(ord) => credit.packet_units(size_of_ord(
                    sender.pacer.mtu_bytes,
                    sender.pacer.total_bytes,
                    ord,
                )),
                None => 0,
            };
            credit.available_credits < needed
        }
        None => controllers[usize::from(class)].len() != 0,
    };
    if !blocked {
        return Ok(None);
    }
    if has_send_work(sender, selective) {
        parked[usize::from(class)].insert(position);
    }
    let parked_status = if selective.exhausted {
        GeneratorStatus::Stopped
    } else {
        GeneratorStatus::Blocked
    };
    settle_selective_sender(generator, sender, selective, parked_status);
    generator.kind = FlowGeneratorKind::Roce(*sender);
    let record = match before {
        Some(before) => Some(sender_record(
            parent.key,
            parent.target,
            flow,
            RoceSelectiveSenderKind::Tick,
            true,
            false,
            class,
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
    Ok(Some(SelectiveTick {
        emission: None,
        tick_ns: None,
        timer_ns: None,
        record,
    }))
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn send(
    generator: &mut FlowGeneratorState,
    sender: &mut RoceGenerator,
    selective: &mut RoceSelectiveSenderState,
    next: &mut u64,
    sourced: &mut u64,
    node: NodeId,
    count: u64,
    now: u64,
    flow: FlowId,
) -> Result<(Option<RoceEmission>, Option<u64>), ExecutionError> {
    // The last queued repair can be acknowledged after this tick was armed. A tick that finds
    // no packet earns no credit.
    let Some(ord) = next_ordinal(sender, selective) else {
        return Ok((None, None));
    };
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
    let mtu = sender.pacer.mtu_bytes;
    let total = sender.pacer.total_bytes;
    let size = size_of_ord(mtu, total, ord);
    let cost = paced_packet_cost(size, scale).ok_or(overflow)?;
    if sender.pacer.credit_quanta < cost {
        return Ok((None, None));
    }
    sender.pacer.credit_quanta -= cost;
    let payload = allocate(node, count, next, sourced)?;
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
        Some(RoceEmission {
            psn: psn_of_ord(mtu, ord),
            bytes: size,
            retransmission: is_repair,
            payload,
        }),
        timer,
    ))
}

#[inline(always)]
fn closing_send_should_park_selective(
    sender: &RoceGenerator,
    selective: &RoceSelectiveSenderState,
    floor: u64,
) -> bool {
    selective_window_bound(sender, selective)
        && !(sender.variable_window && sender.controller.due_ns() <= floor)
        && !(selective.active_timer_generation != 0 && sender.rto_deadline_ns == floor)
}

pub(super) struct SelectiveTick {
    pub emission: Option<RoceEmission>,
    pub tick_ns: Option<u64>,
    pub timer_ns: Option<u64>,
    pub record: Option<crate::MechanismTransitionRecord>,
}

/// One pacing tick: the sender parks at a closed host link, or paces.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
pub(super) fn tick(
    generator: &mut FlowGeneratorState,
    sender: &mut RoceGenerator,
    selective: &mut RoceSelectiveSenderState,
    next: &mut u64,
    sourced: &mut u64,
    link: &mut Option<Box<crate::HostPfcState>>,
    network: &crate::SimulationImage,
    node: NodeId,
    count: u64,
    parent: Event,
    flow: FlowId,
    position: usize,
    before: Option<RoceSelectiveSenderView>,
) -> Result<SelectiveTick, ExecutionError> {
    let parked = gate_tick(
        parent, flow, position, generator, sender, selective, link, network, before,
    )?;
    if let Some(step) = parked {
        return Ok(step);
    }
    pace(
        generator,
        sender,
        selective,
        next,
        sourced,
        node,
        count,
        parent,
        flow,
        network.stop_time_ns,
        before,
        || image_flow_priority(network, flow),
    )
}

#[allow(clippy::too_many_arguments)]
fn pace(
    generator: &mut FlowGeneratorState,
    sender: &mut RoceGenerator,
    selective: &mut RoceSelectiveSenderState,
    next: &mut u64,
    sourced: &mut u64,
    node: NodeId,
    count: u64,
    parent: Event,
    flow: FlowId,
    stop: u64,
    before: Option<RoceSelectiveSenderView>,
    priority: impl FnOnce() -> Result<u8, ExecutionError>,
) -> Result<SelectiveTick, ExecutionError> {
    let now = parent.key.time_ns;
    if is_complete(sender, selective) || selective.exhausted {
        sender.window_parked = false;
        let parked_status = if selective.exhausted {
            GeneratorStatus::Stopped
        } else {
            GeneratorStatus::Blocked
        };
        settle_selective_sender(generator, sender, selective, parked_status);
        generator.kind = FlowGeneratorKind::Roce(*sender);
        let record = match before {
            Some(before) => Some(sender_record(
                parent.key,
                node,
                flow,
                RoceSelectiveSenderKind::Tick,
                false,
                false,
                priority()?,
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
        return Ok(SelectiveTick {
            emission: None,
            tick_ns: None,
            timer_ns: None,
            record,
        });
    }
    if selective_window_bound(sender, selective) {
        sender.window_parked = true;
        let class = priority()?;
        settle_selective_sender(generator, sender, selective, GeneratorStatus::Blocked);
        generator.kind = FlowGeneratorKind::Roce(*sender);
        let record = match before {
            Some(before) => Some(sender_record(
                parent.key,
                node,
                flow,
                RoceSelectiveSenderKind::Tick,
                false,
                true,
                class,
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
        return Ok(SelectiveTick {
            emission: None,
            tick_ns: None,
            timer_ns: None,
            record,
        });
    }

    let rate = sender.controller.current_rate_bps;
    let (emission, timer_ns) = send(
        generator, sender, selective, next, sourced, node, count, now, flow,
    )?;

    let (parked_status, tick_ns) = if !has_send_work(sender, selective) {
        sender.window_parked = false;
        (GeneratorStatus::Blocked, None)
    } else {
        let next_tick = now
            .checked_add(sender.pacer.pacing_interval_ns)
            .ok_or(ExecutionError::GeneratorTimeOverflow(flow))?;
        generator.next_emission.departure_time_ns = next_tick;
        if next_tick > stop {
            sender.window_parked = false;
            (GeneratorStatus::Stopped, None)
        } else if emission.is_some()
            && closing_send_should_park_selective(sender, selective, next_tick)
        {
            sender.window_parked = true;
            (GeneratorStatus::Blocked, None)
        } else {
            sender.window_parked = false;
            sender.pacer_armed = true;
            (GeneratorStatus::Blocked, Some(next_tick))
        }
    };

    settle_selective_sender(generator, sender, selective, parked_status);
    generator.kind = FlowGeneratorKind::Roce(*sender);
    let record = match before {
        Some(before) => Some(sender_record(
            parent.key,
            node,
            flow,
            RoceSelectiveSenderKind::Tick,
            false,
            false,
            priority()?,
            sender,
            selective,
            Some(rate),
            None,
            None,
            None,
            emission,
            before,
            RoceSelectiveSenderView::of(generator, sender, selective),
        )),
        None => None,
    };
    Ok(SelectiveTick {
        emission,
        tick_ns,
        timer_ns,
        record,
    })
}

pub(super) fn restart_selective_pacer(
    generator: &mut FlowGeneratorState,
    sender: &mut RoceGenerator,
    selective: &RoceSelectiveSenderState,
    now_ns: u64,
    stop_time_ns: u64,
    feedback: bool,
) -> Result<Option<u64>, ExecutionError> {
    let window_parked = sender.window_parked;
    sender.window_parked = false;
    if sender.pacer_armed || !has_send_work(sender, selective) {
        return Ok(None);
    }
    if feedback && window_parked {
        let floor = generator.next_emission.departure_time_ns;
        if now_ns <= floor {
            if selective_window_bound(sender, selective)
                && !(sender.variable_window && sender.controller.due_ns() <= floor)
            {
                sender.window_parked = true;
                return Ok(None);
            }
            if floor <= stop_time_ns {
                sender.pacer_armed = true;
                return Ok(Some(floor));
            }
            generator.next_emission.status = GeneratorStatus::Stopped;
            return Ok(None);
        }
    }
    let time_ns = if feedback && window_parked {
        sender.pacer.first_pacing_time_ns = now_ns;
        now_ns
    } else {
        crate::roce::restart_time_ns(sender, now_ns)
            .ok_or(ExecutionError::GeneratorTimeOverflow(generator.flow))?
    };
    generator.next_emission.departure_time_ns = time_ns;
    if time_ns <= stop_time_ns {
        sender.pacer_armed = true;
        Ok(Some(time_ns))
    } else {
        generator.next_emission.status = GeneratorStatus::Stopped;
        Ok(None)
    }
}

#[inline(always)]
fn should_remove_pause_park(
    generator: &FlowGeneratorState,
    sender: &RoceGenerator,
    selective: &RoceSelectiveSenderState,
) -> bool {
    sender.pacer_armed
        || matches!(generator.next_emission.status, GeneratorStatus::Stopped)
        || !has_send_work(sender, selective)
}

pub(super) struct SelectiveFeedbackResult {
    pub timers: qp::Timers,
    pub dcqcn: Option<DcqcnTransitionRecord>,
    pub record: Option<crate::MechanismTransitionRecord>,
    pub remove_pause_park: bool,
    pub completed_stage: Option<(u64, u64, u64)>,
}

/// Apply one selective ACK at the sender host.
#[allow(clippy::too_many_arguments)]
pub(super) fn feedback_ack(
    generator: &mut FlowGeneratorState,
    sender: &mut RoceGenerator,
    selective: &mut RoceSelectiveSenderState,
    node: NodeId,
    parent: Event,
    packet: PacketDescriptor,
    header: RoceSelectiveAckHeader,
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
    let mut tick_ns = None;
    if update.una_advanced && !sender.pacer_armed {
        if has_send_work(sender, selective) {
            tick_ns =
                restart_selective_pacer(generator, sender, selective, now, stop_time_ns, true)?;
        } else {
            sender.window_parked = false;
        }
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
        if sender.variable_window && sender.window_parked {
            match tick_ns {
                None => {
                    tick_ns = recheck_window_park_due(generator, sender, now, stop_time_ns);
                }
                Some(_) => {}
            }
        }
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
    settle_selective_sender(generator, sender, selective, generator.next_emission.status);
    generator.kind = FlowGeneratorKind::Roce(*sender);
    let remove_pause_park = should_remove_pause_park(generator, sender, selective);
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
            false,
            false,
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
        remove_pause_park,
        completed_stage,
    })
}

/// Apply one targeted selective NACK at the sender host.
#[allow(clippy::too_many_arguments)]
pub(super) fn feedback_nack(
    generator: &mut FlowGeneratorState,
    sender: &mut RoceGenerator,
    selective: &mut RoceSelectiveSenderState,
    node: NodeId,
    parent: Event,
    packet: PacketDescriptor,
    header: RoceAckHeader,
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
    let mut tick_ns = None;
    let mut froze = false;
    if update.exhausted_now {
        if sender.congestion_control == RoceCongestionControl::Dcqcn {
            froze = true;
            let settled = sender.controller.settle(now);
            advance.alpha_ticks += settled.alpha_ticks;
            advance.increase_fires += settled.increase_fires;
            advance.decrease_cuts += settled.decrease_cuts;
        }
    } else if update.scheduled_repair && !sender.pacer_armed {
        tick_ns = restart_selective_pacer(generator, sender, selective, now, stop_time_ns, true)?;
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
        if sender.variable_window && sender.window_parked {
            match tick_ns {
                None => {
                    tick_ns = recheck_window_park_due(generator, sender, now, stop_time_ns);
                }
                Some(_) => {}
            }
        }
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
    let parked_status = if selective.exhausted {
        GeneratorStatus::Stopped
    } else {
        generator.next_emission.status
    };
    settle_selective_sender(generator, sender, selective, parked_status);
    generator.kind = FlowGeneratorKind::Roce(*sender);
    let remove_pause_park = should_remove_pause_park(generator, sender, selective);
    let record = match before {
        Some(before) => Some(sender_record(
            parent.key,
            node,
            packet.flow,
            RoceSelectiveSenderKind::Nack,
            false,
            false,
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
        remove_pause_park,
        completed_stage: None,
    })
}

pub(super) struct SelectiveTimeoutResult {
    pub timer_ns: Option<u64>,
    pub tick_ns: Option<u64>,
    pub dcqcn: Option<DcqcnTransitionRecord>,
    pub record: Option<crate::MechanismTransitionRecord>,
    pub remove_pause_park: bool,
}

/// Apply one selective QP retransmission timeout (returns `Ok(None)` when stale).
#[allow(clippy::too_many_arguments)]
pub(super) fn timeout(
    generator: &mut FlowGeneratorState,
    sender: &mut RoceGenerator,
    selective: &mut RoceSelectiveSenderState,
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
    let update = match apply_selective_timeout(sender, selective, now) {
        Ok(u) => u,
        Err(()) => return Err(ExecutionError::GeneratorTimeOverflow(flow)),
    };
    let mut tick_ns = None;
    let mut froze = false;
    if update.exhausted_now {
        if sender.congestion_control == RoceCongestionControl::Dcqcn {
            froze = true;
            let settled = sender.controller.settle(now);
            advance.alpha_ticks += settled.alpha_ticks;
            advance.increase_fires += settled.increase_fires;
            advance.decrease_cuts += settled.decrease_cuts;
        }
    } else {
        tick_ns = restart_selective_pacer(generator, sender, selective, now, stop_time_ns, false)?;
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
    let parked_status = if selective.exhausted {
        GeneratorStatus::Stopped
    } else {
        generator.next_emission.status
    };
    settle_selective_sender(generator, sender, selective, parked_status);
    generator.kind = FlowGeneratorKind::Roce(*sender);
    let remove_pause_park = should_remove_pause_park(generator, sender, selective);
    let record = match before {
        Some(before) => Some(sender_record(
            parent.key,
            node,
            flow,
            RoceSelectiveSenderKind::Timeout,
            false,
            false,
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
        remove_pause_park,
    }))
}

/// Restart one pause/credit-parked selective sender on PFC RESUME or credit return.
pub(super) fn resume_one(
    parent: Event,
    stop: u64,
    generator: &mut FlowGeneratorState,
    selective: &RoceSelectiveSenderState,
    priority: &impl Fn(FlowId) -> Result<u8, ExecutionError>,
    records: &mut Vec<crate::MechanismTransitionRecord>,
) -> Result<Option<(PayloadId, u64)>, ExecutionError> {
    let FlowGeneratorKind::Roce(mut sender) = generator.kind else {
        return Err(ExecutionError::InvalidSchedulerState(parent.target));
    };
    let before = RoceSelectiveSenderView::of(generator, &sender, selective);
    let flow = generator.flow;
    let now = parent.key.time_ns;
    let frozen = is_complete(&sender, selective) || selective.exhausted;
    if let Some((previous, advance)) = dcqcn_materialize(&mut sender.controller, frozen, now) {
        if advance.applied_rate_change() {
            records.push(crate::MechanismTransitionRecord::Dcqcn(dcqcn_record(
                parent.key,
                parent.target,
                flow,
                DcqcnTransitionKind::Advance,
                now,
                advance,
                false,
                previous,
                sender.controller,
            )));
        }
    }
    let tick = restart_selective_pacer(generator, &mut sender, selective, now, stop, false)?;
    let parked_status = if selective.exhausted {
        GeneratorStatus::Stopped
    } else {
        generator.next_emission.status
    };
    settle_selective_sender(generator, &sender, selective, parked_status);
    generator.kind = FlowGeneratorKind::Roce(sender);
    records.push(sender_record(
        parent.key,
        parent.target,
        flow,
        RoceSelectiveSenderKind::Resume,
        false,
        false,
        priority(flow)?,
        &sender,
        selective,
        None,
        None,
        None,
        None,
        None,
        before,
        RoceSelectiveSenderView::of(generator, &sender, selective),
    ));
    Ok(tick.map(|time| (sender.pacing_timer_payload, time)))
}
