//! The two hosts of an unreliable DCQCN flow: at the source, the pacing tick and a CNP's feedback
//! to the reaction point; at the target, the notification point.
//!
//! The handlers in `host.rs` look up the generator, the receiver and the host state, and enqueue,
//! record and emit what these steps decide.

use super::*;

/// What one pacing tick of an unreliable DCQCN flow did.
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
}

/// One pacing tick of an unreliable DCQCN flow at the parent's time, a phase-1 transition. The
/// controller instants at or before the parent's time apply first; the rate source then ticks at
/// the controller's current rate. When no tick follows (every byte sent, or the next tick lies
/// beyond the stop time) the controller freezes at this tick. An error if the event is not the
/// source's next tick: the generator is not DCQCN, is not pending, or is due at another payload or
/// time. A full trace's controller record is written to `record`, which the caller owns, so the
/// returned decision stays small. The sender advances in place; its state is copied only for a
/// full trace.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(in crate::scalar) fn tick(
    node: NodeId,
    node_count: u64,
    stop_time_ns: u64,
    full: bool,
    parent: Event,
    packet: PacketDescriptor,
    generator: &mut crate::FlowGeneratorState,
    next_payload_seq: &mut u64,
    sourced: &mut u64,
    record: &mut Option<crate::DcqcnTransitionRecord>,
) -> Result<Tick, ExecutionError> {
    let unexpected = ExecutionError::UnexpectedGeneratorEmission {
        node,
        flow: packet.flow,
        payload: parent.payload,
    };
    let status = generator.next_emission.status;
    if status != GeneratorStatus::Scheduled && status != GeneratorStatus::Blocked
        || generator.next_emission.payload != parent.payload
        || generator.next_emission.departure_time_ns != parent.key.time_ns
    {
        return Err(unexpected);
    }

    let FlowGeneratorKind::Dcqcn(sender) = &mut generator.kind else {
        return Err(unexpected);
    };
    source::next_packet(
        packet,
        sender.rate.packet_size_bytes,
        sender.rate.total_bytes,
        generator.bytes_emitted,
    )?;
    let bound = parent.key.time_ns.saturating_add(1);
    let before = if full { Some(sender.controller) } else { None };
    let mut advance = match dcqcn_materialize(&mut sender.controller, false, bound) {
        Some((_, advance)) => advance,
        None => crate::DcqcnAdvance::default(),
    };
    let scale = pacing_credit_scale(sender.rate.rate_denominator)
        .ok_or(ExecutionError::CounterOverflow(node))?;
    let tick_credit = pacing_tick_credit(
        sender.controller.current_rate_bps,
        sender.rate.pacing_interval_ns,
    )
    .ok_or(ExecutionError::CounterOverflow(node))?;
    let emitted = source::spend(
        node,
        &mut sender.rate.credit_quanta,
        tick_credit,
        scale,
        packet.size_bytes,
    )?;
    let rate = sender.rate;
    if emitted {
        source::count(node, generator, packet.size_bytes, sourced)?;
    }
    let source::Successor {
        next,
        fresh,
        terminal,
    } = source::successor(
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
    let FlowGeneratorKind::Dcqcn(sender) = &mut generator.kind else {
        return Err(unexpected);
    };
    let frozen = next.is_none();
    if frozen {
        let settled = sender.controller.settle(bound);
        advance.alpha_ticks += settled.alpha_ticks;
        advance.increase_fires += settled.increase_fires;
        advance.decrease_cuts += settled.decrease_cuts;
    }
    sender.rate.rate_numerator_bits_per_second = sender.controller.current_rate_bps;
    // Every tick of an unreliable flow is a row; the rate it read is the row's
    // `after.current_rate_bps`, unchanged by a freeze.
    if let Some(before) = before {
        *record = Some(dcqcn_record(
            parent.key,
            node,
            packet.flow,
            crate::DcqcnTransitionKind::Tick,
            bound,
            advance,
            frozen,
            before,
            sender.controller,
        ));
    }
    Ok(Tick {
        emitted,
        next,
        fresh,
        terminal,
    })
}

/// A CNP at its flow's source, a phase-0 transition at the parent's time. Every CNP counts as a
/// feedback arrival. While the flow is pending its controller takes the feedback, and a rate
/// change re-predicts the pending tick at the new rate. A finished or stopped flow's controller is
/// frozen: `None`.
#[inline(always)]
pub(in crate::scalar) fn feedback(
    parent: Event,
    node: NodeId,
    flow: FlowId,
    generator: &mut crate::FlowGeneratorState,
) -> Result<Option<crate::DcqcnTransitionRecord>, ExecutionError> {
    generator.feedback.arrivals = generator
        .feedback
        .arrivals
        .checked_add(1)
        .ok_or(ExecutionError::CounterOverflow(node))?;
    let FlowGeneratorKind::Dcqcn(mut sender) = generator.kind else {
        return Err(ExecutionError::UnknownGenerator { node, flow });
    };
    let status = generator.next_emission.status;
    if status != GeneratorStatus::Scheduled && status != GeneratorStatus::Blocked {
        return Ok(None);
    }
    let now = parent.key.time_ns;
    let before = sender.controller;
    let advance = sender.controller.on_feedback(now);
    if sender.controller.current_rate_bps != before.current_rate_bps {
        sender.rate.rate_numerator_bits_per_second = sender.controller.current_rate_bps;
        let size = sender
            .rate
            .packet_size_bytes
            .min(sender.rate.total_bytes - generator.bytes_emitted);
        generator.next_emission.status = dcqcn_tick_status(&sender.rate, size);
    }
    generator.kind = FlowGeneratorKind::Dcqcn(sender);
    Ok(Some(dcqcn_record(
        parent.key,
        node,
        flow,
        crate::DcqcnTransitionKind::Feedback,
        now,
        advance,
        false,
        before,
        sender.controller,
    )))
}

/// A data packet's arrival at its unreliable DCQCN flow's target, the notification point: the host
/// receives it, and a CE-marked arrival the CNP interval admits sends a CNP. The CNP takes the
/// host's next payload identity, counts as sourced and claims the transmitter when it is idle.
/// Returns the CNP and whether it claimed the transmitter; at most one payload per arrival.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(in crate::scalar) fn notify(
    node: NodeId,
    node_count: u64,
    parent: Event,
    packet: PacketDescriptor,
    receiver: &mut crate::DcqcnReceiverState,
    received: &mut u64,
    next_payload_seq: &mut u64,
    sourced: &mut u64,
    in_service: Option<PayloadId>,
    tx_ready_pending: &mut bool,
) -> Result<Option<(PacketDescriptor, bool)>, ExecutionError> {
    *received = received
        .checked_add(1)
        .ok_or(ExecutionError::CounterOverflow(node))?;
    if !crate::roce::notification_point_sends_cnp(
        receiver,
        parent.key.time_ns,
        packet.ecn_codepoint() == crate::EcnCodepoint::Ce,
    ) {
        return Ok(None);
    }
    let payload = allocate_payload_id(node, node_count, *next_payload_seq)
        .ok_or(ExecutionError::PayloadSequenceOverflow(node))?;
    *next_payload_seq = next_payload_seq
        .checked_add(1)
        .ok_or(ExecutionError::PayloadSequenceOverflow(node))?;
    let ready = source::inject(node, sourced, in_service, tx_ready_pending)?;
    Ok(Some((
        PacketDescriptor {
            id: payload,
            flow: packet.flow,
            size_bytes: receiver.cnp_size_bytes,
            ecn_marked: false,
            kind: PacketKind::DcqcnCnp(crate::DcqcnCnpHeader {
                trigger_payload: packet.id,
            }),
        },
        ready,
    )))
}
