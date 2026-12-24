//! Admission of selective-recovery RoCE queue pairs (R25), including imported checkpoints.

use crate::roce_selective::{
    MAX_REORDER_PACKETS, MIN_SELECTIVE_ACK_SIZE_BYTES, RoceSelectiveReceiverState,
    RoceSelectiveSenderState, bitmap_popcount, bitmap_words, bitmaps_disjoint, decode_trigger_ord,
    frontier_bytes, has_send_work, is_complete, legal_ack_anchor, ord_of_frontier,
    ring_zero_outside, selective_armed_status, total_packets, valid_data_packet,
};
use crate::{
    DcqcnController, FlowDescriptor, FlowGeneratorKind, FlowGeneratorState, FlowId,
    GeneratorStatus, HostState, NodeDescriptor, NodeId, PacketDescriptor, PacketKind,
    RoceGenerator,
};

use super::qp::{self, SenderRefusal};
use super::roce_boundary;

use SenderRefusal::Invalid;

/// Checks selective-recovery sender invariants and synchronization with `RoceGenerator`.
fn state(
    generator: &FlowGeneratorState,
    sender: &RoceGenerator,
    selective: &RoceSelectiveSenderState,
) -> Result<(), SenderRefusal> {
    let pacer = &sender.pacer;
    if pacer.pacing_interval_ns == 0 || pacer.mtu_bytes == 0 || pacer.total_bytes == 0 {
        return Err(Invalid("needs a positive pacing interval, MTU and total"));
    }
    if pacer.mtu_bytes > u64::from(u32::MAX) {
        return Err(Invalid("needs an MTU of at most 4294967295 bytes"));
    }
    if sender.rto_ns == 0 {
        return Err(Invalid(
            "selective recovery requires a positive retransmit_timeout_ns",
        ));
    }
    if selective.reorder_packets == 0 || selective.reorder_packets > MAX_REORDER_PACKETS {
        return Err(Invalid(
            "selective recovery reorder_packets must be in 1..=32640",
        ));
    }
    if selective.retry_limit == 0 {
        return Err(Invalid("selective recovery retry_limit must be positive"));
    }
    let words = bitmap_words(selective.reorder_packets);
    if selective.acked.len() != words || selective.pending_repairs.len() != words {
        return Err(Invalid(
            "selective recovery bitmap length disagrees with reorder_packets",
        ));
    }
    let total_pkts = total_packets(pacer.mtu_bytes, pacer.total_bytes);
    if selective.una_ord > selective.high_ord
        || selective.high_ord > total_pkts
        || selective.high_ord - selective.una_ord > u64::from(selective.reorder_packets)
    {
        return Err(SenderRefusal::Sequence);
    }
    let expected_snd_una = frontier_bytes(pacer.mtu_bytes, pacer.total_bytes, selective.una_ord);
    let expected_high = frontier_bytes(pacer.mtu_bytes, pacer.total_bytes, selective.high_ord);
    if sender.snd_una != expected_snd_una
        || sender.next_psn != expected_high
        || generator.bytes_emitted != expected_high
        || generator.packets_emitted != selective.high_ord
    {
        return Err(SenderRefusal::Sequence);
    }
    if selective.first_send_time_ns.is_some() != (selective.high_ord > 0) {
        return Err(Invalid(
            "selective recovery first_send_time_ns disagrees with high_ord",
        ));
    }
    let outstanding = expected_high - expected_snd_una;
    if generator.feedback.outstanding_bytes != outstanding
        || generator.feedback.unacknowledged_bytes != outstanding
    {
        return Err(Invalid(
            "feedback mirrors disagree with its outstanding bytes",
        ));
    }
    let acked_lo = if selective.una_ord < selective.high_ord {
        selective.una_ord + 1
    } else {
        selective.una_ord
    };
    if !ring_zero_outside(&selective.acked, acked_lo, selective.high_ord) {
        return Err(Invalid(
            "selective recovery acked bitmap has bits set outside (una_ord, high_ord)",
        ));
    }
    if selective.repair_cursor < selective.una_ord || selective.repair_cursor > selective.high_ord {
        return Err(Invalid(
            "selective recovery repair_cursor lies outside [una_ord, high_ord]",
        ));
    }
    // The sender looks for the next repair from its cursor on, so none is behind it.
    if !ring_zero_outside(
        &selective.pending_repairs,
        selective.repair_cursor,
        selective.high_ord,
    ) {
        return Err(Invalid(
            "selective recovery pending_repairs bitmap has bits set outside [repair_cursor, high_ord)",
        ));
    }
    if !bitmaps_disjoint(&selective.acked, &selective.pending_repairs) {
        return Err(Invalid(
            "selective recovery acked and pending_repairs bitmaps overlap",
        ));
    }
    if bitmap_popcount(&selective.pending_repairs) != selective.pending_repair_count {
        return Err(Invalid(
            "selective recovery pending_repair_count disagrees with bitmap popcount",
        ));
    }
    if selective.pending_repair_count == 0 && selective.repair_cursor != selective.una_ord {
        return Err(Invalid(
            "selective recovery repair_cursor must equal una_ord when no repairs are queued",
        ));
    }
    if selective.retry_count > selective.retry_limit {
        return Err(Invalid(
            "selective recovery retry_count exceeds retry_limit",
        ));
    }
    state_status(generator, sender, selective, total_pkts)
}

fn state_status(
    generator: &FlowGeneratorState,
    sender: &RoceGenerator,
    selective: &RoceSelectiveSenderState,
    total_pkts: u64,
) -> Result<(), SenderRefusal> {
    let status = generator.next_emission.status;
    if (status == GeneratorStatus::Finished) != (selective.una_ord == total_pkts) {
        return Err(SenderRefusal::Completion);
    }
    if selective.exhausted {
        if selective.pending_repair_count != 0
            || selective.active_timer_generation != 0
            || sender.rto_deadline_ns != 0
            || sender.window_parked
            || selective.una_ord >= total_pkts
        {
            return Err(Invalid(
                "exhausted selective sender has active repairs, timer, window park, or completed transfer",
            ));
        }
        let expected_status = if sender.pacer_armed {
            GeneratorStatus::Blocked
        } else {
            GeneratorStatus::Stopped
        };
        if status != expected_status {
            return Err(Invalid(
                "exhausted selective sender status disagrees with pacer state",
            ));
        }
    }
    if sender.variable_window && sender.window_bytes == 0 {
        return Err(Invalid("has a variable window without a window"));
    }
    if sender.window_parked
        && (sender.pacer_armed
            || selective.exhausted
            || status != GeneratorStatus::Blocked
            || selective.pending_repair_count != 0
            || selective.high_ord >= total_pkts
            || selective.una_ord >= selective.high_ord)
    {
        return Err(Invalid(
            "selective sender is window-parked without a parked Blocked pacer or fresh in-flight work",
        ));
    }
    Ok(())
}

fn token(
    generator: &FlowGeneratorState,
    sender: &RoceGenerator,
    resident: Option<&PacketDescriptor>,
) -> Result<(), SenderRefusal> {
    let Some(packet) = resident else {
        return Err(Invalid("names a missing timer token"));
    };
    if packet.flow != generator.flow
        || !matches!(packet.kind, PacketKind::RocePacingTimer)
        || packet.size_bytes != 0
        || packet.ecn_marked
    {
        return Err(Invalid("timer token is inconsistent"));
    }
    if generator.next_emission.payload != sender.pacing_timer_payload {
        return Err(Invalid("pacing token is not its scheduled payload"));
    }
    Ok(())
}

#[allow(clippy::manual_is_multiple_of)]
fn schedule(
    generator: &FlowGeneratorState,
    sender: &RoceGenerator,
    selective: &RoceSelectiveSenderState,
    gated: bool,
    ticks: usize,
    blocked: impl FnOnce() -> bool,
) -> Result<(), SenderRefusal> {
    let departure = generator.next_emission.departure_time_ns;
    let status = generator.next_emission.status;
    let pacer = &sender.pacer;
    let on_grid = departure >= pacer.first_pacing_time_ns
        && (departure - pacer.first_pacing_time_ns) % pacer.pacing_interval_ns == 0;
    if sender.pacer_armed {
        if ticks != 1 || !on_grid {
            return Err(Invalid("armed pacer has no pending on-grid tick"));
        }
        if status == GeneratorStatus::Stopped {
            return Err(Invalid("armed pacer has a stopped status"));
        }
        if !is_complete(sender, selective) {
            if has_send_work(sender, selective) {
                let tick = u128::from(sender.controller.current_rate_bps)
                    * u128::from(pacer.pacing_interval_ns);
                if pacer.credit_quanta.checked_add(tick).is_none() {
                    return Err(Invalid("pacing credit exceeds u128"));
                }
            }
            if status != selective_armed_status(sender, selective) {
                return Err(Invalid(
                    "selective pacer status disagrees with its next-tick credit",
                ));
            }
        }
    } else {
        if ticks != 0 {
            return Err(Invalid("parked pacer owns a pending tick"));
        }
        if status == GeneratorStatus::Scheduled {
            return Err(Invalid("parked pacer is Scheduled"));
        }
        if (sender.window_parked || (!selective.exhausted && status == GeneratorStatus::Stopped))
            && !on_grid
        {
            return Err(Invalid(
                "stopped or window-parked selective pacer departure is not on its pacing grid",
            ));
        }
        if status == GeneratorStatus::Blocked
            && has_send_work(sender, selective)
            && !gated
            && !sender.window_parked
            && !blocked()
        {
            return Err(Invalid("parked selective pacer has packets left to send"));
        }
    }
    Ok(())
}

fn stopped(
    generator: &FlowGeneratorState,
    sender: &RoceGenerator,
    selective: &RoceSelectiveSenderState,
    stop: u64,
    first: Option<u64>,
) -> Result<(), SenderRefusal> {
    if selective.exhausted {
        return Ok(());
    }
    let departure = generator.next_emission.departure_time_ns;
    let stopped = generator.next_emission.status == GeneratorStatus::Stopped;
    if stopped && departure <= stop {
        return Err(Invalid("is Stopped at or before the stop time"));
    }
    if (stopped || sender.window_parked) && departure > stop {
        if let Some(first) = first {
            let next = crate::roce::restart_time_ns(sender, first)
                .ok_or(Invalid("cannot represent its next pacing tick"))?;
            if next <= stop {
                return Err(Invalid("can be Stopped with a pacing tick still reachable"));
            }
        }
    }
    Ok(())
}

fn credit_room(sender: &RoceGenerator, ticks: u64) -> bool {
    let tick = u128::from(sender.controller.config.maximum_rate_bps)
        * u128::from(sender.pacer.pacing_interval_ns);
    match tick.checked_mul(u128::from(ticks)) {
        Some(total) => total.checked_add(sender.pacer.credit_quanta).is_some(),
        None => false,
    }
}

fn timeout(
    sender: &RoceGenerator,
    selective: &RoceSelectiveSenderState,
    count: u64,
    at_deadline: impl FnOnce() -> u64,
) -> Result<(), SenderRefusal> {
    if selective.exhausted || selective.una_ord >= selective.high_ord {
        if count != 0 || sender.rto_deadline_ns != 0 || selective.active_timer_generation != 0 {
            return Err(Invalid(
                "selective sender owns a retransmission timer while none is armed",
            ));
        }
    } else if selective.active_timer_generation == 0
        || selective.active_timer_generation != selective.timer_generation
        || count != 1
        || at_deadline() != 1
    {
        return Err(Invalid(
            "armed selective retransmission timer has no matching single generation-tagged event",
        ));
    }
    Ok(())
}

fn unreleased(
    generator: &FlowGeneratorState,
    sender: &RoceGenerator,
    selective: &RoceSelectiveSenderState,
) -> Result<(), SenderRefusal> {
    if generator.packets_emitted != 0
        || generator.bytes_emitted != 0
        || generator.feedback.arrivals != 0
        || sender.next_psn != 0
        || sender.snd_una != 0
        || sender.rto_deadline_ns != 0
        || sender.pacer.credit_quanta != 0
        || sender.pacer_armed
        || sender.window_parked
        || generator.next_emission.status != GeneratorStatus::Blocked
        || generator.next_emission.departure_time_ns != 0
        || sender.pacer.first_pacing_time_ns != 0
        || sender.controller != DcqcnController::pristine(sender.controller.config)
        || selective.una_ord != 0
        || selective.high_ord != 0
        || selective.pending_repair_count != 0
        || selective.repair_cursor != 0
        || selective.timer_generation != 0
        || selective.active_timer_generation != 0
        || selective.retry_count != 0
        || selective.exhausted
        || selective.first_send_time_ns.is_some()
        || bitmap_popcount(&selective.acked) != 0
        || bitmap_popcount(&selective.pending_repairs) != 0
    {
        return Err(Invalid(
            "collective stage is dependency-blocked after its selective sending state changed",
        ));
    }
    Ok(())
}

fn receiver(
    sender: &RoceGenerator,
    selective: &RoceSelectiveSenderState,
    peer: &RoceSelectiveReceiverState,
) -> Result<(), SenderRefusal> {
    let pacer = &sender.pacer;
    let total_pkts = total_packets(pacer.mtu_bytes, pacer.total_bytes);
    if peer.total_bytes != pacer.total_bytes
        || peer.mtu_bytes != pacer.mtu_bytes
        || peer.reorder_packets != selective.reorder_packets
        || peer.ack_size_bytes < MIN_SELECTIVE_ACK_SIZE_BYTES
        || peer.received.len() != bitmap_words(peer.reorder_packets)
        || peer.expected_ord > peer.high_ord
        || peer.high_ord > total_pkts
        || peer.high_ord - peer.expected_ord > u64::from(peer.reorder_packets)
        || peer.expected_psn
            != frontier_bytes(pacer.mtu_bytes, pacer.total_bytes, peer.expected_ord)
        || peer.expected_ord < selective.una_ord
        || peer.high_ord > selective.high_ord
    {
        return Err(Invalid(
            "selective receiver state disagrees with its sender",
        ));
    }
    let recv_lo = if peer.expected_ord < peer.high_ord {
        peer.expected_ord + 1
    } else {
        peer.expected_ord
    };
    if !ring_zero_outside(&peer.received, recv_lo, peer.high_ord) {
        return Err(Invalid(
            "selective receiver bitmap has bits set outside (expected_ord, high_ord)",
        ));
    }
    if peer.expected_ord < peer.high_ord
        && !crate::roce_selective::ring_test(&peer.received, peer.high_ord - 1)
    {
        return Err(Invalid(
            "selective receiver high_ord - 1 must be set when expected_ord < high_ord",
        ));
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub(super) fn validate_sender<'a>(
    generator: &FlowGeneratorState,
    sender: &RoceGenerator,
    selective: &RoceSelectiveSenderState,
    gated: bool,
    stop: u64,
    first: Option<u64>,
    resident: Option<&PacketDescriptor>,
    ticks: impl FnOnce(Option<u64>) -> usize,
    blocked: impl FnOnce() -> bool,
    timers: impl Fn(Option<u64>) -> u64,
    reverse: bool,
    peer: impl FnOnce() -> Option<&'a RoceSelectiveReceiverState>,
) -> Result<(), SenderRefusal> {
    state(generator, sender, selective)?;
    token(generator, sender, resident)?;
    let departure = sender
        .pacer_armed
        .then_some(generator.next_emission.departure_time_ns);
    schedule(
        generator,
        sender,
        selective,
        gated,
        ticks(departure),
        blocked,
    )?;
    stopped(generator, sender, selective, stop, first)?;
    let count = qp::opportunities(generator, sender, gated, stop, first)?;
    if !credit_room(sender, count) {
        return Err(Invalid("pacing credit can exceed u128 before stop"));
    }
    timeout(sender, selective, timers(None), || {
        timers(Some(sender.rto_deadline_ns))
    })?;
    if gated {
        unreleased(generator, sender, selective)?;
    }
    if !reverse {
        return Err(Invalid("requires a reverse feedback route"));
    }
    let other = peer().ok_or(Invalid("has no selective receiver at its target"))?;
    receiver(sender, selective, other)
}

/// A sender record out of place in the table of its host.
pub(super) enum RecordRefusal {
    /// The table is not in ascending order of the flows.
    Order(FlowId),
    /// Another host sends the flow.
    Owner(FlowId),
}

/// The sender records of the host `owner` are of flows that it sends, in ascending order.
pub(super) fn records(
    senders: &[RoceSelectiveSenderState],
    flows: &[FlowDescriptor],
    owner: NodeId,
) -> Result<(), RecordRefusal> {
    let mut index = 0;
    while index < senders.len() {
        let flow = senders[index].flow;
        if index > 0 && senders[index - 1].flow.0 >= flow.0 {
            return Err(RecordRefusal::Order(flow));
        }
        let Ok(_) = super::senders::own_flow(flows, owner, flow) else {
            return Err(RecordRefusal::Owner(flow));
        };
        index += 1;
    }
    Ok(())
}

/// The host that sends the flow `id` of the image has a record for it.
pub(super) fn recorded(
    flows: &[FlowDescriptor],
    nodes: &[NodeDescriptor],
    hosts: &[HostState],
    id: FlowId,
) -> bool {
    let source = &nodes[flows[id.0 as usize].source.0 as usize];
    let host = &hosts[source.state_slot as usize];
    crate::scalar::selective::find_sender(&host.roce_selective, id).is_some()
}

/// Validates resident RoCE data and selective feedback packets against selective QP endpoints.
pub(super) fn packet(
    packet: &PacketDescriptor,
    generator: &FlowGeneratorState,
    selective: &RoceSelectiveSenderState,
    peer: &RoceSelectiveReceiverState,
) -> Result<(), qp::PacketRefusal> {
    let FlowGeneratorKind::Roce(sender) = &generator.kind else {
        return Err(qp::PacketRefusal::Inconsistent);
    };
    let pacer = &sender.pacer;
    match packet.kind {
        PacketKind::RoceData(header) => {
            if !valid_data_packet(
                pacer.mtu_bytes,
                pacer.total_bytes,
                header.psn,
                packet.size_bytes,
            ) || header.psn / pacer.mtu_bytes >= selective.high_ord
            {
                return Err(qp::PacketRefusal::Inconsistent);
            }
        }
        PacketKind::RoceSelectiveAck(header) => {
            if packet.size_bytes != peer.ack_size_bytes {
                return Err(qp::PacketRefusal::ReplySize(peer.ack_size_bytes));
            }
            if !roce_boundary(header.acknowledgment, pacer.mtu_bytes, pacer.total_bytes)
                || header.acknowledgment > peer.expected_psn
            {
                return Err(qp::PacketRefusal::Inconsistent);
            }
            let cack_ord =
                ord_of_frontier(pacer.mtu_bytes, pacer.total_bytes, header.acknowledgment);
            let Some(trigger_ord) =
                decode_trigger_ord(cack_ord, header.trigger_offset, selective.reorder_packets)
            else {
                return Err(qp::PacketRefusal::Inconsistent);
            };
            let Some(sack_base_ord) = cack_ord.checked_add(u64::from(header.sack_offset)) else {
                return Err(qp::PacketRefusal::Inconsistent);
            };
            if !legal_ack_anchor(
                cack_ord,
                trigger_ord,
                sack_base_ord,
                selective.high_ord,
                selective.reorder_packets,
            ) {
                return Err(qp::PacketRefusal::Inconsistent);
            }
        }
        PacketKind::RoceSelectiveNack(header) => {
            if packet.size_bytes != peer.ack_size_bytes {
                return Err(qp::PacketRefusal::ReplySize(peer.ack_size_bytes));
            }
            if header.acknowledgment >= pacer.total_bytes
                || header.acknowledgment % pacer.mtu_bytes != 0
                || header.acknowledgment / pacer.mtu_bytes >= selective.high_ord
            {
                return Err(qp::PacketRefusal::Inconsistent);
            }
        }
        PacketKind::RoceAck(_) | PacketKind::RoceNack(_) => {
            // Go-Back-N feedback cannot target a selective queue pair.
            return Err(qp::PacketRefusal::Inconsistent);
        }
        _ => {}
    }
    Ok(())
}
