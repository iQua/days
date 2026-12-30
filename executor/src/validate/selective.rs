//! Admission of selective-recovery RoCE queue pairs (R25), including imported checkpoints.

use crate::nscc::{self, MAX_TIME_NS, NsccConfig, NsccSender, NsccState};
use crate::roce_selective::{
    MAX_REORDER_PACKETS, MIN_SELECTIVE_ACK_SIZE_BYTES, RoceSelectiveReceiverState,
    RoceSelectiveSenderState, bitmap_popcount, bitmap_words, bitmaps_disjoint, decode_trigger_ord,
    frontier_bytes, legal_ack_anchor, ord_of_frontier, ring_zero_outside, total_packets,
    valid_data_packet,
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
    qp::pacing(sender)?;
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
    if selective.exhausted
        && (selective.pending_repair_count != 0
            || selective.active_timer_generation != 0
            || sender.rto_deadline_ns != 0
            || selective.una_ord >= total_pkts)
    {
        return Err(Invalid(
            "exhausted selective sender has active repairs, timer, or completed transfer",
        ));
    }
    if sender.variable_window && sender.window_bytes == 0 {
        return Err(Invalid("has a variable window without a window"));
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
        || sender.pacer_armed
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

/// Each packet the sender considers acknowledged was counted by the peer.
fn acknowledged(
    sender: &RoceGenerator,
    selective: &RoceSelectiveSenderState,
    peer: &RoceSelectiveReceiverState,
    units: u64,
) -> bool {
    use crate::roce_selective::{ring_find_first_set, ring_test, size_of_ord};
    let mut bytes = sender.snd_una;
    let mut start = selective.una_ord;
    while let Some(ord) = ring_find_first_set(&selective.acked, start, selective.high_ord) {
        if ord >= peer.high_ord || (ord >= peer.expected_ord && !ring_test(&peer.received, ord)) {
            return false;
        }
        bytes += size_of_ord(peer.mtu_bytes, peer.total_bytes, ord);
        start = ord + 1;
    }
    nscc::rcvd_units(bytes) <= units
}

/// The windows of a controller and its times are within their bounds.
fn windows(c: &NsccConfig, s: &NsccState, rate: u64, mtu_bytes: u64, total_bytes: u64) -> bool {
    s.bytes_to_ignore <= total_bytes
        && s.cwnd >= mtu_bytes
        && s.cwnd <= nscc::max_window(rate, mtu_bytes, c.base_rtt_ns)
        && s.base_rtt_ns <= c.base_rtt_ns
        && s.max_wnd == nscc::max_window(rate, mtu_bytes, s.base_rtt_ns)
        && s.avg_delay_q16 <= 65536 * MAX_TIME_NS
        && s.qa_end_ns <= MAX_TIME_NS + c.base_rtt_ns + c.target_ns
        && s.last_adjust_ns <= MAX_TIME_NS
        && s.last_dec_ns <= MAX_TIME_NS
}

/// The byte counts of a controller are at most what the receiver has `reported`.
fn counted(c: &NsccConfig, s: &NsccState, reported: u64) -> bool {
    let most = c
        .fair_increase
        .max(c.proportional_q16 * c.target_ns / 65536 + 1);
    s.achieved_bytes <= reported
        && s.received_bytes <= reported
        && s.fi_count <= reported
        && s.inc_bytes <= most * s.received_bytes
}

// Aeneas has no model of is_err. The budget is below 2^62 where it is cast.
/// Check the NSCC part of a checkpoint after verifying the selective rows on both ends.
#[allow(clippy::redundant_pattern_matching)]
fn controller(
    sender: &RoceGenerator,
    selective: &RoceSelectiveSenderState,
    peer: &RoceSelectiveReceiverState,
    control: &NsccSender,
    received: u64,
    rate: u64,
    stop: u64,
) -> Result<(), SenderRefusal> {
    let p = &sender.pacer;
    let c = &control.config;
    let s = &control.state;
    if stop > MAX_TIME_NS
        || p.first_pacing_time_ns > MAX_TIME_NS
        || rate != sender.controller.config.initial_rate_bps
        || NsccConfig::new(
            rate,
            p.mtu_bytes,
            c.base_rtt_ns,
            c.target_ns,
            c.qa_threshold_ns,
        ) != Some(*c)
        || matches!(nscc::admits(c, p.total_bytes), Err(_))
    {
        return Err(Invalid(
            "violates NSCC admission, host link rate or time bounds",
        ));
    }
    // Only a received packet strictly beyond the gap can be a short final packet.
    let mut bytes = peer.expected_psn + u64::from(bitmap_popcount(&peer.received)) * p.mtu_bytes;
    if peer.expected_ord < peer.high_ord
        && peer.high_ord == total_packets(p.mtu_bytes, p.total_bytes)
    {
        bytes -= peer.high_ord * p.mtu_bytes - p.total_bytes;
    }
    if bytes != received
        || s.prev_rcvd_units > nscc::rcvd_units(bytes)
        || !acknowledged(sender, selective, peer, s.prev_rcvd_units)
    {
        return Err(Invalid("has inconsistent NSCC received bytes or units"));
    }
    let words = selective.acked.len();
    if control.resent.len() != words
        || control.resent_often.len() != words
        || (selective.high_ord < words as u64 * 64
            && !ring_zero_outside(&control.resent, 0, selective.high_ord))
    {
        return Err(Invalid("has invalid NSCC resend rings"));
    }
    let mut i = 0;
    while i < words && control.resent_often[i] & !control.resent[i] == 0 {
        i += 1;
    }
    if i != words {
        return Err(Invalid("NSCC resent_often must be a subset of resent"));
    }
    // Each emission, including a repair, costs a pacing interval. Four charges
    // per byte plus one rounding error cover the entire prefix (Nscc.Sender).
    let sent =
        u128::from(1 + stop / p.pacing_interval_ns) * u128::from(p.mtu_bytes.min(p.total_bytes));
    let budget = 4 * sent + 255;
    let reported = 256 * s.prev_rcvd_units;
    let waiting = nscc::waiting_bytes(p.mtu_bytes, p.total_bytes, selective);
    if budget >= 1 << 62
        || u128::from(s.bytes_ignored) > budget
        || !counted(c, s, reported)
        || !windows(c, s, rate, p.mtu_bytes, p.total_bytes)
        || s.inflight > budget as i64
        || s.inflight < -(budget as i64)
        || (!selective.exhausted
            && s.inflight != sender.next_psn as i64 - waiting as i64 - reported as i64)
        || (selective.high_ord == 0 && *s != NsccState::new(c, p.first_pacing_time_ns))
    {
        return Err(Invalid("violates NSCC sender bounds or byte accounting"));
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub(super) fn validate_sender(
    generator: &FlowGeneratorState,
    sender: &RoceGenerator,
    selective: &RoceSelectiveSenderState,
    gated: bool,
    stop: u64,
    first: Option<u64>,
    resident: Option<&PacketDescriptor>,
    ticks: impl Fn(Option<u64>) -> usize,
    timers: impl Fn(Option<u64>) -> u64,
    reverse: bool,
    peer: Option<&RoceSelectiveReceiverState>,
    control: Option<(&NsccSender, u64, u64)>,
) -> Result<(), SenderRefusal> {
    state(generator, sender, selective)?;
    token(generator, sender, resident)?;
    let pending = qp::pending(generator, sender.pacer_armed, ticks);
    let other = peer.ok_or(Invalid("has no selective receiver at its target"))?;
    receiver(sender, selective, other)?;
    let need = match control {
        None => crate::roce_selective::need(sender, selective),
        Some((c, received, rate)) => {
            controller(sender, selective, other, c, received, rate, stop)?;
            nscc::need(sender, selective, c)
        }
    };
    qp::schedule(generator, sender.pacer_armed, need, gated, pending, stop)?;
    qp::opportunities(generator, sender, stop, first)?;
    timeout(sender, selective, timers(None), || {
        timers(Some(sender.rto_deadline_ns))
    })?;
    if gated {
        unreleased(generator, sender, selective)?;
    }
    if !reverse {
        return Err(Invalid("requires a reverse feedback route"));
    }
    Ok(())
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

/// A past ACK can omit packets that arrived later. Each bit that it *does* set must
/// still be present or have joined the contiguous prefix, and count towards its report.
fn report(h: crate::RoceNsccAckHeader, peer: &RoceSelectiveReceiverState) -> bool {
    use crate::roce_selective::{ring_test, sack_anchor, size_of_ord};
    let expected = u64::from(h.expected_ord);
    let Some(trigger) = decode_trigger_ord(expected, h.trigger_offset(), peer.reorder_packets)
    else {
        return false;
    };
    let base = sack_anchor(expected, trigger);
    if trigger >= expected && h.sack_bitmap & (1 << (trigger - base)) == 0 {
        return false;
    }
    let mut least = frontier_bytes(peer.mtu_bytes, peer.total_bytes, expected);
    let mut bits = h.sack_bitmap;
    let mut ord = base;
    let mut valid = true;
    while bits != 0 && valid {
        if bits & 1 != 0 {
            if ord == expected
                || ord >= peer.high_ord
                || ord - expected >= u64::from(peer.reorder_packets)
                || (ord >= peer.expected_ord && !ring_test(&peer.received, ord))
            {
                valid = false;
            } else {
                least += size_of_ord(peer.mtu_bytes, peer.total_bytes, ord);
            }
        }
        ord += 1;
        bits >>= 1;
    }
    valid && nscc::rcvd_units(least) <= u64::from(h.rcvd_units)
}

/// Validates resident RoCE data and selective feedback packets against selective QP endpoints.
pub(super) fn packet(
    packet: &PacketDescriptor,
    generator: &FlowGeneratorState,
    selective: &RoceSelectiveSenderState,
    peer: &RoceSelectiveReceiverState,
    trim: Option<crate::trim::TrimConfig>,
    first: u64,
    ack: Option<(u64, bool)>,
) -> Result<(), qp::PacketRefusal> {
    let FlowGeneratorKind::Roce(sender) = &generator.kind else {
        return Err(qp::PacketRefusal::Inconsistent);
    };
    let pacer = &sender.pacer;
    let controlled = sender.congestion_control == crate::RoceCongestionControl::Nscc;
    let kind = match packet.kind {
        PacketKind::RoceNsccAck(h) => {
            let Some((received, queued)) = ack else {
                return Err(qp::PacketRefusal::Inconsistent);
            };
            if !controlled
                || !h.valid()
                || h.time_ns() > first
                || h.departed() == queued
                || u64::from(h.expected_ord) > peer.expected_ord
                || u64::from(h.rcvd_units) > nscc::rcvd_units(received)
                || !report(h, peer)
            {
                return Err(qp::PacketRefusal::Inconsistent);
            }
            PacketKind::RoceSelectiveAck(h.selective(pacer.mtu_bytes, pacer.total_bytes))
        }
        PacketKind::RoceSelectiveAck(_) if controlled => {
            return Err(qp::PacketRefusal::Inconsistent);
        }
        kind => kind,
    };
    match kind {
        PacketKind::RoceTrimmed(header) => {
            let Some(config) = trim else {
                return Err(qp::PacketRefusal::Inconsistent);
            };
            if (controlled && header.sent_time_ns > first)
                || header.psn >= pacer.total_bytes
                || header.psn % pacer.mtu_bytes != 0
                || header.psn / pacer.mtu_bytes >= selective.high_ord
                || packet.size_bytes != config.size_bytes.min(pacer.total_bytes - header.psn)
            {
                return Err(qp::PacketRefusal::Inconsistent);
            }
        }
        PacketKind::RoceData(header) => {
            if (controlled && header.sent_time_ns > first)
                || !valid_data_packet(
                    pacer.mtu_bytes,
                    pacer.total_bytes,
                    header.psn,
                    packet.size_bytes,
                )
                || header.psn / pacer.mtu_bytes >= selective.high_ord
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
            let from_trim = header.reason != crate::RoceNackReason::Missing;
            if (controlled && (!from_trim || header.echoed_sent_time_ns > first))
                || header.acknowledgment >= pacer.total_bytes
                || (header.retransmission && !from_trim)
                || (from_trim
                    && (trim.is_none()
                        || u64::from(header.acknowledged_bytes)
                            != pacer
                                .mtu_bytes
                                .min(pacer.total_bytes - header.acknowledgment)))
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
