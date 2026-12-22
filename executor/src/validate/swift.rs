//! Admission and cut validation for Swift delay-based queue pairs (R28).
//!
//! Written in extraction-friendly Rust so Charon and Aeneas can verify every admission
//! condition and refusal against `SwiftSpec`.

use crate::swift::{
    SWIFT_MAX_CWND_PACKETS, SWIFT_MAX_RX_LEVEL, SWIFT_MAX_RX_PACKETS, SWIFT_MAX_TIME_NS,
    SWIFT_NIC_DECREASE, SWIFT_Q16, ack_meta_departed, ack_meta_level, ack_meta_time,
    ack_meta_valid, aligned, effective_cwnd_q16, packet_size, rx_service_ns, sqrt_scale,
};
use crate::{
    FlowGeneratorKind, FlowGeneratorState, GeneratorStatus, PacketDescriptor, PacketKind,
    SwiftGenerator, SwiftReceiverState,
};

/// Admission refusal for a Swift sender, receiver, or resident packet.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SwiftValidationRefusal {
    Invalid(&'static str),
}

impl SwiftValidationRefusal {
    pub fn message(self, flow: crate::FlowId) -> String {
        match self {
            Self::Invalid(what) => format!("flow {flow:?} Swift queue pair {what}"),
        }
    }
}

use SwiftValidationRefusal::Invalid;

/// Validates the immutable configuration parameters of a Swift sender.
pub fn validate_sender_config(
    sender: &SwiftGenerator,
    forward_hops: u32,
    stop_time_ns: u64,
) -> Result<(), SwiftValidationRefusal> {
    if stop_time_ns > SWIFT_MAX_TIME_NS {
        return Err(Invalid("stop time exceeds 56-bit Swift timestamp range"));
    }
    if sender.mtu_bytes == 0 || sender.total_bytes == 0 {
        return Err(Invalid("needs positive MTU and total bytes"));
    }
    if sender.mtu_bytes > u64::from(u32::MAX) {
        return Err(Invalid("needs an MTU of at most 4294967295 bytes"));
    }
    if sender.max_cwnd_packets == 0 || sender.max_cwnd_packets > SWIFT_MAX_CWND_PACKETS {
        return Err(Invalid(
            "max_cwnd_packets must be in 1..=65536 for Q16.16 fixed-point representation",
        ));
    }
    if sender
        .max_cwnd_packets
        .checked_mul(sender.mtu_bytes)
        .is_none()
    {
        return Err(Invalid("max_cwnd_packets * mtu_bytes exceeds u64"));
    }
    let w_max = sender.max_cwnd_packets * SWIFT_Q16;
    if sender.min_cwnd_q16 == 0 || sender.min_cwnd_q16 > w_max {
        return Err(Invalid(
            "min_cwnd_q16 must be in 1..=max_cwnd_packets*65536",
        ));
    }
    if sender.flow_scale_ns > 0 {
        if sender.min_cwnd_q16 >= w_max {
            return Err(Invalid(
                "invalid scaling domain: flow_scale_ns > 0 requires min_cwnd_q16 < max_cwnd_packets*65536",
            ));
        }
        if sqrt_scale(sender.min_cwnd_q16) >= sqrt_scale(w_max) {
            return Err(Invalid(
                "invalid scaling domain: integer square roots of min and max windows coincide",
            ));
        }
    }
    let ai = u64::from(sender.ai_q16);
    if ai == 0 || ai > w_max {
        return Err(Invalid("ai_q16 must be positive and at most max_cwnd_q16"));
    }
    if u64::from(sender.beta_q16) > SWIFT_Q16 {
        return Err(Invalid("beta_q16 must be at most 65536"));
    }
    if u64::from(sender.max_cut_q16) >= SWIFT_Q16 {
        return Err(Invalid("max_cut_q16 must be strictly less than 65536"));
    }
    if sender.ema_q16 == 0 || u64::from(sender.ema_q16) > SWIFT_Q16 {
        return Err(Invalid("ema_q16 must be in 1..=65536"));
    }
    if sender.rx_target == 0 || sender.rx_target > SWIFT_MAX_RX_LEVEL {
        return Err(Invalid("rx_target must be in 1..=31"));
    }
    if sender.forward_hops != forward_hops {
        return Err(Invalid(
            "forward_hops disagrees with its forward route length",
        ));
    }
    let Some(hop_total) = sender.hop_ns.checked_mul(u64::from(sender.forward_hops)) else {
        return Err(Invalid("hop_ns * forward_hops exceeds u64"));
    };
    let Some(base_plus_hops) = sender.base_target_ns.checked_add(hop_total) else {
        return Err(Invalid(
            "base_target_ns + hop_ns * forward_hops + flow_scale_ns exceeds u64",
        ));
    };
    if base_plus_hops.checked_add(sender.flow_scale_ns).is_none() {
        return Err(Invalid(
            "base_target_ns + hop_ns * forward_hops + flow_scale_ns exceeds u64",
        ));
    }
    Ok(())
}

/// Validates sender sequence alignment, emitted bytes, and feedback mirrors.
fn validate_sender_sequences(
    generator: &FlowGeneratorState,
    sender: &SwiftGenerator,
) -> Result<(), SwiftValidationRefusal> {
    let total = sender.total_bytes;
    let mtu = sender.mtu_bytes;
    if generator.bytes_emitted > total {
        return Err(Invalid("emitted bytes exceed total bytes"));
    }
    let raw_bytes = u128::from(generator.packets_emitted) * u128::from(mtu);
    let total_u128 = u128::from(total);
    let expected_bytes = if raw_bytes < total_u128 {
        raw_bytes
    } else {
        total_u128
    };
    if u128::from(generator.bytes_emitted) != expected_bytes {
        return Err(Invalid(
            "emitted byte bookkeeping disagrees with packet count",
        ));
    }
    let high = generator.bytes_emitted;
    if sender.snd_una > sender.next_psn
        || sender.next_psn > high
        || !aligned(mtu, total, sender.snd_una)
        || !aligned(mtu, total, sender.next_psn)
        || !aligned(mtu, total, high)
    {
        return Err(Invalid("sequence state is inconsistent"));
    }
    let outstanding = high - sender.snd_una;
    if generator.feedback.outstanding_bytes != outstanding
        || generator.feedback.unacknowledged_bytes != outstanding
    {
        return Err(Invalid("feedback mirrors disagree with outstanding bytes"));
    }
    Ok(())
}

/// Validates sender RTO, fabric/NIC congestion windows, direction, markers, and IPG invariants.
fn validate_sender_windows(sender: &SwiftGenerator) -> Result<(), SwiftValidationRefusal> {
    if (sender.min_rto_ns == 0) != (sender.rto_ns == 0) {
        return Err(Invalid(
            "rto_ns and min_rto_ns must both be zero or both positive",
        ));
    }
    if sender.min_rto_ns > 0 && sender.rto_ns < sender.min_rto_ns {
        return Err(Invalid("rto_ns is below min_rto_ns"));
    }
    let w_max = sender.max_cwnd_packets * SWIFT_Q16;
    if sender.fcwnd_q16 < sender.min_cwnd_q16 || sender.fcwnd_q16 > w_max {
        return Err(Invalid("fcwnd_q16 is out of bounds"));
    }
    if sender.ncwnd_q16 < sender.min_cwnd_q16 || sender.ncwnd_q16 > w_max {
        return Err(Invalid("ncwnd_q16 is out of bounds"));
    }
    if sender.ncwnd_direction > SWIFT_NIC_DECREASE {
        return Err(Invalid("ncwnd_direction is invalid"));
    }
    if sender.fabric_marker_ns > SWIFT_MAX_TIME_NS
        || sender.nic_marker_ns > SWIFT_MAX_TIME_NS
        || sender.last_send_ns > SWIFT_MAX_TIME_NS
    {
        return Err(Invalid("timestamp marker exceeds Swift timestamp range"));
    }
    if !sender.has_sample
        && (sender.smoothed_rtt_ns != 0
            || sender.smoothed_delay_ns != 0
            || sender.inter_packet_gap_ns != 0)
    {
        return Err(Invalid(
            "unsampled sender carries nonzero smoothed RTT, delay or inter-packet gap",
        ));
    }
    if effective_cwnd_q16(sender) >= SWIFT_Q16 && sender.inter_packet_gap_ns != 0 {
        return Err(Invalid(
            "inter_packet_gap_ns must be zero when effective cwnd >= 1",
        ));
    }
    Ok(())
}

/// Validates sender retransmit counters, arm/park exclusivity, and generator status consistency.
fn validate_sender_status(
    generator: &FlowGeneratorState,
    sender: &SwiftGenerator,
    stop_time_ns: u64,
) -> Result<(), SwiftValidationRefusal> {
    if sender.in_retransmit {
        if sender.retransmit_count == 0 {
            return Err(Invalid("in_retransmit requires retransmit_count >= 1"));
        }
    } else if sender.retransmit_count != 0 {
        return Err(Invalid(
            "retransmit_count must be zero outside retransmit state",
        ));
    }
    if sender.pacer_armed && sender.pause_parked {
        return Err(Invalid("cannot be both pacer_armed and pause_parked"));
    }
    let status = generator.next_emission.status;
    if (status == GeneratorStatus::Finished) != (sender.snd_una == sender.total_bytes) {
        return Err(Invalid("status disagrees with completion"));
    }
    if status == GeneratorStatus::Stopped
        && (sender.pacer_armed || generator.next_emission.departure_time_ns <= stop_time_ns)
    {
        return Err(Invalid(
            "stopped sender must be disarmed with departure past stop",
        ));
    }
    if sender.pacer_armed && status == GeneratorStatus::Stopped {
        return Err(Invalid("armed pacer cannot be Stopped"));
    }
    Ok(())
}

/// Validates mutable sender state, sequence boundaries, windows, markers, and timers.
pub fn validate_sender_state(
    generator: &FlowGeneratorState,
    sender: &SwiftGenerator,
    stop_time_ns: u64,
) -> Result<(), SwiftValidationRefusal> {
    validate_sender_sequences(generator, sender)?;
    validate_sender_windows(sender)?;
    validate_sender_status(generator, sender, stop_time_ns)
}

/// Validates a Swift sender's resident pacing token, pending timers, and unreleased stage state.
#[allow(clippy::too_many_arguments)]
pub fn validate_sender_timers(
    generator: &FlowGeneratorState,
    sender: &SwiftGenerator,
    gated: bool,
    resident_token: Option<&PacketDescriptor>,
    ticks: usize,
    rto_total: u64,
    rto_at_deadline: u64,
) -> Result<(), SwiftValidationRefusal> {
    let Some(token) = resident_token else {
        return Err(Invalid("names a missing pacing timer token"));
    };
    if token.flow != generator.flow
        || !matches!(token.kind, PacketKind::SwiftPacingTimer)
        || token.size_bytes != 0
        || token.ecn_marked
        || generator.next_emission.payload != sender.pacing_timer_payload
    {
        return Err(Invalid("pacing timer token is inconsistent"));
    }
    if sender.pacer_armed {
        if ticks != 1 {
            return Err(Invalid(
                "armed pacer must own exactly one pending PacingTimer",
            ));
        }
    } else if ticks != 0 {
        return Err(Invalid("disarmed pacer owns a pending PacingTimer"));
    }
    if sender.rto_ns == 0 || sender.snd_una == generator.bytes_emitted {
        if rto_total != 0 || sender.rto_deadline_ns != 0 {
            return Err(Invalid("owns a retransmission timeout while none is armed"));
        }
    } else if rto_total != 1 || rto_at_deadline != 1 {
        return Err(Invalid(
            "armed retransmission timeout has no single pending event at its deadline",
        ));
    }
    if gated
        && (generator.packets_emitted != 0
            || generator.bytes_emitted != 0
            || generator.feedback.arrivals != 0
            || sender.next_psn != 0
            || sender.snd_una != 0
            || sender.rto_deadline_ns != 0
            || sender.pacer_armed
            || sender.pause_parked
            || sender.has_sample
            || sender.has_sent
            || sender.in_retransmit
            || generator.next_emission.status != GeneratorStatus::Blocked
            || generator.next_emission.departure_time_ns != 0)
    {
        return Err(Invalid(
            "dependency-gated stage carries non-initial sender state",
        ));
    }
    Ok(())
}

/// Validates receiver Go-Back-N fields and pool parameters against its sender.
fn validate_receiver_config_and_pools(
    sender: &SwiftGenerator,
    high: u64,
    receiver: &SwiftReceiverState,
) -> Result<(), SwiftValidationRefusal> {
    if receiver.total_bytes != sender.total_bytes || receiver.mtu_bytes != sender.mtu_bytes {
        return Err(Invalid("receiver size or MTU disagrees with sender"));
    }
    if receiver.ack_size_bytes == 0 || receiver.ack_every_packets == 0 {
        return Err(Invalid(
            "receiver needs positive ack_size_bytes and ack_every_packets",
        ));
    }
    if receiver.packets_since_ack >= receiver.ack_every_packets {
        return Err(Invalid("receiver packets_since_ack exceeds cadence"));
    }
    if !aligned(sender.mtu_bytes, sender.total_bytes, receiver.expected_psn)
        || receiver.expected_psn < sender.snd_una
        || receiver.expected_psn > high
    {
        return Err(Invalid("receiver frontier disagrees with sender"));
    }
    if let Some(mark) = receiver.last_nack {
        if mark.expected_psn > receiver.expected_psn || mark.time_ns > SWIFT_MAX_TIME_NS {
            return Err(Invalid("receiver last_nack mark is invalid"));
        }
    }
    if receiver.rx_packets == 0 || receiver.rx_packets > SWIFT_MAX_RX_PACKETS {
        return Err(Invalid("rx_packets must be in 1..=4096"));
    }
    if receiver.rx_bytes == 0 {
        return Err(Invalid("rx_bytes must be positive"));
    }
    if receiver.rx_service_bps == 0 {
        return Err(Invalid("rx_service_bps must be positive"));
    }
    let max_pkt = if sender.mtu_bytes < sender.total_bytes {
        sender.mtu_bytes
    } else {
        sender.total_bytes
    };
    if rx_service_ns(max_pkt, receiver.rx_service_bps).is_none() {
        return Err(Invalid("receiver service time exceeds u64"));
    }
    if receiver.ema_q16 == 0 || u64::from(receiver.ema_q16) > SWIFT_Q16 {
        return Err(Invalid("receiver ema_q16 must be in 1..=65536"));
    }
    Ok(())
}

/// Validates receiver FIFO ring invariants, byte sum, and occupancy EMAs.
fn validate_receiver_ring(receiver: &SwiftReceiverState) -> Result<(), SwiftValidationRefusal> {
    let cap = receiver.ring.len();
    if cap as u64 != receiver.rx_packets {
        return Err(Invalid("receiver ring length disagrees with rx_packets"));
    }
    if (receiver.ring_head as usize) >= cap {
        return Err(Invalid("receiver ring_head out of bounds"));
    }
    if u64::from(receiver.ring_len) != receiver.used_packets
        || receiver.used_packets > receiver.rx_packets
        || receiver.used_bytes > receiver.rx_bytes
    {
        return Err(Invalid("receiver pool counters disagree with ring"));
    }
    let max_ema_pkts = receiver.rx_packets * SWIFT_Q16;
    let max_ema_bytes = u128::from(receiver.rx_bytes) * u128::from(SWIFT_Q16);
    if receiver.ema_packets_q16 > max_ema_pkts || receiver.ema_bytes_q16 > max_ema_bytes {
        return Err(Invalid("receiver occupancy EMA exceeds pool capacity"));
    }

    // Verify FIFO ring entries: strictly increasing finish_ns, positive bytes, exact sum,
    // and inactive slots zeroed for canonical state identity.
    let len = receiver.ring_len as usize;
    let head = receiver.ring_head as usize;
    let mut sum_bytes = 0_u64;
    let mut prev_finish = 0_u64;
    let mut ring_err: u8 = 0;
    let mut i = 0_usize;
    while i < cap {
        if ring_err == 0 {
            let slot = (head + i) % cap;
            let entry = receiver.ring[slot];
            if i < len {
                if entry.bytes == 0 {
                    ring_err = 1;
                } else if i > 0 && entry.finish_ns <= prev_finish {
                    ring_err = 2;
                } else {
                    prev_finish = entry.finish_ns;
                    match sum_bytes.checked_add(entry.bytes) {
                        Some(next_sum) => sum_bytes = next_sum,
                        None => ring_err = 3,
                    }
                }
            } else if entry.finish_ns != 0 || entry.bytes != 0 {
                ring_err = 4;
            }
        }
        i += 1;
    }
    if ring_err == 1 {
        return Err(Invalid("active receiver ring entry has zero bytes"));
    }
    if ring_err == 2 {
        return Err(Invalid(
            "receiver ring release times are not strictly increasing",
        ));
    }
    if ring_err == 3 {
        return Err(Invalid("receiver ring byte sum overflow"));
    }
    if ring_err == 4 {
        return Err(Invalid("inactive receiver ring slot must be zero"));
    }
    if sum_bytes != receiver.used_bytes {
        return Err(Invalid("receiver used_bytes disagrees with ring sum"));
    }
    if len > 0 && prev_finish > receiver.last_finish_ns {
        return Err(Invalid("receiver last_finish_ns lags behind ring tail"));
    }
    Ok(())
}

/// Validates receiver drain timer token and pending drain timer count.
fn validate_receiver_drain(
    receiver: &SwiftReceiverState,
    stop_time_ns: u64,
    resident_drain_token: Option<&PacketDescriptor>,
    drain_ticks_total: usize,
    drain_ticks_at_head: usize,
) -> Result<(), SwiftValidationRefusal> {
    let Some(token) = resident_drain_token else {
        return Err(Invalid("names a missing drain timer token"));
    };
    if token.flow != receiver.flow
        || !matches!(token.kind, PacketKind::SwiftDrainTimer)
        || token.size_bytes != 0
        || token.ecn_marked
    {
        return Err(Invalid("drain timer token is inconsistent"));
    }
    let len = receiver.ring_len as usize;
    let head = receiver.ring_head as usize;
    let expect_armed = len > 0 && receiver.ring[head].finish_ns <= stop_time_ns;
    if receiver.drain_armed != expect_armed {
        return Err(Invalid("receiver drain_armed disagrees with ring head"));
    }
    if expect_armed {
        if drain_ticks_total != 1 || drain_ticks_at_head != 1 {
            return Err(Invalid(
                "armed Swift drain timer must have exactly one pending PacingTimer at ring head",
            ));
        }
    } else if drain_ticks_total != 0 {
        return Err(Invalid(
            "disarmed Swift receiver owns a pending drain timer",
        ));
    }
    Ok(())
}

/// Validates a Swift receiver state and its bounded FIFO reservation ring against its sender.
pub fn validate_receiver_state(
    sender: &SwiftGenerator,
    high: u64,
    receiver: &SwiftReceiverState,
    stop_time_ns: u64,
    resident_drain_token: Option<&PacketDescriptor>,
    drain_ticks_total: usize,
    drain_ticks_at_head: usize,
) -> Result<(), SwiftValidationRefusal> {
    validate_receiver_config_and_pools(sender, high, receiver)?;
    validate_receiver_ring(receiver)?;
    validate_receiver_drain(
        receiver,
        stop_time_ns,
        resident_drain_token,
        drain_ticks_total,
        drain_ticks_at_head,
    )
}

/// Validates a resident Swift data or feedback packet against its sender and receiver at a cut.
pub fn validate_packet(
    packet: &PacketDescriptor,
    generator: &FlowGeneratorState,
    receiver_expected_psn: u64,
    receiver_ack_size: u64,
    remote_arrival_time_ns: Option<u64>,
) -> Result<(), SwiftValidationRefusal> {
    let FlowGeneratorKind::Swift(sender) = &generator.kind else {
        return Err(Invalid("packet references a non-Swift generator"));
    };
    match packet.kind {
        PacketKind::SwiftData(header) => {
            if !aligned(sender.mtu_bytes, sender.total_bytes, header.psn)
                || header.psn >= generator.bytes_emitted
                || packet.size_bytes
                    != packet_size(sender.mtu_bytes, sender.total_bytes, header.psn)
            {
                return Err(Invalid("data packet PSN or size is inconsistent"));
            }
            if header.t1_ns > SWIFT_MAX_TIME_NS {
                return Err(Invalid("data packet timestamp exceeds Swift range"));
            }
            if let Some(arrival_ns) = remote_arrival_time_ns {
                if !header.departed {
                    return Err(Invalid("in-flight Swift data packet is unstamped"));
                }
                if header.t1_ns > arrival_ns || arrival_ns > SWIFT_MAX_TIME_NS {
                    return Err(Invalid(
                        "in-flight Swift data packet has nonmonotone timestamp",
                    ));
                }
            }
        }
        PacketKind::SwiftAck(header)
        | PacketKind::SwiftNack(header)
        | PacketKind::SwiftResourceNack(header) => {
            if packet.size_bytes != receiver_ack_size {
                return Err(Invalid(
                    "feedback packet size disagrees with ack_size_bytes",
                ));
            }
            if !aligned(sender.mtu_bytes, sender.total_bytes, header.acknowledgment)
                || header.acknowledgment > receiver_expected_psn
                || header.acknowledgment > generator.bytes_emitted
            {
                return Err(Invalid("feedback acknowledgment is inconsistent with cut"));
            }
            if !ack_meta_valid(header.meta) || header.t1_ns > SWIFT_MAX_TIME_NS {
                return Err(Invalid("feedback header metadata or timestamp is invalid"));
            }
            let level = ack_meta_level(header.meta);
            if level > SWIFT_MAX_RX_LEVEL {
                return Err(Invalid("feedback rx_buffer_level exceeds 31"));
            }
            let departed = ack_meta_departed(header.meta);
            let t_or_turn = ack_meta_time(header.meta);
            if !departed {
                // Queued at receiver host: `t_or_turn` is `T2`, must satisfy `T1 <= T2`.
                if t_or_turn < header.t1_ns || t_or_turn > SWIFT_MAX_TIME_NS {
                    return Err(Invalid("queued Swift feedback has nonmonotone T2 < T1"));
                }
                if remote_arrival_time_ns.is_some() {
                    return Err(Invalid("in-flight Swift feedback packet is unstamped"));
                }
            } else if let Some(arrival_ns) = remote_arrival_time_ns {
                if header.t1_ns > arrival_ns
                    || arrival_ns > SWIFT_MAX_TIME_NS
                    || t_or_turn > arrival_ns - header.t1_ns
                {
                    return Err(Invalid(
                        "in-flight Swift feedback has nonmonotone turnaround or T4 < T1",
                    ));
                }
            }
        }
        PacketKind::SwiftPacingTimer | PacketKind::SwiftDrainTimer
            if packet.size_bytes != 0 || packet.ecn_marked =>
        {
            return Err(Invalid("Swift timer token must be zero-byte and unmarked"));
        }
        _ => {}
    }
    Ok(())
}
