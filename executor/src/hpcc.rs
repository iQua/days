//! INT-based High Precision Congestion Control (HPCC) — Li et al., ACM SIGCOMM 2019.
//!
//! Pure Q32.32 fixed-point arithmetic, INT dequeue stamping, route-bound sample
//! reconstruction, sorted live-INT ownership helpers, and the aggregate-window
//! controller state machine. Kept free of floating-point operations and structured
//! for Charon/Aeneas extraction against `proofs/Proof/Hpcc/Spec.lean`.

use crate::{FlowId, LinkId, PayloadId, RocePacer};

/// Q32.32 fixed-point unit (`1.0`).
pub const Q32_ONE: u64 = 1_u64 << 32;

/// Bits per byte per nanosecond (`1 B/ns = 8 * 10^9 bit/s`).
pub const BITS_PER_BYTE_NS: u64 = 8_000_000_000;

/// Parts-per-million denominator for `target_ppm`.
pub const PPM_SCALE: u64 = 1_000_000;

/// Immutable HPCC controller configuration (`[flow.traffic.hpcc]`).
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HpccConfig {
    /// Baseline propagation RTT `T` in nanoseconds.
    pub base_rtt_ns: u64,
    /// Additive increase step `W_AI` in bytes.
    pub ai_bytes: u64,
    /// Minimum pacing rate `R_min` in bit/s.
    pub min_rate_bps: u64,
    /// Maximum (and initial BDP) rate `R_max` in bit/s.
    pub max_rate_bps: u64,
    /// Per-hop INT wire overhead in bytes (0 permitted).
    pub int_bytes_per_hop: u64,
    /// Target link utilization `eta` in parts per million (`1..=1_000_000`).
    pub target_ppm: u32,
    /// Maximum consecutive AI stages before multiplicative adjustment.
    pub max_stage: u32,
}

/// Minimal 3-word INT telemetry tuple stamped by one switch egress at dequeue.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HpccIntHop {
    /// Egress waiting bytes AFTER removing the stamped packet from the queue.
    pub qlen_bytes: u64,
    /// Switch egress dequeue timestamp `now_ns`.
    pub ts_ns: u64,
    /// Cumulative serialized bytes on the switch egress BEFORE charging this packet.
    pub tx_bytes: u64,
}

/// Reconstructed per-hop telemetry sample passed to the HPCC controller.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HpccLinkSample {
    pub link_id: LinkId,
    pub rate_bps: u64,
    pub hop: HpccIntHop,
}

/// Per-hop previous-sample history entry stored at the HPCC sender.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HpccHistoryEntry {
    pub link_id: LinkId,
    pub hop: HpccIntHop,
}

/// Live INT prefix owned by the LP currently holding `payload` (queued or incoming).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HpccPacketInt {
    pub payload: PayloadId,
    pub hops: Vec<HpccIntHop>,
}

/// Per-flow INT history owned by an HPCC sender host LP.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HpccSenderHistory {
    pub flow: FlowId,
    pub entries: Vec<HpccHistoryEntry>,
}

/// Actor-local HPCC state owned by a participating host LP (sender and/or receiver).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct HostHpccState {
    /// Whether this host also participates in host-link PFC (`[link.pfc] host_links`).
    pub link_pfc: bool,
    /// Sender-side per-hop INT histories, sorted strictly ascending by `FlowId`.
    pub histories: Vec<HpccSenderHistory>,
    /// Live INT prefixes for packets currently arriving at or queued on this host,
    /// sorted strictly ascending by `PayloadId`.
    pub live_int: Vec<HpccPacketInt>,
}

/// Actor-local INT state owned by a participating switch egress queue.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SwitchIntState {
    /// Cumulative serialized wire bytes across all traffic departing this switch egress.
    pub tx_bytes: u64,
    /// Whether this egress lies on at least one forward HPCC route and stamps `HpccData`.
    pub stamps: bool,
    /// Live INT prefixes for packets currently arriving at or queued on this egress,
    /// sorted strictly ascending by `PayloadId`.
    pub live_int: Vec<HpccPacketInt>,
}

/// Combined switch egress PFC + HPCC INT state (boxed inside `SwitchLinkControl`).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct PfcIntQueueState {
    pub pfc: crate::PfcQueueState,
    pub int: SwitchIntState,
}

/// Combined switch egress Credit + HPCC INT state (boxed inside `SwitchLinkControl`).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct CreditIntQueueState {
    pub credit: crate::CreditQueueState,
    pub int: SwitchIntState,
}

/// HPCC data packet header (`24` bytes, fits inside `PacketKind`).
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HpccDataHeader {
    /// Byte offset of the packet's first application payload byte.
    pub psn: u64,
    pub sent_time_ns: u64,
    /// Application payload length in bytes (excludes INT wire overhead).
    pub payload_bytes: u32,
    pub retransmission: bool,
}

/// Mutable scalar controller state of an HPCC sender (mirrors `HpccSpec.State` minus history).
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HpccControlState {
    pub window_bytes: u64,
    pub reference_window_bytes: u64,
    pub current_rate_bps: u64,
    pub last_update_seq: u64,
    pub smoothed_u_q32: u64,
    pub inc_stage: u32,
}

/// Fixed-width source-owned HPCC queue pair (192 bytes, `Copy`, fits in `FlowGeneratorKind`).
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HpccGenerator {
    /// `first_pacing_time_ns` is the time of the last frame, or the start of the flow before the
    /// first one. A frame leaves when the time of a full frame at the present rate has passed since
    /// then. `pacing_interval_ns` is this time at the largest rate, the least gap between two
    /// frames. HPCC keeps no credit, so `credit_quanta` is 0.
    pub pacer: RocePacer,
    pub config: HpccConfig,
    /// Stable zero-byte token of the pacing tick and retransmission timeout
    /// (`PacketKind::HpccPacingTimer`).
    pub pacing_timer_payload: PayloadId,
    /// PSN of the next payload byte to send.
    pub next_psn: u64,
    /// Cumulative acknowledgment (application payload bytes).
    pub snd_una: u64,
    /// Deadline of the armed retransmission timeout, or zero when unarmed.
    pub rto_deadline_ns: u64,
    /// Fixed retransmission timeout in nanoseconds; zero disables timeout recovery.
    pub rto_ns: u64,
    /// Current HPCC inflight window `W` in bytes.
    pub window_bytes: u64,
    /// Reference window `W_c` in bytes, advanced on full-RTT ACKs.
    pub reference_window_bytes: u64,
    /// Current pacing rate `R` in bit/s (`rate_from_window(config, window_bytes)`).
    pub current_rate_bps: u64,
    /// High-water sequence `lastUpdateSeq` separating fast vs full-RTT updates.
    pub last_update_seq: u64,
    /// EWMA smoothed peak utilization `U` in Q32.32.
    pub smoothed_u_q32: u64,
    /// Precomputed total INT wire overhead `H * config.int_bytes_per_hop`.
    pub int_wire_bytes: u64,
    /// Consecutive AI stage counter `incStage`.
    pub inc_stage: u32,
    /// Whether exactly one pacing tick is pending, at `next_emission.departure_time_ns`. It never
    /// moves.
    pub pacer_armed: bool,
    /// Whether the sender has no tick because its window is closed. Each reply looks at it again.
    pub window_parked: bool,
}

impl HpccGenerator {
    #[inline(always)]
    pub const fn control_state(&self) -> HpccControlState {
        HpccControlState {
            window_bytes: self.window_bytes,
            reference_window_bytes: self.reference_window_bytes,
            current_rate_bps: self.current_rate_bps,
            last_update_seq: self.last_update_seq,
            smoothed_u_q32: self.smoothed_u_q32,
            inc_stage: self.inc_stage,
        }
    }

    #[inline(always)]
    pub fn apply_control_state(&mut self, state: HpccControlState) {
        self.window_bytes = state.window_bytes;
        self.reference_window_bytes = state.reference_window_bytes;
        self.current_rate_bps = state.current_rate_bps;
        self.last_update_seq = state.last_update_seq;
        self.smoothed_u_q32 = state.smoothed_u_q32;
        self.inc_stage = state.inc_stage;
    }
}

/// Target utilization `eta` quantized to Q32.32 (`floor(target_ppm * 2^32 / 1_000_000)`).
pub const fn target_q32(config: HpccConfig) -> u64 {
    (((config.target_ppm as u128) * (Q32_ONE as u128)) / (PPM_SCALE as u128)) as u64
}

/// Checked maximum (initial BDP) window `floor(max_rate_bps * base_rtt_ns / (8 * 10^9))`.
pub const fn window_max_checked(config: HpccConfig) -> Option<u64> {
    let raw =
        ((config.max_rate_bps as u128) * (config.base_rtt_ns as u128)) / (BITS_PER_BYTE_NS as u128);
    if raw == 0 || raw > (u64::MAX as u128) {
        None
    } else {
        Some(raw as u64)
    }
}

/// Maximum window `W_max` for a validated config.
pub const fn window_max(config: HpccConfig) -> u64 {
    let raw =
        ((config.max_rate_bps as u128) * (config.base_rtt_ns as u128)) / (BITS_PER_BYTE_NS as u128);
    if raw > (u64::MAX as u128) {
        u64::MAX
    } else {
        raw as u64
    }
}

/// Minimum legal window `max(1, floor(min_rate_bps * base_rtt_ns / (8 * 10^9)))`.
pub const fn window_min(config: HpccConfig) -> u64 {
    let raw =
        ((config.min_rate_bps as u128) * (config.base_rtt_ns as u128)) / (BITS_PER_BYTE_NS as u128);
    if raw == 0 {
        1
    } else if raw > (u64::MAX as u128) {
        u64::MAX
    } else {
        raw as u64
    }
}

/// Clamp a `u128` candidate window into `[W_min, W_max]`.
pub const fn clamp_window_u128(config: HpccConfig, candidate: u128) -> u64 {
    let w_min = window_min(config);
    let w_max = window_max(config);
    if candidate <= (w_min as u128) {
        w_min
    } else if candidate >= (w_max as u128) {
        w_max
    } else {
        candidate as u64
    }
}

/// Clamp a `u64` candidate window into `[W_min, W_max]`.
pub const fn clamp_window(config: HpccConfig, candidate: u64) -> u64 {
    clamp_window_u128(config, candidate as u128)
}

/// Pacing rate `clamp(floor(window_bytes * 8 * 10^9 / base_rtt_ns), min_rate_bps, max_rate_bps)`.
pub const fn rate_from_window(config: HpccConfig, window_bytes: u64) -> u64 {
    if config.base_rtt_ns == 0 {
        return config.max_rate_bps;
    }
    let raw = ((window_bytes as u128) * (BITS_PER_BYTE_NS as u128)) / (config.base_rtt_ns as u128);
    if raw <= (config.min_rate_bps as u128) {
        config.min_rate_bps
    } else if raw >= (config.max_rate_bps as u128) {
        config.max_rate_bps
    } else {
        raw as u64
    }
}

/// Admission rules for `HpccConfig` (`HpccSpec.validConfig`).
pub const fn valid_config(config: HpccConfig) -> bool {
    config.base_rtt_ns > 0
        && config.target_ppm > 0
        && (config.target_ppm as u64) <= PPM_SCALE
        && config.ai_bytes > 0
        && config.max_stage > 0
        && config.min_rate_bps > 0
        && config.min_rate_bps <= config.max_rate_bps
        && window_max_checked(config).is_some()
}

/// Total INT wire overhead `hops * int_bytes_per_hop`, checked against `u64`.
pub const fn int_wire_bytes(config: HpccConfig, hops: u64) -> Option<u64> {
    hops.checked_mul(config.int_bytes_per_hop)
}

/// Wire size of a data packet (`payload_bytes + hops * int_bytes_per_hop`).
pub const fn data_wire_bytes(config: HpccConfig, hops: u64, payload_bytes: u64) -> Option<u64> {
    match int_wire_bytes(config, hops) {
        Some(overhead) => payload_bytes.checked_add(overhead),
        None => None,
    }
}

/// Wire size of an echoed ACK or NACK (`ack_size_bytes + hops * int_bytes_per_hop`).
pub const fn feedback_wire_bytes(
    config: HpccConfig,
    hops: u64,
    ack_size_bytes: u64,
) -> Option<u64> {
    match int_wire_bytes(config, hops) {
        Some(overhead) => ack_size_bytes.checked_add(overhead),
        None => None,
    }
}

/// Line-rate pacing interval `ceil(wire_mtu * 8 * 10^9 / max_rate_bps)`.
#[allow(clippy::manual_div_ceil)]
pub const fn pacing_interval_ns(wire_mtu: u64, max_rate_bps: u64) -> Option<u64> {
    if wire_mtu == 0 || max_rate_bps == 0 {
        return None;
    }
    let num = (wire_mtu as u128) * (BITS_PER_BYTE_NS as u128);
    let denom = max_rate_bps as u128;
    let period = (num + denom - 1) / denom;
    if period > (u64::MAX as u128) {
        None
    } else {
        Some(period as u64)
    }
}

/// Initial HPCC controller state for a validated configuration (`HpccSpec.initialState`). The
/// smoothed utilization starts at one, as in the ns-3 code of the authors.
pub const fn initial_control_state(config: HpccConfig) -> HpccControlState {
    let w_max = window_max(config);
    HpccControlState {
        window_bytes: w_max,
        reference_window_bytes: w_max,
        current_rate_bps: rate_from_window(config, w_max),
        last_update_seq: 0,
        smoothed_u_q32: Q32_ONE,
        inc_stage: 0,
    }
}

/// Whether the sender window `W` is currently closed (`next_psn - snd_una >= W`).
pub const fn window_bound(next_psn: u64, snd_una: u64, window_bytes: u64) -> bool {
    next_psn.saturating_sub(snd_una) >= window_bytes
}

/// Application payload size of the packet at `psn` (`min(mtu, total - psn)`).
pub const fn packet_payload_bytes(mtu: u64, total: u64, psn: u64) -> u64 {
    let remaining = total.saturating_sub(psn);
    if remaining < mtu { remaining } else { mtu }
}

/// Whether a sender with `rto_ns == 0` can always reach its ACK cadence even at `W_min`.
pub const fn can_reach_acks(
    config: HpccConfig,
    mtu: u64,
    total: u64,
    rto_ns: u64,
    ack_every: u64,
) -> bool {
    if rto_ns != 0 || ack_every == 1 {
        return true;
    }
    if mtu == 0 || ack_every == 0 {
        return false;
    }
    let pkts = total.div_ceil(mtu);
    let min_reach = window_min(config).div_ceil(mtu);
    let needed = if ack_every < pkts { ack_every } else { pkts };
    min_reach >= needed
}

/// Exact checked Q32.32 ratio `floor(bytes * 8 * 10^9 * 2^32 / (denom_a * denom_b))`.
///
/// Computed with exact 128-bit quotient/remainder plus 32 binary restoring-division
/// steps, without overflowing `u128` or using floating point.
pub fn mul_div_floor_q32(bytes: u64, denom_a: u64, denom_b: u64) -> Option<u64> {
    if denom_a == 0 || denom_b == 0 {
        return None;
    }
    let denom: u128 = (denom_a as u128) * (denom_b as u128);
    let prod: u128 = (bytes as u128) * (BITS_PER_BYTE_NS as u128);
    let int_part: u128 = prod / denom;
    if int_part >= (Q32_ONE as u128) {
        return None;
    }
    let mut rem: u128 = prod % denom;
    let mut frac: u64 = 0;
    let mut bit: u32 = 0;
    while bit < 32 {
        let carry = (rem >> 127) != 0;
        let doubled = rem << 1;
        frac <<= 1;
        if carry {
            // `rem >= 2^127` and `rem < denom <= u128::MAX`, so
            // `2 * rem - denom = doubled + (u128::MAX - denom) + 1 < denom <= u128::MAX`.
            rem = doubled + (u128::MAX - denom) + 1;
            frac |= 1;
        } else if doubled >= denom {
            rem = doubled - denom;
            frac |= 1;
        } else {
            rem = doubled;
        }
        bit += 1;
    }
    Some(((int_part as u64) << 32) | frac)
}

/// Single-link normalized inflight utilization `u_i` in Q32.32 (Li et al., Eq. 2).
#[allow(clippy::question_mark)]
pub fn link_util_q32(
    base_rtt_ns: u64,
    prev: HpccIntHop,
    curr: HpccIntHop,
    rate_bps: u64,
) -> Option<u64> {
    if curr.ts_ns <= prev.ts_ns || curr.tx_bytes < prev.tx_bytes {
        return None;
    }
    let dt = curr.ts_ns - prev.ts_ns;
    let dtx = curr.tx_bytes - prev.tx_bytes;
    let q_min = if curr.qlen_bytes < prev.qlen_bytes {
        curr.qlen_bytes
    } else {
        prev.qlen_bytes
    };
    let Some(q_term) = mul_div_floor_q32(q_min, rate_bps, base_rtt_ns) else {
        return None;
    };
    let Some(tx_term) = mul_div_floor_q32(dtx, rate_bps, dt) else {
        return None;
    };
    q_term.checked_add(tx_term)
}

/// Exact integer EWMA smoothing `floor(((T - tau) * prev_u + tau * u_max) / T)`.
pub fn ewma_q32(base_rtt_ns: u64, prev_u: u64, u_max: u64, dt: u64) -> u64 {
    if base_rtt_ns == 0 {
        return u_max;
    }
    let tau = if dt < base_rtt_ns { dt } else { base_rtt_ns };
    let keep = base_rtt_ns - tau;
    let num = (keep as u128) * (prev_u as u128) + (tau as u128) * (u_max as u128);
    (num / (base_rtt_ns as u128)) as u64
}

/// Window calculation `ComputeWind` (Li et al., Algorithm 1 lines 11–19).
pub fn compute_wind(config: HpccConfig, wc: u64, inc_stage: u32, u_next: u64) -> (u64, u32) {
    let eta = target_q32(config);
    if u_next >= eta || inc_stage >= config.max_stage {
        if u_next == 0 {
            (window_max(config), 0)
        } else {
            let scaled = ((wc as u128) * (eta as u128)) / (u_next as u128);
            let candidate = scaled + (config.ai_bytes as u128);
            (clamp_window_u128(config, candidate), 0)
        }
    } else {
        let candidate = (wc as u128) + (config.ai_bytes as u128);
        (clamp_window_u128(config, candidate), inc_stage + 1)
    }
}

/// Switch egress dequeue accounting and optional HPCC INT stamping.
#[allow(clippy::question_mark)]
pub fn stamp_dequeue(
    stamps: bool,
    is_hpcc_data: bool,
    waiting_after_dequeue: u64,
    now_ns: u64,
    tx_bytes_before: u64,
    packet_wire_bytes: u64,
    hops: &mut Vec<HpccIntHop>,
) -> Option<u64> {
    let Some(next_tx) = tx_bytes_before.checked_add(packet_wire_bytes) else {
        return None;
    };
    if stamps && is_hpcc_data {
        hops.push(HpccIntHop {
            qlen_bytes: waiting_after_dequeue,
            ts_ns: now_ns,
            tx_bytes: tx_bytes_before,
        });
    }
    Some(next_tx)
}

/// Reconstruct `HpccLinkSample`s from a raw INT prefix and validated switch links `(link_id, rate_bps)`.
pub fn reconstruct_samples(
    switch_links: &[(LinkId, u64)],
    hops: &[HpccIntHop],
) -> Option<Vec<HpccLinkSample>> {
    if switch_links.len() != hops.len() {
        return None;
    }
    let mut out = Vec::with_capacity(hops.len());
    let mut i = 0;
    while i < hops.len() {
        let (link_id, rate_bps) = switch_links[i];
        if rate_bps == 0 {
            return None;
        }
        out.push(HpccLinkSample {
            link_id,
            rate_bps,
            hop: hops[i],
        });
        i += 1;
    }
    Some(out)
}

/// True iff any hop sharing a link identity with history moves backward in time or `tx_bytes`.
pub fn is_stale_vector(history: &[HpccHistoryEntry], incoming: &[HpccLinkSample]) -> bool {
    if history.len() != incoming.len() {
        return false;
    }
    let mut i = 0;
    while i < history.len() {
        let prev = history[i];
        let curr = incoming[i];
        if prev.link_id == curr.link_id
            && (curr.hop.ts_ns < prev.hop.ts_ns || curr.hop.tx_bytes < prev.hop.tx_bytes)
        {
            return true;
        }
        i += 1;
    }
    false
}

/// Full HPCC ACK/NACK controller transition (`HpccSpec.onAck`).
///
/// Updates `history` only when returning `Some`; returns `None` on empty input or checked
/// utilization overflow.
#[allow(clippy::question_mark)]
pub fn on_ack(
    config: HpccConfig,
    state: HpccControlState,
    history: &mut Vec<HpccHistoryEntry>,
    ack_seq: u64,
    snd_nxt: u64,
    incoming: &[HpccLinkSample],
) -> Option<HpccControlState> {
    if incoming.is_empty() {
        return None;
    }
    if history.is_empty() {
        let mut i = 0;
        while i < incoming.len() {
            let sample = incoming[i];
            history.push(HpccHistoryEntry {
                link_id: sample.link_id,
                hop: sample.hop,
            });
            i += 1;
        }
        let next_seq = if ack_seq > state.last_update_seq {
            if snd_nxt > state.last_update_seq {
                snd_nxt
            } else {
                state.last_update_seq
            }
        } else {
            state.last_update_seq
        };
        return Some(HpccControlState {
            last_update_seq: next_seq,
            ..state
        });
    }
    if history.len() != incoming.len() {
        let mut seeded = Vec::with_capacity(incoming.len());
        let mut i = 0;
        while i < incoming.len() {
            let sample = incoming[i];
            seeded.push(HpccHistoryEntry {
                link_id: sample.link_id,
                hop: sample.hop,
            });
            i += 1;
        }
        *history = seeded;
        return Some(state);
    }
    if is_stale_vector(history, incoming) {
        return Some(state);
    }

    let mut next_history = Vec::with_capacity(incoming.len());
    let mut has_peak = false;
    let mut peak_u: u64 = 0;
    let mut peak_dt: u64 = 0;
    let mut i = 0;
    while i < incoming.len() {
        let prev = history[i];
        let curr = incoming[i];
        if prev.link_id != curr.link_id {
            next_history.push(HpccHistoryEntry {
                link_id: curr.link_id,
                hop: curr.hop,
            });
        } else if curr.hop.ts_ns == prev.hop.ts_ns {
            next_history.push(prev);
        } else {
            let Some(u) = link_util_q32(config.base_rtt_ns, prev.hop, curr.hop, curr.rate_bps)
            else {
                return None;
            };
            let dt = curr.hop.ts_ns - prev.hop.ts_ns;
            if !has_peak || u > peak_u {
                has_peak = true;
                peak_u = u;
                peak_dt = dt;
            }
            next_history.push(HpccHistoryEntry {
                link_id: curr.link_id,
                hop: curr.hop,
            });
        }
        i += 1;
    }
    *history = next_history;

    if !has_peak {
        return Some(state);
    }

    let u_next = ewma_q32(config.base_rtt_ns, state.smoothed_u_q32, peak_u, peak_dt);
    let (w_new, stage_proposed) = compute_wind(
        config,
        state.reference_window_bytes,
        state.inc_stage,
        u_next,
    );
    let r_new = rate_from_window(config, w_new);
    let full_update = ack_seq > state.last_update_seq;
    let next_wc = if full_update {
        w_new
    } else {
        state.reference_window_bytes
    };
    let next_seq = if full_update {
        if snd_nxt > state.last_update_seq {
            snd_nxt
        } else {
            state.last_update_seq
        }
    } else {
        state.last_update_seq
    };
    let next_stage = if full_update {
        stage_proposed
    } else {
        state.inc_stage
    };
    Some(HpccControlState {
        window_bytes: w_new,
        reference_window_bytes: next_wc,
        current_rate_bps: r_new,
        last_update_seq: next_seq,
        smoothed_u_q32: u_next,
        inc_stage: next_stage,
    })
}

/// Insert `record` into a `live_int` table sorted strictly ascending by `PayloadId`.
/// Returns `false` if a record with the same `PayloadId` already exists.
pub fn live_int_insert(table: &mut Vec<HpccPacketInt>, record: HpccPacketInt) -> bool {
    let mut pos = 0;
    while pos < table.len() {
        let key = table[pos].payload.0;
        if key == record.payload.0 {
            return false;
        }
        if key > record.payload.0 {
            break;
        }
        pos += 1;
    }
    let mut next = Vec::with_capacity(table.len() + 1);
    let mut i = 0;
    while i < pos {
        next.push(table[i].clone());
        i += 1;
    }
    next.push(record);
    while i < table.len() {
        next.push(table[i].clone());
        i += 1;
    }
    *table = next;
    true
}

/// Remove and return the `HpccPacketInt` for `payload` from a sorted `live_int` table.
pub fn live_int_remove(
    table: &mut Vec<HpccPacketInt>,
    payload: PayloadId,
) -> Option<HpccPacketInt> {
    let mut pos = 0;
    let mut found = false;
    while pos < table.len() {
        let key = table[pos].payload.0;
        if key == payload.0 {
            found = true;
            break;
        }
        if key > payload.0 {
            return None;
        }
        pos += 1;
    }
    if !found {
        return None;
    }
    let removed = table[pos].clone();
    let mut next = Vec::with_capacity(table.len() - 1);
    let mut i = 0;
    while i < table.len() {
        if i != pos {
            next.push(table[i].clone());
        }
        i += 1;
    }
    *table = next;
    Some(removed)
}

/// Find the index of `flow` in a `histories` table sorted strictly ascending by `FlowId`.
pub fn history_index(histories: &[HpccSenderHistory], flow: FlowId) -> Option<usize> {
    let mut pos = 0;
    while pos < histories.len() {
        let key = histories[pos].flow.0;
        if key == flow.0 {
            return Some(pos);
        }
        if key > flow.0 {
            return None;
        }
        pos += 1;
    }
    None
}

/// Check controller state invariant (`HpccSpec.validState`).
pub fn valid_control_state(
    config: HpccConfig,
    hops: usize,
    state: HpccControlState,
    history: &[HpccHistoryEntry],
) -> bool {
    let w_min = window_min(config);
    let w_max = window_max(config);
    state.window_bytes >= w_min
        && state.window_bytes <= w_max
        && state.reference_window_bytes >= w_min
        && state.reference_window_bytes <= w_max
        && state.current_rate_bps == rate_from_window(config, state.window_bytes)
        && state.inc_stage <= config.max_stage
        && (history.is_empty() || history.len() == hops)
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigUint;

    fn sample_config() -> HpccConfig {
        HpccConfig {
            base_rtt_ns: 10_000,
            ai_bytes: 1_000,
            min_rate_bps: 1_000_000_000,
            max_rate_bps: 100_000_000_000,
            int_bytes_per_hop: 8,
            target_ppm: 950_000,
            max_stage: 5,
        }
    }

    fn exact_mul_div_q32(bytes: u64, denom_a: u64, denom_b: u64) -> Option<u64> {
        if denom_a == 0 || denom_b == 0 {
            return None;
        }
        let num = BigUint::from(bytes) * BigUint::from(BITS_PER_BYTE_NS) * BigUint::from(Q32_ONE);
        let den = BigUint::from(denom_a) * BigUint::from(denom_b);
        let q = num / den;
        u64::try_from(q).ok()
    }

    #[test]
    fn mul_div_floor_q32_matches_bigint_on_boundaries() {
        let cases = [
            (0, 1, 1),
            (1, 1, 1),
            (1, u64::MAX, u64::MAX),
            (u64::MAX, u64::MAX, u64::MAX),
            (u64::MAX, u64::MAX, 1_000_000_000),
            (1_000, 100_000_000_000, 10_000),
            (125_000, 100_000_000_000, 10_000),
            (536_870_911, 1, 1_000_000_000),
            (536_870_912, 1, 1_000_000_000), // exact 2^32 boundary -> overflow
            (1_000_000, 1, 1),               // overflow
            (10, 0, 100),                    // div by zero
            (10, 100, 0),                    // div by zero
            (123_456_789_012_345, (1_u64 << 63) + 7, (1_u64 << 63) + 19),
            (u64::MAX - 1, (1_u64 << 63) + 1, 8_000_000_000),
        ];
        for (b, da, db) in cases {
            assert_eq!(
                mul_div_floor_q32(b, da, db),
                exact_mul_div_q32(b, da, db),
                "mismatch for bytes={b}, da={da}, db={db}"
            );
        }
    }

    #[test]
    fn fast_ack_vs_full_rtt_and_equal_maxima_tie_break() {
        let c = sample_config();
        assert!(valid_config(c));
        let mut st = initial_control_state(c);
        assert_eq!(st.window_bytes, 125_000);
        let mut hist = Vec::new();

        // First ACK seeds history and sets last_update_seq = snd_nxt (5000).
        let s0 = vec![
            HpccLinkSample {
                link_id: LinkId(1),
                rate_bps: 100_000_000_000,
                hop: HpccIntHop {
                    qlen_bytes: 0,
                    ts_ns: 1_000,
                    tx_bytes: 0,
                },
            },
            HpccLinkSample {
                link_id: LinkId(2),
                rate_bps: 100_000_000_000,
                hop: HpccIntHop {
                    qlen_bytes: 0,
                    ts_ns: 2_000,
                    tx_bytes: 0,
                },
            },
        ];
        st = on_ack(c, st, &mut hist, 1_000, 5_000, &s0).unwrap();
        assert_eq!(st.last_update_seq, 5_000);
        assert_eq!(st.window_bytes, 125_000);
        assert_eq!(hist.len(), 2);

        // Second ACK is a fast ACK (ack_seq = 2000 <= 5000) with EQUAL utilization (u = 2.0)
        // on both hops, but hop 0 has dt = 1000 and hop 1 has dt = 2000.
        // Tie-break must choose hop 0 (dt = 1000)!
        let s1 = vec![
            HpccLinkSample {
                link_id: LinkId(1),
                rate_bps: 100_000_000_000,
                hop: HpccIntHop {
                    qlen_bytes: 0,
                    ts_ns: 2_000,
                    tx_bytes: 25_000, // 25000 * 8e9 / (1e11 * 1000) = 2.0
                },
            },
            HpccLinkSample {
                link_id: LinkId(2),
                rate_bps: 100_000_000_000,
                hop: HpccIntHop {
                    qlen_bytes: 0,
                    ts_ns: 4_000,
                    tx_bytes: 50_000, // 50000 * 8e9 / (1e11 * 2000) = 2.0
                },
            },
        ];
        let st_fast = on_ack(c, st, &mut hist, 2_000, 6_000, &s1).unwrap();
        // Fast ACK must preserve W_c, inc_stage, last_update_seq.
        assert_eq!(st_fast.reference_window_bytes, 125_000);
        assert_eq!(st_fast.inc_stage, 0);
        assert_eq!(st_fast.last_update_seq, 5_000);
        // EWMA used dt = 1000 (hop 0): U' = floor((9000*Q32 + 1000*(2*Q32)) / 10000) = 1.1 * Q32.
        let expected_u = ewma_q32(10_000, Q32_ONE, 2 * Q32_ONE, 1_000);
        assert_eq!(st_fast.smoothed_u_q32, expected_u);
        assert_eq!(st_fast.smoothed_u_q32, Q32_ONE * 11 / 10);

        // Stale vector (ts backwards on hop 1) must be ignored completely.
        let stale = vec![
            HpccLinkSample {
                link_id: LinkId(1),
                rate_bps: 100_000_000_000,
                hop: HpccIntHop {
                    qlen_bytes: 50_000,
                    ts_ns: 3_000,
                    tx_bytes: 30_000,
                },
            },
            HpccLinkSample {
                link_id: LinkId(2),
                rate_bps: 100_000_000_000,
                hop: HpccIntHop {
                    qlen_bytes: 50_000,
                    ts_ns: 3_500, // < 4_000 -> stale!
                    tx_bytes: 50_000,
                },
            },
        ];
        let hist_before = hist.clone();
        let st_stale = on_ack(c, st_fast, &mut hist, 6_000, 7_000, &stale).unwrap();
        assert_eq!(st_stale, st_fast);
        assert_eq!(hist, hist_before);

        // Full-RTT ACK (ack_seq = 6000 > 5000) with zero load at stage limit clamps to W_max.
        let mut st_lim = st_fast;
        st_lim.window_bytes = 50_000;
        st_lim.reference_window_bytes = 50_000;
        st_lim.smoothed_u_q32 = 0;
        st_lim.inc_stage = c.max_stage;
        let zero_s = vec![
            HpccLinkSample {
                link_id: LinkId(1),
                rate_bps: 100_000_000_000,
                hop: HpccIntHop {
                    qlen_bytes: 0,
                    ts_ns: 12_000,
                    tx_bytes: 25_000,
                },
            },
            HpccLinkSample {
                link_id: LinkId(2),
                rate_bps: 100_000_000_000,
                hop: HpccIntHop {
                    qlen_bytes: 0,
                    ts_ns: 14_000,
                    tx_bytes: 50_000,
                },
            },
        ];
        let st_full = on_ack(c, st_lim, &mut hist, 6_000, 8_000, &zero_s).unwrap();
        assert_eq!(st_full.window_bytes, 125_000);
        assert_eq!(st_full.reference_window_bytes, 125_000);
        assert_eq!(st_full.inc_stage, 0);
        assert_eq!(st_full.last_update_seq, 8_000);
    }

    #[test]
    fn generator_fits_in_flow_generator_kind_budget() {
        assert_eq!(std::mem::size_of::<HpccConfig>(), 48);
        assert_eq!(std::mem::size_of::<HpccGenerator>(), 192);
        assert_eq!(std::mem::size_of::<HpccDataHeader>(), 24);
    }
}
