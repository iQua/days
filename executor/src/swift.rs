//! Swift delay-based congestion control for reliable RoCE queue pairs (R28).
//!
//! Implements the single-path OCP Falcon v1.2.0 §§10.1–10.3.6 and §10.5 Swift profile with
//! Kumar et al. (SIGCOMM 2020) §3.5 endpoint-preserving flow scaling, exact Q16.16 fixed-point
//! arithmetic, config-time integer scaling tables, and bounded per-flow receiver resource pools.
//!
//! Every function here is written in extraction-friendly Rust (no floating point, no `sqrt`/`pow`,
//! no `abs_diff`, no `saturating_pow`, no iterator callbacks, only bounded indexed loops) so
//! Charon and Aeneas translate it directly for the Lean refinement proofs in `proofs/Proof/Swift/`.

use crate::{
    EventKey, FlowId, GeneratorStatus, NodeId, PayloadId, RoceNackMark, SwiftAckHeader,
    SwiftDataHeader, SwiftGenerator, SwiftReceiverState, SwiftRxReservation,
};

/// Q16.16 fixed-point unit (`1.0` packet or gain `1.0`).
pub const SWIFT_Q16: u64 = 65_536;
/// Maximum representable Swift timestamp or turnaround (56 bits, ≈ 2.28 years in ns).
pub const SWIFT_MAX_TIME_NS: u64 = (1_u64 << 56) - 1;
/// Maximum `max_cwnd_packets` (16 bits so `max_cwnd_q16 <= 2^32`).
pub const SWIFT_MAX_CWND_PACKETS: u64 = 65_536;
/// Maximum receiver packet pool capacity (bounded index ring).
pub const SWIFT_MAX_RX_PACKETS: u64 = 4_096;
/// Consecutive timeouts before resetting `fcwnd` to `min_cwnd_q16` (Falcon Table 20).
pub const SWIFT_RETRANSMIT_LIMIT: u32 = 5;
/// Multiplier applied to `smoothed_rtt_ns` for the dynamic RTO floor (Falcon Table 20).
pub const SWIFT_RETRANSMIT_TIMEOUT_SCALAR: u64 = 2;
/// Number of entries in the config-time quantized flow-scaling table (`0..=129`).
pub const SWIFT_SCALE_TABLE_LEN: usize = 130;
/// Maximum quantized receiver buffer level (`0..=31`, 32 levels per Falcon §10.2).
pub const SWIFT_MAX_RX_LEVEL: u8 = 31;
/// Nanoseconds per second.
pub const SWIFT_NS_PER_SECOND: u128 = 1_000_000_000;

/// Mask of the 56-bit timestamp/turnaround field in `SwiftAckHeader::meta`.
pub const SWIFT_TIME_MASK: u64 = (1_u64 << 56) - 1;
/// Bit offset of the 5-bit `rx_buffer_level` field in `SwiftAckHeader::meta`.
pub const SWIFT_LEVEL_SHIFT: u32 = 56;
/// 5-bit mask of `rx_buffer_level`.
pub const SWIFT_LEVEL_MASK: u64 = 31;
/// Bit 61 indicates the feedback packet has departed the receiver host wire (`T3` stamped).
pub const SWIFT_DEPARTED_BIT: u64 = 1_u64 << 61;
/// Reserved upper bits (`62..64`) must stay zero.
pub const SWIFT_META_RESERVED_MASK: u64 = !((1_u64 << 62) - 1);

/// Direction of the last NIC congestion window change (`ncwnd_direction`).
pub const SWIFT_NIC_INCREASE: u8 = 0;
pub const SWIFT_NIC_DECREASE: u8 = 1;

/// Exact ceiling division for `u128` with positive divisor `b`, avoiding `a + b - 1` overflow.
#[inline(always)]
pub const fn div_ceil_u128(a: u128, b: u128) -> u128 {
    if b == 0 || a == 0 { 0 } else { (a - 1) / b + 1 }
}

/// Exact ceiling division for `u64` with positive divisor `b`, avoiding `a + b - 1` overflow.
#[inline(always)]
pub const fn div_ceil_u64(a: u64, b: u64) -> u64 {
    if b == 0 || a == 0 { 0 } else { (a - 1) / b + 1 }
}

/// Clamps `x` to `[lo, hi]`.
#[inline(always)]
pub const fn clamp_u64(x: u64, lo: u64, hi: u64) -> u64 {
    if x < lo {
        lo
    } else if x > hi {
        hi
    } else {
        x
    }
}

/// Clamps `x` to `[lo, hi]` in `u128` and narrows to `u64` (caller guarantees `hi <= u64::MAX`).
#[inline(always)]
pub const fn clamp_u128_to_u64(x: u128, lo: u64, hi: u64) -> u64 {
    let lo128 = lo as u128;
    let hi128 = hi as u128;
    if x < lo128 {
        lo
    } else if x > hi128 {
        hi
    } else {
        x as u64
    }
}

/// Exact size of packet starting at byte offset `psn` of a `total_bytes` transfer.
#[inline(always)]
pub const fn packet_size(mtu_bytes: u64, total_bytes: u64, psn: u64) -> u64 {
    let remaining = total_bytes - psn;
    if mtu_bytes < remaining {
        mtu_bytes
    } else {
        remaining
    }
}

/// Whether `pos` is a valid packet boundary of `(mtu_bytes, total_bytes)`.
#[inline(always)]
#[allow(clippy::manual_is_multiple_of)]
pub const fn aligned(mtu_bytes: u64, total_bytes: u64, pos: u64) -> bool {
    mtu_bytes > 0 && pos <= total_bytes && (pos == total_bytes || pos % mtu_bytes == 0)
}

/// Exact EWMA update (Falcon §§10.1, 10.2) with floor rounding in `u128`.
#[inline(always)]
pub const fn ema_update_u64(old: u64, sample: u64, ema_q16: u32) -> u64 {
    let alpha = ema_q16 as u128;
    let one_minus = (SWIFT_Q16 as u128) - alpha;
    let num = one_minus * (old as u128) + alpha * (sample as u128);
    (num / (SWIFT_Q16 as u128)) as u64
}

/// Exact EWMA update for Q16.16 byte pool occupancy in `u128`.
#[inline(always)]
pub const fn ema_update_u128(old: u128, sample: u128, ema_q16: u32) -> u128 {
    let alpha = ema_q16 as u128;
    let one_minus = (SWIFT_Q16 as u128) - alpha;
    let num = one_minus * old + alpha * sample;
    num / (SWIFT_Q16 as u128)
}

/// Packs `SwiftAckHeader::meta` from `(turnaround_or_t2_ns, rx_buffer_level, departed)`.
#[inline(always)]
pub const fn pack_ack_meta(turnaround_or_t2_ns: u64, rx_buffer_level: u8, departed: bool) -> u64 {
    let t = turnaround_or_t2_ns & SWIFT_TIME_MASK;
    let lvl = ((rx_buffer_level as u64) & SWIFT_LEVEL_MASK) << SWIFT_LEVEL_SHIFT;
    let dep = if departed { SWIFT_DEPARTED_BIT } else { 0 };
    t | lvl | dep
}

/// Whether `SwiftAckHeader::meta` has zero reserved upper bits.
#[inline(always)]
pub const fn ack_meta_valid(meta: u64) -> bool {
    (meta & SWIFT_META_RESERVED_MASK) == 0
}

#[inline(always)]
pub const fn ack_meta_time(meta: u64) -> u64 {
    meta & SWIFT_TIME_MASK
}

#[inline(always)]
pub const fn ack_meta_level(meta: u64) -> u8 {
    ((meta >> SWIFT_LEVEL_SHIFT) & SWIFT_LEVEL_MASK) as u8
}

#[inline(always)]
pub const fn ack_meta_departed(meta: u64) -> bool {
    (meta & SWIFT_DEPARTED_BIT) != 0
}

/// Exact floor integer square root for `n <= 2^64` (covers `w << 32` for `w <= 2^32`).
/// Satisfies `r^2 <= n < (r + 1)^2`.
pub fn isqrt_u64_domain(n: u128) -> u64 {
    let mut res: u64 = 0;
    let mut step: u32 = 33;
    while step > 0 {
        step -= 1;
        let bit: u64 = 1_u64 << step;
        let cand: u64 = res | bit;
        let sq: u128 = (cand as u128) * (cand as u128);
        if sq <= n {
            res = cand;
        }
    }
    res
}

/// Scaled integer square root `isqrt(w * 2^32)` for `w <= 2^32`.
pub fn sqrt_scale(w: u64) -> u64 {
    let scaled: u128 = (w as u128) << 32;
    isqrt_u64_domain(scaled)
}

/// Exact discrete endpoint-preserving inverse-square-root scaling adder in ns
/// (Kumar et al. SIGCOMM 2020 §3.5, replacing Falcon §10.3.4's inverted denominator).
pub fn flow_scale_exact(w: u64, w_min: u64, w_max: u64, flow_scale_ns: u64) -> u64 {
    if flow_scale_ns == 0 || w >= w_max {
        return 0;
    }
    if w <= w_min {
        return flow_scale_ns;
    }
    let s_min = sqrt_scale(w_min);
    let s_max = sqrt_scale(w_max);
    let s_w = sqrt_scale(w);
    if s_max <= s_min || s_w == 0 || s_max <= s_w {
        return 0;
    }
    let num_factor: u128 = (s_min as u128) * ((s_max - s_w) as u128);
    let num: u128 = (flow_scale_ns as u128) * num_factor;
    let den: u128 = (s_w as u128) * ((s_max - s_min) as u128);
    (num / den) as u64
}

/// Exact `floor(log2(w))` for `1 <= w < 2^32`, bounded to `0..=31`.
#[inline(always)]
pub const fn octave_of(w: u64) -> u32 {
    let mut x = w;
    let mut e: u32 = 0;
    if x >= (1_u64 << 16) {
        x >>= 16;
        e += 16;
    }
    if x >= (1_u64 << 8) {
        x >>= 8;
        e += 8;
    }
    if x >= (1_u64 << 4) {
        x >>= 4;
        e += 4;
    }
    if x >= (1_u64 << 2) {
        x >>= 2;
        e += 2;
    }
    if x >= (1_u64 << 1) {
        e += 1;
    }
    if e > 31 { 31 } else { e }
}

/// Sub-bin index in `0..=3` within octave `e`.
#[inline(always)]
pub const fn mantissa_of(w: u64, e: u32) -> u32 {
    if e < 2 {
        if e == 0 {
            0
        } else if w >= 2 {
            (w - 2) as u32
        } else {
            0
        }
    } else {
        ((w >> (e - 2)) & 3) as u32
    }
}

/// Quantized window bin in `0..130` for `w` on scaling domain `[w_min, w_max]`.
#[inline(always)]
pub const fn scale_bin(w: u64, w_min: u64, w_max: u64) -> usize {
    if w <= w_min {
        0
    } else if w >= w_max {
        SWIFT_SCALE_TABLE_LEN - 1
    } else {
        let e = octave_of(w);
        let q = mantissa_of(w, e);
        (1 + 4 * e + q) as usize
    }
}

/// Representative window of interior bin `idx = 4 * e + q` (`0 <= idx < 128`).
#[inline(always)]
pub const fn interior_rep(idx: usize) -> u64 {
    let e = (idx / 4) as u32;
    let q = (idx % 4) as u64;
    if e == 0 {
        1
    } else if e == 1 {
        let q1 = if q > 1 { 1 } else { q };
        2 + q1
    } else {
        (4 + q) << (e - 2)
    }
}

/// Representative window of table bin `b ∈ 0..130`, clamped to `[w_min, w_max]`.
#[inline(always)]
pub const fn bin_window(b: usize, w_min: u64, w_max: u64) -> u64 {
    if b == 0 {
        w_min
    } else if b + 1 >= SWIFT_SCALE_TABLE_LEN {
        w_max
    } else {
        clamp_u64(interior_rep(b - 1), w_min, w_max)
    }
}

/// Bounded config-time integer scaling table for one Swift profile.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SwiftScaleTable {
    pub entries: [u64; SWIFT_SCALE_TABLE_LEN],
}

/// Builds the 130-entry config-time scaling table from exact integer square-root inequalities.
pub fn build_scale_table(w_min: u64, w_max: u64, flow_scale_ns: u64) -> SwiftScaleTable {
    let mut entries = [0_u64; SWIFT_SCALE_TABLE_LEN];
    let mut b: usize = 0;
    while b < SWIFT_SCALE_TABLE_LEN {
        let w = bin_window(b, w_min, w_max);
        entries[b] = flow_scale_exact(w, w_min, w_max, flow_scale_ns);
        b += 1;
    }
    SwiftScaleTable { entries }
}

/// Looks up the discrete flow-scaling delay adder in ns.
#[inline(always)]
pub fn lookup_flow_scale(table: &SwiftScaleTable, w: u64, w_min: u64, w_max: u64) -> u64 {
    let bin = scale_bin(w, w_min, w_max);
    table.entries[bin]
}

/// Fabric delay target in ns (Falcon §10.3.4, Swift §3.5).
#[inline(always)]
pub fn fabric_delay_target(sender: &SwiftGenerator, table: &SwiftScaleTable) -> u64 {
    let w_max = sender.max_cwnd_packets * SWIFT_Q16;
    let flow_adder = lookup_flow_scale(table, sender.fcwnd_q16, sender.min_cwnd_q16, w_max);
    let hop_adder = sender.hop_ns * (sender.forward_hops as u64);
    sender.base_target_ns + hop_adder + flow_adder
}

/// Protocol-level refusal codes for extracted Swift steps.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SwiftRefusal {
    NonMonotoneTimestamp = 0,
    UnstampedPacket = 1,
    DoubleStampedPacket = 2,
    InconsistentPacket = 3,
    InvalidState = 4,
    TimeOverflow = 5,
    CounterOverflow = 6,
}

/// Stamp `T1` on a Swift data packet at sender host `TxReady`.
#[inline(always)]
pub fn stamp_data_departure(
    header: SwiftDataHeader,
    now_ns: u64,
) -> Result<SwiftDataHeader, SwiftRefusal> {
    if header.departed {
        return Err(SwiftRefusal::DoubleStampedPacket);
    }
    if now_ns > SWIFT_MAX_TIME_NS {
        return Err(SwiftRefusal::NonMonotoneTimestamp);
    }
    Ok(SwiftDataHeader {
        psn: header.psn,
        t1_ns: now_ns,
        retransmission: header.retransmission,
        departed: true,
    })
}

/// Stamp `T3` on a Swift feedback packet at receiver host `TxReady`, recording `T3 - T2`.
#[inline(always)]
pub fn stamp_feedback_departure(
    header: SwiftAckHeader,
    now_ns: u64,
) -> Result<SwiftAckHeader, SwiftRefusal> {
    if !ack_meta_valid(header.meta) {
        return Err(SwiftRefusal::InconsistentPacket);
    }
    if ack_meta_departed(header.meta) {
        return Err(SwiftRefusal::DoubleStampedPacket);
    }
    let t2_ns = ack_meta_time(header.meta);
    if now_ns < t2_ns || now_ns > SWIFT_MAX_TIME_NS {
        return Err(SwiftRefusal::NonMonotoneTimestamp);
    }
    let turnaround = now_ns - t2_ns;
    if turnaround > SWIFT_MAX_TIME_NS {
        return Err(SwiftRefusal::NonMonotoneTimestamp);
    }
    let level = ack_meta_level(header.meta);
    Ok(SwiftAckHeader {
        acknowledgment: header.acknowledgment,
        t1_ns: header.t1_ns,
        meta: pack_ack_meta(turnaround, level, true),
    })
}

/// Receiver service duration in ns (ceiling division).
#[inline(always)]
pub fn rx_service_ns(size_bytes: u64, rx_service_bps: u64) -> Option<u64> {
    if rx_service_bps == 0 {
        return None;
    }
    let bits_ns: u128 = (size_bytes as u128) * 8 * SWIFT_NS_PER_SECOND;
    let dur: u128 = div_ceil_u128(bits_ns, rx_service_bps as u128);
    if dur > (u64::MAX as u128) {
        None
    } else {
        Some(dur as u64)
    }
}

/// Uniform 32-level quantization (`0..=31`, 31 thresholds `i * cap / 32`) of a Q16.16 pool EMA.
#[inline(always)]
pub const fn quantize_pool_u128(ema_q16_val: u128, cap: u64) -> u8 {
    if cap == 0 {
        return 0;
    }
    let bucket = ema_q16_val / ((cap as u128) * 2048);
    if bucket >= (SWIFT_MAX_RX_LEVEL as u128) {
        SWIFT_MAX_RX_LEVEL
    } else {
        bucket as u8
    }
}

/// Quantized receiver buffer level returned on feedback: max across both pools (Falcon §10.2).
#[inline(always)]
pub const fn rx_buffer_level(receiver: &SwiftReceiverState) -> u8 {
    let pkts = quantize_pool_u128(receiver.ema_packets_q16 as u128, receiver.rx_packets);
    let bytes = quantize_pool_u128(receiver.ema_bytes_q16, receiver.rx_bytes);
    if pkts >= bytes { pkts } else { bytes }
}

/// Receiver response to one Swift data arrival.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SwiftReceiverAction {
    Ack = 0,
    DuplicateAck = 1,
    Nack = 2,
    ResourceNack = 3,
    NackSuppressed = 4,
    Silent = 5,
}

impl SwiftReceiverAction {
    #[inline(always)]
    pub const fn sends_feedback(self) -> bool {
        matches!(
            self,
            Self::Ack | Self::DuplicateAck | Self::Nack | Self::ResourceNack
        )
    }

    pub const fn label(self) -> &'static str {
        match self {
            Self::Ack => "ack",
            Self::DuplicateAck => "duplicate_ack",
            Self::Nack => "nack",
            Self::ResourceNack => "resource_nack",
            Self::NackSuppressed => "nack_suppressed",
            Self::Silent => "silent",
        }
    }
}

/// Feedback packet kind emitted by a Swift receiver or received by a Swift sender.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SwiftFeedbackKind {
    Ack = 0,
    Nack = 1,
    ResourceNack = 2,
}

/// Feedback packet emitted by a Swift receiver.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SwiftFeedbackPacket {
    pub kind: SwiftFeedbackKind,
    pub header: SwiftAckHeader,
}

/// Result of one Swift receiver data arrival step.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SwiftReceiveResult {
    pub action: SwiftReceiverAction,
    pub advance_bytes: u64,
    pub feedback: Option<SwiftFeedbackPacket>,
    pub drain_timer_ns: Option<u64>,
}

/// Outcome of Go-Back-N receipt on an admitted packet.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct SwiftGbnOutcome {
    action: SwiftReceiverAction,
    advance_bytes: u64,
}

/// Reserves one packet and its bytes in the receiver pool FIFO ring and updates pool EMAs.
fn reserve_rx_pool(
    receiver: &mut SwiftReceiverState,
    stop_time_ns: u64,
    now_ns: u64,
    size_bytes: u64,
) -> Result<Option<u64>, SwiftRefusal> {
    let service_ns =
        rx_service_ns(size_bytes, receiver.rx_service_bps).ok_or(SwiftRefusal::TimeOverflow)?;
    let start_ns = if now_ns >= receiver.last_finish_ns {
        now_ns
    } else {
        receiver.last_finish_ns
    };
    let finish_ns = start_ns
        .checked_add(service_ns)
        .ok_or(SwiftRefusal::TimeOverflow)?;
    let cap = receiver.ring.len();
    if cap == 0 || (receiver.ring_len as usize) >= cap || (receiver.ring_head as usize) >= cap {
        return Err(SwiftRefusal::InvalidState);
    }
    let tail = ((receiver.ring_head as usize) + (receiver.ring_len as usize)) % cap;
    receiver.ring[tail] = SwiftRxReservation {
        finish_ns,
        bytes: size_bytes,
    };
    receiver.ring_len += 1;
    receiver.used_packets += 1;
    receiver.used_bytes += size_bytes;
    receiver.last_finish_ns = finish_ns;
    let pkt_sample = receiver.used_packets * SWIFT_Q16;
    let byte_sample = (receiver.used_bytes as u128) * (SWIFT_Q16 as u128);
    receiver.ema_packets_q16 =
        ema_update_u64(receiver.ema_packets_q16, pkt_sample, receiver.ema_q16);
    receiver.ema_bytes_q16 = ema_update_u128(receiver.ema_bytes_q16, byte_sample, receiver.ema_q16);
    if !receiver.drain_armed && finish_ns <= stop_time_ns {
        receiver.drain_armed = true;
        Ok(Some(finish_ns))
    } else {
        Ok(None)
    }
}

/// Applies Go-Back-N receipt on an admitted packet and decides the receiver's action.
fn apply_gbn_receive(
    receiver: &mut SwiftReceiverState,
    now_ns: u64,
    psn: u64,
    size_bytes: u64,
) -> SwiftGbnOutcome {
    if psn == receiver.expected_psn {
        receiver.expected_psn += size_bytes;
        receiver.packets_since_ack += 1;
        let action = if receiver.packets_since_ack >= receiver.ack_every_packets
            || receiver.expected_psn == receiver.total_bytes
        {
            SwiftReceiverAction::Ack
        } else {
            SwiftReceiverAction::Silent
        };
        SwiftGbnOutcome {
            action,
            advance_bytes: size_bytes,
        }
    } else if psn < receiver.expected_psn {
        let action = if receiver.duplicate_ack {
            SwiftReceiverAction::DuplicateAck
        } else {
            SwiftReceiverAction::Silent
        };
        SwiftGbnOutcome {
            action,
            advance_bytes: 0,
        }
    } else {
        let admitted = match receiver.last_nack {
            None => true,
            Some(mark) => {
                if mark.expected_psn != receiver.expected_psn {
                    true
                } else {
                    match mark.time_ns.checked_add(receiver.nack_interval_ns) {
                        Some(earliest) => now_ns >= earliest,
                        None => false,
                    }
                }
            }
        };
        if admitted {
            receiver.last_nack = Some(RoceNackMark {
                expected_psn: receiver.expected_psn,
                time_ns: now_ns,
            });
            SwiftGbnOutcome {
                action: SwiftReceiverAction::Nack,
                advance_bytes: 0,
            }
        } else {
            SwiftGbnOutcome {
                action: SwiftReceiverAction::NackSuppressed,
                advance_bytes: 0,
            }
        }
    }
}

/// Builds the optional feedback header emitted by `receiver` for `action`.
fn build_receiver_feedback(
    receiver: &SwiftReceiverState,
    action: SwiftReceiverAction,
    t1_ns: u64,
    now_ns: u64,
) -> Option<SwiftFeedbackPacket> {
    if !action.sends_feedback() {
        return None;
    }
    let level = rx_buffer_level(receiver);
    let kind = match action {
        SwiftReceiverAction::Nack => SwiftFeedbackKind::Nack,
        SwiftReceiverAction::ResourceNack => SwiftFeedbackKind::ResourceNack,
        _ => SwiftFeedbackKind::Ack,
    };
    Some(SwiftFeedbackPacket {
        kind,
        header: SwiftAckHeader {
            acknowledgment: receiver.expected_psn,
            t1_ns,
            meta: pack_ack_meta(now_ns, level, false),
        },
    })
}

/// Applies one Swift data arrival at `now_ns = T2` to `receiver`.
pub fn on_data(
    receiver: &mut SwiftReceiverState,
    stop_time_ns: u64,
    now_ns: u64,
    size_bytes: u64,
    header: SwiftDataHeader,
) -> Result<SwiftReceiveResult, SwiftRefusal> {
    if !header.departed {
        return Err(SwiftRefusal::UnstampedPacket);
    }
    if header.t1_ns > now_ns || now_ns > SWIFT_MAX_TIME_NS {
        return Err(SwiftRefusal::NonMonotoneTimestamp);
    }
    let Some(end) = header.psn.checked_add(size_bytes) else {
        return Err(SwiftRefusal::InconsistentPacket);
    };
    if size_bytes == 0 || end > receiver.total_bytes {
        return Err(SwiftRefusal::InconsistentPacket);
    }
    let pkts_full = match receiver.used_packets.checked_add(1) {
        Some(next) => next > receiver.rx_packets,
        None => true,
    };
    let bytes_full = match receiver.used_bytes.checked_add(size_bytes) {
        Some(next) => next > receiver.rx_bytes,
        None => true,
    };
    if pkts_full || bytes_full {
        receiver.packets_since_ack = 0;
        let feedback = build_receiver_feedback(
            receiver,
            SwiftReceiverAction::ResourceNack,
            header.t1_ns,
            now_ns,
        );
        return Ok(SwiftReceiveResult {
            action: SwiftReceiverAction::ResourceNack,
            advance_bytes: 0,
            feedback,
            drain_timer_ns: None,
        });
    }
    let drain_timer_ns = reserve_rx_pool(receiver, stop_time_ns, now_ns, size_bytes)?;
    let gbn = apply_gbn_receive(receiver, now_ns, header.psn, size_bytes);
    if gbn.action.sends_feedback() {
        receiver.packets_since_ack = 0;
    }
    let feedback = build_receiver_feedback(receiver, gbn.action, header.t1_ns, now_ns);
    Ok(SwiftReceiveResult {
        action: gbn.action,
        advance_bytes: gbn.advance_bytes,
        feedback,
        drain_timer_ns,
    })
}

/// Applies one receiver FIFO pool drain event at `now_ns` (phase 1).
/// Returns the next drain timer timestamp, if another reservation remains within `stop_time_ns`.
pub fn on_drain(
    receiver: &mut SwiftReceiverState,
    stop_time_ns: u64,
    now_ns: u64,
) -> Result<Option<u64>, SwiftRefusal> {
    let cap = receiver.ring.len();
    if !receiver.drain_armed
        || receiver.ring_len == 0
        || cap == 0
        || (receiver.ring_head as usize) >= cap
    {
        return Err(SwiftRefusal::InvalidState);
    }
    let head_idx = receiver.ring_head as usize;
    let entry = receiver.ring[head_idx];
    if entry.finish_ns != now_ns || receiver.used_packets == 0 || receiver.used_bytes < entry.bytes
    {
        return Err(SwiftRefusal::InvalidState);
    }
    receiver.ring[head_idx] = SwiftRxReservation {
        finish_ns: 0,
        bytes: 0,
    };
    receiver.ring_head = ((head_idx + 1) % cap) as u32;
    receiver.ring_len -= 1;
    receiver.used_packets -= 1;
    receiver.used_bytes -= entry.bytes;
    let pkt_sample = receiver.used_packets * SWIFT_Q16;
    let byte_sample = (receiver.used_bytes as u128) * (SWIFT_Q16 as u128);
    receiver.ema_packets_q16 =
        ema_update_u64(receiver.ema_packets_q16, pkt_sample, receiver.ema_q16);
    receiver.ema_bytes_q16 = ema_update_u128(receiver.ema_bytes_q16, byte_sample, receiver.ema_q16);

    if receiver.ring_len > 0 {
        let next_idx = receiver.ring_head as usize;
        let next_finish = receiver.ring[next_idx].finish_ns;
        if next_finish <= stop_time_ns {
            receiver.drain_armed = true;
            return Ok(Some(next_finish));
        }
    }
    receiver.drain_armed = false;
    Ok(None)
}

/// Effective congestion window in Q16.16 packets (`min(fcwnd, ncwnd)`).
#[inline(always)]
pub const fn effective_cwnd_q16(sender: &SwiftGenerator) -> u64 {
    if sender.fcwnd_q16 <= sender.ncwnd_q16 {
        sender.fcwnd_q16
    } else {
        sender.ncwnd_q16
    }
}

/// Allowed packets in flight (`max(1, floor(effective_cwnd))`, Falcon §10.3.5).
#[inline(always)]
pub const fn allowed_packets(cwnd_q16: u64) -> u64 {
    let whole = cwnd_q16 / SWIFT_Q16;
    if whole >= 1 { whole } else { 1 }
}

/// Packets currently in flight between `snd_una` and `next_psn`.
#[inline(always)]
#[allow(clippy::implicit_saturating_sub)]
pub const fn in_flight_packets(sender: &SwiftGenerator) -> u64 {
    let bytes = if sender.next_psn >= sender.snd_una {
        sender.next_psn - sender.snd_una
    } else {
        0
    };
    div_ceil_u64(bytes, sender.mtu_bytes)
}

/// Whether the effective congestion window permits another packet in flight.
#[inline(always)]
pub const fn window_open(sender: &SwiftGenerator) -> bool {
    in_flight_packets(sender) < allowed_packets(effective_cwnd_q16(sender))
}

/// First permitted send time at or after `now_ns` under sub-unity pacing.
#[inline(always)]
pub fn first_permitted_send(sender: &SwiftGenerator, now_ns: u64) -> Result<u64, SwiftRefusal> {
    if sender.has_sent && sender.inter_packet_gap_ns > 0 {
        let due = sender
            .last_send_ns
            .checked_add(sender.inter_packet_gap_ns)
            .ok_or(SwiftRefusal::TimeOverflow)?;
        Ok(if now_ns >= due { now_ns } else { due })
    } else {
        Ok(now_ns)
    }
}

/// RTT guard check (Falcon §§10.3.4, 10.3.6).
#[inline(always)]
pub const fn has_rtt_elapsed(marker_ns: u64, now_ns: u64, rtt_ns: u64) -> bool {
    now_ns >= marker_ns && (now_ns - marker_ns) >= rtt_ns
}

/// Wrap-tolerant time marker advance (Falcon §§10.3.4, 10.3.6).
#[inline(always)]
pub const fn update_time_marker(marker_ns: u64, now_ns: u64, rtt_ns: u64) -> u64 {
    if now_ns >= marker_ns && (now_ns - marker_ns) > rtt_ns {
        now_ns - rtt_ns
    } else {
        marker_ns
    }
}

/// Inter-packet gap in ns when `cwnd_q16 < Q16` (Swift Algorithm 1, Falcon §10.3.5).
#[inline(always)]
pub fn compute_ipg(cwnd_q16: u64, rtt_ns: u64) -> Result<u64, SwiftRefusal> {
    if cwnd_q16 >= SWIFT_Q16 || rtt_ns == 0 {
        return Ok(0);
    }
    let ipg = div_ceil_u128((rtt_ns as u128) * (SWIFT_Q16 as u128), cwnd_q16 as u128);
    if ipg > (u64::MAX as u128) {
        Err(SwiftRefusal::TimeOverflow)
    } else {
        Ok(ipg as u64)
    }
}

/// Updated fabric window and RTT guard time marker.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SwiftFabricWindow {
    pub fcwnd_q16: u64,
    pub fabric_marker_ns: u64,
}

/// Updated NIC window, direction state, and RTT guard time marker.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SwiftNicWindow {
    pub ncwnd_q16: u64,
    pub ncwnd_direction: u8,
    pub nic_marker_ns: u64,
}

/// Fabric congestion window update on ACK or NACK (Falcon §§10.3.1, 10.3.4, 10.3.6).
pub fn compute_fabric_window(
    sender: &SwiftGenerator,
    table: &SwiftScaleTable,
    smoothed_delay_ns: u64,
    rtt_ns: u64,
    now_ns: u64,
    num_acked: u64,
) -> SwiftFabricWindow {
    let prev = sender.fcwnd_q16;
    let w_min = sender.min_cwnd_q16;
    let w_max = sender.max_cwnd_packets * SWIFT_Q16;
    let target = fabric_delay_target(sender, table);
    let raw: u128 = if smoothed_delay_ns <= target {
        let ai = sender.ai_q16 as u128;
        let acked = num_acked as u128;
        if prev >= SWIFT_Q16 {
            let inc = (ai * acked * (SWIFT_Q16 as u128)) / (prev as u128);
            (prev as u128) + inc
        } else {
            (prev as u128) + ai * acked
        }
    } else if has_rtt_elapsed(sender.fabric_marker_ns, now_ns, rtt_ns) {
        let excess = (smoothed_delay_ns - target) as u128;
        let cut_q16 = ((sender.beta_q16 as u128) * excess) / (smoothed_delay_ns as u128);
        let max_cut = sender.max_cut_q16 as u128;
        let eff_cut = if cut_q16 <= max_cut { cut_q16 } else { max_cut };
        let factor = (SWIFT_Q16 as u128) - eff_cut;
        ((prev as u128) * factor) / (SWIFT_Q16 as u128)
    } else {
        prev as u128
    };
    let next = clamp_u128_to_u64(raw, w_min, w_max);
    let marker = if next < prev || next == w_min {
        now_ns
    } else {
        update_time_marker(sender.fabric_marker_ns, now_ns, rtt_ns)
    };
    SwiftFabricWindow {
        fcwnd_q16: next,
        fabric_marker_ns: marker,
    }
}

/// A loss cuts the fabric window by `max_cut`, at most once per RTT (Kumar et al., Algorithm 1,
/// lines 22-24; Falcon §10.3.2).
fn cut_for_loss(
    sender: &SwiftGenerator,
    window: SwiftFabricWindow,
    rtt_ns: u64,
    now_ns: u64,
) -> SwiftFabricWindow {
    if !has_rtt_elapsed(window.fabric_marker_ns, now_ns, rtt_ns) {
        return window;
    }
    let factor = (SWIFT_Q16 as u128) - (sender.max_cut_q16 as u128);
    let raw = ((window.fcwnd_q16 as u128) * factor) / (SWIFT_Q16 as u128);
    let w_max = sender.max_cwnd_packets * SWIFT_Q16;
    SwiftFabricWindow {
        fcwnd_q16: clamp_u128_to_u64(raw, sender.min_cwnd_q16, w_max),
        fabric_marker_ns: now_ns,
    }
}

/// NIC congestion window update on non-resource-exhaustion ACK/NACK (Falcon §§10.3.1, 10.3.6).
pub fn compute_nic_window(
    sender: &SwiftGenerator,
    rx_level: u8,
    rtt_ns: u64,
    now_ns: u64,
) -> SwiftNicWindow {
    let prev = sender.ncwnd_q16;
    let w_min = sender.min_cwnd_q16;
    let w_max = sender.max_cwnd_packets * SWIFT_Q16;
    let mut dir = sender.ncwnd_direction;
    let raw: u128 = if rx_level < sender.rx_target {
        if dir == SWIFT_NIC_DECREASE || has_rtt_elapsed(sender.nic_marker_ns, now_ns, rtt_ns) {
            dir = SWIFT_NIC_INCREASE;
            (prev as u128) + (sender.ai_q16 as u128)
        } else {
            prev as u128
        }
    } else if has_rtt_elapsed(sender.nic_marker_ns, now_ns, rtt_ns) {
        let rx_delta = (rx_level - sender.rx_target) as u128;
        let cut_q16 = ((SWIFT_Q16 as u128) * rx_delta) / (rx_level as u128);
        let max_cut = sender.max_cut_q16 as u128;
        let eff_cut = if cut_q16 <= max_cut { cut_q16 } else { max_cut };
        let factor = (SWIFT_Q16 as u128) - eff_cut;
        dir = SWIFT_NIC_DECREASE;
        ((prev as u128) * factor) / (SWIFT_Q16 as u128)
    } else {
        prev as u128
    };
    let next = clamp_u128_to_u64(raw, w_min, w_max);
    let marker = if next < prev || next == w_min || next > prev || next == w_max {
        now_ns
    } else {
        update_time_marker(sender.nic_marker_ns, now_ns, rtt_ns)
    };
    SwiftNicWindow {
        ncwnd_q16: next,
        ncwnd_direction: dir,
        nic_marker_ns: marker,
    }
}

/// NIC congestion window update on NIC resource-exhaustion NACK (Falcon §10.3.3).
pub fn compute_nic_resource_nack(
    sender: &SwiftGenerator,
    rtt_ns: u64,
    now_ns: u64,
) -> SwiftNicWindow {
    if sender.ncwnd_direction == SWIFT_NIC_INCREASE
        || has_rtt_elapsed(sender.nic_marker_ns, now_ns, rtt_ns)
    {
        let w_min = sender.min_cwnd_q16;
        let w_max = sender.max_cwnd_packets * SWIFT_Q16;
        let factor = (SWIFT_Q16 as u128) - (sender.max_cut_q16 as u128);
        let raw = ((sender.ncwnd_q16 as u128) * factor) / (SWIFT_Q16 as u128);
        let next = clamp_u128_to_u64(raw, w_min, w_max);
        SwiftNicWindow {
            ncwnd_q16: next,
            ncwnd_direction: SWIFT_NIC_DECREASE,
            nic_marker_ns: now_ns,
        }
    } else {
        SwiftNicWindow {
            ncwnd_q16: sender.ncwnd_q16,
            ncwnd_direction: sender.ncwnd_direction,
            nic_marker_ns: sender.nic_marker_ns,
        }
    }
}

/// Status after a sender transition given parked status.
#[inline(always)]
pub const fn settle_status(sender: &SwiftGenerator, parked: GeneratorStatus) -> GeneratorStatus {
    if sender.snd_una >= sender.total_bytes {
        GeneratorStatus::Finished
    } else if sender.pacer_armed {
        GeneratorStatus::Scheduled
    } else {
        parked
    }
}

/// Arm a single pacing timer when unarmed, unblocked, data remains, and window is open.
pub fn maybe_schedule_pace(
    sender: &mut SwiftGenerator,
    next_tick_ns: &mut u64,
    status: &mut GeneratorStatus,
    now_ns: u64,
    stop_time_ns: u64,
) -> Result<Option<u64>, SwiftRefusal> {
    if sender.pacer_armed {
        *status = settle_status(sender, GeneratorStatus::Blocked);
        return Ok(None);
    }
    if sender.snd_una >= sender.total_bytes {
        sender.pause_parked = false;
        *status = GeneratorStatus::Finished;
        return Ok(None);
    }
    if sender.pause_parked || sender.next_psn >= sender.total_bytes || !window_open(sender) {
        *status = GeneratorStatus::Blocked;
        return Ok(None);
    }
    let target = first_permitted_send(sender, now_ns)?;
    *next_tick_ns = target;
    if target > stop_time_ns {
        *status = GeneratorStatus::Stopped;
        Ok(None)
    } else {
        sender.pacer_armed = true;
        *status = GeneratorStatus::Scheduled;
        Ok(Some(target))
    }
}

/// Result of one Swift sender feedback step.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SwiftFeedbackResult {
    pub superseded_rto_ns: Option<u64>,
    pub new_rto_ns: Option<u64>,
    pub pace_timer_ns: Option<u64>,
    pub completed_now: bool,
    pub rtt_ns: Option<u64>,
    pub fabric_delay_ns: Option<u64>,
}

/// Validated delay sample extracted from an incoming Swift feedback header.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SwiftFeedbackSample {
    pub rtt_ns: u64,
    pub fabric_delay_ns: u64,
    pub rx_level: u8,
}

/// Checks timestamp provenance, turnaround monotonicity, RX level, and frontier alignment.
pub fn validate_feedback_header(
    sender: &SwiftGenerator,
    bytes_emitted: u64,
    header: SwiftAckHeader,
    now_ns: u64,
) -> Result<SwiftFeedbackSample, SwiftRefusal> {
    if !ack_meta_valid(header.meta) {
        return Err(SwiftRefusal::InconsistentPacket);
    }
    if !ack_meta_departed(header.meta) {
        return Err(SwiftRefusal::UnstampedPacket);
    }
    if header.t1_ns > now_ns || now_ns > SWIFT_MAX_TIME_NS {
        return Err(SwiftRefusal::NonMonotoneTimestamp);
    }
    let rtt_ns = now_ns - header.t1_ns;
    let turnaround = ack_meta_time(header.meta);
    if turnaround > rtt_ns {
        return Err(SwiftRefusal::NonMonotoneTimestamp);
    }
    let rx_level = ack_meta_level(header.meta);
    if rx_level > SWIFT_MAX_RX_LEVEL {
        return Err(SwiftRefusal::InconsistentPacket);
    }
    if header.acknowledgment > bytes_emitted
        || !aligned(sender.mtu_bytes, sender.total_bytes, header.acknowledgment)
    {
        return Err(SwiftRefusal::InconsistentPacket);
    }
    Ok(SwiftFeedbackSample {
        rtt_ns,
        fabric_delay_ns: rtt_ns - turnaround,
        rx_level,
    })
}

/// Outcome of frontier and RTO updates on one non-stale Swift feedback arrival.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct SwiftFrontierOutcome {
    num_acked: u64,
    superseded_rto_ns: Option<u64>,
    new_rto_ns: Option<u64>,
    completed_now: bool,
}

/// Applies EWMA delay smoothing and cumulative frontier / RTO updates on non-stale feedback.
fn apply_feedback_frontier(
    sender: &mut SwiftGenerator,
    bytes_emitted: u64,
    kind: SwiftFeedbackKind,
    acknowledgment: u64,
    sample: SwiftFeedbackSample,
    now_ns: u64,
) -> Result<SwiftFrontierOutcome, SwiftRefusal> {
    if !sender.has_sample {
        sender.smoothed_rtt_ns = sample.rtt_ns;
        sender.smoothed_delay_ns = sample.fabric_delay_ns;
        sender.has_sample = true;
    } else {
        sender.smoothed_rtt_ns =
            ema_update_u64(sender.smoothed_rtt_ns, sample.rtt_ns, sender.ema_q16);
        sender.smoothed_delay_ns = ema_update_u64(
            sender.smoothed_delay_ns,
            sample.fabric_delay_ns,
            sender.ema_q16,
        );
    }
    sender.in_retransmit = false;
    sender.retransmit_count = 0;

    let is_nack = !matches!(kind, SwiftFeedbackKind::Ack);
    let old_una = sender.snd_una;
    let new_una = if acknowledgment >= old_una {
        acknowledgment
    } else {
        old_una
    };
    let num_acked = if new_una > old_una {
        div_ceil_u64(new_una - old_una, sender.mtu_bytes)
    } else {
        0
    };
    let fresh = acknowledgment > old_una || (is_nack && acknowledgment == old_una);
    let outstanding_before = old_una < bytes_emitted;
    if fresh {
        sender.snd_una = new_una;
        if is_nack || sender.next_psn < new_una {
            sender.next_psn = new_una;
        }
    }
    let mut superseded_rto_ns = None;
    let mut new_rto_ns = None;
    if fresh && sender.rto_ns > 0 {
        if outstanding_before {
            superseded_rto_ns = Some(sender.rto_deadline_ns);
        }
        if sender.snd_una < bytes_emitted {
            let deadline = now_ns
                .checked_add(sender.rto_ns)
                .ok_or(SwiftRefusal::TimeOverflow)?;
            sender.rto_deadline_ns = deadline;
            new_rto_ns = Some(deadline);
        } else {
            sender.rto_deadline_ns = 0;
        }
    }
    let completed_now = old_una < sender.total_bytes && sender.snd_una >= sender.total_bytes;
    Ok(SwiftFrontierOutcome {
        num_acked,
        superseded_rto_ns,
        new_rto_ns,
        completed_now,
    })
}

/// Selects the NIC window update rule for `kind`.
fn compute_nic_for_feedback(
    sender: &SwiftGenerator,
    kind: SwiftFeedbackKind,
    rx_level: u8,
    rtt_ns: u64,
    now_ns: u64,
) -> SwiftNicWindow {
    match kind {
        SwiftFeedbackKind::ResourceNack => compute_nic_resource_nack(sender, rtt_ns, now_ns),
        SwiftFeedbackKind::Ack | SwiftFeedbackKind::Nack => {
            compute_nic_window(sender, rx_level, rtt_ns, now_ns)
        }
    }
}

/// Applies fabric window, NIC window, and inter-packet gap updates on an active Swift flow.
fn apply_feedback_windows(
    sender: &mut SwiftGenerator,
    table: &SwiftScaleTable,
    kind: SwiftFeedbackKind,
    sample: SwiftFeedbackSample,
    now_ns: u64,
    num_acked: u64,
) -> Result<(), SwiftRefusal> {
    let mut fab = compute_fabric_window(
        sender,
        table,
        sender.smoothed_delay_ns,
        sample.rtt_ns,
        now_ns,
        num_acked,
    );
    if matches!(kind, SwiftFeedbackKind::Nack) {
        fab = cut_for_loss(sender, fab, sample.rtt_ns, now_ns);
    }
    let nic = compute_nic_for_feedback(sender, kind, sample.rx_level, sample.rtt_ns, now_ns);
    let eff = if fab.fcwnd_q16 <= nic.ncwnd_q16 {
        fab.fcwnd_q16
    } else {
        nic.ncwnd_q16
    };
    let ipg = compute_ipg(eff, sample.rtt_ns)?;
    sender.fcwnd_q16 = fab.fcwnd_q16;
    sender.fabric_marker_ns = fab.fabric_marker_ns;
    sender.ncwnd_q16 = nic.ncwnd_q16;
    sender.ncwnd_direction = nic.ncwnd_direction;
    sender.nic_marker_ns = nic.nic_marker_ns;
    sender.inter_packet_gap_ns = ipg;
    Ok(())
}

/// Applies one incoming `SwiftAck`, `SwiftNack`, or `SwiftResourceNack` at `now_ns = T4`.
#[allow(clippy::too_many_arguments)]
pub fn on_feedback(
    sender: &mut SwiftGenerator,
    bytes_emitted: u64,
    next_tick_ns: &mut u64,
    status: &mut GeneratorStatus,
    table: &SwiftScaleTable,
    kind: SwiftFeedbackKind,
    header: SwiftAckHeader,
    stop_time_ns: u64,
    now_ns: u64,
) -> Result<SwiftFeedbackResult, SwiftRefusal> {
    let sample = validate_feedback_header(sender, bytes_emitted, header, now_ns)?;
    if sender.snd_una >= sender.total_bytes || header.acknowledgment < sender.snd_una {
        return Ok(SwiftFeedbackResult {
            superseded_rto_ns: None,
            new_rto_ns: None,
            pace_timer_ns: None,
            completed_now: false,
            rtt_ns: None,
            fabric_delay_ns: None,
        });
    }
    let frontier = apply_feedback_frontier(
        sender,
        bytes_emitted,
        kind,
        header.acknowledgment,
        sample,
        now_ns,
    )?;
    if sender.snd_una >= sender.total_bytes {
        sender.pause_parked = false;
        *status = GeneratorStatus::Finished;
        return Ok(SwiftFeedbackResult {
            superseded_rto_ns: frontier.superseded_rto_ns,
            new_rto_ns: frontier.new_rto_ns,
            pace_timer_ns: None,
            completed_now: frontier.completed_now,
            rtt_ns: Some(sample.rtt_ns),
            fabric_delay_ns: Some(sample.fabric_delay_ns),
        });
    }
    apply_feedback_windows(sender, table, kind, sample, now_ns, frontier.num_acked)?;
    let pace_timer_ns = maybe_schedule_pace(sender, next_tick_ns, status, now_ns, stop_time_ns)?;
    Ok(SwiftFeedbackResult {
        superseded_rto_ns: frontier.superseded_rto_ns,
        new_rto_ns: frontier.new_rto_ns,
        pace_timer_ns,
        completed_now: false,
        rtt_ns: Some(sample.rtt_ns),
        fabric_delay_ns: Some(sample.fabric_delay_ns),
    })
}

/// Whether a retransmission timeout event at `now_ns` is live for `sender`.
#[inline(always)]
pub const fn live_timeout(sender: &SwiftGenerator, bytes_emitted: u64, now_ns: u64) -> bool {
    sender.rto_ns > 0 && sender.snd_una < bytes_emitted && sender.rto_deadline_ns == now_ns
}

/// Result of one Swift retransmission timeout step.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SwiftTimeoutResult {
    pub new_rto_ns: u64,
    pub pace_timer_ns: Option<u64>,
}

/// Applies a live Swift retransmission timeout at `now_ns` (Falcon §10.3.2).
pub fn on_timeout(
    sender: &mut SwiftGenerator,
    bytes_emitted: u64,
    next_tick_ns: &mut u64,
    status: &mut GeneratorStatus,
    stop_time_ns: u64,
    now_ns: u64,
) -> Result<SwiftTimeoutResult, SwiftRefusal> {
    if !live_timeout(sender, bytes_emitted, now_ns) {
        return Err(SwiftRefusal::InvalidState);
    }
    if now_ns > SWIFT_MAX_TIME_NS {
        return Err(SwiftRefusal::NonMonotoneTimestamp);
    }
    let retx_count = if !sender.in_retransmit {
        1
    } else if sender.retransmit_count < u32::MAX {
        sender.retransmit_count + 1
    } else {
        u32::MAX
    };
    let mut fab = SwiftFabricWindow {
        fcwnd_q16: sender.fcwnd_q16,
        fabric_marker_ns: sender.fabric_marker_ns,
    };
    if retx_count == 1 {
        fab = cut_for_loss(sender, fab, sender.smoothed_rtt_ns, now_ns);
    } else if retx_count >= SWIFT_RETRANSMIT_LIMIT {
        fab.fcwnd_q16 = sender.min_cwnd_q16;
        fab.fabric_marker_ns = now_ns;
    }
    let scaled_rtt = sender
        .smoothed_rtt_ns
        .checked_mul(SWIFT_RETRANSMIT_TIMEOUT_SCALAR)
        .ok_or(SwiftRefusal::TimeOverflow)?;
    let rto_next = if scaled_rtt >= sender.min_rto_ns {
        scaled_rtt
    } else {
        sender.min_rto_ns
    };
    let deadline_next = now_ns
        .checked_add(rto_next)
        .ok_or(SwiftRefusal::TimeOverflow)?;
    let eff = if fab.fcwnd_q16 <= sender.ncwnd_q16 {
        fab.fcwnd_q16
    } else {
        sender.ncwnd_q16
    };
    let ipg = compute_ipg(eff, sender.smoothed_rtt_ns)?;

    sender.next_psn = sender.snd_una;
    sender.rto_ns = rto_next;
    sender.rto_deadline_ns = deadline_next;
    sender.fcwnd_q16 = fab.fcwnd_q16;
    sender.fabric_marker_ns = fab.fabric_marker_ns;
    sender.inter_packet_gap_ns = ipg;
    sender.retransmit_count = retx_count;
    sender.in_retransmit = true;

    let pace_timer_ns = maybe_schedule_pace(sender, next_tick_ns, status, now_ns, stop_time_ns)?;
    Ok(SwiftTimeoutResult {
        new_rto_ns: deadline_next,
        pace_timer_ns,
    })
}

/// Data packet emitted by one Swift pacing tick.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SwiftEmission {
    pub psn: u64,
    pub bytes: u64,
    pub retransmission: bool,
}

/// Result of one Swift pacing tick.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SwiftPaceResult {
    pub emitted: Option<SwiftEmission>,
    pub pace_timer_ns: Option<u64>,
    pub rto_timer_ns: Option<u64>,
}

/// Emits one packet at `now_ns`, updating counters, RTO, and scheduling the next tick.
#[allow(clippy::too_many_arguments)]
fn emit_paced_packet(
    sender: &mut SwiftGenerator,
    bytes_emitted: &mut u64,
    packets_emitted: &mut u64,
    next_tick_ns: &mut u64,
    status: &mut GeneratorStatus,
    stop_time_ns: u64,
    now_ns: u64,
) -> Result<SwiftPaceResult, SwiftRefusal> {
    let psn = sender.next_psn;
    let size = packet_size(sender.mtu_bytes, sender.total_bytes, psn);
    let retransmission = psn < *bytes_emitted;
    let outstanding_before = sender.snd_una < *bytes_emitted;
    let next_psn = psn + size;
    if !retransmission {
        let next_pkts = packets_emitted
            .checked_add(1)
            .ok_or(SwiftRefusal::CounterOverflow)?;
        *bytes_emitted = next_psn;
        *packets_emitted = next_pkts;
    }
    let rto_timer_ns = if sender.rto_ns > 0 && !outstanding_before {
        let deadline = now_ns
            .checked_add(sender.rto_ns)
            .ok_or(SwiftRefusal::TimeOverflow)?;
        sender.rto_deadline_ns = deadline;
        Some(deadline)
    } else {
        None
    };
    sender.next_psn = next_psn;
    sender.last_send_ns = now_ns;
    sender.has_sent = true;

    let pace_timer_ns = maybe_schedule_pace(sender, next_tick_ns, status, now_ns, stop_time_ns)?;
    Ok(SwiftPaceResult {
        emitted: Some(SwiftEmission {
            psn,
            bytes: size,
            retransmission,
        }),
        pace_timer_ns,
        rto_timer_ns,
    })
}

/// Applies one Swift pacing timer at `now_ns` (phase 1). Emits at most one packet.
#[allow(clippy::too_many_arguments)]
pub fn on_pace(
    sender: &mut SwiftGenerator,
    bytes_emitted: &mut u64,
    packets_emitted: &mut u64,
    next_tick_ns: &mut u64,
    status: &mut GeneratorStatus,
    stop_time_ns: u64,
    now_ns: u64,
    link_blocked: bool,
) -> Result<SwiftPaceResult, SwiftRefusal> {
    if !sender.pacer_armed {
        return Err(SwiftRefusal::InvalidState);
    }
    if now_ns > SWIFT_MAX_TIME_NS {
        return Err(SwiftRefusal::NonMonotoneTimestamp);
    }
    sender.pacer_armed = false;
    if sender.snd_una >= sender.total_bytes {
        sender.pause_parked = false;
        *status = GeneratorStatus::Finished;
        return Ok(SwiftPaceResult {
            emitted: None,
            pace_timer_ns: None,
            rto_timer_ns: None,
        });
    }
    if sender.next_psn >= sender.total_bytes {
        *status = GeneratorStatus::Blocked;
        return Ok(SwiftPaceResult {
            emitted: None,
            pace_timer_ns: None,
            rto_timer_ns: None,
        });
    }
    if link_blocked {
        sender.pause_parked = true;
        *status = GeneratorStatus::Blocked;
        return Ok(SwiftPaceResult {
            emitted: None,
            pace_timer_ns: None,
            rto_timer_ns: None,
        });
    }
    if !window_open(sender) {
        *status = GeneratorStatus::Blocked;
        return Ok(SwiftPaceResult {
            emitted: None,
            pace_timer_ns: None,
            rto_timer_ns: None,
        });
    }
    let permitted = first_permitted_send(sender, now_ns)?;
    if now_ns < permitted {
        *next_tick_ns = permitted;
        if permitted > stop_time_ns {
            *status = GeneratorStatus::Stopped;
            return Ok(SwiftPaceResult {
                emitted: None,
                pace_timer_ns: None,
                rto_timer_ns: None,
            });
        }
        sender.pacer_armed = true;
        *status = GeneratorStatus::Scheduled;
        return Ok(SwiftPaceResult {
            emitted: None,
            pace_timer_ns: Some(permitted),
            rto_timer_ns: None,
        });
    }
    emit_paced_packet(
        sender,
        bytes_emitted,
        packets_emitted,
        next_tick_ns,
        status,
        stop_time_ns,
        now_ns,
    )
}

/// Resumes a Swift sender parked by host-link PFC or hop-by-hop credit flow control.
pub fn on_resume(
    sender: &mut SwiftGenerator,
    next_tick_ns: &mut u64,
    status: &mut GeneratorStatus,
    stop_time_ns: u64,
    now_ns: u64,
) -> Result<Option<u64>, SwiftRefusal> {
    if !sender.pause_parked {
        return Err(SwiftRefusal::InvalidState);
    }
    if now_ns > SWIFT_MAX_TIME_NS {
        return Err(SwiftRefusal::NonMonotoneTimestamp);
    }
    sender.pause_parked = false;
    maybe_schedule_pace(sender, next_tick_ns, status, now_ns, stop_time_ns)
}

/// Kind of Swift transition recorded under Full observation.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SwiftTransitionKind {
    Pace = 0,
    Ack = 1,
    Nack = 2,
    ResourceNack = 3,
    Timeout = 4,
    Resume = 5,
    Data = 6,
    Drain = 7,
}

/// Full-observation record of one Swift sender or receiver transition.
/// Boxed inside `MechanismTransitionRecord` so the enum keeps its 384 B size.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SwiftTransitionRecord {
    pub key: EventKey,
    pub node: NodeId,
    pub flow: FlowId,
    pub kind: SwiftTransitionKind,
    pub fcwnd_before_q16: u64,
    pub fcwnd_after_q16: u64,
    pub ncwnd_before_q16: u64,
    pub ncwnd_after_q16: u64,
    pub rtt_ns: Option<u64>,
    pub fabric_delay_ns: Option<u64>,
    pub smoothed_rtt_ns: u64,
    pub smoothed_delay_ns: u64,
    pub inter_packet_gap_ns: u64,
    pub rx_buffer_level: u8,
    pub used_packets: u64,
    pub used_bytes: u64,
    pub payload: Option<PayloadId>,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn isqrt_satisfies_exact_inequalities() {
        for w in [
            0_u64,
            1,
            2,
            3,
            66,
            1000,
            65_536,
            65_536 * 16,
            65_536 * 100,
            u32::MAX as u64,
            1_u64 << 32,
        ] {
            let n = (w as u128) << 32;
            let r = isqrt_u64_domain(n) as u128;
            assert!(r * r <= n, "r^2 <= n failed for w={w}");
            assert!(n < (r + 1) * (r + 1), "n < (r+1)^2 failed for w={w}");
        }
    }

    #[test]
    fn flow_scale_table_matches_endpoints_and_zero_scaling() {
        let w_min = 6_554;
        let w_max = 16 * SWIFT_Q16;
        let scale_ns = 1_000;
        let table = build_scale_table(w_min, w_max, scale_ns);
        assert_eq!(lookup_flow_scale(&table, w_min, w_min, w_max), scale_ns);
        assert_eq!(lookup_flow_scale(&table, 1, w_min, w_max), scale_ns);
        assert_eq!(lookup_flow_scale(&table, w_max, w_min, w_max), 0);
        assert_eq!(lookup_flow_scale(&table, w_max + 1, w_min, w_max), 0);
        // Monotonically non-increasing across all bins.
        for pair in table.entries.windows(2) {
            assert!(pair[0] >= pair[1], "table must be non-increasing");
        }
        // Zero scaling is identically zero everywhere.
        let zero = build_scale_table(w_min, w_max, 0);
        assert!(zero.entries.iter().all(|&v| v == 0));
    }

    #[test]
    fn ack_meta_round_trips() {
        let meta = pack_ack_meta(123_456_789, 31, true);
        assert!(ack_meta_valid(meta));
        assert_eq!(ack_meta_time(meta), 123_456_789);
        assert_eq!(ack_meta_level(meta), 31);
        assert!(ack_meta_departed(meta));
        assert!(!ack_meta_valid(1_u64 << 62));
    }
}
