//! Selective recovery and out-of-order placement for RoCE queue pairs (R25).
//!
//! Follows Ultra Ethernet Specification 1.0.2 (January 2026) RUD reliability:
//! §§3.5.7.1, 3.5.10.6, 3.5.11.4.5–7, 3.5.11.13–14, 3.5.12.3.1, 3.5.12.5–7,
//! 3.5.15.1–3 and 3.5.20.3.
//!
//! Every circular bitmap primitive and state transition in this module uses
//! bounded indexed loops and Aeneas-supported integer operations so it can be
//! extracted directly into Lean (`proofs/Proof/Selective/`) without external
//! templates or a second reference implementation.

// Explicit integer operations and unit-error results keep the Charon/Aeneas extraction direct.
#![allow(
    clippy::implicit_saturating_sub,
    clippy::large_enum_variant,
    clippy::manual_div_ceil,
    clippy::manual_is_multiple_of,
    clippy::result_unit_err
)]

use crate::scalar::card::Need;
use crate::{
    EventKey, FlowGeneratorState, FlowId, GeneratorStatus, NodeId, PayloadId,
    RoceCongestionControl, RoceEmission, RoceGenerator, RocePacerState,
};

/// Maximum reorder window in packets (UE 1.0.2 Table 3-50: `255 * 128`).
pub const MAX_REORDER_PACKETS: u32 = 32_640;

/// Minimum wire size in bytes of a SACK-carrying feedback frame (UE 1.0.2 Table 3-36 `ACK_CC`).
pub const MIN_SELECTIVE_ACK_SIZE_BYTES: u64 = 32;

/// Number of 64-bit circular bitmap words needed for `reorder_packets`.
#[inline(always)]
pub const fn bitmap_words(reorder_packets: u32) -> usize {
    ((reorder_packets as usize) + 63) / 64
}

/// SWAR 64-bit population count using only Aeneas-supported bitwise and wrapping operations.
/// Compiles to a single `popcnt`/`cnt` instruction in release builds.
#[inline(always)]
pub const fn popcount64(mut x: u64) -> u32 {
    x = x - ((x >> 1) & 0x5555_5555_5555_5555);
    x = (x & 0x3333_3333_3333_3333) + ((x >> 2) & 0x3333_3333_3333_3333);
    x = (x + (x >> 4)) & 0x0f0f_0f0f_0f0f_0f0f;
    let mut acc = x;
    acc = acc.wrapping_add(acc >> 8);
    acc = acc.wrapping_add(acc >> 16);
    acc = acc.wrapping_add(acc >> 32);
    (acc & 0x7f) as u32
}

/// Count trailing zeros of a 64-bit word using `leading_zeros` and `wrapping_neg`
/// (both natively modelled by Aeneas).
#[inline(always)]
pub const fn ctz64(x: u64) -> u32 {
    if x == 0 {
        64
    } else {
        let low = x & 0_u64.wrapping_sub(x);
        63 - low.leading_zeros()
    }
}

/// Count trailing ones of a 64-bit word.
#[inline(always)]
pub const fn cto64(x: u64) -> u32 {
    ctz64(!x)
}

/// Number of packets covering `total_bytes` at `mtu_bytes` (`ceil(total / mtu)`).
#[inline(always)]
pub const fn total_packets(mtu_bytes: u64, total_bytes: u64) -> u64 {
    total_bytes.div_ceil(mtu_bytes)
}

/// Starting byte PSN of packet ordinal `ord`.
#[inline(always)]
pub const fn psn_of_ord(mtu_bytes: u64, ord: u64) -> u64 {
    ord * mtu_bytes
}

/// Wire byte size of packet ordinal `ord` (`ord < total_packets`).
#[inline(always)]
pub const fn size_of_ord(mtu_bytes: u64, total_bytes: u64, ord: u64) -> u64 {
    let start = ord * mtu_bytes;
    let remaining = total_bytes - start;
    if mtu_bytes < remaining {
        mtu_bytes
    } else {
        remaining
    }
}

/// Cumulative byte frontier corresponding to cumulative ordinal `ord <= total_packets`.
#[inline(always)]
pub const fn frontier_bytes(mtu_bytes: u64, total_bytes: u64, ord: u64) -> u64 {
    let total_pkts = total_packets(mtu_bytes, total_bytes);
    if ord >= total_pkts {
        total_bytes
    } else {
        ord * mtu_bytes
    }
}

/// Map an aligned byte frontier (`psn == total_bytes || psn % mtu_bytes == 0`) to its ordinal.
#[inline(always)]
pub const fn ord_of_frontier(mtu_bytes: u64, total_bytes: u64, psn: u64) -> u64 {
    if psn == total_bytes {
        total_packets(mtu_bytes, total_bytes)
    } else {
        psn / mtu_bytes
    }
}

/// Trigger-relative 64-bit SACK anchor (UE 1.0.2 §3.5.12.3.1): `max(cack_ord, trigger_ord - 63)`.
#[inline(always)]
pub const fn sack_anchor(cack_ord: u64, trigger_ord: u64) -> u64 {
    let floor = trigger_ord.saturating_sub(63);
    if cack_ord > floor { cack_ord } else { floor }
}

/// Checks whether `(psn, size_bytes)` is a valid aligned packet for `(mtu_bytes, total_bytes)`.
#[inline(always)]
pub const fn valid_data_packet(
    mtu_bytes: u64,
    total_bytes: u64,
    psn: u64,
    size_bytes: u64,
) -> bool {
    if mtu_bytes == 0 || psn >= total_bytes || psn % mtu_bytes != 0 {
        return false;
    }
    size_bytes == size_of_ord(mtu_bytes, total_bytes, psn / mtu_bytes)
}

/// Checks whether a selective ACK's anchor and trigger ordinal are legal within `reorder_packets`.
#[inline(always)]
pub const fn legal_ack_anchor(
    cack_ord: u64,
    trigger_ord: u64,
    sack_base_ord: u64,
    high_limit: u64,
    reorder_packets: u32,
) -> bool {
    let w = reorder_packets as u64;
    if cack_ord > high_limit || trigger_ord >= high_limit {
        return false;
    }
    if sack_base_ord < cack_ord {
        return false;
    }
    if sack_base_ord - cack_ord >= w {
        return false;
    }
    if trigger_ord >= cack_ord {
        trigger_ord - cack_ord < w
    } else {
        cack_ord - trigger_ord <= w
    }
}

/// Decodes `trigger_ord = cack_ord + trigger_offset` safely, checking bounds against `reorder_packets`.
#[inline(always)]
pub const fn decode_trigger_ord(
    cack_ord: u64,
    trigger_offset: i32,
    reorder_packets: u32,
) -> Option<u64> {
    let w = reorder_packets as u64;
    if trigger_offset >= 0 {
        let delta = trigger_offset as u64;
        if delta >= w {
            return None;
        }
        cack_ord.checked_add(delta)
    } else {
        let neg = (-(trigger_offset as i64)) as u64;
        if neg > w || neg > cack_ord {
            return None;
        }
        Some(cack_ord - neg)
    }
}

/// Encodes `trigger_ord - cack_ord` as `i32` for an in-window trigger ordinal.
#[inline(always)]
pub const fn encode_trigger_offset(cack_ord: u64, trigger_ord: u64) -> i32 {
    if trigger_ord >= cack_ord {
        (trigger_ord - cack_ord) as i32
    } else {
        -((cack_ord - trigger_ord) as i32)
    }
}

/* =========================================================================
 * Circular bitmap ring primitives
 * ========================================================================= */

/// Tests whether `ord`'s bit is set in the circular bitmap `words`.
/// Caller ensures `!words.is_empty()`.
#[inline(always)]
pub fn ring_test(words: &[u64], ord: u64) -> bool {
    let count = words.len() as u64;
    let w = ((ord >> 6) % count) as usize;
    let b = (ord & 63) as u32;
    ((words[w] >> b) & 1) != 0
}

/// Sets `ord`'s bit in the circular bitmap `words`. Returns `true` iff the bit was previously 0.
#[inline(always)]
pub fn ring_set(words: &mut [u64], ord: u64) -> bool {
    let count = words.len() as u64;
    let w = ((ord >> 6) % count) as usize;
    let b = (ord & 63) as u32;
    let mask = 1_u64 << b;
    let was_clear = (words[w] & mask) == 0;
    words[w] |= mask;
    was_clear
}

/// Clears `ord`'s bit in the circular bitmap `words`. Returns `true` iff the bit was previously 1.
#[inline(always)]
pub fn ring_clear(words: &mut [u64], ord: u64) -> bool {
    let count = words.len() as u64;
    let w = ((ord >> 6) % count) as usize;
    let b = (ord & 63) as u32;
    let mask = 1_u64 << b;
    let was_set = (words[w] & mask) != 0;
    words[w] &= !mask;
    was_set
}

/// Clears every ordinal bit in `[from_ord, to_ord)` in the circular bitmap `words`,
/// returning the number of set bits cleared.
pub fn ring_clear_range(words: &mut [u64], from_ord: u64, to_ord: u64) -> u32 {
    if to_ord <= from_ord || words.is_empty() {
        return 0;
    }
    let count = words.len() as u64;
    let ring_bits = count * 64;
    let span = to_ord - from_ord;
    if span >= ring_bits {
        let mut cleared = 0_u32;
        let mut i = 0_usize;
        while i < words.len() {
            cleared += popcount64(words[i]);
            words[i] = 0;
            i += 1;
        }
        return cleared;
    }
    let mut cleared = 0_u32;
    let mut cur = from_ord;
    while cur < to_ord {
        let bit = (cur & 63) as u32;
        let rem = to_ord - cur;
        let in_word = 64 - (bit as u64);
        let take = if in_word < rem { in_word } else { rem };
        let mask = if take == 64 {
            u64::MAX
        } else {
            ((1_u64 << (take as u32)) - 1) << bit
        };
        let w = ((cur >> 6) % count) as usize;
        cleared += popcount64(words[w] & mask);
        words[w] &= !mask;
        cur += take;
    }
    cleared
}

/// Advances `base_ord` across all contiguous set bits below `limit_ord`, clearing each
/// consumed bit in the circular bitmap `words`, and returns the new frontier ordinal.
pub fn ring_close_prefix(words: &mut [u64], base_ord: u64, limit_ord: u64) -> u64 {
    if words.is_empty() {
        return base_ord;
    }
    let count = words.len() as u64;
    let mut cur = base_ord;
    let mut done = false;
    while !done && cur < limit_ord {
        let bit = (cur & 63) as u32;
        let w = ((cur >> 6) % count) as usize;
        let shifted = words[w] >> bit;
        let avail = limit_ord - cur;
        let in_word = 64 - (bit as u64);
        let cap = if avail < in_word { avail } else { in_word };
        let run = cto64(shifted) as u64;
        let adv = if run < cap { run } else { cap };
        if adv == 0 {
            done = true;
        } else {
            let mask = if adv == 64 {
                u64::MAX
            } else {
                ((1_u64 << (adv as u32)) - 1) << bit
            };
            words[w] &= !mask;
            cur += adv;
            if adv < in_word {
                done = true;
            }
        }
    }
    cur
}

/// Extracts up to 64 bits starting at `sack_base_ord` (clipped strictly below `limit_ord`)
/// from the circular bitmap `words`.
pub fn ring_extract_sack(words: &[u64], sack_base_ord: u64, limit_ord: u64) -> u64 {
    if words.is_empty() || sack_base_ord >= limit_ord {
        return 0;
    }
    let avail = limit_ord - sack_base_ord;
    let take = if avail < 64 { avail } else { 64 };
    let count = words.len() as u64;
    let bit = (sack_base_ord & 63) as u32;
    let w0 = ((sack_base_ord >> 6) % count) as usize;
    let lo = words[w0] >> bit;
    let in_first = 64 - (bit as u64);
    let hi = if bit == 0 || take <= in_first {
        0
    } else {
        let w1 = if w0 + 1 == words.len() { 0 } else { w0 + 1 };
        words[w1] << (64 - bit)
    };
    let combined = lo | hi;
    if take == 64 {
        combined
    } else {
        combined & ((1_u64 << (take as u32)) - 1)
    }
}

/// ORs positive SACK evidence in `[una_ord, high_ord)` into `acked` and cancels any newly
/// acknowledged ordinals from `repairs`, decrementing `repair_count`.
/// Never clears any bit of `acked` (UE 1.0.2 §3.5.11.14).
pub fn ring_or_sack(
    acked: &mut [u64],
    repairs: &mut [u64],
    repair_count: &mut u32,
    sack_base_ord: u64,
    sack_bitmap: u64,
    una_ord: u64,
    high_ord: u64,
) {
    if acked.is_empty()
        || acked.len() != repairs.len()
        || sack_bitmap == 0
        || high_ord <= una_ord
        || sack_base_ord >= high_ord
    {
        return;
    }
    let skip_lo = if sack_base_ord < una_ord {
        una_ord - sack_base_ord
    } else {
        0
    };
    if skip_lo >= 64 {
        return;
    }
    let start = sack_base_ord + skip_lo;
    let shifted = sack_bitmap >> (skip_lo as u32);
    let avail = high_ord - start;
    let clipped = if avail >= 64 {
        shifted
    } else {
        shifted & ((1_u64 << (avail as u32)) - 1)
    };
    if clipped == 0 {
        return;
    }
    let count = acked.len() as u64;
    let bit = (start & 63) as u32;
    let w0 = ((start >> 6) % count) as usize;
    let lo_mask = clipped << bit;
    acked[w0] |= lo_mask;
    let c0 = popcount64(repairs[w0] & lo_mask);
    repairs[w0] &= !lo_mask;
    *repair_count -= c0;
    if bit > 0 {
        let hi_mask = clipped >> (64 - bit);
        if hi_mask != 0 {
            let w1 = if w0 + 1 == acked.len() { 0 } else { w0 + 1 };
            acked[w1] |= hi_mask;
            let c1 = popcount64(repairs[w1] & hi_mask);
            repairs[w1] &= !hi_mask;
            *repair_count -= c1;
        }
    }
}

/// Finds the smallest ordinal in `[start_ord, limit_ord)` whose bit is set in `words`.
pub fn ring_find_first_set(words: &[u64], start_ord: u64, limit_ord: u64) -> Option<u64> {
    if words.is_empty() || start_ord >= limit_ord {
        return None;
    }
    let count = words.len() as u64;
    let mut cur = start_ord;
    while cur < limit_ord {
        let bit = (cur & 63) as u32;
        let rem = limit_ord - cur;
        let in_word = 64 - (bit as u64);
        let take = if in_word < rem { in_word } else { rem };
        let w = ((cur >> 6) % count) as usize;
        let shifted = words[w] >> bit;
        let masked = if take == 64 {
            shifted
        } else {
            shifted & ((1_u64 << (take as u32)) - 1)
        };
        if masked != 0 {
            return Some(cur + (ctz64(masked) as u64));
        }
        cur += take;
    }
    None
}

/// Fills `repairs` with all unacknowledged ordinals `[una_ord, high_ord) \ acked`
/// in one bounded word pass, returning the exact count of queued repairs.
pub fn ring_fill_unacked(acked: &[u64], repairs: &mut [u64], una_ord: u64, high_ord: u64) -> u32 {
    let mut i = 0_usize;
    while i < repairs.len() {
        repairs[i] = 0;
        i += 1;
    }
    if acked.is_empty() || acked.len() != repairs.len() || high_ord <= una_ord {
        return 0;
    }
    let count = acked.len() as u64;
    let mut total = 0_u32;
    let mut cur = una_ord;
    while cur < high_ord {
        let bit = (cur & 63) as u32;
        let rem = high_ord - cur;
        let in_word = 64 - (bit as u64);
        let take = if in_word < rem { in_word } else { rem };
        let mask = if take == 64 {
            u64::MAX
        } else {
            ((1_u64 << (take as u32)) - 1) << bit
        };
        let w = ((cur >> 6) % count) as usize;
        let bits = mask & !acked[w];
        repairs[w] |= bits;
        total += popcount64(bits);
        cur += take;
    }
    total
}

/// Sums the popcount of all words in a bitmap.
pub fn bitmap_popcount(words: &[u64]) -> u32 {
    let mut total = 0_u32;
    let mut i = 0_usize;
    while i < words.len() {
        total += popcount64(words[i]);
        i += 1;
    }
    total
}

/// Checks that every bit outside `[lo_ord, hi_ord)` in the circular bitmap `words` is zero.
/// Requires `hi_ord - lo_ord <= words.len() * 64`.
pub fn ring_zero_outside(words: &[u64], lo_ord: u64, hi_ord: u64) -> bool {
    if words.is_empty() {
        return false;
    }
    let count = words.len() as u64;
    let total_bits = count * 64;
    if hi_ord < lo_ord || hi_ord - lo_ord > total_bits {
        return false;
    }
    let active_bits = hi_ord - lo_ord;
    let outside_bits = total_bits - active_bits;
    if outside_bits == 0 {
        return true;
    }
    let mut cur = hi_ord;
    let end = hi_ord + outside_bits;
    while cur < end {
        let bit = (cur & 63) as u32;
        let rem = end - cur;
        let in_word = 64 - (bit as u64);
        let take = if in_word < rem { in_word } else { rem };
        let mask = if take == 64 {
            u64::MAX
        } else {
            ((1_u64 << (take as u32)) - 1) << bit
        };
        let w = ((cur >> 6) % count) as usize;
        if (words[w] & mask) != 0 {
            return false;
        }
        cur += take;
    }
    true
}

/// Checks that two circular bitmaps of equal length are bitwise disjoint (`a[i] & b[i] == 0`).
pub fn bitmaps_disjoint(a: &[u64], b: &[u64]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0_usize;
    while i < a.len() {
        if (a[i] & b[i]) != 0 {
            return false;
        }
        i += 1;
    }
    true
}

/* =========================================================================
 * Image and wire header types
 * ========================================================================= */

/// Selective ACK metadata carried in a 24-byte `PacketKind::RoceSelectiveAck` payload
/// without enlarging `RoceAckHeader` or `PacketKind` (UE 1.0.2 §§3.5.10.6, 3.5.11.4.5–7, 3.5.11.14).
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RoceSelectiveAckHeader {
    /// Cumulative byte frontier (`cack_psn`): every byte below it is received.
    pub acknowledgment: u64,
    /// Trigger-relative 64-bit SACK bitmap anchored at `cack_ord + sack_offset`.
    pub sack_bitmap: u64,
    /// Signed packet-ordinal offset `trigger_ord - cack_ord` (UE §3.5.11.4.6).
    pub trigger_offset: i32,
    /// Unsigned packet-ordinal offset `sack_base_ord - cack_ord` (UE §3.5.11.4.7).
    pub sack_offset: u16,
    /// ECN echo of the triggering data packet.
    pub ce_echo: bool,
}

/// Target-owned selective-recovery receiver state for one RoCE queue pair.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RoceSelectiveReceiverState {
    pub flow: FlowId,
    pub total_bytes: u64,
    pub mtu_bytes: u64,
    pub reorder_packets: u32,
    pub ack_size_bytes: u64,
    /// Cumulative received packet ordinal: every ordinal below it has been received.
    pub expected_ord: u64,
    /// Contiguous byte frontier (`frontier_bytes(mtu_bytes, total_bytes, expected_ord)`).
    pub expected_psn: u64,
    /// High-water mark ordinal (`max(0, highest received ordinal + 1)`).
    pub high_ord: u64,
    /// Owner-local circular bitmap of out-of-order received ordinals in
    /// `(expected_ord, expected_ord + reorder_packets)`.
    pub received: Box<[u64]>,
}

/// Source-owned selective-recovery sender state paired with one `RoceGenerator`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RoceSelectiveSenderState {
    pub flow: FlowId,
    pub reorder_packets: u32,
    pub retry_limit: u32,
    /// Cumulative acknowledged packet ordinal.
    pub una_ord: u64,
    /// High-water mark ordinal (next never-sent ordinal; equals `packets_emitted`).
    pub high_ord: u64,
    /// Owner-local circular bitmap of selectively acknowledged ordinals in `(una_ord, high_ord)`.
    pub acked: Box<[u64]>,
    /// Owner-local circular bitmap of queued selective repairs in `[una_ord, high_ord) \ acked`.
    pub pending_repairs: Box<[u64]>,
    /// Exact popcount of `pending_repairs`.
    pub pending_repair_count: u32,
    /// Lowest ordinal `>= una_ord` that may be set in `pending_repairs`.
    pub repair_cursor: u64,
    /// Monotonic generation tag of the single QP timer.
    pub timer_generation: u64,
    /// Generation tag of the currently armed QP timer (`0` when disarmed).
    pub active_timer_generation: u64,
    /// Timeouts since the last cumulative advance. A NACK leaves this count alone.
    pub retry_count: u32,
    /// Terminal retry exhaustion flag, set when the timer expires at the limit.
    pub exhausted: bool,
    /// Send timestamp of the first data emission (used by collective stage completion).
    pub first_send_time_ns: Option<u64>,
}

#[derive(Clone, Default, Eq, PartialEq)]
pub struct SelectiveRows {
    /// Selective senders in ascending `FlowId` order.
    pub senders: Box<[RoceSelectiveSenderState]>,
    /// Selective receivers in ascending `FlowId` order.
    pub receivers: Box<[RoceSelectiveReceiverState]>,
}

/// Only the endpoints using NSCC own these records. Keys follow the selective rows' flow order.
#[derive(Clone, Default, Debug, Eq, PartialEq)]
pub struct NsccHost {
    pub senders: std::collections::BTreeMap<FlowId, crate::nscc::NsccSender>,
    pub received: std::collections::BTreeMap<FlowId, u64>,
}

/// Like TcpReceivers, the optional box uses a slice's spare null representation.
/// Plain selective hosts keep exactly two boxed slices and their original Debug text.
#[derive(Clone, Eq, PartialEq)]
pub enum HostSelectiveRoceState {
    Plain(SelectiveRows),
    WithNscc(Box<(SelectiveRows, NsccHost)>),
}

impl HostSelectiveRoceState {
    pub fn new(rows: SelectiveRows, control: Option<NsccHost>) -> Self {
        match control {
            Some(table) => Self::WithNscc(Box::new((rows, table))),
            None => Self::Plain(rows),
        }
    }

    pub fn into_parts(self) -> (SelectiveRows, Option<NsccHost>) {
        match self {
            Self::Plain(rows) => (rows, None),
            Self::WithNscc(both) => (both.0, Some(both.1)),
        }
    }

    pub fn nscc(&self) -> Option<&NsccHost> {
        match self {
            Self::Plain(_) => None,
            Self::WithNscc(both) => Some(&both.1),
        }
    }

    #[inline(always)]
    pub fn parts_mut(&mut self) -> (&mut SelectiveRows, Option<&mut NsccHost>) {
        match self {
            Self::Plain(rows) => (rows, None),
            Self::WithNscc(both) => (&mut both.0, Some(&mut both.1)),
        }
    }

    /// All the pairs of the host, and the controller of the sender `flow` if it has one.
    #[inline(always)]
    pub(crate) fn sender_parts(
        &mut self,
        flow: FlowId,
    ) -> (&mut SelectiveRows, Option<&mut crate::nscc::NsccSender>) {
        match self {
            Self::Plain(rows) => (rows, None),
            Self::WithNscc(both) => (&mut both.0, both.1.senders.get_mut(&flow)),
        }
    }

    /// All the pairs of the host, and what the NSCC receiver `flow` has received.
    #[inline(always)]
    pub(crate) fn receiver_parts(
        &mut self,
        flow: FlowId,
    ) -> (&mut SelectiveRows, Option<&mut u64>) {
        match self {
            Self::Plain(rows) => (rows, None),
            Self::WithNscc(both) => (&mut both.0, both.1.received.get_mut(&flow)),
        }
    }
}

impl std::ops::Deref for HostSelectiveRoceState {
    type Target = SelectiveRows;

    #[inline(always)]
    fn deref(&self) -> &SelectiveRows {
        match self {
            Self::Plain(rows) => rows,
            Self::WithNscc(both) => &both.0,
        }
    }
}

impl std::ops::DerefMut for HostSelectiveRoceState {
    fn deref_mut(&mut self) -> &mut SelectiveRows {
        self.parts_mut().0
    }
}

impl std::fmt::Debug for HostSelectiveRoceState {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut fields = f.debug_struct("HostSelectiveRoceState");
        fields
            .field("senders", &self.senders)
            .field("receivers", &self.receivers);
        if let Some(table) = self.nscc() {
            fields.field("nscc", table);
        }
        fields.finish()
    }
}

impl RoceSelectiveReceiverState {
    pub fn new(
        flow: FlowId,
        total_bytes: u64,
        mtu_bytes: u64,
        reorder_packets: u32,
        ack_size_bytes: u64,
    ) -> Self {
        let words = bitmap_words(reorder_packets);
        Self {
            flow,
            total_bytes,
            mtu_bytes,
            reorder_packets,
            ack_size_bytes,
            expected_ord: 0,
            expected_psn: 0,
            high_ord: 0,
            received: vec![0_u64; words].into_boxed_slice(),
        }
    }
}

impl RoceSelectiveSenderState {
    pub fn new(flow: FlowId, reorder_packets: u32, retry_limit: u32) -> Self {
        let words = bitmap_words(reorder_packets);
        Self {
            flow,
            reorder_packets,
            retry_limit,
            una_ord: 0,
            high_ord: 0,
            acked: vec![0_u64; words].into_boxed_slice(),
            pending_repairs: vec![0_u64; words].into_boxed_slice(),
            pending_repair_count: 0,
            repair_cursor: 0,
            timer_generation: 0,
            active_timer_generation: 0,
            retry_count: 0,
            exhausted: false,
            first_send_time_ns: None,
        }
    }
}

/* =========================================================================
 * Core selective receiver transition
 * ========================================================================= */

/// The selective receiver's response to one data arrival.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RoceSelectiveReceiverAction {
    /// Fresh in-order packet advancing the contiguous frontier.
    Ack = 0,
    /// Fresh out-of-order packet buffered inside the reorder window (`frontier_advance == 0`).
    OutOfOrderAck = 1,
    /// Duplicate packet within `[expected_ord - reorder_packets, expected_ord + reorder_packets)`.
    DuplicateAck = 2,
    /// Packet at or above `expected_ord + reorder_packets`: dropped silently (UE §3.5.12.6).
    OutOfWindowDrop = 3,
    /// Packet strictly below `expected_ord - reorder_packets`: dropped silently (UE §3.5.12.6).
    OldDuplicateDrop = 4,
}

impl RoceSelectiveReceiverAction {
    pub const fn label(self) -> &'static str {
        match self {
            Self::Ack => "ack",
            Self::OutOfOrderAck => "ooo_ack",
            Self::DuplicateAck => "duplicate_ack",
            Self::OutOfWindowDrop => "out_of_window_drop",
            Self::OldDuplicateDrop => "old_duplicate_drop",
        }
    }

    pub const fn sends_ack(self) -> bool {
        matches!(self, Self::Ack | Self::OutOfOrderAck | Self::DuplicateAck)
    }
}

/// Output of one selective receiver data arrival step.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SelectiveReceiveOutcome {
    pub action: RoceSelectiveReceiverAction,
    /// Exact increase in the contiguous byte frontier published to S1.
    pub frontier_advance: u64,
    /// Selective ACK header to transmit, if any.
    pub reply: Option<RoceSelectiveAckHeader>,
}

/// Applies the selective RUD receiver step to one data packet `(psn, size_bytes, ce)`.
/// Returns `None` if `(psn, size_bytes)` violates packet alignment or byte bounds.
pub fn receive_selective(
    receiver: &mut RoceSelectiveReceiverState,
    psn: u64,
    size_bytes: u64,
    ce: bool,
) -> Option<SelectiveReceiveOutcome> {
    let mtu = receiver.mtu_bytes;
    let total = receiver.total_bytes;
    if !valid_data_packet(mtu, total, psn, size_bytes) {
        return None;
    }
    let ord = psn / mtu;
    let w = u64::from(receiver.reorder_packets);
    let total_pkts = total_packets(mtu, total);
    let expected = receiver.expected_ord;

    // Above window: drop silently, no ACK/NACK (UE §3.5.12.6, Table 3-56).
    if ord >= expected && ord - expected >= w {
        return Some(SelectiveReceiveOutcome {
            action: RoceSelectiveReceiverAction::OutOfWindowDrop,
            frontier_advance: 0,
            reply: None,
        });
    }
    // Below duplicate ACK window (`ord < expected - w`): drop silently (UE §3.5.12.6).
    if ord < expected && expected - ord > w {
        return Some(SelectiveReceiveOutcome {
            action: RoceSelectiveReceiverAction::OldDuplicateDrop,
            frontier_advance: 0,
            reply: None,
        });
    }

    if ord < expected {
        let win_end = expected.saturating_add(w).min(total_pkts);
        let sack_base = sack_anchor(expected, ord);
        let sack_bitmap = ring_extract_sack(&receiver.received, sack_base, win_end);
        let header = RoceSelectiveAckHeader {
            acknowledgment: receiver.expected_psn,
            sack_bitmap,
            trigger_offset: encode_trigger_offset(expected, ord),
            sack_offset: (sack_base - expected) as u16,
            ce_echo: ce,
        };
        return Some(SelectiveReceiveOutcome {
            action: RoceSelectiveReceiverAction::DuplicateAck,
            frontier_advance: 0,
            reply: Some(header),
        });
    }

    // In reorder window `[expected, expected + w)`.
    if ring_test(&receiver.received, ord) {
        let win_end = expected.saturating_add(w).min(total_pkts);
        let sack_base = sack_anchor(expected, ord);
        let sack_bitmap = ring_extract_sack(&receiver.received, sack_base, win_end);
        let header = RoceSelectiveAckHeader {
            acknowledgment: receiver.expected_psn,
            sack_bitmap,
            trigger_offset: encode_trigger_offset(expected, ord),
            sack_offset: (sack_base - expected) as u16,
            ce_echo: ce,
        };
        return Some(SelectiveReceiveOutcome {
            action: RoceSelectiveReceiverAction::DuplicateAck,
            frontier_advance: 0,
            reply: Some(header),
        });
    }

    // Fresh in-window packet: set bit, update high-water mark, close contiguous prefix if at frontier.
    let _ = ring_set(&mut receiver.received, ord);
    let next_ord = ord + 1;
    if next_ord > receiver.high_ord {
        receiver.high_ord = next_ord;
    }
    let old_psn = receiver.expected_psn;
    let action = if ord == expected {
        let new_expected = ring_close_prefix(&mut receiver.received, expected, receiver.high_ord);
        receiver.expected_ord = new_expected;
        receiver.expected_psn = frontier_bytes(mtu, total, new_expected);
        RoceSelectiveReceiverAction::Ack
    } else {
        RoceSelectiveReceiverAction::OutOfOrderAck
    };
    let new_expected = receiver.expected_ord;
    let advance = receiver.expected_psn - old_psn;
    let win_end = new_expected.saturating_add(w).min(total_pkts);
    let sack_base = sack_anchor(new_expected, ord);
    let sack_bitmap = ring_extract_sack(&receiver.received, sack_base, win_end);
    let header = RoceSelectiveAckHeader {
        acknowledgment: receiver.expected_psn,
        sack_bitmap,
        trigger_offset: encode_trigger_offset(new_expected, ord),
        sack_offset: (sack_base - new_expected) as u16,
        ce_echo: ce,
    };
    Some(SelectiveReceiveOutcome {
        action,
        frontier_advance: advance,
        reply: Some(header),
    })
}

/* =========================================================================
 * Core selective sender helpers
 * ========================================================================= */

/// Whether all packets of the selective transfer are cumulatively acknowledged.
#[inline(always)]
pub const fn is_complete(sender: &RoceGenerator, selective: &RoceSelectiveSenderState) -> bool {
    selective.una_ord >= total_packets(sender.pacer.mtu_bytes, sender.pacer.total_bytes)
}

/// Whether the selective sender has either a pending repair or an unsent fresh packet.
#[inline(always)]
pub const fn has_send_work(sender: &RoceGenerator, selective: &RoceSelectiveSenderState) -> bool {
    !selective.exhausted
        && !is_complete(sender, selective)
        && (selective.pending_repair_count > 0
            || selective.high_ord < total_packets(sender.pacer.mtu_bytes, sender.pacer.total_bytes))
}

/// Next ordinal to transmit: smallest pending repair (increasing order), else `high_ord`.
pub fn next_ordinal(sender: &RoceGenerator, selective: &RoceSelectiveSenderState) -> Option<u64> {
    if selective.exhausted || is_complete(sender, selective) {
        return None;
    }
    if selective.pending_repair_count > 0 {
        let start = if selective.repair_cursor < selective.una_ord {
            selective.una_ord
        } else {
            selective.repair_cursor
        };
        if let Some(found) =
            ring_find_first_set(&selective.pending_repairs, start, selective.high_ord)
        {
            return Some(found);
        }
        return ring_find_first_set(
            &selective.pending_repairs,
            selective.una_ord,
            selective.high_ord,
        );
    }
    let total_pkts = total_packets(sender.pacer.mtu_bytes, sender.pacer.total_bytes);
    if selective.high_ord < total_pkts {
        Some(selective.high_ord)
    } else {
        None
    }
}

/// Whether sending a fresh packet `high_ord` is blocked by `reorder_packets` (`MP_RANGE`)
/// or by the configured byte window.
#[inline(always)]
pub fn fresh_window_bound(sender: &RoceGenerator, selective: &RoceSelectiveSenderState) -> bool {
    let w = u64::from(selective.reorder_packets);
    if selective.high_ord - selective.una_ord >= w {
        return true;
    }
    crate::roce::window_bound(sender)
}

/// Whether the next send candidate is window-blocked (retransmissions bypass windows per UE §3.5.12.6).
#[inline(always)]
pub fn selective_window_bound(
    sender: &RoceGenerator,
    selective: &RoceSelectiveSenderState,
) -> bool {
    selective.pending_repair_count == 0
        && selective.high_ord < total_packets(sender.pacer.mtu_bytes, sender.pacer.total_bytes)
        && fresh_window_bound(sender, selective)
}

/// What a sender with selective recovery could do if it were its turn.
#[inline(always)]
pub(crate) fn need(sender: &RoceGenerator, selective: &RoceSelectiveSenderState) -> Need {
    if is_complete(sender, selective) {
        Need::Finished
    } else if selective.exhausted {
        Need::Exhausted
    } else if !has_send_work(sender, selective) || selective_window_bound(sender, selective) {
        Need::Rest
    } else {
        Need::Send
    }
}

/// Result of applying a selective ACK's reliability update (before pacer restart / DCQCN).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SelectiveAckUpdate {
    pub old_una_ord: u64,
    pub old_snd_una: u64,
    pub trigger_ord: u64,
    pub una_advanced: bool,
    pub superseded_deadline_ns: Option<u64>,
    pub armed_deadline_ns: Option<u64>,
}

/// Applies one selective ACK's cumulative and SACK evidence to the sender state.
/// Returns `Ok(None)` if the ACK header fails legality/range validation, or `Err(())`
/// on `now + rto_ns` or `timer_generation + 1` overflow.
pub fn apply_selective_ack(
    sender: &mut RoceGenerator,
    selective: &mut RoceSelectiveSenderState,
    header: RoceSelectiveAckHeader,
    now_ns: u64,
) -> Result<Option<SelectiveAckUpdate>, ()> {
    let mtu = sender.pacer.mtu_bytes;
    let total = sender.pacer.total_bytes;
    let total_pkts = total_packets(mtu, total);
    if header.acknowledgment > total
        || (header.acknowledgment != total && header.acknowledgment % mtu != 0)
    {
        return Ok(None);
    }
    let cack_ord = ord_of_frontier(mtu, total, header.acknowledgment);
    if cack_ord > total_pkts {
        return Ok(None);
    }
    let Some(trigger_ord) =
        decode_trigger_ord(cack_ord, header.trigger_offset, selective.reorder_packets)
    else {
        return Ok(None);
    };
    let Some(sack_base_ord) = cack_ord.checked_add(u64::from(header.sack_offset)) else {
        return Ok(None);
    };
    if !legal_ack_anchor(
        cack_ord,
        trigger_ord,
        sack_base_ord,
        selective.high_ord,
        selective.reorder_packets,
    ) {
        return Ok(None);
    }

    let old_una_ord = selective.una_ord;
    let old_snd_una = sender.snd_una;
    if selective.exhausted {
        return Ok(Some(SelectiveAckUpdate {
            old_una_ord,
            old_snd_una,
            trigger_ord,
            una_advanced: false,
            superseded_deadline_ns: None,
            armed_deadline_ns: None,
        }));
    }

    let outstanding_before = old_una_ord < selective.high_ord;
    if cack_ord > selective.una_ord {
        let _ = ring_clear_range(&mut selective.acked, selective.una_ord, cack_ord);
        let cleared_repairs =
            ring_clear_range(&mut selective.pending_repairs, selective.una_ord, cack_ord);
        selective.pending_repair_count -= cleared_repairs;
        selective.una_ord = cack_ord;
    }

    // Positive evidence from trigger_ord (OR only).
    if trigger_ord >= selective.una_ord && trigger_ord < selective.high_ord {
        let _ = ring_set(&mut selective.acked, trigger_ord);
        if ring_clear(&mut selective.pending_repairs, trigger_ord) {
            selective.pending_repair_count -= 1;
        }
    }

    // Positive evidence from 64-bit SACK bitmap (OR only; never infer loss from 0 bits).
    ring_or_sack(
        &mut selective.acked,
        &mut selective.pending_repairs,
        &mut selective.pending_repair_count,
        sack_base_ord,
        header.sack_bitmap,
        selective.una_ord,
        selective.high_ord,
    );

    // Advance cumulative frontier across newly contiguous acknowledged prefix.
    let new_una_ord =
        ring_close_prefix(&mut selective.acked, selective.una_ord, selective.high_ord);
    if new_una_ord > selective.una_ord {
        let cleared = ring_clear_range(
            &mut selective.pending_repairs,
            selective.una_ord,
            new_una_ord,
        );
        selective.pending_repair_count -= cleared;
        selective.una_ord = new_una_ord;
    }

    sender.snd_una = frontier_bytes(mtu, total, selective.una_ord);
    if selective.pending_repair_count == 0 || selective.repair_cursor < selective.una_ord {
        selective.repair_cursor = selective.una_ord;
    }

    let una_advanced = selective.una_ord > old_una_ord;
    let mut superseded_deadline_ns = None;
    let mut armed_deadline_ns = None;
    if una_advanced {
        selective.retry_count = 0;
        if outstanding_before {
            superseded_deadline_ns = Some(sender.rto_deadline_ns);
        }
        selective.timer_generation = selective.timer_generation.checked_add(1).ok_or(())?;
        if selective.una_ord < selective.high_ord {
            let deadline = now_ns.checked_add(sender.rto_ns).ok_or(())?;
            sender.rto_deadline_ns = deadline;
            selective.active_timer_generation = selective.timer_generation;
            armed_deadline_ns = Some(deadline);
        } else {
            sender.rto_deadline_ns = 0;
            selective.active_timer_generation = 0;
        }
    }

    Ok(Some(SelectiveAckUpdate {
        old_una_ord,
        old_snd_una,
        trigger_ord,
        una_advanced,
        superseded_deadline_ns,
        armed_deadline_ns,
    }))
}

/// Result of applying a targeted selective NACK's reliability update.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SelectiveNackUpdate {
    pub target_ord: u64,
    pub scheduled_repair: bool,
    pub exhausted_now: bool,
    pub superseded_deadline_ns: Option<u64>,
    pub armed_deadline_ns: Option<u64>,
}

/// Transitions the selective sender into terminal retry exhaustion.
pub fn exhaust_selective_sender(
    sender: &mut RoceGenerator,
    selective: &mut RoceSelectiveSenderState,
    cancel_active: bool,
) -> Result<Option<u64>, ()> {
    let mut i = 0_usize;
    while i < selective.pending_repairs.len() {
        selective.pending_repairs[i] = 0;
        i += 1;
    }
    selective.pending_repair_count = 0;
    selective.repair_cursor = selective.una_ord;
    let superseded = if cancel_active && selective.active_timer_generation != 0 {
        Some(sender.rto_deadline_ns)
    } else {
        None
    };
    selective.timer_generation = selective.timer_generation.checked_add(1).ok_or(())?;
    selective.active_timer_generation = 0;
    sender.rto_deadline_ns = 0;
    selective.exhausted = true;
    Ok(superseded)
}

/// A deadline beyond the clock stays pending past every admitted stop time.
/// Check both the power of two and the product before adding the interval.
fn selective_deadline(now: u64, base: u64, retries: u32) -> u64 {
    if retries >= 64 {
        return u64::MAX;
    }
    match base.checked_mul(1_u64 << retries) {
        Some(interval) => now.saturating_add(interval),
        None => u64::MAX,
    }
}

/// Applies one targeted selective NACK for `target_psn`.
/// Returns `Ok(None)` if `target_psn` is misaligned or beyond `bytes_emitted`,
/// or `Err(())` on generation overflow.
pub fn apply_selective_nack(
    sender: &mut RoceGenerator,
    selective: &mut RoceSelectiveSenderState,
    target_psn: u64,
    now_ns: u64,
) -> Result<Option<SelectiveNackUpdate>, ()> {
    let mtu = sender.pacer.mtu_bytes;
    let total = sender.pacer.total_bytes;
    if target_psn >= total || target_psn % mtu != 0 {
        return Ok(None);
    }
    let target_ord = target_psn / mtu;
    if target_ord >= selective.high_ord {
        return Ok(None);
    }
    if selective.exhausted || is_complete(sender, selective) {
        return Ok(Some(SelectiveNackUpdate {
            target_ord,
            scheduled_repair: false,
            exhausted_now: false,
            superseded_deadline_ns: None,
            armed_deadline_ns: None,
        }));
    }
    // Stale (already acknowledged) or already queued for repair: no state change.
    if target_ord < selective.una_ord
        || ring_test(&selective.acked, target_ord)
        || ring_test(&selective.pending_repairs, target_ord)
    {
        return Ok(Some(SelectiveNackUpdate {
            target_ord,
            scheduled_repair: false,
            exhausted_now: false,
            superseded_deadline_ns: None,
            armed_deadline_ns: None,
        }));
    }
    let _ = ring_set(&mut selective.pending_repairs, target_ord);
    selective.pending_repair_count += 1;
    if selective.pending_repair_count == 1 || target_ord < selective.repair_cursor {
        selective.repair_cursor = target_ord;
    }
    let superseded = if selective.active_timer_generation != 0 {
        Some(sender.rto_deadline_ns)
    } else {
        None
    };
    selective.timer_generation = selective.timer_generation.checked_add(1).ok_or(())?;
    let deadline = selective_deadline(now_ns, sender.rto_ns, selective.retry_count);
    sender.rto_deadline_ns = deadline;
    selective.active_timer_generation = selective.timer_generation;
    Ok(Some(SelectiveNackUpdate {
        target_ord,
        scheduled_repair: true,
        exhausted_now: false,
        superseded_deadline_ns: superseded,
        armed_deadline_ns: Some(deadline),
    }))
}

/// Checks whether a `RetransmissionTimeout` event matches the live generation-tagged QP timer.
#[inline(always)]
pub const fn live_selective_timeout(
    sender: &RoceGenerator,
    selective: &RoceSelectiveSenderState,
    token: PayloadId,
    now_ns: u64,
) -> bool {
    !selective.exhausted
        && selective.una_ord < selective.high_ord
        && selective.active_timer_generation != 0
        && selective.active_timer_generation == selective.timer_generation
        && sender.rto_deadline_ns == now_ns
        && sender.pacing_timer_payload.0 == token.0
}

/// Result of a live selective QP timeout expiry.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SelectiveTimeoutUpdate {
    pub exhausted_now: bool,
    pub armed_deadline_ns: Option<u64>,
}

/// Applies a live selective QP timeout expiry: either exhausts at `retry_limit`, or
/// queues all still-unacknowledged ordinals `[una_ord, high_ord) \ acked` in increasing
/// order and re-arms the generation-tagged timer.
pub fn apply_selective_timeout(
    sender: &mut RoceGenerator,
    selective: &mut RoceSelectiveSenderState,
    now_ns: u64,
) -> Result<SelectiveTimeoutUpdate, ()> {
    if selective.retry_count >= selective.retry_limit {
        let _ = exhaust_selective_sender(sender, selective, false)?;
        return Ok(SelectiveTimeoutUpdate {
            exhausted_now: true,
            armed_deadline_ns: None,
        });
    }
    selective.retry_count += 1;
    let count = ring_fill_unacked(
        &selective.acked,
        &mut selective.pending_repairs,
        selective.una_ord,
        selective.high_ord,
    );
    selective.pending_repair_count = count;
    selective.repair_cursor = selective.una_ord;
    selective.timer_generation = selective.timer_generation.checked_add(1).ok_or(())?;
    let deadline = selective_deadline(now_ns, sender.rto_ns, selective.retry_count);
    sender.rto_deadline_ns = deadline;
    selective.active_timer_generation = selective.timer_generation;
    Ok(SelectiveTimeoutUpdate {
        exhausted_now: false,
        armed_deadline_ns: Some(deadline),
    })
}

/* =========================================================================
 * Full-mode transition records (LeanGuard selective bridge)
 * ========================================================================= */

/// Sender transition kind for selective RoCE logs.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RoceSelectiveSenderKind {
    Tick = 0,
    Ack = 1,
    Nack = 2,
    Timeout = 3,
    /// The card of the host was free and it was the sender's turn: a packet left.
    Frame = 4,
}

impl RoceSelectiveSenderKind {
    pub const fn label(self) -> &'static str {
        match self {
            Self::Tick => "tick",
            Self::Ack => "ack",
            Self::Nack => "nack",
            Self::Timeout => "timeout",
            Self::Frame => "frame",
        }
    }
}

/// Receiver state projection recorded before and after a selective data arrival.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RoceSelectiveReceiverView {
    pub expected_ord: u64,
    pub expected_psn: u64,
    pub high_ord: u64,
    pub buffered_packets: u32,
}

impl RoceSelectiveReceiverView {
    pub fn of(receiver: &RoceSelectiveReceiverState) -> Self {
        Self {
            expected_ord: receiver.expected_ord,
            expected_psn: receiver.expected_psn,
            high_ord: receiver.high_ord,
            buffered_packets: bitmap_popcount(&receiver.received),
        }
    }
}

/// One selective receiver transition record (`roce_selective_receiver_transitions_csv`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RoceSelectiveReceiverRecord {
    pub key: EventKey,
    pub node: NodeId,
    pub flow: FlowId,
    pub total_bytes: u64,
    pub mtu_bytes: u64,
    pub reorder_packets: u32,
    pub ack_size_bytes: u64,
    pub packet_psn: u64,
    pub packet_bytes: u64,
    pub packet_sent_time_ns: u64,
    pub packet_retransmission: bool,
    pub packet_ce: bool,
    pub action: RoceSelectiveReceiverAction,
    pub frontier_advance: u64,
    pub feedback_payload: Option<PayloadId>,
    pub feedback_ack: Option<RoceSelectiveAckHeader>,
    pub before: RoceSelectiveReceiverView,
    pub after: RoceSelectiveReceiverView,
}

/// Sender state projection recorded before and after a selective sender transition.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RoceSelectiveSenderView {
    pub una_ord: u64,
    pub snd_una: u64,
    pub high_ord: u64,
    pub bytes_emitted: u64,
    pub packets_emitted: u64,
    pub acked_count: u32,
    pub pending_repair_count: u32,
    pub timer_generation: u64,
    pub active_timer_generation: u64,
    pub rto_deadline_ns: Option<u64>,
    pub retry_count: u32,
    pub exhausted: bool,
    pub pacer: RocePacerState,
    pub next_tick_ns: Option<u64>,
    pub status: GeneratorStatus,
    pub last_frame_ns: u64,
}

impl RoceSelectiveSenderView {
    pub fn of(
        generator: &FlowGeneratorState,
        sender: &RoceGenerator,
        selective: &RoceSelectiveSenderState,
    ) -> Self {
        let pacer = if selective.exhausted && !sender.pacer_armed {
            RocePacerState::Parked
        } else {
            RocePacerState::of(sender.pacer_armed, generator.next_emission.status)
        };
        let next_tick_ns = match pacer {
            RocePacerState::Armed | RocePacerState::Stopped => {
                Some(generator.next_emission.departure_time_ns)
            }
            _ => None,
        };
        Self {
            una_ord: selective.una_ord,
            snd_una: sender.snd_una,
            high_ord: selective.high_ord,
            bytes_emitted: generator.bytes_emitted,
            packets_emitted: generator.packets_emitted,
            acked_count: bitmap_popcount(&selective.acked),
            pending_repair_count: selective.pending_repair_count,
            timer_generation: selective.timer_generation,
            active_timer_generation: selective.active_timer_generation,
            rto_deadline_ns: (selective.active_timer_generation != 0)
                .then_some(sender.rto_deadline_ns),
            retry_count: selective.retry_count,
            exhausted: selective.exhausted,
            pacer,
            next_tick_ns,
            status: generator.next_emission.status,
            last_frame_ns: sender.pacer.first_pacing_time_ns,
        }
    }
}

/// One selective sender transition record (`roce_selective_sender_transitions_csv`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RoceSelectiveSenderRecord {
    pub key: EventKey,
    pub node: NodeId,
    pub flow: FlowId,
    pub kind: RoceSelectiveSenderKind,
    pub data_class: u8,
    pub mtu_bytes: u64,
    pub total_bytes: u64,
    pub reorder_packets: u32,
    pub retry_limit: u32,
    pub rto_ns: u64,
    pub window_bytes: u64,
    pub variable_window: bool,
    pub maximum_rate_bps: u64,
    pub initial_rate_bps: u64,
    pub congestion_control: RoceCongestionControl,
    /// The rate of the controller after the step.
    pub rate_bps: u64,
    pub input_ack: Option<RoceSelectiveAckHeader>,
    pub input_nack_psn: Option<u64>,
    pub input_ce_echo: Option<bool>,
    pub emitted: Option<RoceEmission>,
    /// When the frame has left the card.
    pub end_ns: Option<u64>,
    pub before: RoceSelectiveSenderView,
    pub after: RoceSelectiveSenderView,
}

/// One selective queue-pair reliability transition record.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RoceSelectiveTransitionRecord {
    Sender(RoceSelectiveSenderRecord),
    Receiver(RoceSelectiveReceiverRecord),
}

impl RoceSelectiveTransitionRecord {
    pub const fn key(&self) -> EventKey {
        match self {
            Self::Sender(record) => record.key,
            Self::Receiver(record) => record.key,
        }
    }

    pub const fn flow(&self) -> FlowId {
        match self {
            Self::Sender(record) => record.flow,
            Self::Receiver(record) => record.flow,
        }
    }
}
