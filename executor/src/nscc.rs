//! NSCC, the congestion control of Ultra Ethernet (R42).
//!
//! Follows Ultra Ethernet Specification 1.1 §3.6.13, as specified in `proofs/Proof/Nscc/Spec.lean`.
//! A sender keeps a window of bytes. Each ACK brings the ECN mark and the round trip of the packet
//! that it answers, and together they choose one of four reactions. A trimmed packet or a very long
//! delay sets the window once per round trip to the bytes that arrived.
//!
//! The sender and the receiver of selective recovery (`roce_selective`) stay as they are. This
//! module has the controller, what it reads from their steps, and its ACK.
//!
//! # Word sizes
//!
//! All products are exact. [`admits`] bounds them for a flow, once, before it runs:
//!
//! | Value | Largest | Word |
//! |---|---|---|
//! | `cwnd`, `max_wnd` | `2^32 - 1`, by the configuration | 64 |
//! | a time | `2^41 - 1` (36 minutes), [`MAX_TIME_NS`] | 64 |
//! | average delay | `2^57`; `80 * 2^57` in its update | 64 |
//! | `cwnd * (average + 4 * target)` | `7 * max_wnd * target`, at most `2^64 - 1` | 64 |
//! | `inc_bytes`, `fi * bytes`, `bytes * bdp` | `2^63 - 1`, by the bytes of the flow | 64 |
//! | `alpha * (target - delay)` | `2^64 - 1`, by the configuration | 64 |
//! | the same times the new bytes | `2^79` | 128 |

use crate::roce_selective::{
    RoceSelectiveAckHeader, RoceSelectiveReceiverAction, RoceSelectiveSenderState, bitmap_words,
    frontier_bytes, has_send_work, is_complete, ring_clear, ring_set, ring_test, sack_anchor,
    size_of_ord, total_packets,
};
use crate::scalar::card::Need;
use crate::{FlowId, RoceGenerator};

/// One in Q16.16.
const Q16: u64 = 65_536;

/// A delay below this one counts as no delay.
const NEAR_ZERO_NS: u64 = 1_000;

/// The simulated time of a run with NSCC ends here at the latest. The ACK has 41 bits for a time.
pub const MAX_TIME_NS: u64 = (1 << 41) - 1;

/// `qa_threshold` of a sender whose switches trim: no delay is longer.
pub const QA_OFF: u64 = u64::MAX;

/// The parameters of a flow and what follows from them (UE Table 3-97, §3.6.13.3).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NsccConfig {
    pub link_bps: u64,
    /// The size of a full packet.
    pub mtu_bytes: u64,
    /// The round trip of a full packet on the longest path without queues.
    pub base_rtt_ns: u64,
    pub target_ns: u64,
    /// [`QA_OFF`] if quick adapt needs a loss.
    pub qa_threshold_ns: u64,
    pub bdp_bytes: u64,
    /// `fi`, bytes times bytes of window for each new byte.
    pub fair_increase: u64,
    /// `alpha`, the same for each ns below the target, Q16.
    pub proportional_q16: u64,
    pub eta_bytes: u64,
}

/// What a sender keeps for NSCC (UE Table 3-98).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NsccState {
    pub cwnd: u64,
    /// It can be negative: the receiver counts in units of 256 bytes.
    pub inflight: i64,
    pub base_rtt_ns: u64,
    pub max_wnd: u64,
    /// Bytes that arrived since quick adapt last looked.
    pub achieved_bytes: u64,
    /// Bytes that arrived since the window was last adjusted.
    pub received_bytes: u64,
    /// Bytes in a row that saw no delay.
    pub fi_count: u64,
    /// `qa_endtime`; 0 before the first look.
    pub qa_end_ns: u64,
    pub bytes_to_ignore: u64,
    pub bytes_ignored: u64,
    /// The increase that waits to be applied, in bytes times bytes of window.
    pub inc_bytes: u64,
    pub last_adjust_ns: u64,
    pub last_dec_ns: u64,
    /// The average delay, Q16.
    pub avg_delay_q16: u64,
    /// What the receiver has counted, in units of 256 bytes.
    pub prev_rcvd_units: u64,
    pub trigger_qa: bool,
    pub increase_mode: bool,
}

/// Why a flow cannot have NSCC.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NsccRefusal {
    /// A parameter is out of range, or the largest window needs more than 32 bits.
    Config,
    /// The ACK cannot count the bytes or the packets of the flow.
    FlowSize,
    /// A product of the controller could need more than its word.
    Products,
}

/// `target_qdelay` if the scenario gives none.
pub const fn default_target_ns(base_rtt_ns: u64, trimming: bool) -> u64 {
    if trimming {
        3 * base_rtt_ns / 4
    } else {
        base_rtt_ns
    }
}

/// `qa_threshold` if the scenario gives none.
pub const fn default_qa_threshold_ns(base_rtt_ns: u64, trimming: bool) -> u64 {
    if trimming { QA_OFF } else { 4 * base_rtt_ns }
}

/// `max_wnd` for a round trip: `1.5 * linkspeed * base_rtt`, at least one packet.
pub const fn max_window(link_bps: u64, mtu_bytes: u64, rtt_ns: u64) -> u64 {
    // floor(3 * link * rtt / 16e9). The whole Gbit/s and the rest are apart, so 64 bits hold both.
    let whole = 3 * rtt_ns * (link_bps / 1_000_000_000);
    let rest = 3 * rtt_ns * (link_bps % 1_000_000_000) / 1_000_000_000;
    let window = (whole + rest) / 16;
    if window < mtu_bytes {
        mtu_bytes
    } else {
        window
    }
}

const MAX_U32: u64 = u32::MAX as u64;

impl NsccConfig {
    /// `None` if a parameter is out of range or the largest window needs more than 32 bits.
    pub const fn new(
        link_bps: u64,
        mtu_bytes: u64,
        base_rtt_ns: u64,
        target_ns: u64,
        qa_threshold_ns: u64,
    ) -> Option<Self> {
        if link_bps == 0
            || mtu_bytes == 0
            || mtu_bytes > MAX_U32
            || base_rtt_ns == 0
            || base_rtt_ns > MAX_U32
            || target_ns == 0
            || target_ns > MAX_U32
            || qa_threshold_ns == 0
        {
            return None;
        }
        if 3 * (link_bps as u128) * base_rtt_ns as u128 / 16_000_000_000 > MAX_U32 as u128 {
            return None;
        }
        let bdp = link_bps as u128 * base_rtt_ns as u128 / 8_000_000_000;
        let product = mtu_bytes as u128 * bdp;
        Some(Self {
            link_bps,
            mtu_bytes,
            base_rtt_ns,
            target_ns,
            qa_threshold_ns,
            bdp_bytes: bdp as u64,
            fair_increase: (product / 30_000) as u64,
            proportional_q16: (Q16 as u128 * product / 450_000_000) as u64,
            eta_bytes: (product / 1_000_000) as u64,
        })
    }
}

/// Whether the ACK and the words of the controller hold a flow of `total_bytes`.
pub const fn admits(config: &NsccConfig, total_bytes: u64) -> Result<(), NsccRefusal> {
    let units = total_bytes.div_ceil(256);
    if units > MAX_U32 || total_bytes.div_ceil(config.mtu_bytes) > MAX_U32 {
        return Err(NsccRefusal::FlowSize);
    }
    let bytes = 256 * units as u128;
    let most = i64::MAX as u128;
    // The most that one new byte adds to `inc_bytes` without a mark, and to the window.
    let slope = config.proportional_q16 as u128 * config.target_ns as u128;
    let window = max_window(config.link_bps, config.mtu_bytes, config.base_rtt_ns);
    if slope > u64::MAX as u128
        || (slope / Q16 as u128 + 1) * bytes > most
        || config.fair_increase as u128 * bytes > most
        || config.bdp_bytes as u128 * bytes > most
        || 7 * window as u128 * config.target_ns as u128 > u64::MAX as u128
    {
        return Err(NsccRefusal::Products);
    }
    Ok(())
}

impl NsccState {
    /// The controller of a flow, or of a later stage of a collective, that starts at `start_ns`.
    pub const fn new(config: &NsccConfig, start_ns: u64) -> Self {
        let window = max_window(config.link_bps, config.mtu_bytes, config.base_rtt_ns);
        Self {
            cwnd: window,
            inflight: 0,
            base_rtt_ns: config.base_rtt_ns,
            max_wnd: window,
            achieved_bytes: 0,
            received_bytes: 0,
            fi_count: 0,
            qa_end_ns: 0,
            bytes_to_ignore: 0,
            bytes_ignored: 0,
            inc_bytes: 0,
            last_adjust_ns: start_ns,
            last_dec_ns: start_ns,
            avg_delay_q16: 0,
            prev_rcvd_units: 0,
            trigger_qa: false,
            increase_mode: false,
        }
    }
}

/// `calculate_rtt`: the round trip of the answered packet, if it is clear which copy was answered.
/// `resends` says how often the packet was sent again (2 for more than once), `None` that it was
/// acknowledged before. `sent_ns` is when the answered copy left, plus the service time.
pub const fn round_trip(
    resends: Option<u8>,
    retransmission: bool,
    now_ns: u64,
    sent_ns: u64,
) -> Option<u64> {
    match resends {
        Some(count) if count == retransmission as u8 => Some(now_ns.saturating_sub(sent_ns)),
        _ => None,
    }
}

/* The parts of the steps (UE §3.6.13.6), each a function of the specification */

/// `newly_rcvd_bytes`. An ACK that comes late says nothing new.
#[inline(always)]
const fn newly_received(rcvd_units: u64, prev_rcvd_units: u64) -> u64 {
    rcvd_units.saturating_sub(prev_rcvd_units) * 256
}

/// `update_base_rtt`. It does not touch `cwnd`.
#[inline(always)]
const fn update_base_rtt(config: &NsccConfig, state: &mut NsccState, rtt_ns: u64) {
    if rtt_ns < state.base_rtt_ns {
        state.base_rtt_ns = rtt_ns;
        state.max_wnd = max_window(config.link_bps, config.mtu_bytes, rtt_ns);
    }
}

/// `update_delay`: a sample has the weight 1/80.
#[inline(always)]
const fn update_delay(state: &mut NsccState, delay_ns: u64) {
    state.avg_delay_q16 = (79 * state.avg_delay_q16 + Q16 * delay_ns) / 80;
}

/// `fast_increase`.
#[inline(always)]
fn fast_increase(config: &NsccConfig, state: &mut NsccState, newly: u64, delay_ns: u64) {
    if delay_ns >= NEAR_ZERO_NS {
        state.fi_count = 0;
        state.increase_mode = false;
        return;
    }
    state.fi_count += newly;
    if state.fi_count > state.cwnd || state.increase_mode {
        // `fi_scale = 0.25 * scaling_a = BDP / 600000`
        state.cwnd = (state.cwnd + newly * config.bdp_bytes / 600_000).min(state.max_wnd);
        state.increase_mode = true;
    }
}

/// `proportional_increase`: no mark, and the delay is below the target.
#[inline(always)]
fn proportional_increase(config: &NsccConfig, state: &mut NsccState, newly: u64, delay_ns: u64) {
    fast_increase(config, state, newly, delay_ns);
    if !state.increase_mode {
        let slope = config.proportional_q16 * (config.target_ns - delay_ns);
        state.inc_bytes += (slope as u128 * newly as u128 / Q16 as u128) as u64;
    }
}

/// `fair_increase`: no mark, and the delay is at the target or above.
#[inline(always)]
const fn fair_increase(config: &NsccConfig, state: &mut NsccState, newly: u64) {
    state.inc_bytes += config.fair_increase * newly;
}

/// `cwnd * max(1 - gamma * (average - target) / average, max_md_jump)`, `gamma = 4/5`. The first
/// factor is `(average + 4 * target) / (5 * average)`, and at most a half if `3 * average` is at
/// least `8 * target`.
#[inline(always)]
const fn decreased(cwnd: u64, average_ns: u64, target_ns: u64) -> u64 {
    if 3 * average_ns >= 8 * target_ns {
        cwnd / 2
    } else {
        cwnd * (average_ns + 4 * target_ns) / (5 * average_ns)
    }
}

/// `multiplicative_decrease`: a mark, and the delay is at the target or above.
#[inline(always)]
fn multiplicative_decrease(config: &NsccConfig, state: &mut NsccState, now_ns: u64) {
    state.increase_mode = false;
    state.fi_count = 0;
    let average_ns = state.avg_delay_q16 / Q16;
    if average_ns > config.target_ns && now_ns.saturating_sub(state.last_dec_ns) > state.base_rtt_ns
    {
        state.cwnd = decreased(state.cwnd, average_ns, config.target_ns).max(config.mtu_bytes);
        state.last_dec_ns = now_ns;
    }
}

/// The first condition of `quick_adapt`: this packet was on its way when the window was set.
#[inline(always)]
const fn was_on_its_way(state: &NsccState, marked: bool) -> bool {
    marked && state.bytes_ignored < state.bytes_to_ignore
}

/// Whether `quick_adapt` sets the window: it has a reason, and less than an eighth of the largest
/// window has arrived (`qa_gate = 3`). The first look only starts the first interval.
#[inline(always)]
const fn adapts(config: &NsccConfig, state: &NsccState, loss: bool, delay_ns: u64) -> bool {
    state.qa_end_ns != 0
        && state.achieved_bytes < state.max_wnd / 8
        && (state.trigger_qa || loss || delay_ns > config.qa_threshold_ns)
}

/// The window becomes what has arrived.
#[inline(always)]
fn set_to_achieved(config: &NsccConfig, state: &mut NsccState) {
    state.cwnd = state.achieved_bytes.max(config.mtu_bytes);
    // `bytes_to_ignore` is unsigned.
    state.bytes_to_ignore = if state.inflight > 0 {
        state.inflight as u64
    } else {
        0
    };
    state.bytes_ignored = 0;
    state.trigger_qa = false;
    state.inc_bytes = 0;
    state.received_bytes = 0;
}

/// `quick_adapt`: whether the window was set, or this packet was on its way when it was set.
/// Then the step ends.
#[inline(always)]
fn quick_adapt(
    config: &NsccConfig,
    state: &mut NsccState,
    now_ns: u64,
    loss: bool,
    marked: bool,
    delay_ns: u64,
) -> bool {
    let on_its_way = was_on_its_way(state, marked);
    if on_its_way {
        state.inc_bytes = 0;
        state.received_bytes = 0;
        return true;
    }
    if now_ns < state.qa_end_ns {
        return false;
    }
    let adapt = adapts(config, state, loss, delay_ns);
    if adapt {
        set_to_achieved(config, state);
    }
    state.achieved_bytes = 0;
    state.qa_end_ns = now_ns + state.base_rtt_ns + config.target_ns;
    adapt
}

/// `fulfill_adjustment`. If a base round trip has passed since the last time, `eta` is added.
#[inline(always)]
fn fulfill(config: &NsccConfig, state: &mut NsccState, now_ns: u64, late: bool) {
    let mut cwnd = state.cwnd + state.inc_bytes / state.cwnd;
    if late {
        cwnd += config.eta_bytes;
        state.last_adjust_ns = now_ns;
    }
    state.cwnd = cwnd.min(state.max_wnd);
    state.inc_bytes = 0;
    state.received_bytes = 0;
}

/// `fulfill_adjustment`, if it is time: a base round trip has passed, or eight packets.
#[inline(always)]
fn fulfill_due(config: &NsccConfig, state: &mut NsccState, now_ns: u64) {
    let late = now_ns.saturating_sub(state.last_adjust_ns) >= config.base_rtt_ns;
    if late || state.received_bytes > 8 * config.mtu_bytes {
        fulfill(config, state, now_ns, late);
    }
}

/// The window after packets of `bytes` were lost.
#[inline(always)]
fn less(config: &NsccConfig, cwnd: u64, bytes: u64) -> u64 {
    cwnd.saturating_sub(bytes).max(config.mtu_bytes)
}

/* The steps of the sender (UE §3.6.13.5) */

/// `NSCC.OnACK`. `rcvd_units` is what the receiver has counted, `marked` the echo of the ECN mark.
pub fn on_ack(
    config: &NsccConfig,
    state: &mut NsccState,
    now_ns: u64,
    rcvd_units: u64,
    marked: bool,
    round_trip_ns: Option<u64>,
) {
    let newly = newly_received(rcvd_units, state.prev_rcvd_units);
    state.prev_rcvd_units = state.prev_rcvd_units.max(rcvd_units);
    state.inflight -= newly as i64;
    state.bytes_ignored += newly;
    state.received_bytes += newly;
    state.achieved_bytes += newly;
    let Some(rtt_ns) = round_trip_ns else {
        return;
    };
    update_base_rtt(config, state, rtt_ns);
    let delay_ns = rtt_ns - state.base_rtt_ns;
    update_delay(state, delay_ns);
    if quick_adapt(config, state, now_ns, false, marked, delay_ns) {
        return;
    }
    react(config, state, now_ns, newly, marked, delay_ns);
    fulfill_due(config, state, now_ns);
}

/// One of the four cases (UE p. 484).
#[inline(always)]
fn react(
    config: &NsccConfig,
    state: &mut NsccState,
    now_ns: u64,
    newly: u64,
    marked: bool,
    delay_ns: u64,
) {
    if delay_ns >= config.target_ns {
        if marked {
            multiplicative_decrease(config, state, now_ns);
        } else {
            fair_increase(config, state, newly);
        }
    } else if !marked {
        proportional_increase(config, state, newly, delay_ns);
    }
}

/// `NSCC.OnNACK` for a trimmed packet of `bytes`. Its delay counts as the configured round trip.
pub fn on_nack(
    config: &NsccConfig,
    state: &mut NsccState,
    now_ns: u64,
    bytes: u64,
    round_trip_ns: Option<u64>,
) {
    // First of all: quick adapt reads it.
    state.inflight -= bytes as i64;
    if let Some(rtt_ns) = round_trip_ns {
        update_base_rtt(config, state, rtt_ns);
    }
    update_delay(state, config.base_rtt_ns);
    state.bytes_ignored += bytes;
    state.trigger_qa = true;
    if !quick_adapt(config, state, now_ns, true, true, 0) {
        state.cwnd = less(config, state.cwnd, bytes);
    }
}

/// `NSCC.OnInferredLoss` for packets of `bytes` in all.
pub fn on_inferred_loss(config: &NsccConfig, state: &mut NsccState, bytes: u64) {
    state.cwnd = less(config, state.cwnd, bytes);
    state.bytes_ignored += bytes;
    state.inflight -= bytes as i64;
}

/// `NSCC.OnSend`, for new packets and retransmissions.
pub fn on_send(state: &mut NsccState, bytes: u64) {
    state.inflight += bytes as i64;
}

/// Packets of `bytes` in all were taken for lost and are acknowledged before they were sent again.
pub fn on_unmark(state: &mut NsccState, bytes: u64) {
    state.inflight += bytes as i64;
}

/// `NSCC.CanSend`. It asks for the room of a full packet, also if the next one is shorter.
pub const fn can_send(config: &NsccConfig, state: &NsccState) -> bool {
    state.inflight + config.mtu_bytes as i64 <= state.cwnd as i64
}

/* The receiver and its ACK */

/// The bytes that the receiver has counted, after a packet of `bytes`.
pub const fn count_received(
    rcvd_bytes: u64,
    bytes: u64,
    action: RoceSelectiveReceiverAction,
) -> u64 {
    match action {
        RoceSelectiveReceiverAction::Ack | RoceSelectiveReceiverAction::OutOfOrderAck => {
            rcvd_bytes + bytes
        }
        RoceSelectiveReceiverAction::DuplicateAck
        | RoceSelectiveReceiverAction::OutOfWindowDrop
        | RoceSelectiveReceiverAction::OldDuplicateDrop => rcvd_bytes,
    }
}

/// `Rcvd_Bytes` of the ACK, in units of 256 bytes.
pub const fn rcvd_units(rcvd_bytes: u64) -> u64 {
    rcvd_bytes.div_ceil(256)
}

/// The ACK of a queue pair with NSCC: a selective ACK, the bytes that the receiver has counted, and
/// a time. Packets are named by their ordinals.
///
/// `stamp` holds the time (bits `0..41`), whether the ACK has left its host (bit `41`), the ECN echo
/// (bit `42`), whether the answered packet was a retransmission (bit `43`) and the ordinal of that
/// packet minus `expected_ord` (bits `48..64`, signed: the reorder window is at most 32640). The
/// time is that between the departure of the answered packet and its arrival, until the ACK leaves.
/// Then it becomes the departure of the packet plus the service time, all that the sender needs.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RoceNsccAckHeader {
    pub sack_bitmap: u64,
    /// The first packet that has not arrived.
    pub expected_ord: u32,
    pub rcvd_units: u32,
    pub stamp: u64,
}

// Factors, not masks: the compiler makes the shifts, and the proof stays linear.
const STAMP_DEPARTED: u64 = 1 << 41;
const STAMP_CE: u64 = 1 << 42;
const STAMP_RETRANSMISSION: u64 = 1 << 43;
/// Bits `44..48` are zero.
const STAMP_UNUSED: u64 = 1 << 44;
const STAMP_TRIGGER: u64 = 1 << 48;

impl RoceNsccAckHeader {
    /// The ACK that waits in its host. `reply` is the answer of selective recovery, whose first
    /// missing packet is `expected_ord`, and `on_way_ns` the time from the departure of the data
    /// packet to its arrival.
    pub const fn new(
        reply: &RoceSelectiveAckHeader,
        expected_ord: u64,
        rcvd_bytes: u64,
        on_way_ns: u64,
        retransmission: bool,
    ) -> Self {
        let trigger = reply.trigger_offset as i16 as u16 as u64;
        Self {
            sack_bitmap: reply.sack_bitmap,
            expected_ord: expected_ord as u32,
            rcvd_units: rcvd_units(rcvd_bytes) as u32,
            stamp: trigger * STAMP_TRIGGER
                + retransmission as u64 * STAMP_RETRANSMISSION
                + reply.ce_echo as u64 * STAMP_CE
                + on_way_ns % STAMP_DEPARTED,
        }
    }

    /// The ACK leaves its host. `None` if it has left before, or if the time does not fit.
    pub const fn depart(self, now_ns: u64) -> Option<Self> {
        let on_way_ns = self.time_ns();
        if self.departed() || now_ns < on_way_ns || now_ns - on_way_ns > MAX_TIME_NS {
            return None;
        }
        Some(Self {
            stamp: self.stamp - on_way_ns + (now_ns - on_way_ns) + STAMP_DEPARTED,
            ..self
        })
    }

    /// Whether the unused bits are zero.
    pub const fn valid(self) -> bool {
        self.stamp % STAMP_TRIGGER < STAMP_UNUSED
    }

    pub const fn time_ns(self) -> u64 {
        self.stamp % STAMP_DEPARTED
    }

    pub const fn departed(self) -> bool {
        self.stamp / STAMP_DEPARTED % 2 == 1
    }

    pub const fn ce_echo(self) -> bool {
        self.stamp / STAMP_CE % 2 == 1
    }

    pub const fn retransmission(self) -> bool {
        self.stamp / STAMP_RETRANSMISSION % 2 == 1
    }

    pub const fn trigger_offset(self) -> i32 {
        (self.stamp / STAMP_TRIGGER) as u16 as i16 as i32
    }

    /// The packet that this ACK answers.
    pub const fn trigger_ord(self) -> u64 {
        let offset = self.trigger_offset();
        if offset >= 0 {
            self.expected_ord as u64 + offset as u64
        } else {
            (self.expected_ord as u64).saturating_sub(-(offset as i64) as u64)
        }
    }

    /// The selective ACK that recovery reads.
    pub const fn selective(self, mtu_bytes: u64, total_bytes: u64) -> RoceSelectiveAckHeader {
        let expected_ord = self.expected_ord as u64;
        RoceSelectiveAckHeader {
            acknowledgment: frontier_bytes(mtu_bytes, total_bytes, expected_ord),
            sack_bitmap: self.sack_bitmap,
            trigger_offset: self.trigger_offset(),
            sack_offset: (sack_anchor(expected_ord, self.trigger_ord()) - expected_ord) as u16,
            ce_echo: self.ce_echo(),
        }
    }
}

/* The sender beside selective recovery */

/// NSCC of one queue pair, beside its [`RoceSelectiveSenderState`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NsccSender {
    pub flow: FlowId,
    pub config: NsccConfig,
    pub state: NsccState,
    /// Packets on their way that were sent again, as a ring of ordinals like `acked`.
    pub resent: Box<[u64]>,
    /// Those of them that were sent again more than once.
    pub resent_often: Box<[u64]>,
}

/// What the controller needs from the time before an ACK.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BeforeAck {
    /// [`waiting_bytes`].
    pub waiting_bytes: u64,
    /// How often the answered packet was sent again; `None` if it was acknowledged before.
    pub resends: Option<u8>,
}

/// The bytes of all packets that wait to be sent again.
pub fn waiting_bytes(
    mtu_bytes: u64,
    total_bytes: u64,
    selective: &RoceSelectiveSenderState,
) -> u64 {
    let count = selective.pending_repair_count as u64;
    if count == 0 {
        return 0;
    }
    let packets = total_packets(mtu_bytes, total_bytes);
    if selective.high_ord == packets && ring_test(&selective.pending_repairs, packets - 1) {
        // The last packet can be short.
        (count - 1) * mtu_bytes + size_of_ord(mtu_bytes, total_bytes, packets - 1)
    } else {
        count * mtu_bytes
    }
}

impl NsccSender {
    pub fn new(flow: FlowId, config: NsccConfig, start_ns: u64, reorder_packets: u32) -> Self {
        let words = bitmap_words(reorder_packets);
        Self {
            flow,
            config,
            state: NsccState::new(&config, start_ns),
            resent: vec![0; words].into_boxed_slice(),
            resent_often: vec![0; words].into_boxed_slice(),
        }
    }

    /// How often a packet on its way was sent again: 0, 1, or 2 for more than once.
    pub fn resends(&self, ord: u64) -> u8 {
        if !ring_test(&self.resent, ord) {
            0
        } else if !ring_test(&self.resent_often, ord) {
            1
        } else {
            2
        }
    }

    /// Packet `ord` leaves the host.
    pub fn frame(&mut self, ord: u64, bytes: u64, retransmission: bool) {
        if !retransmission {
            // The place in the ring can have the bits of an older packet.
            let _ = ring_clear(&mut self.resent, ord);
            let _ = ring_clear(&mut self.resent_often, ord);
        } else if !ring_set(&mut self.resent, ord) {
            let _ = ring_set(&mut self.resent_often, ord);
        }
        on_send(&mut self.state, bytes);
    }

    /// How often the packet that an ACK answers was sent again; `None` if it is not on its way.
    pub fn answered(&self, selective: &RoceSelectiveSenderState, ord: u64) -> Option<u8> {
        if ord < selective.una_ord || ord >= selective.high_ord {
            return None;
        }
        if ring_test(&selective.acked, ord) {
            return None;
        }
        Some(self.resends(ord))
    }

    /// To be read before selective recovery applies the ACK.
    pub fn before_ack(
        &self,
        total_bytes: u64,
        selective: &RoceSelectiveSenderState,
        header: RoceNsccAckHeader,
    ) -> BeforeAck {
        BeforeAck {
            waiting_bytes: waiting_bytes(self.config.mtu_bytes, total_bytes, selective),
            resends: self.answered(selective, header.trigger_ord()),
        }
    }

    /// Selective recovery has applied the ACK. A pair that has given up ignores it.
    pub fn ack(
        &mut self,
        total_bytes: u64,
        selective: &RoceSelectiveSenderState,
        before: BeforeAck,
        header: RoceNsccAckHeader,
        now_ns: u64,
    ) {
        if selective.exhausted {
            return;
        }
        let waiting = waiting_bytes(self.config.mtu_bytes, total_bytes, selective);
        on_unmark(&mut self.state, before.waiting_bytes - waiting);
        let round_trip_ns = round_trip(
            before.resends,
            header.retransmission(),
            now_ns,
            header.time_ns(),
        );
        on_ack(
            &self.config,
            &mut self.state,
            now_ns,
            header.rcvd_units as u64,
            header.ce_echo(),
            round_trip_ns,
        );
    }

    /// Selective recovery has queued packet `ord` again because of a NACK. The NACK returns the send
    /// time of the trimmed packet and whether that was a retransmission.
    pub fn nack(
        &mut self,
        total_bytes: u64,
        ord: u64,
        sent_ns: u64,
        retransmission: bool,
        now_ns: u64,
    ) {
        let round_trip_ns = round_trip(Some(self.resends(ord)), retransmission, now_ns, sent_ns);
        let bytes = size_of_ord(self.config.mtu_bytes, total_bytes, ord);
        on_nack(&self.config, &mut self.state, now_ns, bytes, round_trip_ns);
    }

    /// Selective recovery has applied a live timeout. `waiting_before` is [`waiting_bytes`] before
    /// it. Each packet that it has newly queued is an inferred loss.
    pub fn timeout(
        &mut self,
        total_bytes: u64,
        selective: &RoceSelectiveSenderState,
        waiting_before: u64,
    ) {
        // A pair that gives up has no packet that waits, so the difference is not positive.
        let waiting = waiting_bytes(self.config.mtu_bytes, total_bytes, selective);
        on_inferred_loss(
            &self.config,
            &mut self.state,
            waiting.saturating_sub(waiting_before),
        );
    }
}

/// What a sender with NSCC could do if it were its turn. The congestion window holds back
/// retransmissions too, the reorder window new packets only.
pub(crate) fn need(
    sender: &RoceGenerator,
    selective: &RoceSelectiveSenderState,
    controller: &NsccSender,
) -> Need {
    if is_complete(sender, selective) {
        Need::Finished
    } else if selective.exhausted {
        Need::Exhausted
    } else if !has_send_work(sender, selective)
        || !can_send(&controller.config, &controller.state)
        || (selective.pending_repair_count == 0
            && selective.high_ord - selective.una_ord >= selective.reorder_packets as u64)
    {
        Need::Rest
    } else {
        Need::Send
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{DcqcnController, PayloadId, RoceCongestionControl, RocePacer};

    /// Five packets of 4000 bytes, a reorder window of 3 packets, packets 0 to 2 on their way.
    fn sender() -> (RoceGenerator, RoceSelectiveSenderState, NsccSender) {
        let config = NsccConfig::new(100_000_000_000, 4_000, 12_000, 9_000, QA_OFF).unwrap();
        let generator = RoceGenerator {
            pacer: RocePacer {
                first_pacing_time_ns: 0,
                pacing_interval_ns: 1,
                mtu_bytes: 4_000,
                total_bytes: 20_000,
            },
            controller: DcqcnController::fixed_rate(config.link_bps),
            pacing_timer_payload: PayloadId(0),
            next_psn: 12_000,
            snd_una: 0,
            rto_deadline_ns: 0,
            rto_ns: 1,
            window_bytes: 0,
            pacer_armed: false,
            variable_window: false,
            congestion_control: RoceCongestionControl::None,
        };
        let mut selective = RoceSelectiveSenderState::new(FlowId(0), 3, 7);
        selective.high_ord = 3;
        (
            generator,
            selective,
            NsccSender::new(FlowId(0), config, 0, 3),
        )
    }

    #[test]
    fn a_new_packet_needs_both_windows() {
        let (generator, mut selective, mut nscc) = sender();
        assert_eq!(need(&generator, &selective, &nscc), Need::Rest);
        selective.una_ord = 1;
        assert_eq!(need(&generator, &selective, &nscc), Need::Send);
        nscc.state.inflight = 221_001;
        assert_eq!(need(&generator, &selective, &nscc), Need::Rest);
    }

    #[test]
    fn a_retransmission_needs_the_congestion_window_only() {
        let (generator, mut selective, mut nscc) = sender();
        let _ = ring_set(&mut selective.pending_repairs, 1);
        selective.pending_repair_count = 1;
        nscc.state.inflight = 221_000;
        assert_eq!(need(&generator, &selective, &nscc), Need::Send);
        nscc.state.inflight = 221_001;
        assert_eq!(need(&generator, &selective, &nscc), Need::Rest);
    }

    #[test]
    fn a_sender_at_its_end_needs_nothing() {
        let (generator, mut selective, nscc) = sender();
        selective.high_ord = 5;
        selective.una_ord = 3;
        assert_eq!(need(&generator, &selective, &nscc), Need::Rest);
        selective.exhausted = true;
        assert_eq!(need(&generator, &selective, &nscc), Need::Exhausted);
        selective.una_ord = 5;
        assert_eq!(need(&generator, &selective, &nscc), Need::Finished);
    }
}
