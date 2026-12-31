//! Falcon: reliable delivery with selective repair, two Swift windows and Protective Load
//! Balancing (R45).
//!
//! Follows the Falcon Networking Transport Protocol Specification 1.2.0 (8 November 2026), as
//! specified in `proofs/Proof/Falcon/Spec.lean`. This file has the rules of the two ends of one
//! connection: what the receiver keeps and answers, what the sender may send, what it takes for
//! lost, and when it looks again. The packets of a window are in `crate::falcon_window`, the
//! congestion control is in `crate::falcon_cc`.
//!
//! Each function reads and writes the state of its own end only. A packet carries the rest.

// Aeneas has no model of `?` on an `Option` or of ranges.
#![allow(clippy::question_mark, clippy::manual_range_contains)]

use crate::falcon_cc::{FalconPlbEvent, FalconReplyEvent, on_repeat, on_reply_event, plb_event};
use crate::falcon_window::{
    FalconWindow, NOT_IN_FLIGHT, acknowledge_below, acknowledge_bits, earliest_departure,
    earliest_departure_below, lose_packet, lowest_waiting, new_window, next_departed, place_of,
    send_again, send_first,
};
use crate::roce_selective::{
    ring_close_prefix, ring_extract_sack, ring_set, ring_test, total_packets,
};
use crate::scalar::card::Need;
use crate::swift::{
    SWIFT_MAX_RX_PACKETS, SWIFT_MAX_TIME_NS, SWIFT_Q16, SwiftScaleTable, ack_meta_departed,
    ack_meta_level, ack_meta_time, ack_meta_valid, allowed_packets, div_ceil_u128, ema_update_u64,
    ema_update_u128, pack_ack_meta, packet_size, quantize_pool_u128, rx_service_ns,
};
use crate::{PayloadId, SwiftAckHeader, SwiftGenerator, SwiftRxReservation};

/// Packets in the largest window of a sender.
pub const FALCON_MAX_TX_WINDOW: u32 = 1024;
/// Packets in the largest window of a receiver (Falcon §9).
pub const FALCON_MAX_RX_WINDOW: u32 = 512;
/// Packets that the bitmap of an extended ACK covers (Falcon §7.7).
pub const FALCON_BITMAP_PACKETS: u64 = 128;
/// Bytes of an ACK, an extended ACK and a NACK in Falcon (Figures 22, 23 and 24).
pub const FALCON_ACK_BYTES: u64 = 32;
pub const FALCON_EXTENDED_ACK_BYTES: u64 = 72;
pub const FALCON_NACK_BYTES: u64 = 40;
/// Bytes of Ethernet, IPv6 and UDP around them.
pub const FALCON_LOWER_LAYER_BYTES: u64 = 62;
/// The last packet of a full receive buffer leaves within this time. So no time overflows.
pub const FALCON_MAX_RX_TIME_NS: u64 = 1 << 62;

/* =========================================================================
 * Parameters
 * ========================================================================= */

/// How the sender finds lost packets (Falcon §9).
#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum FalconRecovery {
    /// By the distance in the bitmap, and by the notice of a drop outside the window (OWN).
    Distance = 0,
    /// By time (RACK), with a tail loss probe (TLP).
    RackTlp = 1,
}

/// The parameters of a flow beside those of Swift, which are in its [`SwiftGenerator`].
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct FalconConfig {
    /// The first windows, Q16.16.
    pub first_fcwnd_q16: u64,
    pub first_ncwnd_q16: u64,
    pub recovery: FalconRecovery,
    /// Out-of-order Distance Threshold.
    pub ooo_threshold: u32,
    /// `reordering_window_rtt_factor` and `tlp_pto_rtt_factor`, Q16.16.
    pub rack_factor_q16: u32,
    pub tlp_factor_q16: u32,
    /// `min_tlp_pto`.
    pub min_tlp_ns: u64,
    /// Packets in the windows of the two ends.
    pub tx_window: u32,
    pub rx_window: u32,
    /// ACK Request Fcwnd Threshold, Q16.16.
    pub ar_threshold_q16: u64,
    /// With `n`, each `2^n`-th packet asks for an ACK.
    pub ar_rate: u32,
    /// ACK Coalescing Timeout.
    pub ack_timeout_ns: u64,
    pub max_timeouts: u32,
    pub max_early: u32,
    /// The receive buffer.
    pub rx_packets: u64,
    pub rx_bytes: u64,
    pub rx_service_bps: u64,
}

impl FalconConfig {
    /// The default values of the specification (its points 31 and 33).
    pub const fn default_for(mtu_bytes: u64) -> Self {
        Self {
            first_fcwnd_q16: 32 * SWIFT_Q16,
            first_ncwnd_q16: 64 * SWIFT_Q16,
            recovery: FalconRecovery::RackTlp,
            ooo_threshold: 2,
            rack_factor_q16: 16_384,
            tlp_factor_q16: 131_072,
            min_tlp_ns: 50_000,
            tx_window: 512,
            rx_window: 512,
            ar_threshold_q16: 2 * SWIFT_Q16,
            ar_rate: 4,
            ack_timeout_ns: 8_000,
            max_timeouts: u32::MAX,
            max_early: u32::MAX,
            rx_packets: 64,
            rx_bytes: 64 * mtu_bytes,
            rx_service_bps: 100_000_000_000,
        }
    }
}

/// The first parameter that is out of its range.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FalconLimit {
    MinRto,
    Packets,
    FirstFcwnd,
    FirstNcwnd,
    OooThreshold,
    RackFactor,
    TlpFactor,
    MinTlp,
    TxWindow,
    RxWindow,
    ArThreshold,
    ArRate,
    AckTimeout,
    MaxTimeouts,
    MaxEarly,
    RxPackets,
    RxBytes,
    RxService,
    RxTime,
}

/// The ranges of the parameters. Those of Swift in `control` are the ones of
/// `validate::swift::validate_sender_config`. `RxTime` is no rule of the specification: it refuses
/// a receive buffer that takes a century to empty.
pub fn check_config(control: &SwiftGenerator, config: &FalconConfig) -> Result<(), FalconLimit> {
    let most_q16 = control.max_cwnd_packets * SWIFT_Q16;
    if control.min_rto_ns == 0 {
        return Err(FalconLimit::MinRto);
    }
    if total_packets(control.mtu_bytes, control.total_bytes) > u32::MAX as u64 {
        return Err(FalconLimit::Packets);
    }
    if config.first_fcwnd_q16 < control.min_cwnd_q16 || config.first_fcwnd_q16 > most_q16 {
        return Err(FalconLimit::FirstFcwnd);
    }
    if config.first_ncwnd_q16 < SWIFT_Q16 || config.first_ncwnd_q16 > most_q16 {
        return Err(FalconLimit::FirstNcwnd);
    }
    if config.ooo_threshold as u64 >= FALCON_BITMAP_PACKETS {
        return Err(FalconLimit::OooThreshold);
    }
    if config.rack_factor_q16 == 0 {
        return Err(FalconLimit::RackFactor);
    }
    if config.tlp_factor_q16 == 0 {
        return Err(FalconLimit::TlpFactor);
    }
    if config.min_tlp_ns == 0 {
        return Err(FalconLimit::MinTlp);
    }
    if config.tx_window == 0 || config.tx_window > FALCON_MAX_TX_WINDOW {
        return Err(FalconLimit::TxWindow);
    }
    if config.rx_window == 0 || config.rx_window > FALCON_MAX_RX_WINDOW {
        return Err(FalconLimit::RxWindow);
    }
    if config.ar_threshold_q16 > most_q16 {
        return Err(FalconLimit::ArThreshold);
    }
    if config.ar_rate > 15 {
        return Err(FalconLimit::ArRate);
    }
    if config.ack_timeout_ns == 0 {
        return Err(FalconLimit::AckTimeout);
    }
    if config.max_timeouts == 0 {
        return Err(FalconLimit::MaxTimeouts);
    }
    if config.max_early == 0 {
        return Err(FalconLimit::MaxEarly);
    }
    if config.rx_packets == 0 || config.rx_packets > SWIFT_MAX_RX_PACKETS {
        return Err(FalconLimit::RxPackets);
    }
    if config.rx_bytes < control.mtu_bytes {
        return Err(FalconLimit::RxBytes);
    }
    if config.rx_service_bps == 0 {
        return Err(FalconLimit::RxService);
    }
    let one_ns = match rx_service_ns(control.mtu_bytes, config.rx_service_bps) {
        Some(time) => time,
        None => return Err(FalconLimit::RxTime),
    };
    match one_ns.checked_mul(config.rx_packets) {
        Some(all_ns) if all_ns <= FALCON_MAX_RX_TIME_NS => Ok(()),
        _ => Err(FalconLimit::RxTime),
    }
}

/// An input that no run makes.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FalconRefusal {
    /// A packet or reply that does not fit the flow, or a packet without its turn.
    Invalid,
    /// A time above [`SWIFT_MAX_TIME_NS`], or one that the receive buffer cannot count.
    Time,
}

/* =========================================================================
 * Messages
 * ========================================================================= */

/// A data packet. The card builds it when it takes the sender, so `t1_ns` is the time of its
/// departure.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FalconDataHeader {
    pub psn: u32,
    /// The bit AR.
    pub ack_request: bool,
    /// The bit ER.
    pub eack_request: bool,
    pub t1_ns: u64,
}

#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FalconReplyKind {
    Ack = 0,
    ExtendedAck = 1,
    /// This packet found no place in the receive buffer.
    Nack = 2,
}

/// A reply. Its header is the one of Swift, so `swift::stamp_feedback_departure` writes the time
/// `T3` into it. The word `acknowledgment` has two halves, see [`reply_word`].
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FalconReply {
    pub kind: FalconReplyKind,
    pub header: SwiftAckHeader,
    /// Bit `n` of an extended ACK: the packet `base + n` has arrived. Zero in the other kinds.
    pub bitmap: [u64; 2],
}

/// The base, every packet below which has arrived, and above it what depends on the kind: the
/// packet of a NACK, or 1 in an extended ACK that reports a drop beyond the window (OWN).
#[inline(always)]
pub const fn reply_word(base: u64, detail: u64) -> u64 {
    base | (detail << 32)
}

#[inline(always)]
pub const fn reply_base(word: u64) -> u64 {
    word & 0xffff_ffff
}

#[inline(always)]
pub const fn reply_detail(word: u64) -> u64 {
    word >> 32
}

/// Bytes of a reply on the wire.
pub const fn reply_bytes(kind: FalconReplyKind) -> u64 {
    let own_bytes = match kind {
        FalconReplyKind::Ack => FALCON_ACK_BYTES,
        FalconReplyKind::ExtendedAck => FALCON_EXTENDED_ACK_BYTES,
        FalconReplyKind::Nack => FALCON_NACK_BYTES,
    };
    own_bytes + FALCON_LOWER_LAYER_BYTES
}

/* =========================================================================
 * The receiver
 * ========================================================================= */

/// The receive buffer (Falcon §10.2). A packet leaves it in the order of arrival.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FalconPool {
    pub used_bytes: u64,
    /// Moving averages of the used packets and bytes, Q16.16.
    pub packets_ema_q16: u64,
    pub bytes_ema_q16: u128,
    /// When the last packet leaves the buffer.
    pub last_finish_ns: u64,
    /// The buffer holds `held` entries from `head` on. Empty slots hold (0, 0).
    pub head: u32,
    pub held: u32,
    pub ring: Box<[SwiftRxReservation]>,
}

/// The state of the receiving end of one flow.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FalconReceiver {
    pub mtu_bytes: u64,
    pub total_bytes: u64,
    pub packets: u64,
    pub ema_q16: u32,
    pub config: FalconConfig,
    /// The first packet that has not arrived.
    pub base: u64,
    /// A ring with one bit for each packet above the base that has arrived.
    pub arrived: [u64; 8],
    /// `T1`, `T2` and the flow label of the last packet that came, also if it was dropped.
    pub t1_ns: u64,
    pub t2_ns: u64,
    pub label: u32,
    /// A packet was dropped beyond the window since the last ACK.
    pub own: bool,
    /// When the next coalesced ACK is due, if any.
    pub ack_due_ns: Option<u64>,
    /// Stable token of the receiver's PacingTimer, separate from the sender's.
    pub ack_timer_payload: PayloadId,
    /// Set by the caller when it posts the event. An immediate ACK cancels
    /// the deadline but leaves the posted event in the queue.
    pub ack_timer_armed: bool,
    pub pool: FalconPool,
}

/// What the receiver does with a data packet (Falcon §9.2.2.4).
#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FalconVerdict {
    Accept = 0,
    /// It has arrived before.
    Duplicate = 1,
    /// It lies beyond the window.
    Outside = 2,
    /// The receive buffer is full.
    NoRoom = 3,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FalconArrival {
    pub verdict: FalconVerdict,
    pub reply: Option<FalconReply>,
    /// With this packet all packets of the flow have arrived.
    pub completed: bool,
}

/// The receiver of a flow whose sender has this congestion control.
pub fn new_receiver(
    control: &SwiftGenerator,
    config: FalconConfig,
    ack_timer_payload: PayloadId,
) -> FalconReceiver {
    let packets = total_packets(control.mtu_bytes, control.total_bytes);
    // The buffer never holds more packets than the flow has.
    let entries = if packets < config.rx_packets {
        packets
    } else {
        config.rx_packets
    };
    let none = SwiftRxReservation {
        finish_ns: 0,
        bytes: 0,
    };
    FalconReceiver {
        mtu_bytes: control.mtu_bytes,
        total_bytes: control.total_bytes,
        packets,
        ema_q16: control.ema_q16,
        config,
        base: 0,
        arrived: [0; 8],
        t1_ns: 0,
        t2_ns: 0,
        label: 0,
        own: false,
        ack_due_ns: None,
        ack_timer_payload,
        ack_timer_armed: false,
        pool: FalconPool {
            used_bytes: 0,
            packets_ema_q16: 0,
            bytes_ema_q16: 0,
            last_finish_ns: 0,
            head: 0,
            held: 0,
            ring: vec![none; entries as usize].into_boxed_slice(),
        },
    }
}

fn has_room(receiver: &FalconReceiver, bytes: u64) -> bool {
    let pool = &receiver.pool;
    if pool.held as u64 >= receiver.config.rx_packets {
        return false;
    }
    match pool.used_bytes.checked_add(bytes) {
        Some(used) => used <= receiver.config.rx_bytes,
        None => false,
    }
}

/// The averages follow each change of the content.
fn update_averages(pool: &mut FalconPool, ema_q16: u32) {
    pool.packets_ema_q16 =
        ema_update_u64(pool.packets_ema_q16, pool.held as u64 * SWIFT_Q16, ema_q16);
    pool.bytes_ema_q16 = ema_update_u128(
        pool.bytes_ema_q16,
        pool.used_bytes as u128 * SWIFT_Q16 as u128,
        ema_q16,
    );
}

/// A packet enters the buffer. Its service starts when the packet before it has left.
fn add_to_pool(
    receiver: &mut FalconReceiver,
    now_ns: u64,
    bytes: u64,
) -> Result<(), FalconRefusal> {
    let service_ns = match rx_service_ns(bytes, receiver.config.rx_service_bps) {
        Some(time) => time,
        None => return Err(FalconRefusal::Time),
    };
    let ema_q16 = receiver.ema_q16;
    let pool = &mut receiver.pool;
    let start_ns = if now_ns >= pool.last_finish_ns {
        now_ns
    } else {
        pool.last_finish_ns
    };
    let finish_ns = match start_ns.checked_add(service_ns) {
        Some(time) => time,
        None => return Err(FalconRefusal::Time),
    };
    let entries = pool.ring.len();
    let mut tail = pool.head as usize + pool.held as usize;
    if tail >= entries {
        tail -= entries;
    }
    pool.ring[tail] = SwiftRxReservation { finish_ns, bytes };
    pool.held += 1;
    pool.used_bytes += bytes;
    pool.last_finish_ns = finish_ns;
    update_averages(pool, ema_q16);
    Ok(())
}

/// The oldest packet leaves the buffer.
fn drain_one(pool: &mut FalconPool, ema_q16: u32) {
    let head = pool.head as usize;
    pool.used_bytes -= pool.ring[head].bytes;
    pool.head = if head + 1 == pool.ring.len() {
        0
    } else {
        pool.head + 1
    };
    pool.held -= 1;
    pool.ring[head] = SwiftRxReservation {
        finish_ns: 0,
        bytes: 0,
    };
    update_averages(pool, ema_q16);
}

/// All packets leave the buffer whose time was before `now_ns`. Only replies and arrivals read the
/// buffer, so it needs no event of its own. A packet whose time is now is still in it.
fn drain_before(receiver: &mut FalconReceiver, now_ns: u64) {
    let ema_q16 = receiver.ema_q16;
    let pool = &mut receiver.pool;
    while pool.held > 0 && pool.ring[pool.head as usize].finish_ns < now_ns {
        drain_one(pool, ema_q16);
    }
}

/// The fill level of the buffer, 0 to 31: the higher one of packets and bytes.
fn pool_level(receiver: &FalconReceiver) -> u8 {
    let packets = quantize_pool_u128(
        receiver.pool.packets_ema_q16 as u128,
        receiver.config.rx_packets,
    );
    let bytes = quantize_pool_u128(receiver.pool.bytes_ema_q16, receiver.config.rx_bytes);
    if packets >= bytes { packets } else { bytes }
}

/// The packet has arrived. If it was the first missing one, the base moves to the next missing one.
fn mark_arrived(receiver: &mut FalconReceiver, psn: u64) {
    let base = receiver.base;
    if psn == base && !ring_test(&receiver.arrived, base + 1) {
        receiver.base = base + 1;
        return;
    }
    ring_set(&mut receiver.arrived, psn);
    if psn == base {
        let limit = base + receiver.config.rx_window as u64;
        receiver.base = ring_close_prefix(&mut receiver.arrived, base, limit);
    }
}

/// Whether a packet above the base has arrived, so that one is missing.
fn has_hole(arrived: &[u64]) -> bool {
    let mut any = 0_u64;
    let mut word = 0;
    while word < arrived.len() {
        any |= arrived[word];
        word += 1;
    }
    any != 0
}

fn reply_of(
    receiver: &FalconReceiver,
    kind: FalconReplyKind,
    detail: u64,
    bitmap: [u64; 2],
) -> FalconReply {
    FalconReply {
        kind,
        header: SwiftAckHeader {
            acknowledgment: reply_word(receiver.base, detail),
            t1_ns: receiver.t1_ns,
            meta: pack_ack_meta(receiver.t2_ns, pool_level(receiver), false),
        },
        bitmap,
    }
}

/// An ACK leaves (Falcon §9.1.6): an extended one if it is asked for, if a packet is missing, or
/// to report a drop beyond the window. It stops the coalescing timer.
fn acknowledge(receiver: &mut FalconReceiver, eack_request: bool) -> FalconReply {
    let extended = eack_request || receiver.own || has_hole(&receiver.arrived);
    let reply = if extended {
        let base = receiver.base;
        let limit = base + receiver.config.rx_window as u64;
        let low = ring_extract_sack(&receiver.arrived, base, limit);
        let high = ring_extract_sack(&receiver.arrived, base + 64, limit);
        reply_of(
            receiver,
            FalconReplyKind::ExtendedAck,
            receiver.own as u64,
            [low, high],
        )
    } else {
        reply_of(receiver, FalconReplyKind::Ack, 0, [0, 0])
    };
    receiver.own = false;
    receiver.ack_due_ns = None;
    reply
}

/// An ACK at once, or else the coalescing timer, which starts if it does not run.
fn answer(
    receiver: &mut FalconReceiver,
    verdict: FalconVerdict,
    now_ns: u64,
    at_once: bool,
    eack_request: bool,
) -> FalconArrival {
    let reply = if at_once {
        Some(acknowledge(receiver, eack_request))
    } else {
        if receiver.ack_due_ns.is_none() {
            receiver.ack_due_ns = Some(now_ns.saturating_add(receiver.config.ack_timeout_ns));
        }
        None
    };
    FalconArrival {
        verdict,
        reply,
        completed: false,
    }
}

fn verdict_of(receiver: &FalconReceiver, psn: u64, bytes: u64) -> FalconVerdict {
    if psn < receiver.base {
        FalconVerdict::Duplicate
    } else if psn >= receiver.base + receiver.config.rx_window as u64 {
        FalconVerdict::Outside
    } else if ring_test(&receiver.arrived, psn) {
        FalconVerdict::Duplicate
    } else if !has_room(receiver, bytes) {
        FalconVerdict::NoRoom
    } else {
        FalconVerdict::Accept
    }
}

/// A data packet arrives at `now_ns`, which is `T2`. AR and ER ask for an ACK at once. On a
/// packet that is dropped only ER does, and a full buffer always answers with a NACK.
pub fn on_data(
    receiver: &mut FalconReceiver,
    now_ns: u64,
    bytes: u64,
    header: FalconDataHeader,
    label: u32,
) -> Result<FalconArrival, FalconRefusal> {
    if now_ns > SWIFT_MAX_TIME_NS {
        return Err(FalconRefusal::Time);
    }
    let psn = header.psn as u64;
    if psn >= receiver.packets
        || bytes
            != packet_size(
                receiver.mtu_bytes,
                receiver.total_bytes,
                psn * receiver.mtu_bytes,
            )
        || header.t1_ns > now_ns
    {
        return Err(FalconRefusal::Invalid);
    }
    drain_before(receiver, now_ns);
    receiver.t1_ns = header.t1_ns;
    receiver.t2_ns = now_ns;
    receiver.label = label;
    let eack = header.eack_request;
    match verdict_of(receiver, psn, bytes) {
        FalconVerdict::Duplicate => Ok(answer(
            receiver,
            FalconVerdict::Duplicate,
            now_ns,
            eack,
            eack,
        )),
        FalconVerdict::Outside => {
            receiver.own = true;
            Ok(answer(receiver, FalconVerdict::Outside, now_ns, eack, eack))
        }
        FalconVerdict::NoRoom => Ok(FalconArrival {
            verdict: FalconVerdict::NoRoom,
            reply: Some(reply_of(receiver, FalconReplyKind::Nack, psn, [0, 0])),
            completed: false,
        }),
        FalconVerdict::Accept => {
            if let Err(refusal) = add_to_pool(receiver, now_ns, bytes) {
                return Err(refusal);
            }
            mark_arrived(receiver, psn);
            let mut arrival = answer(
                receiver,
                FalconVerdict::Accept,
                now_ns,
                header.ack_request || eack,
                eack,
            );
            arrival.completed = receiver.base == receiver.packets;
            Ok(arrival)
        }
    }
}

/// Consume the posted event even if an immediate ACK cancelled its deadline.
/// If it fires early, the caller posts the remaining deadline.
pub fn on_ack_timer(receiver: &mut FalconReceiver, now_ns: u64) -> Option<FalconReply> {
    receiver.ack_timer_armed = false;
    match receiver.ack_due_ns {
        Some(due_ns) => {
            if due_ns <= now_ns {
                drain_before(receiver, now_ns);
                Some(acknowledge(receiver, false))
            } else {
                None
            }
        }
        None => None,
    }
}

/* =========================================================================
 * The sender
 * ========================================================================= */

/// The state of the sending end of one flow.
///
/// The timers of RACK need no word of their own in a packet. An extended ACK sets the timer of
/// each packet in flight that is below `rack_limit` and that left at `rack_sent_ns` or before, all
/// with the same `rack_rto_ns`. The next extended ACK covers at least the same packets, so it sets
/// all of these timers again. A packet that leaves later has none.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FalconSender {
    pub control: SwiftGenerator,
    pub config: FalconConfig,
    pub packets: u64,
    pub window: FalconWindow,
    /// `RACK.xmit_ts`: the latest departure that a reply has answered.
    pub rack_xmit_ns: u64,
    pub rack_limit: u64,
    pub rack_sent_ns: u64,
    pub rack_rto_ns: u64,
    /// `tlp_pto`.
    pub tlp_pto_ns: u64,
    /// When the last data packet left or the last reply arrived.
    pub last_activity_ns: u64,
    /// Data packets that have left.
    pub departures: u64,
    /// The probe of this period of inactivity has been decided.
    pub probed: bool,
    /// The base waits to leave again as a probe. It is the only packet that can be one.
    pub probe: bool,
    /// The repetitions of a packet are used up.
    pub failed: bool,
}

/// Why a packet is found lost.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Cause {
    Timeout,
    Early,
    Probe,
}

/// The packet that the sender would send now.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FalconChoice {
    Again(u64),
    First,
    Nothing,
}

/// The data packet of a sender. `bytes` is its size on the wire.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FalconFrame {
    pub bytes: u64,
    pub header: FalconDataHeader,
    /// It left before.
    pub repeated: bool,
}

/// What a reply did beside changing the state.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FalconReplyOutcome {
    /// Packets that are acknowledged for the first time.
    pub packets_acked: u64,
    /// With this reply all packets are acknowledged.
    pub completed: bool,
    /// For PLB, if the caller asked for it and the reply is an ACK that the controller saw.
    pub plb: Option<FalconPlbEvent>,
}

/// The sender of a flow. `control` has the parameters of Swift. The first tick, or none for a
/// stage of a collective that waits, is the caller's.
pub fn new_sender(control: SwiftGenerator, config: FalconConfig) -> FalconSender {
    let packets = total_packets(control.mtu_bytes, control.total_bytes);
    // `fcwnd` is at most the largest window, so no more packets than that are ever kept.
    let mut room = config.tx_window as u64;
    if control.max_cwnd_packets < room {
        room = control.max_cwnd_packets;
    }
    if packets < room {
        room = packets;
    }
    let mut control = control;
    control.fcwnd_q16 = config.first_fcwnd_q16;
    control.ncwnd_q16 = config.first_ncwnd_q16;
    control.rto_ns = control.min_rto_ns;
    FalconSender {
        control,
        config,
        packets,
        window: new_window(room),
        rack_xmit_ns: 0,
        rack_limit: 0,
        rack_sent_ns: 0,
        rack_rto_ns: 0,
        tlp_pto_ns: 0,
        last_activity_ns: 0,
        departures: 0,
        probed: false,
        probe: false,
        failed: false,
    }
}

/// Bytes of the flow that are acknowledged without a gap.
pub fn acknowledged_bytes(sender: &FalconSender) -> u64 {
    crate::roce_selective::frontier_bytes(
        sender.control.mtu_bytes,
        sender.control.total_bytes,
        sender.window.base,
    )
}

/// The packet that the sender would send now (Falcon §9.1.2): the lowest one that waits to leave
/// again, else a new one. If the windows stop the first, they stop the second too.
pub fn choice(sender: &FalconSender) -> FalconChoice {
    let window = &sender.window;
    let fcwnd = allowed_packets(sender.control.fcwnd_q16);
    let ncwnd = allowed_packets(sender.control.ncwnd_q16);
    match lowest_waiting(window) {
        Some(psn) => {
            if psn < window.base + fcwnd && window.repeated < ncwnd {
                FalconChoice::Again(psn)
            } else {
                FalconChoice::Nothing
            }
        }
        None => {
            let most = if fcwnd < sender.config.tx_window as u64 {
                fcwnd
            } else {
                sender.config.tx_window as u64
            };
            if window.next < sender.packets
                && window.next < window.base + most
                && window.unacknowledged < ncwnd
            {
                FalconChoice::First
            } else {
                FalconChoice::Nothing
            }
        }
    }
}

/// What the sender could do if it were its turn. The turn is that of Swift, `swift::turn_ns`.
pub(crate) fn need(sender: &FalconSender) -> Need {
    if sender.packets <= sender.window.base {
        Need::Finished
    } else if sender.failed {
        Need::Exhausted
    } else {
        match choice(sender) {
            FalconChoice::Nothing => Need::Rest,
            _ => Need::Send,
        }
    }
}

/// The bit AR: on a probe, on the last packet, on each packet of a small window, and on each
/// `2^n`-th packet that leaves.
fn ack_request(sender: &FalconSender, psn: u64, probe: bool) -> bool {
    probe
        || psn + 1 == sender.packets
        || sender.control.fcwnd_q16 <= sender.config.ar_threshold_q16
        || (sender.departures + 1) & ((1_u64 << sender.config.ar_rate) - 1) == 0
}

/// The card has chosen the sender at `now_ns`: a packet leaves.
pub fn on_frame(sender: &mut FalconSender, now_ns: u64) -> Result<FalconFrame, FalconRefusal> {
    if now_ns > SWIFT_MAX_TIME_NS {
        return Err(FalconRefusal::Time);
    }
    let (psn, probe, repeated) = match choice(sender) {
        FalconChoice::Nothing => return Err(FalconRefusal::Invalid),
        FalconChoice::First => (sender.window.next, false, false),
        FalconChoice::Again(psn) => (psn, sender.probe && psn == sender.window.base, true),
    };
    let ack_request = ack_request(sender, psn, probe);
    if repeated {
        send_again(&mut sender.window, psn, now_ns);
        if probe {
            sender.probe = false;
        }
    } else {
        send_first(&mut sender.window, now_ns);
    }
    sender.last_activity_ns = now_ns;
    sender.probed = false;
    sender.departures += 1;
    sender.control.last_send_ns = now_ns;
    sender.control.has_sent = true;
    Ok(FalconFrame {
        bytes: packet_size(
            sender.control.mtu_bytes,
            sender.control.total_bytes,
            psn * sender.control.mtu_bytes,
        ),
        header: FalconDataHeader {
            psn: psn as u32,
            ack_request,
            eack_request: probe,
            t1_ns: now_ns,
        },
        repeated,
    })
}

/// Whether one of these packets has used up its repetitions.
fn used_up(sender: &FalconSender, cause: Cause, limit: u64, bound_ns: u64) -> bool {
    let window = &sender.window;
    let mut from = window.base;
    while let Some(psn) = next_departed(window, from, limit, bound_ns) {
        let repeats = window.repeats[place_of(window, psn)];
        let (most, count) = match cause {
            Cause::Timeout => (sender.config.max_timeouts, repeats.timeouts),
            _ => (sender.config.max_early, repeats.early),
        };
        if most <= count {
            return true;
        }
        from = psn + 1;
    }
    false
}

/// All packets in flight below `limit` that left at `bound_ns` or before are found lost, in the
/// order of their numbers. Each is one event of the congestion control. If one of them has used up
/// its repetitions, the connection fails and nothing else changes.
fn lose(sender: &mut FalconSender, cause: Cause, limit: u64, bound_ns: u64, now_ns: u64) {
    if sender.failed || earliest_departure(&sender.window) > bound_ns {
        return;
    }
    if used_up(sender, cause, limit, bound_ns) {
        sender.failed = true;
        return;
    }
    let mut from = sender.window.base;
    while let Some(psn) = next_departed(&sender.window, from, limit, bound_ns) {
        let count = lose_packet(&mut sender.window, psn, matches!(cause, Cause::Timeout));
        if matches!(cause, Cause::Probe) {
            sender.probe = true;
        }
        on_repeat(&mut sender.control, count, now_ns);
        from = psn + 1;
    }
}

/// The highest bit of a word that is not 0.
fn highest_bit(word: u64) -> u64 {
    let mut rest = word;
    let mut bit = 0;
    let mut step = 32_u32;
    while step > 0 {
        if rest >> step != 0 {
            rest >>= step;
            bit += step as u64;
        }
        step /= 2;
    }
    bit
}

/// The packets below this one are too far below the highest one of the bitmap (Falcon §9.1.4.1).
fn distance_limit(sender: &FalconSender, bitmap: [u64; 2]) -> u64 {
    let base = sender.window.base;
    let highest = if bitmap[1] != 0 {
        base + 64 + highest_bit(bitmap[1])
    } else if bitmap[0] != 0 {
        base + highest_bit(bitmap[0])
    } else {
        return base;
    };
    highest.saturating_sub(sender.config.ooo_threshold as u64)
}

/// A factor of the smoothed RTT, rounded up. What does not fit is longer than any run.
fn times_rtt(rtt_ns: u64, factor_q16: u32) -> u64 {
    let time = div_ceil_u128(rtt_ns as u128 * factor_q16 as u128, SWIFT_Q16 as u128);
    if time > u64::MAX as u128 {
        u64::MAX
    } else {
        time as u64
    }
}

/// The search for lost packets after an extended ACK (Falcon §9.1.4).
fn after_extended_ack(
    sender: &mut FalconSender,
    bitmap: [u64; 2],
    own: bool,
    rtt_ns: u64,
    now_ns: u64,
) {
    match sender.config.recovery {
        FalconRecovery::Distance => {
            let limit = if own {
                sender.window.next
            } else {
                distance_limit(sender, bitmap)
            };
            // At least an RTT has passed since they left.
            lose(sender, Cause::Early, limit, now_ns - rtt_ns, now_ns);
        }
        FalconRecovery::RackTlp => {
            let limit = sender.window.base + FALCON_BITMAP_PACKETS;
            let sent_ns = sender.rack_xmit_ns;
            let rto_ns = rtt_ns.saturating_add(times_rtt(
                sender.control.smoothed_rtt_ns,
                sender.config.rack_factor_q16,
            ));
            lose_overdue(sender, Cause::Early, limit, sent_ns, rto_ns, now_ns);
            sender.rack_limit = limit;
            sender.rack_sent_ns = sent_ns;
            sender.rack_rto_ns = rto_ns;
        }
    }
}

/// Those are found lost that left at `sent_ns` or before, and `wait_ns` or longer ago.
fn lose_overdue(
    sender: &mut FalconSender,
    cause: Cause,
    limit: u64,
    sent_ns: u64,
    wait_ns: u64,
    now_ns: u64,
) {
    if wait_ns <= now_ns {
        let latest_ns = now_ns - wait_ns;
        let bound_ns = if sent_ns < latest_ns {
            sent_ns
        } else {
            latest_ns
        };
        lose(sender, cause, limit, bound_ns, now_ns);
    }
}

/// Whether the packets that a bitmap reports have left.
pub(crate) fn bits_fit(bitmap: [u64; 2], sent: u64) -> bool {
    if sent < 64 {
        bitmap[0] >> sent == 0 && bitmap[1] == 0
    } else if sent < 128 {
        bitmap[1] >> (sent - 64) == 0
    } else {
        true
    }
}

/// Whether a reply can belong to this sender. Its RTT is `rtt_ns`.
fn reply_fits(sender: &FalconSender, reply: &FalconReply, base: u64, rtt_ns: u64) -> bool {
    if ack_meta_time(reply.header.meta) > rtt_ns || base > sender.window.next {
        return false;
    }
    match reply.kind {
        FalconReplyKind::ExtendedAck => bits_fit(reply.bitmap, sender.window.next - base),
        _ => true,
    }
}

/// The packets below `base` and those of the bitmap are acknowledged. Returns how many are new.
fn acknowledge_reply(sender: &mut FalconSender, reply: &FalconReply, base: u64) -> u64 {
    let mut count = 0;
    if base > sender.window.base {
        count = acknowledge_below(&mut sender.window, base);
        // The packet that was the probe is acknowledged.
        sender.probe = false;
    }
    if let FalconReplyKind::ExtendedAck = reply.kind {
        count += acknowledge_bits(&mut sender.window, base, reply.bitmap[0]);
        count += acknowledge_bits(&mut sender.window, base + 64, reply.bitmap[1]);
    }
    count
}

/// The congestion control, the times of RACK and the probe, and then the search for lost packets.
fn control_reply(
    sender: &mut FalconSender,
    table: &SwiftScaleTable,
    reply: &FalconReply,
    event: FalconReplyEvent,
) {
    on_reply_event(&mut sender.control, table, event);
    if reply.header.t1_ns > sender.rack_xmit_ns {
        sender.rack_xmit_ns = reply.header.t1_ns;
    }
    let tlp_ns = times_rtt(sender.control.smoothed_rtt_ns, sender.config.tlp_factor_q16);
    sender.tlp_pto_ns = if tlp_ns >= sender.config.min_tlp_ns {
        tlp_ns
    } else {
        sender.config.min_tlp_ns
    };
    if let FalconReplyKind::ExtendedAck = reply.kind {
        let own = reply_detail(reply.header.acknowledgment) != 0;
        after_extended_ack(sender, reply.bitmap, own, event.rtt_ns, event.now_ns);
    }
}

/// A reply arrives at `now_ns`, which is `T4` (Falcon §9.2.3, §9.2.4): the window and the bitmap,
/// then the congestion control, then the search for lost packets. A reply that is behind the
/// window only ends a period of inactivity.
pub fn on_reply(
    sender: &mut FalconSender,
    table: &SwiftScaleTable,
    reply: &FalconReply,
    now_ns: u64,
    with_plb: bool,
) -> Result<FalconReplyOutcome, FalconRefusal> {
    if now_ns > SWIFT_MAX_TIME_NS {
        return Err(FalconRefusal::Time);
    }
    let header = reply.header;
    if !ack_meta_valid(header.meta) || !ack_meta_departed(header.meta) || header.t1_ns > now_ns {
        return Err(FalconRefusal::Invalid);
    }
    let base = reply_base(header.acknowledgment);
    let rtt_ns = now_ns - header.t1_ns;
    if !reply_fits(sender, reply, base, rtt_ns) {
        return Err(FalconRefusal::Invalid);
    }
    let mut outcome = FalconReplyOutcome {
        packets_acked: 0,
        completed: false,
        plb: None,
    };
    if sender.failed || sender.packets <= sender.window.base {
        return Ok(outcome);
    }
    sender.last_activity_ns = now_ns;
    sender.probed = false;
    if base < sender.window.base {
        return Ok(outcome);
    }
    outcome.packets_acked = acknowledge_reply(sender, reply, base);
    if sender.packets <= base {
        // Nothing is left to control.
        outcome.completed = true;
        return Ok(outcome);
    }
    let event = FalconReplyEvent {
        nack: matches!(reply.kind, FalconReplyKind::Nack),
        rtt_ns,
        delay_ns: rtt_ns - ack_meta_time(header.meta),
        rx_level: ack_meta_level(header.meta),
        packets_acked: outcome.packets_acked,
        now_ns,
    };
    if with_plb && !event.nack {
        outcome.plb = Some(plb_event(&sender.control, table, event));
    }
    control_reply(sender, table, reply, event);
    Ok(outcome)
}

/// When the probe is due. There is none before the first measurement.
fn probe_due_ns(sender: &FalconSender) -> Option<u64> {
    if matches!(sender.config.recovery, FalconRecovery::RackTlp)
        && sender.control.has_sample
        && !sender.probed
        && sender.window.base < sender.window.next
    {
        Some(sender.last_activity_ns.saturating_add(sender.tlp_pto_ns))
    } else {
        None
    }
}

/// When [`on_timer`] must run next: the first timeout, timer of RACK or probe. The time can lie in
/// the past, because a repetition can make the timeout shorter. Then it runs at once.
pub fn due_ns(sender: &FalconSender) -> Option<u64> {
    if sender.failed {
        return None;
    }
    let mut due = u64::MAX;
    let earliest = earliest_departure(&sender.window);
    if earliest != NOT_IN_FLIGHT {
        due = earliest.saturating_add(sender.control.rto_ns);
        if sender.window.base < sender.rack_limit && earliest <= sender.rack_sent_ns {
            let covered = earliest_departure_below(&sender.window, sender.rack_limit);
            if covered <= sender.rack_sent_ns {
                let rack_ns = covered.saturating_add(sender.rack_rto_ns);
                if rack_ns < due {
                    due = rack_ns;
                }
            }
        }
    }
    if let Some(probe_ns) = probe_due_ns(sender) {
        if probe_ns < due {
            due = probe_ns;
        }
    }
    if due == u64::MAX { None } else { Some(due) }
}

/// The timers at `now_ns`: what RACK takes for lost, then the timeouts, then the probe, which is
/// the base. Without a timer that is due nothing changes.
pub fn on_timer(sender: &mut FalconSender, now_ns: u64) {
    if now_ns > SWIFT_MAX_TIME_NS {
        return;
    }
    // Both are those from before this step: a repetition can change them.
    let rto_ns = sender.control.rto_ns;
    let probe_is_due = match probe_due_ns(sender) {
        Some(due_ns) => due_ns <= now_ns,
        None => false,
    };
    let (limit, sent_ns, wait_ns) = (sender.rack_limit, sender.rack_sent_ns, sender.rack_rto_ns);
    lose_overdue(sender, Cause::Early, limit, sent_ns, wait_ns, now_ns);
    let all = sender.window.next;
    lose_overdue(sender, Cause::Timeout, all, now_ns, rto_ns, now_ns);
    if probe_is_due {
        let base = sender.window.base;
        lose(sender, Cause::Probe, base + 1, now_ns, now_ns);
        sender.probed = true;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Section 7 of `proofs/Proof/Falcon/Examples.lean`, and a flow that is complete. The other
    /// cases are in `executor/tests/falcon`; `Need` is not visible there.
    #[test]
    fn need_of_a_sender() {
        let control = SwiftGenerator {
            total_bytes: 20_000,
            min_rto_ns: 100_000,
            max_cwnd_packets: 64,
            ..zero_control()
        };
        let mut sender = new_sender(control, FalconConfig::default_for(1000));
        assert_eq!(need(&sender), Need::Send);
        sender.failed = true;
        assert_eq!(need(&sender), Need::Exhausted);
        sender.failed = false;
        sender.control.ncwnd_q16 = SWIFT_Q16;
        assert!(on_frame(&mut sender, 0).is_ok());
        assert_eq!(need(&sender), Need::Rest);
        sender.window.base = 20;
        assert_eq!(need(&sender), Need::Finished);
    }

    fn zero_control() -> SwiftGenerator {
        SwiftGenerator {
            mtu_bytes: 1000,
            total_bytes: 0,
            pacing_timer_payload: crate::PayloadId(0),
            next_psn: 0,
            snd_una: 0,
            rto_ns: 0,
            min_rto_ns: 0,
            rto_deadline_ns: 0,
            base_target_ns: 10_000,
            hop_ns: 0,
            flow_scale_ns: 0,
            smoothed_rtt_ns: 0,
            smoothed_delay_ns: 0,
            fcwnd_q16: 0,
            ncwnd_q16: 0,
            fabric_marker_ns: 0,
            nic_marker_ns: 0,
            inter_packet_gap_ns: 0,
            last_send_ns: 0,
            min_cwnd_q16: 655,
            max_cwnd_packets: 0,
            ai_q16: 65_536,
            beta_q16: 52_429,
            max_cut_q16: 32_768,
            ema_q16: 65_536,
            retransmit_count: 0,
            forward_hops: 4,
            rx_target: 16,
            ncwnd_direction: 0,
            has_sample: false,
            has_sent: false,
            in_retransmit: false,
            pacer_armed: false,
        }
    }
}
