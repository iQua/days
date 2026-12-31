//! Admission and cut validation for Falcon queue pairs (R45).
//!
//! The parameters of Swift in a Falcon sender have the ranges of `super::swift`, the others those of
//! `crate::falcon::check_config`.

use super::*;
use crate::falcon::{
    FalconLimit, FalconPool, FalconReceiver, FalconReply, FalconReplyKind, FalconSender,
    acknowledged_bytes, bits_fit, check_config, due_ns, need, new_receiver, new_sender, reply_base,
    reply_bytes, reply_detail,
};
use crate::falcon_window::{FalconPlace, FalconWindow, NOT_IN_FLIGHT, place, place_of};
use crate::roce_selective::frontier_bytes;
use crate::swift::{
    SWIFT_MAX_TIME_NS, SWIFT_NIC_INCREASE, ack_meta_departed, ack_meta_time, ack_meta_valid,
};
use crate::{FalconHandle, FlowGeneratorState, SwiftGenerator};

/// The largest reply of a flow is an extended ACK, the smallest one a plain ACK.
pub(super) const MAX_REPLY_BYTES: u64 = reply_bytes(FalconReplyKind::ExtendedAck);
pub(super) const MIN_REPLY_BYTES: u64 = reply_bytes(FalconReplyKind::Ack);

/// The key of a parameter below `[flow.traffic.falcon]`, and its range.
pub const fn limit_message(limit: FalconLimit) -> &'static str {
    match limit {
        FalconLimit::MinRto => "retransmit_timeout_ns must be positive",
        FalconLimit::Packets => "a flow must have at most 4294967295 packets",
        FalconLimit::FirstFcwnd => {
            "initial_fcwnd_packets must be in min_cwnd_packets..=max_cwnd_packets"
        }
        FalconLimit::FirstNcwnd => "initial_ncwnd_packets must be in 1..=max_cwnd_packets",
        FalconLimit::OooThreshold => "ooo_threshold must be below 128",
        FalconLimit::RackFactor => "rack_rtt_factor must be positive",
        FalconLimit::TlpFactor => "tlp_rtt_factor must be positive",
        FalconLimit::MinTlp => "min_tlp_ns must be positive",
        FalconLimit::TxWindow => "tx_window_packets must be in 1..=1024",
        FalconLimit::RxWindow => "rx_window_packets must be in 1..=512",
        FalconLimit::ArThreshold => "ack_request_cwnd_packets must be at most max_cwnd_packets",
        FalconLimit::ArRate => "ack_request_log2 must be at most 15",
        FalconLimit::AckTimeout => "ack_timeout_ns must be positive",
        FalconLimit::MaxTimeouts => "max_timeouts must be positive",
        FalconLimit::MaxEarly => "max_early_retransmissions must be positive",
        FalconLimit::RxPackets => "rx_packets must be in 1..=4096",
        FalconLimit::RxBytes => "rx_bytes must hold a full packet",
        FalconLimit::RxService => "rx_service_gbps must be positive",
        FalconLimit::RxTime => "the receive buffer needs too long to empty",
    }
}

/// Every flow found both ends. Equal counts exclude any extra entry.
pub(super) fn paired(flows: usize, ends: (usize, usize)) -> bool {
    ends.0 == flows && ends.1 == flows
}

/// The ends of the flow, each at its own host.
fn ends<'a>(
    image: &'a SimulationImage,
    flow: &FlowDescriptor,
) -> Option<(&'a FalconSender, &'a FalconReceiver)> {
    let target = node(image, flow.target)?;
    let host = image.host_states.get(target.state_slot as usize)?;
    let receiver = host.falcon()?.receivers.get(&flow.id)?;
    Some((image.falcon_sender(flow.id)?, receiver))
}

/// The comparison of two boxed slices has no translation for the proofs.
fn same<T: Copy + PartialEq>(left: &[T], right: &[T]) -> bool {
    let mut place = 0;
    while place < left.len() && place < right.len() {
        if left[place] != right[place] {
            return false;
        }
        place += 1;
    }
    left.len() == right.len()
}

/// Whether the sender is `new`, which has its parameters, and its controller has seen nothing.
fn sender_is_new(sender: &FalconSender, new: &FalconSender) -> bool {
    let (control, window) = (&sender.control, &sender.window);
    let seen = control.fabric_marker_ns | control.nic_marker_ns | control.inter_packet_gap_ns;
    let seen = seen | control.smoothed_rtt_ns | control.smoothed_delay_ns | control.last_send_ns;
    let seen = seen | control.next_psn | control.snd_una | sender.departures | sender.tlp_pto_ns;
    let seen = seen | sender.rack_xmit_ns | sender.rack_limit | sender.rack_sent_ns;
    let seen = seen | sender.rack_rto_ns | sender.last_activity_ns;
    let seen = seen | window.base | window.next | window.unacknowledged | window.lost;
    (seen | window.repeated) == 0
        && !(control.has_sample || control.has_sent)
        && !(sender.probed || sender.probe || sender.failed)
        && control.ncwnd_direction == SWIFT_NIC_INCREASE
        && control.fcwnd_q16 == new.control.fcwnd_q16
        && control.ncwnd_q16 == new.control.ncwnd_q16
        && control.rto_ns == new.control.rto_ns
        && sender.packets == new.packets
        && same(&window.open, &new.window.open)
        && same(&window.waiting, &new.window.waiting)
        && same(&window.departures, &new.window.departures)
        && same(&window.repeats, &new.window.repeats)
}

fn receiver_is_new(receiver: &FalconReceiver, new: &FalconReceiver) -> bool {
    let (pool, empty) = (&receiver.pool, &new.pool);
    let seen = receiver.base | receiver.t1_ns | receiver.t2_ns | receiver.label as u64;
    let seen = seen | pool.used_bytes | pool.packets_ema_q16 | pool.last_finish_ns;
    (seen | pool.head as u64 | pool.held as u64) == 0
        && pool.bytes_ema_q16 == 0
        && !(receiver.own || receiver.ack_timer_armed || receiver.ack_due_ns.is_some())
        && receiver.config == new.config
        && receiver.mtu_bytes == new.mtu_bytes
        && receiver.total_bytes == new.total_bytes
        && receiver.packets == new.packets
        && receiver.ema_q16 == new.ema_q16
        && same(&receiver.arrived, &new.arrived)
        && same(&pool.ring, &empty.ring)
}

/// Checks the parameters of a flow. A pair that has sent nothing must be as the compiler made it,
/// with a status that fits. `waits`: its stage has not been released. Returns the new sender.
fn start(
    (stop_ns, hops, waits): (u64, u32, bool),
    generator: &FlowGeneratorState,
    handle: FalconHandle,
    sender: &FalconSender,
    receiver: &FalconReceiver,
) -> Result<FalconSender, &'static str> {
    let control = &sender.control;
    match super::swift::validate_sender_config(control, hops, stop_ns) {
        Err(super::swift::SwiftValidationRefusal::Invalid(what)) => return Err(what),
        Ok(()) => {}
    }
    if let Err(limit) = check_config(control, &sender.config) {
        return Err(limit_message(limit));
    }
    let new = new_sender(*control, sender.config);
    let feedback = &generator.feedback;
    let counts = generator.packets_emitted | generator.bytes_emitted;
    let counts = counts | feedback.outstanding_bytes | feedback.unacknowledged_bytes;
    if waits
        && (sender.window.next > 0
            || handle.pacer_armed
            || !matches!(generator.next_emission.status, GeneratorStatus::Blocked))
    {
        return Err("collective stage has sent before its release");
    }
    if sender.window.next > 0 {
        return Ok(new);
    }
    let peer = new_receiver(control, sender.config, receiver.ack_timer_payload);
    if !sender_is_new(sender, &new)
        || !receiver_is_new(receiver, &peer)
        || counts != 0
        || handle.timer_ns.is_some()
    {
        return Err("has sent nothing but is not as at its start");
    }
    if !waits {
        let next = &generator.next_emission;
        card::status(next, handle.pacer_armed, need(sender), stop_ns)?;
    }
    Ok(new)
}

fn window_shape(window: &FalconWindow, empty: &FalconWindow) -> bool {
    let places = empty.repeats.len();
    window.repeats.len() == places
        && window.open.len() == empty.open.len()
        && window.waiting.len() == empty.waiting.len()
        && window.departures.len() == 2 * places
        && window.next >= window.base
        && window.next - window.base <= places as u64
}

fn departure_time(left_ns: u64) -> bool {
    left_ns <= SWIFT_MAX_TIME_NS
}

fn window_counts(window: &FalconWindow, open: u64, lost: u64, repeated: u64) -> bool {
    open == window.unacknowledged && lost == window.lost && repeated == window.repeated
}

/// The two bitmaps and the occupied leaves account for exactly the live packets.
fn occupancy(open: u64, lost: u64, bits: (u64, u64), in_flight: usize) -> bool {
    open == bits.0 && lost == bits.1 && in_flight as u64 == open - lost
}

fn branch(tree: &[u64], i: usize) -> bool {
    tree[i] == tree[2 * i].min(tree[2 * i + 1])
}

/// Whether the counts and the tree of a window say what its two rings say.
fn window_agrees(window: &FalconWindow, empty: &FalconWindow) -> bool {
    let places = empty.repeats.len();
    if !window_shape(window, empty) {
        return false;
    }
    let (mut open, mut lost, mut repeated) = (0, 0, 0);
    for psn in window.base..window.next {
        match place(window, psn) {
            FalconPlace::Acknowledged => continue,
            FalconPlace::Waiting => lost += 1,
            FalconPlace::InFlight(left_ns) => {
                let repeats = window.repeats[place_of(window, psn)];
                repeated += u64::from(repeats.timeouts > 0 || repeats.early > 0);
                if !departure_time(left_ns) {
                    return false;
                }
            }
        }
        open += 1;
    }
    let bits = |ring: &[u64]| ring.iter().map(|word| u64::from(word.count_ones())).sum();
    let tree = &window.departures;
    let in_flight = tree[places..].iter().filter(|&&t| t != NOT_IN_FLIGHT);
    window_counts(window, open, lost, repeated)
        && occupancy(
            open,
            lost,
            (bits(&window.open), bits(&window.waiting)),
            in_flight.count(),
        )
        && (1..places).all(|i| branch(tree, i))
}

/// The handle and the sender must describe the same stream, even at a saved cut.
fn sender_shape(
    generator: &FlowGeneratorState,
    handle: FalconHandle,
    sender: &FalconSender,
    fresh: &FalconSender,
) -> bool {
    handle.mtu_bytes == sender.control.mtu_bytes
        && handle.total_bytes == sender.control.total_bytes
        && handle.pacing_timer_payload == sender.control.pacing_timer_payload
        && generator.next_emission.payload == handle.pacing_timer_payload
        && sender.packets == fresh.packets
        && sender.window.next <= sender.packets
        // A first send must fit the ring sized by new_sender, also at a saved cut.
        && sender.control.fcwnd_q16 <= sender.control.max_cwnd_packets * crate::swift::SWIFT_Q16
}

fn sender_agrees(
    generator: &FlowGeneratorState,
    handle: FalconHandle,
    sender: &FalconSender,
    fresh: &FalconSender,
) -> bool {
    let SwiftGenerator {
        mtu_bytes: mtu,
        total_bytes: total,
        ..
    } = sender.control;
    let outstanding = generator
        .bytes_emitted
        .checked_sub(acknowledged_bytes(sender));
    sender_shape(generator, handle, sender, fresh)
        && window_agrees(&sender.window, &fresh.window)
        && generator.packets_emitted == sender.window.next
        && generator.bytes_emitted == frontier_bytes(mtu, total, sender.window.next)
        && outstanding == Some(generator.feedback.outstanding_bytes)
        && outstanding == Some(generator.feedback.unacknowledged_bytes)
        && sender.control.rto_ns >= sender.control.min_rto_ns
        && sender.control.last_send_ns <= SWIFT_MAX_TIME_NS
        && sender.last_activity_ns <= SWIFT_MAX_TIME_NS
}

fn pool_agrees(pool: &FalconPool, receiver: &FalconReceiver) -> bool {
    let entries = pool.ring.len();
    if entries as u64 != receiver.config.rx_packets.min(receiver.packets)
        || pool.head as usize >= entries
        || pool.held as usize > entries
        || pool.used_bytes > receiver.config.rx_bytes
    {
        return false;
    }
    let (mut bytes, mut last_ns) = (0_u64, 0);
    for offset in 0..entries {
        let entry = pool.ring[(pool.head as usize + offset) % entries];
        if offset >= pool.held as usize {
            if entry.bytes != 0 || entry.finish_ns != 0 {
                return false;
            }
            continue;
        }
        if entry.finish_ns < last_ns || entry.bytes == 0 {
            return false;
        }
        last_ns = entry.finish_ns;
        bytes = bytes.saturating_add(entry.bytes);
    }
    bytes == pool.used_bytes && last_ns <= pool.last_finish_ns
}

fn receiver_agrees(sender: &FalconSender, receiver: &FalconReceiver) -> bool {
    let sent = sender.window.next;
    let window_end = receiver
        .base
        .saturating_add(receiver.config.rx_window.into());
    let arrived: u32 = receiver.arrived.iter().map(|word| word.count_ones()).sum();
    let above = (receiver.base + 1..window_end.min(sent))
        .filter(|&psn| crate::roce_selective::ring_test(&receiver.arrived, psn));
    receiver.config == sender.config
        && receiver.mtu_bytes == sender.control.mtu_bytes
        && receiver.total_bytes == sender.control.total_bytes
        && receiver.ema_q16 == sender.control.ema_q16
        && receiver.packets == sender.packets
        && (sender.window.base..=sent).contains(&receiver.base)
        && above.count() == arrived as usize
        && receiver.t1_ns <= receiver.t2_ns
        && receiver.t2_ns <= SWIFT_MAX_TIME_NS
        && pool_agrees(&receiver.pool, receiver)
}

/// A past deadline is clamped to the time of the sender's last step. No pending event
/// can be earlier than that step, including when the pacer is idle.
fn timer_agrees(timer_ns: Option<u64>, sender: &FalconSender, first_ns: u64, stop_ns: u64) -> bool {
    match (timer_ns, due_ns(sender)) {
        (Some(timer_ns), Some(due_ns)) => {
            due_ns <= timer_ns
                && timer_ns <= stop_ns
                && (due_ns == timer_ns || timer_ns <= first_ns)
        }
        (None, Some(due_ns)) => due_ns > stop_ns,
        (None, None) => true,
        (Some(_), None) => false,
    }
}

fn timeout_count(armed: bool, count: u64) -> bool {
    count == u64::from(armed)
}

/// An immediate ACK clears the deadline but can leave a stale timer.
pub(super) fn owes_ack(receiver: &FalconReceiver) -> bool {
    receiver.ack_due_ns.is_some()
}

fn ack_token(flow: crate::FlowId, token: &crate::PacketDescriptor) -> bool {
    matches!(token.kind, PacketKind::FalconAckTimer)
        && token.flow == flow
        && token.size_bytes == 0
        && !token.ecn_marked
}

/// What the image has pending for a token.
pub(super) struct Pending<'a> {
    pub token: Option<&'a crate::PacketDescriptor>,
    /// The number of its ticks at a time, or of all its ticks.
    pub ticks: &'a dyn Fn(NodeId, PayloadId, Option<u64>) -> usize,
    /// The same for the timeouts of the sender.
    pub timeouts: &'a dyn Fn(Option<u64>) -> u64,
}

/// Checks one flow: its parameters, both ends, and their timers.
pub(super) fn flow(
    image: &SimulationImage,
    generator: StagedGenerator<'_>,
    flow: &FlowDescriptor,
    handle: FalconHandle,
    pending: Pending<'_>,
) -> Result<(), &'static str> {
    let stop_ns = image.stop_time_ns;
    let (sender, receiver) = ends(image, flow).ok_or("lacks its sender or receiver state")?;
    if flow.reverse_route.is_empty() {
        return Err("requires a non-empty reverse route");
    }
    let hops = u32::try_from(flow.route.len()).map_err(|_| "route is too long")?;
    let waits = generator.stage.is_some_and(|stage| !stage.activated);
    let case = (stop_ns, hops, waits);
    let fresh = start(case, generator.generator, handle, sender, receiver)?;
    if !sender_agrees(generator.generator, handle, sender, &fresh) {
        return Err("sender state is inconsistent");
    }
    if !receiver_agrees(sender, receiver) {
        return Err("receiver state is inconsistent with its sender");
    }
    if !pending
        .token
        .is_some_and(|token| senders::timer_token(generator.generator, token))
    {
        return Err("pacing timer token is inconsistent");
    }
    let tick_ns = generator.next_emission.departure_time_ns;
    let token = handle.pacing_timer_payload;
    let armed = usize::from(handle.pacer_armed);
    if (pending.ticks)(flow.source, token, None) != armed
        || handle.pacer_armed && (pending.ticks)(flow.source, token, Some(tick_ns)) != 1
    {
        return Err("does not own one pending tick exactly if its pacer is armed");
    }
    if sender.window.next > 0 {
        card::status(
            &generator.next_emission,
            handle.pacer_armed,
            need(sender),
            stop_ns,
        )?;
        let first_ns = image
            .initial_events
            .first()
            .map_or(stop_ns, |e| e.key.time_ns);
        if !timer_agrees(handle.timer_ns, sender, first_ns, stop_ns) {
            return Err("pending timeout disagrees with the timers of the sender");
        }
    }
    let armed = handle.timer_ns.is_some();
    if !timeout_count(armed, (pending.timeouts)(None))
        || armed && !timeout_count(true, (pending.timeouts)(handle.timer_ns))
    {
        return Err("does not own exactly the timeout that it names");
    }
    let ack_timer = receiver.ack_timer_payload;
    if !packet(image, ack_timer).is_some_and(|token| ack_token(flow.id, token)) {
        return Err("ACK timer token is inconsistent");
    }
    let armed = receiver.ack_timer_armed;
    if (pending.ticks)(flow.target, ack_timer, None) != usize::from(armed)
        || !armed && receiver.ack_due_ns.is_some_and(|due_ns| due_ns <= stop_ns)
    {
        return Err("does not own one pending ACK timer exactly if it is armed");
    }
    Ok(())
}

/// Data names a packet that has left. Even a reply with base zero needs a first frame.
fn sent(kind: PacketKind, sender: &FalconSender) -> bool {
    match kind {
        PacketKind::FalconData(header) => u64::from(header.psn) < sender.window.next,
        PacketKind::FalconAck(_) | PacketKind::FalconExtendedAck(_) | PacketKind::FalconNack(_) => {
            sender.window.next > 0
        }
        _ => true,
    }
}

/// Every resident Falcon packet belongs to its flow. `arrival_ns` is the time at which it arrives, if
/// it is on the wire.
pub(super) fn packet_agrees(
    image: &SimulationImage,
    packet: &crate::PacketDescriptor,
    arrival_ns: Option<u64>,
) -> bool {
    let Some((sender, receiver)) =
        super::flow(image, packet.flow).and_then(|flow| ends(image, flow))
    else {
        return false;
    };
    if !sent(packet.kind, sender) {
        return false;
    }
    let control = &sender.control;
    if let PacketKind::FalconData(header) = packet.kind {
        let psn = u64::from(header.psn);
        return packet.size_bytes
            == crate::swift::packet_size(
                control.mtu_bytes,
                control.total_bytes,
                psn * control.mtu_bytes,
            )
            && header.t1_ns <= arrival_ns.unwrap_or(SWIFT_MAX_TIME_NS);
    }
    let Some((kind, header)) = FalconReplyKind::of(packet.kind) else {
        return packet.size_bytes == 0 && !packet.ecn_marked;
    };
    let base = reply_base(header.acknowledgment);
    let detail = reply_detail(header.acknowledgment);
    let detail_fits = match kind {
        FalconReplyKind::Ack => detail == 0,
        FalconReplyKind::ExtendedAck => detail <= 1,
        FalconReplyKind::Nack => detail < sender.window.next,
    };
    let (departed, time_ns) = (ack_meta_departed(header.meta), ack_meta_time(header.meta));
    let times_fit = match arrival_ns {
        Some(now_ns) => departed && header.t1_ns <= now_ns && time_ns <= now_ns - header.t1_ns,
        None => departed || header.t1_ns <= time_ns,
    };
    packet.size_bytes == reply_bytes(kind)
        && base <= receiver.base
        && detail_fits
        && ack_meta_valid(header.meta)
        && header.t1_ns <= SWIFT_MAX_TIME_NS
        && times_fit
}

/// Whether the row beside an extended ACK has only bits of packets that have left.
pub(super) fn row_agrees(
    image: &SimulationImage,
    packet: &crate::PacketDescriptor,
    row: &crate::SackReply,
) -> bool {
    let (Some((kind, header)), Some(sender)) = (
        FalconReplyKind::of(packet.kind),
        image.falcon_sender(packet.flow),
    ) else {
        return false;
    };
    let reply = FalconReply {
        kind,
        header,
        bitmap: row.bitmap(),
    };
    *row == crate::SackReply::of_bitmap(reply.bitmap) && {
        let base = reply_base(reply.header.acknowledgment);
        bits_fit(reply.bitmap, sender.window.next.saturating_sub(base))
    }
}

/// Upper bounds on what one flow can still do until the stop time.
#[derive(Clone, Copy)]
pub(super) struct Bounds {
    /// Data packets that leave.
    pub sends: u128,
    /// Packets that can be on the way at once.
    pub flight: u128,
}

/// A packet leaves for the first time or again. It leaves again after it was found lost: at most once
/// for each extended ACK that covers it, at most once in `min_rto_ns` by a timeout, and as a probe
/// at most once in `min_tlp_ns` for the whole flow. `ack_ns` is the time of the shortest reply on
/// the last link, `replies` the number of replies that are already on the way.
pub(super) fn bounds(
    generator: &FlowGeneratorState,
    sender: &FalconSender,
    first_ns: Option<u64>,
    stop_ns: u64,
    ack_ns: u64,
    replies: u64,
) -> Bounds {
    let ended = matches!(
        generator.next_emission.status,
        GeneratorStatus::Finished | GeneratorStatus::Stopped
    );
    let flight = sender.window.repeats.len() as u128;
    let Some(first_ns) = first_ns.filter(|_| !ended) else {
        return Bounds { sends: 0, flight };
    };
    let replies = u128::from(replies) + u128::from(stop_ns.saturating_sub(first_ns) / ack_ns) + 1;
    let timeouts = ticks_from(first_ns, stop_ns, sender.control.min_rto_ns);
    let probes = ticks_from(first_ns, stop_ns, sender.config.min_tlp_ns);
    let left = u128::from(sender.packets - sender.window.base);
    Bounds {
        sends: left + flight * (replies + timeouts) + probes,
        flight,
    }
}

impl Bounds {
    /// Ticks and timeouts of the sender. Each step of the sender sets at most one of each: a frame, a
    /// reply, a tick or a timeout. A timeout finds a packet lost or decides a probe.
    pub(super) fn timers(self, replies: u64) -> u128 {
        let expiries = 2 * self.sends + self.flight + u128::from(replies) + 1;
        let ticks = self.sends + u128::from(replies) + expiries + 1;
        let timeouts = self.sends + u128::from(replies) + ticks + expiries;
        ticks + timeouts
    }
}
