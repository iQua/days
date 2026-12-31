//! The words of a Falcon queue pair on the devices. `kernels/falcon.inc` names those of the two
//! records (`FS_*`, `FR_*`), which stand in the Swift region. The row of
//! a sender is in device_mechanism.rs.
#![cfg_attr(
    not(any(feature = "cuda", all(feature = "metal", target_vendor = "apple"))),
    allow(dead_code)
)]
use crate::falcon::{FalconReceiver, FalconRecovery, FalconSender};
use crate::falcon_window::FalconRepeats;
use crate::{HostState, SwiftRxReservation};

const RECEIVER_MARKER: u64 = 8;
const NONE: u64 = u64::MAX;
const SENDER_WORDS: usize = 37;
const RECEIVER_WORDS: usize = 29;

fn pair(low: u32, high: u32) -> u64 {
    u64::from(low) | u64::from(high) << 32
}

fn sender_len(sender: &FalconSender) -> usize {
    let window = &sender.window;
    SENDER_WORDS + 2 * window.open.len() + 3 * window.repeats.len()
}

fn receiver_len(receiver: &FalconReceiver) -> usize {
    RECEIVER_WORDS + 2 * receiver.pool.ring.len()
}

/// The record of a sender, in the order of the constants `FS_*`.
fn push_sender(s: &FalconSender, words: &mut Vec<u64>) {
    let (k, c, w) = (&s.control, &s.config, &s.window);
    words.extend([
        s.packets,
        k.mtu_bytes,
        k.total_bytes,
        k.base_target_ns + k.hop_ns * u64::from(k.forward_hops),
        k.min_cwnd_q16,
        k.max_cwnd_packets * crate::swift::SWIFT_Q16,
        pair(k.ai_q16, k.beta_q16),
        pair(k.max_cut_q16, k.ema_q16),
        k.min_rto_ns,
        u64::from(k.rx_target)
            | u64::from(c.ooo_threshold) << 8
            | u64::from(c.ar_rate) << 16
            | u64::from(c.recovery == FalconRecovery::RackTlp) << 24
            | u64::from(c.tx_window) << 32,
        pair(c.rack_factor_q16, c.tlp_factor_q16),
        c.min_tlp_ns,
        c.ar_threshold_q16,
        pair(c.max_timeouts, c.max_early),
        w.repeats.len() as u64,
        w.base,
        w.next,
        w.unacknowledged,
        w.lost,
        w.repeated,
        s.rack_xmit_ns,
        s.rack_limit,
        s.rack_sent_ns,
        s.rack_rto_ns,
        s.tlp_pto_ns,
        s.last_activity_ns,
        s.departures,
        u64::from(s.probed)
            | u64::from(s.probe) << 1
            | u64::from(s.failed) << 2
            | u64::from(k.has_sample) << 3
            | u64::from(k.ncwnd_direction) << 4,
        k.fcwnd_q16,
        k.ncwnd_q16,
        k.fabric_marker_ns,
        k.nic_marker_ns,
        k.inter_packet_gap_ns,
        k.last_send_ns,
        k.smoothed_rtt_ns,
        k.smoothed_delay_ns,
        k.rto_ns,
    ]);
    words.extend(w.open.iter().chain(&w.waiting));
    words.extend(w.repeats.iter().map(|r| pair(r.timeouts, r.early)));
    words.extend(&w.departures);
}

/// The record of a receiver, in the order of the constants `FR_*`.
fn push_receiver(r: &FalconReceiver, words: &mut Vec<u64>) {
    let (c, p) = (&r.config, &r.pool);
    words.extend([
        r.packets,
        r.mtu_bytes,
        r.total_bytes,
        pair(r.ema_q16, c.rx_window),
        c.ack_timeout_ns,
        c.rx_packets,
        c.rx_bytes,
        c.rx_service_bps,
        p.ring.len() as u64,
        r.base,
        r.t1_ns,
        r.t2_ns,
        u64::from(r.label) | u64::from(r.own) << 32 | u64::from(r.ack_timer_armed) << 33,
        r.ack_due_ns.unwrap_or(NONE),
        p.used_bytes,
        p.packets_ema_q16,
        p.bytes_ema_q16 as u64,
        (p.bytes_ema_q16 >> 64) as u64,
        p.last_finish_ns,
        pair(p.head, p.held),
    ]);
    words.extend(r.arrived);
    words.push(r.ack_timer_payload.0);
    words.extend(p.ring.iter().flat_map(|e| [e.finish_ns, e.bytes]));
}

/// Reads the state of a sender. The parameters are those of the image, and the words that they
/// give must be those of the record.
fn read_sender(words: &[u64], s: &mut FalconSender) -> bool {
    let w = &mut s.window;
    [w.base, w.next, w.unacknowledged, w.lost, w.repeated] = words[15..20].try_into().unwrap();
    [
        s.rack_xmit_ns,
        s.rack_limit,
        s.rack_sent_ns,
        s.rack_rto_ns,
        s.tlp_pto_ns,
        s.last_activity_ns,
        s.departures,
    ] = words[20..27].try_into().unwrap();
    let flags = words[27];
    [s.probed, s.probe, s.failed] = [0, 1, 2].map(|bit| flags >> bit & 1 != 0);
    let k = &mut s.control;
    k.has_sample = flags >> 3 & 1 != 0;
    k.ncwnd_direction = (flags >> 4 & 1) as u8;
    k.has_sent = s.departures > 0;
    [
        k.fcwnd_q16,
        k.ncwnd_q16,
        k.fabric_marker_ns,
        k.nic_marker_ns,
        k.inter_packet_gap_ns,
        k.last_send_ns,
        k.smoothed_rtt_ns,
        k.smoothed_delay_ns,
        k.rto_ns,
    ] = words[28..37].try_into().unwrap();
    let (rings, rest) = words[SENDER_WORDS..].split_at(2 * w.open.len());
    let (open, waiting) = rings.split_at(w.open.len());
    w.open.copy_from_slice(open);
    w.waiting.copy_from_slice(waiting);
    let (repeats, departures) = rest.split_at(w.repeats.len());
    for (repeat, word) in w.repeats.iter_mut().zip(repeats) {
        *repeat = FalconRepeats {
            timeouts: *word as u32,
            early: (*word >> 32) as u32,
        };
    }
    w.departures.copy_from_slice(departures);
    let mut again = Vec::with_capacity(words.len());
    push_sender(s, &mut again);
    again == words
}

fn read_receiver(words: &[u64], r: &mut FalconReceiver) -> bool {
    let flags = words[12];
    [r.base, r.t1_ns, r.t2_ns] = words[9..12].try_into().unwrap();
    r.label = flags as u32;
    r.own = flags >> 32 & 1 != 0;
    r.ack_timer_armed = flags >> 33 & 1 != 0;
    r.ack_due_ns = (words[13] != NONE).then_some(words[13]);
    let p = &mut r.pool;
    [p.used_bytes, p.packets_ema_q16] = words[14..16].try_into().unwrap();
    p.bytes_ema_q16 = u128::from(words[16]) | u128::from(words[17]) << 64;
    p.last_finish_ns = words[18];
    (p.head, p.held) = (words[19] as u32, (words[19] >> 32) as u32);
    r.arrived.copy_from_slice(&words[20..28]);
    let (entries, _) = words[RECEIVER_WORDS..].as_chunks::<2>();
    for (entry, &[finish_ns, bytes]) in p.ring.iter_mut().zip(entries) {
        *entry = SwiftRxReservation { finish_ns, bytes };
    }
    let mut again = Vec::with_capacity(words.len());
    push_receiver(r, &mut again);
    again == words
}

/// The words of all records, those that [`append`] writes.
pub(crate) fn region_words(hosts: &[HostState]) -> Option<usize> {
    let mut lengths = hosts.iter().filter_map(HostState::falcon).flat_map(|host| {
        let senders = host.senders.values().map(sender_len);
        senders.chain(host.receivers.values().map(receiver_len))
    });
    lengths.try_fold(0_usize, usize::checked_add)
}

/// Appends the records of every host. The receiver row of a flow at `rows` leads to both.
pub(crate) fn append(hosts: &[HostState], rows: usize, state: &mut Vec<u64>) {
    let row =
        |flow: crate::FlowId| rows + flow.0 as usize * crate::device_sizing::TCP_RECEIVER_WORDS;
    for host in hosts.iter().filter_map(HostState::falcon) {
        for (&flow, sender) in &host.senders {
            state[row(flow) + 2] = state.len() as u64;
            push_sender(sender, state);
        }
        for (&flow, receiver) in &host.receivers {
            state[row(flow)] = RECEIVER_MARKER;
            state[row(flow) + 1] = state.len() as u64;
            push_receiver(receiver, state);
        }
    }
}

/// Reads the records in the order of [`append`].
pub(crate) fn decode(mut words: &[u64], hosts: &mut [HostState]) -> Result<(), &'static str> {
    const BAD: &str = "invalid device Falcon record";
    let mut next = |length: usize| {
        let (record, rest) = words.split_at_checked(length).ok_or(BAD)?;
        words = rest;
        Ok(record)
    };
    for host in hosts.iter_mut().filter_map(HostState::falcon_mut) {
        for sender in host.senders.values_mut() {
            if !read_sender(next(sender_len(sender))?, sender) {
                return Err(BAD);
            }
        }
        for receiver in host.receivers.values_mut() {
            if !read_receiver(next(receiver_len(receiver))?, receiver) {
                return Err(BAD);
            }
        }
    }
    Ok(())
}
