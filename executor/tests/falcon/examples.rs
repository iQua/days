//! The cases of `proofs/Proof/Falcon/Examples.lean`, with its numbers and in its order.
//!
//! The two cases of PLB and the case of the label need `plb`. Here they check what this transport
//! gives to it: the four numbers of an acknowledgment. The case of `accept` is one of the join.

use days_executor::SwiftAckHeader;
use days_executor::falcon::{
    FalconConfig, FalconLimit, FalconReply, FalconReplyKind, check_config, on_ack_timer,
    reply_bytes, reply_word,
};
use days_executor::falcon_cc::pace_ns;
use days_executor::swift::pack_ack_meta;
use days_executor::validate::swift::validate_sender_config;

use crate::both::{Rx, Tx, config_of, control_of};
use crate::reference::{
    Choice, Config, Control, Data, Need, Packet, Place, Recovery, Sender, Verdict,
};

const STOP: u64 = 1_000_000_000;

pub fn cfg() -> Config {
    Config {
        mtu: 1000,
        total: 20_000,
        min_rto: 100_000,
        base_target: 10_000,
        hop: 0,
        hops: 4,
        flow_scale: 0,
        min_cwnd: 655,
        max_cwnd_packets: 64,
        ai: 65_536,
        beta: 52_429,
        max_cut: 32_768,
        ema: 65_536,
        rx_target: 16,
        first_fcwnd: 524_288,
        first_ncwnd: 1_048_576,
        recovery: Recovery::Distance,
        ooo_threshold: 2,
        rack_factor: 16_384,
        tlp_factor: 131_072,
        min_tlp: 5000,
        tx_window: 512,
        rx_window: 8,
        ar_threshold: 131_072,
        ar_rate: 2,
        ack_timeout: 1000,
        max_timeouts: 3,
        max_early: 7,
        rx_packets: 64,
        rx_bytes: 64_000,
        rx_service: 100_000_000_000,
    }
}

fn rack() -> Config {
    Config {
        recovery: Recovery::RackTlp,
        ..cfg()
    }
}

fn fly(t: u128) -> Packet {
    Packet {
        place: Place::InFlight,
        sent: t,
        rack_due: None,
        timeouts: 0,
        early: 0,
    }
}

fn again(t: u128, n: u128) -> Packet {
    Packet { early: n, ..fly(t) }
}

fn lost(t: u128) -> Packet {
    Packet {
        place: Place::Waiting { probe: false },
        early: 1,
        ..fly(t)
    }
}

fn arrived(t: u128) -> Packet {
    Packet {
        place: Place::Acked,
        ..fly(t)
    }
}

/// Both windows as in `cfg`, smoothed RTT 10000 ns.
fn sender(c: Config, packets: &[Packet]) -> Sender {
    let first = Sender::new(&c);
    Sender {
        departures: packets.len() as u128,
        packets: packets.to_vec(),
        control: Control {
            has_sample: true,
            srtt: 10_000,
            sdelay: 5000,
            ..first.control
        },
        ..first
    }
}

fn windows(mut s: Sender, fcwnd: u128, ncwnd: u128) -> Sender {
    s.control.fcwnd = fcwnd;
    s.control.ncwnd = ncwnd;
    s
}

fn tx(c: Config, packets: &[Packet]) -> Tx {
    Tx::with(c, sender(c, packets))
}

/// `(place, left at, RACK timer, timeouts, early)` as in the examples.
type P = (u8, u128, u128, u128, u128);

fn code(p: &Packet) -> P {
    let place = match p.place {
        Place::InFlight => 0,
        Place::Waiting { probe: false } => 1,
        Place::Waiting { probe: true } => 2,
        Place::Acked => 3,
    };
    let rack = p.rack_due.unwrap_or(0);
    (place, p.sent, rack, p.timeouts, p.early)
}

/// Base, packets, `fcwnd`. `Tx::compare` has shown that the code has the same.
fn view(tx: &Tx) -> (u128, Vec<P>, u128) {
    let s = &tx.plain;
    (
        s.base,
        s.packets.iter().map(code).collect(),
        s.control.fcwnd,
    )
}

#[derive(Clone, Copy)]
enum Kind {
    Back,
    Eack(u64, bool),
    Nack(u64),
}

/// A reply to a packet that left at `t1`, arrived 5000 ns later and was answered at once.
fn reply(kind: Kind, base: u64, t1: u64) -> FalconReply {
    leveled(kind, base, t1, 0)
}

fn leveled(kind: Kind, base: u64, t1: u64, level: u8) -> FalconReply {
    let (kind, detail, bits) = match kind {
        Kind::Back => (FalconReplyKind::Ack, 0, 0),
        Kind::Eack(bits, own) => (FalconReplyKind::ExtendedAck, u64::from(own), bits),
        Kind::Nack(psn) => (FalconReplyKind::Nack, psn, 0),
    };
    FalconReply {
        kind,
        header: SwiftAckHeader {
            acknowledgment: reply_word(base, detail),
            t1_ns: t1,
            meta: pack_ack_meta(t1 + 5000, level, false),
        },
        bitmap: [bits, 0],
    }
}

/// The reply reaches the sender 5000 ns after it left.
#[track_caller]
fn after(tx: &mut Tx, kind: Kind, base: u64, t1: u64) -> Option<[u128; 4]> {
    let taken = tx.reply(t1 + 5000, t1 + 10_000, reply(kind, base, t1));
    taken.expect("the reply is refused")
}

fn data(psn: u128, t1: u128, ar: bool, er: bool) -> Data {
    let bytes = 1000;
    Data {
        psn,
        bytes,
        t1,
        ar,
        er,
    }
}

/// The replies with their times.
#[track_caller]
fn arrivals(rx: &mut Rx, packets: &[(u64, Data)]) -> Vec<(u64, FalconReply)> {
    let mut out = Vec::new();
    for (now, p) in packets {
        let (_, reply) = rx.data(*now, *p, 0).expect("the packet is refused");
        out.extend(reply.map(|r| (*now, r)));
    }
    out
}

/// Base, bitmap, OWN, time of the coalescing timer (0 for none).
fn state(rx: &Rx) -> (u128, u128, bool, u128) {
    let r = &rx.plain;
    let bits = r
        .arrived
        .iter()
        .rev()
        .fold(0, |b, bit| b << 1 | u128::from(*bit));
    (r.base, bits, r.own, r.ack_due.unwrap_or(0))
}

/* 0. Parameters */

#[test]
fn parameters_are_valid() {
    let default = Config {
        max_cwnd_packets: 1000,
        ..cfg()
    };
    for (c, config) in [
        (cfg(), config_of(&cfg())),
        (rack(), config_of(&rack())),
        (default, FalconConfig::default_for(1000)),
    ] {
        let control = control_of(&c);
        assert_eq!(check_config(&control, &config), Ok(()));
        assert!(validate_sender_config(&control, 4, STOP).is_ok());
    }
}

/// Section 10 has `rxWindow := 513`. The others follow the ranges of `Config.valid`.
#[test]
fn a_parameter_out_of_its_range_is_named() {
    let control = control_of(&cfg());
    let ok = config_of(&cfg());
    let most = 64 * 65_536;
    let wrong: [(FalconLimit, FalconConfig); 25] = [
        (
            FalconLimit::FirstFcwnd,
            FalconConfig {
                first_fcwnd_q16: 654,
                ..ok
            },
        ),
        (
            FalconLimit::FirstFcwnd,
            FalconConfig {
                first_fcwnd_q16: most + 1,
                ..ok
            },
        ),
        (
            FalconLimit::FirstNcwnd,
            FalconConfig {
                first_ncwnd_q16: 65_535,
                ..ok
            },
        ),
        (
            FalconLimit::FirstNcwnd,
            FalconConfig {
                first_ncwnd_q16: most + 1,
                ..ok
            },
        ),
        (
            FalconLimit::OooThreshold,
            FalconConfig {
                ooo_threshold: 128,
                ..ok
            },
        ),
        (
            FalconLimit::RackFactor,
            FalconConfig {
                rack_factor_q16: 0,
                ..ok
            },
        ),
        (
            FalconLimit::TlpFactor,
            FalconConfig {
                tlp_factor_q16: 0,
                ..ok
            },
        ),
        (
            FalconLimit::MinTlp,
            FalconConfig {
                min_tlp_ns: 0,
                ..ok
            },
        ),
        (FalconLimit::TxWindow, FalconConfig { tx_window: 0, ..ok }),
        (
            FalconLimit::TxWindow,
            FalconConfig {
                tx_window: 1025,
                ..ok
            },
        ),
        (FalconLimit::RxWindow, FalconConfig { rx_window: 0, ..ok }),
        (
            FalconLimit::RxWindow,
            FalconConfig {
                rx_window: 513,
                ..ok
            },
        ),
        (
            FalconLimit::ArThreshold,
            FalconConfig {
                ar_threshold_q16: most + 1,
                ..ok
            },
        ),
        (FalconLimit::ArRate, FalconConfig { ar_rate: 16, ..ok }),
        (
            FalconLimit::AckTimeout,
            FalconConfig {
                ack_timeout_ns: 0,
                ..ok
            },
        ),
        (
            FalconLimit::MaxTimeouts,
            FalconConfig {
                max_timeouts: 0,
                ..ok
            },
        ),
        (FalconLimit::MaxEarly, FalconConfig { max_early: 0, ..ok }),
        (
            FalconLimit::RxPackets,
            FalconConfig {
                rx_packets: 0,
                ..ok
            },
        ),
        (
            FalconLimit::RxPackets,
            FalconConfig {
                rx_packets: 4097,
                ..ok
            },
        ),
        (
            FalconLimit::RxBytes,
            FalconConfig {
                rx_bytes: 999,
                ..ok
            },
        ),
        (
            FalconLimit::RxService,
            FalconConfig {
                rx_service_bps: 0,
                ..ok
            },
        ),
        (
            FalconLimit::FirstFcwnd,
            FalconConfig {
                first_fcwnd_q16: 0,
                ..ok
            },
        ),
        (
            FalconLimit::OooThreshold,
            FalconConfig {
                ooo_threshold: u32::MAX,
                ..ok
            },
        ),
        (FalconLimit::RxBytes, FalconConfig { rx_bytes: 0, ..ok }),
        (
            FalconLimit::FirstNcwnd,
            FalconConfig {
                first_ncwnd_q16: 0,
                ..ok
            },
        ),
    ];
    for (limit, config) in wrong {
        assert_eq!(check_config(&control, &config), Err(limit), "{config:?}");
    }
    let mut no_timeout = control;
    no_timeout.min_rto_ns = 0;
    assert_eq!(check_config(&no_timeout, &ok), Err(FalconLimit::MinRto));
    let mut long = control;
    long.total_bytes = 1000 * (1 << 32);
    assert_eq!(check_config(&long, &ok), Err(FalconLimit::Packets));
    let mut large = control;
    large.mtu_bytes = 1 << 50;
    let config = FalconConfig {
        rx_bytes: 1 << 50,
        rx_service_bps: 1,
        ..ok
    };
    assert_eq!(check_config(&large, &config), Err(FalconLimit::RxTime));
}

/* 1. The receiver: when an ACK leaves (pp. 76-77) */

#[test]
fn with_ar_the_ack_leaves_at_once() {
    let mut rx = Rx::new(cfg());
    let out = arrivals(&mut rx, &[(5000, data(0, 0, true, false))]);
    assert_eq!(state(&rx), (1, 0, false, 0));
    assert_eq!(out, [(5000, reply(Kind::Back, 1, 0))]);
}

fn two_without_ar() -> Rx {
    let mut rx = Rx::new(cfg());
    let first = (5000, data(0, 0, false, false));
    let second = (5080, data(1, 80, false, false));
    assert_eq!(arrivals(&mut rx, &[first, second]), []);
    rx
}

#[test]
fn without_ar_the_timer_starts_once() {
    assert_eq!(state(&two_without_ar()), (2, 0, false, 6000));
}

#[test]
fn the_timer_sends_one_ack_for_both() {
    let mut rx = two_without_ar();
    assert_eq!(rx.ack_timer(5999), None);
    assert_eq!(rx.ack_timer(6000), Some(reply_after_drain()));
    assert_eq!(state(&rx), (2, 0, false, 0));
}

/// In the specification nothing leaves the buffer in this case, and the level is 1. Here both
/// packets leave it at 5080 and 5160, so the level at 6000 is 0. The case with its own number is
/// the next one.
fn reply_after_drain() -> FalconReply {
    reply(Kind::Back, 2, 80)
}

#[test]
fn the_timer_sends_the_level_of_the_buffer() {
    let mut slow = cfg();
    // 80 microseconds for each packet: both are still in the buffer.
    slow.rx_service = 100_000_000;
    let mut rx = Rx::new(slow);
    arrivals(
        &mut rx,
        &[
            (5000, data(0, 0, false, false)),
            (5080, data(1, 80, false, false)),
        ],
    );
    assert_eq!(rx.ack_timer(6000), Some(leveled(Kind::Back, 2, 80, 1)));
}

#[test]
fn an_ar_packet_stops_the_timer() {
    let mut rx = Rx::new(cfg());
    let first = (5000, data(0, 0, false, false));
    let second = (5080, data(1, 80, true, false));
    let out = arrivals(&mut rx, &[first, second]);
    assert_eq!(state(&rx), (2, 0, false, 0));
    // Packet 0 leaves the buffer at 5080, so it still counts.
    assert_eq!(out, [(5080, leveled(Kind::Back, 2, 80, 1))]);
}

#[test]
fn an_immediate_ack_leaves_one_event_for_the_next_deadline() {
    let mut rx = Rx::new(cfg());
    assert!(!rx.code.ack_timer_armed);
    assert_ne!(
        rx.code.ack_timer_payload,
        control_of(&rx.c).pacing_timer_payload
    );
    rx.data(5000, data(0, 0, false, false), 0).unwrap();
    assert_eq!(rx.code.ack_due_ns, Some(6000));
    // The host posts the event. An immediate ACK cancels the deadline only.
    rx.code.ack_timer_armed = true;
    rx.data(5080, data(1, 80, true, false), 1).unwrap();
    assert_eq!(rx.code.ack_due_ns, None);
    assert!(rx.code.ack_timer_armed);
    rx.data(5160, data(2, 160, false, false), 2).unwrap();
    assert_eq!(rx.code.ack_due_ns, Some(6160));
    assert!(rx.code.ack_timer_armed);
    // The old event is early. The host can now post its replacement.
    assert_eq!(rx.ack_timer(6000), None);
    assert!(!rx.code.ack_timer_armed);
    assert_eq!(rx.code.ack_due_ns, Some(6160));
    rx.code.ack_timer_armed = true;
    assert_eq!(rx.ack_timer(6160), Some(reply(Kind::Back, 3, 160)));
    assert!(!rx.code.ack_timer_armed);
    assert_eq!(rx.code.ack_due_ns, None);
}

#[test]
fn the_example_of_the_text() {
    let mut slow = cfg();
    slow.rx_service = 10_000_000_000;
    let mut rx = Rx::new(slow);
    let out = arrivals(
        &mut rx,
        &[
            (5080, data(1, 80, false, false)),
            (5160, data(2, 160, false, false)),
            (5240, data(3, 240, true, false)),
        ],
    );
    assert_eq!(state(&rx), (0, 14, false, 0));
    assert_eq!(out, [(5240, leveled(Kind::Eack(14, false), 0, 240, 1))]);
}

#[test]
fn the_missing_packet_closes_the_gap() {
    let mut rx = Rx::with(cfg(), 0, 14, false);
    let out = arrivals(&mut rx, &[(15_000, data(0, 10_000, true, false))]);
    assert_eq!(state(&rx), (4, 0, false, 0));
    assert_eq!(out, [(15_000, reply(Kind::Back, 4, 10_000))]);
}

#[test]
fn it_closes_only_the_first_gap() {
    let mut rx = Rx::with(cfg(), 0, 22, false);
    let out = arrivals(&mut rx, &[(15_000, data(0, 10_000, true, false))]);
    assert_eq!(state(&rx), (3, 2, false, 0));
    assert_eq!(out, [(15_000, reply(Kind::Eack(2, false), 3, 10_000))]);
}

/* 2. The receiver: packets that it drops (pp. 83-84) */

#[test]
fn a_duplicate_below_the_window() {
    let mut rx = Rx::with(cfg(), 1, 0, false);
    let out = arrivals(&mut rx, &[(105_000, data(0, 100_000, true, false))]);
    assert_eq!((state(&rx), out), ((1, 0, false, 106_000), vec![]));
    assert_eq!(rx.ack_timer(106_000), Some(reply(Kind::Back, 1, 100_000)));
}

#[test]
fn a_duplicate_probe_is_answered_at_once() {
    let mut rx = Rx::with(cfg(), 1, 0, false);
    let out = arrivals(&mut rx, &[(105_000, data(0, 100_000, true, true))]);
    assert_eq!(state(&rx), (1, 0, false, 0));
    assert_eq!(out, [(105_000, reply(Kind::Eack(0, false), 1, 100_000))]);
}

#[test]
fn a_new_probe_gets_an_eack() {
    let mut rx = Rx::new(cfg());
    let out = arrivals(&mut rx, &[(5000, data(0, 0, true, true))]);
    assert_eq!(state(&rx), (1, 0, false, 0));
    assert_eq!(out, [(5000, reply(Kind::Eack(0, false), 1, 0))]);
}

#[test]
fn a_duplicate_inside_the_window() {
    let mut rx = Rx::with(cfg(), 0, 14, false);
    let taken = rx.data(5000, data(2, 0, true, false), 0);
    assert_eq!(taken, Some((Verdict::Duplicate, None)));
    assert_eq!(state(&rx), (0, 14, false, 6000));
}

#[test]
fn the_boundary_of_the_window() {
    let mut rx = Rx::new(cfg());
    let eack = reply(Kind::Eack(128, false), 0, 0);
    let inside = rx.data(5000, data(7, 0, true, false), 0);
    assert_eq!(inside, Some((Verdict::Accept, Some(eack))));
    assert_eq!(state(&rx), (0, 128, false, 0));
    let mut rx = Rx::new(cfg());
    let outside = rx.data(5000, data(8, 0, true, false), 0);
    assert_eq!(outside, Some((Verdict::Outside, None)));
    assert_eq!(state(&rx), (0, 0, true, 6000));
}

#[test]
fn own_makes_the_next_ack_an_eack() {
    let mut rx = Rx::with(cfg(), 0, 0, true);
    rx.code.ack_due_ns = Some(6000);
    rx.plain.ack_due = Some(6000);
    rx.code.t2_ns = 5000;
    rx.plain.t2 = 5000;
    let eack = reply(Kind::Eack(0, true), 0, 0);
    assert_eq!(rx.ack_timer(6000), Some(eack));
    assert_eq!(state(&rx), (0, 0, false, 0));
}

fn small_buffer() -> Rx {
    Rx::new(Config {
        rx_packets: 2,
        ..cfg()
    })
}

#[test]
fn a_full_buffer_sends_a_nack() {
    let mut rx = small_buffer();
    let out = arrivals(
        &mut rx,
        &[
            (5000, data(0, 0, false, false)),
            (5010, data(1, 10, false, false)),
            (5020, data(2, 20, true, false)),
        ],
    );
    assert_eq!(state(&rx), (2, 0, false, 6000));
    assert_eq!(rx.plain.pool.held[0].0, 5080);
    assert_eq!(out, [(5020, leveled(Kind::Nack(2), 2, 20, 31))]);
}

#[test]
fn a_packet_that_leaves_makes_room() {
    let mut rx = small_buffer();
    let first = (5000, data(0, 0, false, false));
    let second = (5010, data(1, 10, false, false));
    // Packet 0 leaves at 5080.
    let third = (5090, data(2, 90, false, false));
    assert_eq!(arrivals(&mut rx, &[first, second, third]), []);
    assert_eq!(state(&rx), (3, 0, false, 6000));
    let held: Vec<_> = rx.plain.pool.held.iter().map(|p| p.0).collect();
    assert_eq!(held, [5160, 5240]);
}

#[test]
fn sizes_of_the_replies() {
    let kinds = [
        FalconReplyKind::Ack,
        FalconReplyKind::ExtendedAck,
        FalconReplyKind::Nack,
    ];
    assert_eq!(kinds.map(reply_bytes), [94, 134, 102]);
    assert_eq!(kinds.map(|k| reply_bytes(k) - 62), [32, 72, 40]);
}

/* 3. What may leave (pp. 70-71, 93-94) */

#[track_caller]
fn choices(packets: &[Packet], cases: &[(u128, u128, Choice)]) {
    for (fcwnd, ncwnd, expected) in cases {
        let tx = Tx::with(cfg(), windows(sender(cfg(), packets), *fcwnd, *ncwnd));
        assert_eq!(tx.plain.choice(&cfg()), *expected, "{fcwnd} {ncwnd}");
    }
}

const fn repeat(psn: u128) -> Choice {
    Choice::Again { psn, probe: false }
}

#[test]
fn the_integer_part_of_the_window() {
    choices(&[fly(0)], &[(180_224, 1_048_576, Choice::First)]);
    choices(&[fly(0), fly(80)], &[(180_224, 1_048_576, Choice::Nothing)]);
}

#[test]
fn below_one_packet() {
    choices(&[], &[(16_384, 1_048_576, Choice::First)]);
    choices(&[fly(0)], &[(16_384, 1_048_576, Choice::Nothing)]);
    assert_eq!(pace_ns(16_384, 10_000), 40_000);
}

#[test]
fn the_two_windows_count_differently() {
    choices(
        &[fly(0), arrived(80), arrived(160), fly(240)],
        &[
            (524_288, 196_608, Choice::First),
            (524_288, 131_072, Choice::Nothing),
            (262_144, 1_048_576, Choice::Nothing),
        ],
    );
}

#[test]
fn a_repetition_counts_against_repeated_packets() {
    choices(
        &[lost(0), fly(80), fly(160)],
        &[(524_288, 131_072, repeat(0))],
    );
    choices(
        &[again(0, 1), again(80, 1), lost(160)],
        &[
            (524_288, 131_072, Choice::Nothing),
            (524_288, 196_608, repeat(2)),
        ],
    );
}

#[test]
fn a_repetition_lies_below_fcwnd() {
    choices(
        &[fly(0), fly(80), lost(160)],
        &[
            (131_072, 1_048_576, Choice::Nothing),
            (196_608, 1_048_576, repeat(2)),
        ],
    );
}

#[test]
fn repetitions_leave_in_order() {
    let packets = [fly(0), lost(80), lost(160)];
    choices(&packets, &[(524_288, 1_048_576, repeat(1))]);
}

/// The bit of the packet that leaves next, after `departures` others.
#[track_caller]
fn ack_request(mut s: Sender, departures: u128) -> bool {
    s.departures = departures;
    let mut tx = Tx::with(cfg(), s);
    tx.frame(1_000_000).expect("a packet leaves").ar
}

#[test]
fn which_packets_ask_for_an_ack() {
    let bits: Vec<_> = (0..5).map(|n| ack_request(sender(cfg(), &[]), n)).collect();
    assert_eq!(bits, [false, false, false, true, false]);
    let small = |fcwnd| windows(sender(cfg(), &[]), fcwnd, 1_048_576);
    assert!(ack_request(small(131_072), 0));
    assert!(!ack_request(small(131_073), 0));
    let mut last = sender(cfg(), &[]);
    last.base = 19;
    assert!(ack_request(last, 0));
    let probe = Packet {
        place: Place::Waiting { probe: true },
        ..lost(0)
    };
    assert!(ack_request(sender(cfg(), &[probe]), 0));
}

/* 4. Lost by distance (pp. 73-74) */

fn five() -> [Packet; 5] {
    [1000, 1080, 1160, 1240, 1320].map(fly)
}

#[test]
fn more_than_the_threshold_below_the_highest() {
    let mut tx = tx(cfg(), &five());
    after(&mut tx, Kind::Eack(8, false), 0, 1240);
    let packets = vec![
        (1, 1000, 0, 0, 1),
        (0, 1080, 0, 0, 0),
        (0, 1160, 0, 0, 0),
        (3, 1240, 0, 0, 0),
        (0, 1320, 0, 0, 0),
    ];
    assert_eq!(view(&tx), (0, packets, 266_240));
}

#[test]
fn the_check_of_recency() {
    for (t, head, fcwnd) in [
        (1240, (1, 1240, 0, 0, 2), 532_480),
        (1241, (0, 1241, 0, 0, 1), 532_480),
    ] {
        let mut tx = tx(cfg(), &[again(t, 1), fly(1080), fly(1160), fly(1240)]);
        after(&mut tx, Kind::Eack(8, false), 0, 1240);
        assert_eq!((code(&tx.plain.packets[0]), view(&tx).2), (head, fcwnd));
    }
}

#[test]
fn a_plain_ack_starts_no_search() {
    let mut tx = tx(cfg(), &[fly(1000), fly(1080)]);
    after(&mut tx, Kind::Back, 1, 1000);
    assert_eq!(view(&tx), (1, vec![(0, 1080, 0, 0, 0)], 532_480));
}

#[test]
fn a_burst_cuts_the_window_once() {
    let packets: Vec<_> = (0..8).map(|n| fly(1000 + 80 * n)).collect();
    let mut tx = tx(cfg(), &packets);
    after(&mut tx, Kind::Eack(128, false), 0, 1560);
    let places: Vec<_> = view(&tx).1.iter().map(|p| p.0).collect();
    assert_eq!(places, [1, 1, 1, 1, 1, 0, 0, 3]);
    let k = tx.plain.control;
    assert_eq!((k.fcwnd, k.fabric_marker), (266_240, 11_560));
}

/// The EACK moves the marker to 1240 and then reveals the loss. An RTT below the average does not
/// cut the window, one above it does.
#[test]
fn the_guard_takes_the_smoothed_rtt() {
    for (half, srtt, fcwnd, marker) in
        [(4000, 9750, 532_480, 1240), (6000, 10_250, 266_240, 13_240)]
    {
        let c = Config { ema: 8192, ..cfg() };
        let mut tx = tx(c, &[fly(1000), fly(1080), fly(1160), fly(1240)]);
        let mut eack = reply(Kind::Eack(8, false), 0, 1240);
        eack.header.meta = pack_ack_meta(1240 + half, 0, false);
        let taken = tx.reply(1240 + half, 1240 + 2 * half, eack);
        taken.expect("the reply is refused");
        assert_eq!(code(&tx.plain.packets[0]), (1, 1000, 0, 0, 1));
        let k = tx.plain.control;
        assert_eq!((k.srtt, k.fcwnd, k.fabric_marker), (srtt, fcwnd, marker));
    }
}

#[test]
fn the_fifth_repetition() {
    let packets = [again(1000, 4), fly(1080), fly(1160), fly(1240)];
    let mut tx = tx(cfg(), &packets);
    after(&mut tx, Kind::Eack(8, false), 0, 1240);
    assert_eq!(code(&tx.plain.packets[0]), (1, 1000, 0, 0, 5));
    let k = tx.plain.control;
    assert_eq!((k.fcwnd, k.gap), (655, 1_000_550));
}

#[test]
fn own_takes_everything_an_rtt_old() {
    let mut tx = tx(cfg(), &five());
    after(&mut tx, Kind::Eack(2, true), 0, 1240);
    let packets = vec![
        (1, 1000, 0, 0, 1),
        (3, 1080, 0, 0, 0),
        (1, 1160, 0, 0, 1),
        (1, 1240, 0, 0, 1),
        (0, 1320, 0, 0, 0),
    ];
    assert_eq!(view(&tx), (0, packets, 266_240));
}

/* 5. RACK (pp. 74-75) */

/// 10000 + 0.25 * 10000, and the fraction of 0.25 * 10001 rounded up. The RTT of the second is the
/// one of the first measurement, 10001 ns: 1 more.
#[test]
fn the_time_of_rack() {
    let mut tx = tx(rack(), &[fly(1000), fly(1240)]);
    after(&mut tx, Kind::Eack(0, false), 0, 1240);
    assert_eq!(tx.code.rack_rto_ns, 12_500);
    let mut late = Tx::with(rack(), sender(rack(), &[fly(1000), fly(1240)]));
    late.reply(6240, 11_241, reply(Kind::Eack(0, false), 0, 1240));
    assert_eq!(late.code.rack_rto_ns, 12_502);
}

#[test]
fn packets_that_left_before_get_timers() {
    let mut tx = tx(rack(), &five());
    after(&mut tx, Kind::Eack(8, false), 0, 1240);
    let packets = vec![
        (0, 1000, 13_500, 0, 0),
        (0, 1080, 13_580, 0, 0),
        (0, 1160, 13_660, 0, 0),
        (3, 1240, 0, 0, 0),
        (0, 1320, 0, 0, 0),
    ];
    assert_eq!(view(&tx), (0, packets, 532_480));
    assert_eq!(tx.plain.due_ns(&rack()), Some(13_500));
}

#[test]
fn the_timer_of_rack_expires() {
    let mut tx = tx(rack(), &[fly(1000), fly(1080), fly(1240)]);
    after(&mut tx, Kind::Eack(4, false), 0, 1240);
    tx.timer(13_499);
    let rest = [(0, 1080, 13_580, 0, 0), (3, 1240, 0, 0, 0)];
    let first = |head| [[head].as_slice(), rest.as_slice()].concat();
    assert_eq!(view(&tx), (0, first((0, 1000, 13_500, 0, 0)), 532_480));
    tx.timer(13_500);
    assert_eq!(view(&tx), (0, first((1, 1000, 0, 0, 1)), 266_240));
}

#[test]
fn a_tie_is_lost_at_once() {
    let mut tx = tx(rack(), &[fly(1000), fly(1001), fly(3500)]);
    after(&mut tx, Kind::Eack(4, false), 0, 3500);
    let packets = vec![
        (1, 1000, 0, 0, 1),
        (0, 1001, 13_501, 0, 0),
        (3, 3500, 0, 0, 0),
    ];
    assert_eq!(view(&tx), (0, packets, 266_240));
}

#[test]
fn the_bitmap_covers_128_packets() {
    let mut c = rack();
    c.total = 200_000;
    c.max_cwnd_packets = 200;
    let mut tx = tx(c, &[fly(1000); 130]);
    after(&mut tx, Kind::Eack(0, false), 0, 1000);
    assert_eq!(tx.plain.packets[127].rack_due, Some(13_500));
    assert_eq!(tx.plain.packets[128].rack_due, None);
}

#[test]
fn with_rack_own_finds_nothing_lost() {
    let mut tx = tx(rack(), &[fly(1000), fly(1240)]);
    after(&mut tx, Kind::Eack(0, true), 0, 1240);
    let packets = vec![(0, 1000, 13_500, 0, 0), (0, 1240, 13_740, 0, 0)];
    assert_eq!(view(&tx), (0, packets, 524_288));
}

/* 6. The tail loss probe (p. 75) */

#[test]
fn the_time_of_the_probe() {
    for (srtt, expected) in [(10_000, 20_000), (2000, 5000)] {
        let mut tx = Tx::new(rack());
        tx.frame(0);
        tx.frame(1);
        tx.reply(srtt - 1, srtt, reply_of_rtt(srtt)).unwrap();
        assert_eq!(tx.code.tlp_pto_ns, expected);
    }
}

/// An ACK for packet 0, which left at 0 and arrived one nanosecond before the reply left.
fn reply_of_rtt(rtt: u64) -> FalconReply {
    let mut r = reply(Kind::Back, 1, 0);
    r.header.meta = pack_ack_meta(rtt - 2, 0, false);
    r
}

fn quiet() -> Sender {
    Sender {
        last_activity: 1080,
        tlp_pto: 20_000,
        ..sender(rack(), &[fly(1000), fly(1080)])
    }
}

#[test]
fn the_oldest_packet_is_the_probe() {
    let mut tx = Tx::with(rack(), quiet());
    assert_eq!(tx.plain.due_ns(&rack()), Some(21_080));
    tx.timer(21_080);
    let packets = vec![(2, 1000, 0, 0, 1), (0, 1080, 0, 0, 0)];
    assert_eq!(view(&tx), (0, packets, 262_144));
    assert_eq!(tx.plain.due_ns(&rack()), Some(101_080));
}

#[test]
fn the_probe_leaves() {
    let mut tx = Tx::with(rack(), quiet());
    tx.timer(21_080);
    let p = tx.frame(21_100).unwrap();
    let packets = vec![(0, 21_100, 0, 0, 1), (0, 1080, 0, 0, 0)];
    assert_eq!(view(&tx), (0, packets, 262_144));
    assert_eq!(tx.plain.due_ns(&rack()), Some(41_100));
    assert_eq!((p.psn, p.ar, p.er), (0, true, true));
}

#[test]
fn when_there_is_no_probe() {
    let mut new = quiet();
    new.control = Sender::new(&cfg()).control;
    let no_sample = Tx::with(rack(), new);
    assert_eq!(no_sample.plain.due_ns(&rack()), Some(101_000));
    let distance = Tx::with(cfg(), quiet());
    assert_eq!(distance.plain.due_ns(&cfg()), Some(101_000));
}

/* 7. The timeout (p. 76, p. 92) */

#[test]
fn one_timeout_for_each_packet() {
    let mut tx = tx(cfg(), &[fly(1000), fly(1080)]);
    assert_eq!(tx.plain.due_ns(&cfg()), Some(101_000));
    tx.timer(100_999);
    let packets = vec![(0, 1000, 0, 0, 0), (0, 1080, 0, 0, 0)];
    assert_eq!(view(&tx), (0, packets, 524_288));
    tx.timer(101_000);
    let packets = vec![(1, 1000, 0, 1, 0), (0, 1080, 0, 0, 0)];
    assert_eq!(view(&tx), (0, packets, 262_144));
    assert_eq!(tx.plain.due_ns(&cfg()), Some(101_080));
    tx.timer(101_080);
    let packets = vec![(1, 1000, 0, 1, 0), (1, 1080, 0, 1, 0)];
    assert_eq!(view(&tx), (0, packets, 262_144));
}

#[test]
fn the_new_timeout_holds_for_all() {
    let mut s = sender(cfg(), &[fly(1000), fly(1080)]);
    s.control.srtt = 60_000;
    let mut tx = Tx::with(cfg(), s);
    tx.timer(101_000);
    assert_eq!(tx.plain.control.rto, 120_000);
    assert_eq!(tx.plain.due_ns(&cfg()), Some(121_080));
}

#[test]
fn a_waiting_packet_has_no_timer() {
    let tx = tx(cfg(), &[lost(1000)]);
    assert_eq!(tx.plain.due_ns(&cfg()), None);
}

#[test]
fn the_fourth_timeout_is_fatal() {
    for (n, packet, failed, need) in [
        (2, (1, 1000, 0, 3, 0), false, Need::Send),
        (3, (0, 1000, 0, 3, 0), true, Need::Exhausted),
    ] {
        let packets = [Packet {
            timeouts: n,
            ..fly(1000)
        }];
        let mut tx = tx(cfg(), &packets);
        tx.timer(101_000);
        assert_eq!(view(&tx).1, [packet]);
        assert_eq!((tx.code.failed, tx.plain.need(&cfg())), (failed, need));
    }
}

/* 8. Windows and PLB at a reply (pp. 84-86, 90-97) */

#[test]
fn a_packet_counts_once() {
    let mut tx = tx(cfg(), &[fly(1000), fly(1080), fly(1160)]);
    after(&mut tx, Kind::Eack(2, false), 0, 1080);
    let packets = vec![(0, 1000, 0, 0, 0), (3, 1080, 0, 0, 0), (0, 1160, 0, 0, 0)];
    assert_eq!(view(&tx), (0, packets, 532_480));
    after(&mut tx, Kind::Back, 2, 1160);
    assert_eq!(view(&tx), (2, vec![(0, 1160, 0, 0, 0)], 540_545));
}

#[test]
fn a_reply_behind_the_base_is_dropped() {
    let mut s = sender(cfg(), &[fly(1000), fly(1080)]);
    s.base = 5;
    let mut tx = Tx::with(cfg(), s);
    after(&mut tx, Kind::Eack(2, false), 4, 1080);
    let packets = vec![(0, 1000, 0, 0, 0), (0, 1080, 0, 0, 0)];
    assert_eq!(view(&tx), (5, packets, 524_288));
}

#[test]
fn a_nack_halves_ncwnd_once_per_rtt() {
    let mut tx = tx(cfg(), &[fly(1000), fly(1080), fly(1160)]);
    after(&mut tx, Kind::Nack(1), 1, 1080);
    let packets = vec![(0, 1080, 0, 0, 0), (0, 1160, 0, 0, 0)];
    assert_eq!(view(&tx), (1, packets, 532_480));
    assert_eq!(tx.code.control.ncwnd_q16, 524_288);
    after(&mut tx, Kind::Nack(2), 1, 1160);
    assert_eq!(tx.code.control.ncwnd_q16, 524_288);
}

/// What PLB reads: 2 packets, a delay of 20000 ns against a target of 10000, a window of 2.
#[test]
fn plb_sees_an_ack_but_no_nack() {
    let packets = [fly(1000), fly(1080), fly(1160)];
    for (kind, seen) in [
        (Kind::Back, Some([2, 20_000, 10_000, 131_072])),
        (Kind::Nack(2), None),
    ] {
        let state = windows(sender(cfg(), &packets), 131_072, 1_048_576);
        let mut tx = Tx::with(cfg(), state);
        let event = tx.reply(6080, 21_080, reply(kind, 2, 1080)).unwrap();
        assert_eq!((event, view(&tx).2), (seen, 78_644));
    }
}

/* 9. A whole flow with one loss */

#[test]
fn a_whole_flow_with_one_loss() {
    let four = Config {
        total: 4000,
        ooo_threshold: 1,
        ..cfg()
    };
    let mut tx = Tx::new(four);
    let sent: Vec<_> = [0, 80, 160, 240].map(|t| tx.frame(t).unwrap()).to_vec();
    let packets = [0, 80, 160, 240].map(|t| (0, t, 0, 0, 0)).to_vec();
    assert_eq!(view(&tx), (0, packets, 524_288));
    assert_eq!(tx.plain.need(&four), Need::Rest);
    let bits: Vec<_> = sent.iter().map(|p| (p.psn, p.t1, p.ar)).collect();
    assert_eq!(
        bits,
        [
            (0, 0, false),
            (1, 80, false),
            (2, 160, false),
            (3, 240, true)
        ]
    );

    let mut rx = Rx::new(four);
    let out = arrivals(
        &mut rx,
        &[(5000, sent[0]), (5160, sent[2]), (5240, sent[3])],
    );
    assert_eq!(state(&rx), (1, 6, false, 0));
    // Packet 0 has left the buffer, so the level is 0 and not 1 as without a drain. Two packets of
    // 64 are 1 of 32: packet 2 leaves at 5240 and counts.
    assert_eq!(out, [(5240, leveled(Kind::Eack(6, false), 1, 240, 1))]);

    tx.reply(5240, 10_240, out[0].1).unwrap();
    let found = vec![(1, 80, 0, 0, 1), (3, 160, 0, 0, 0), (3, 240, 0, 0, 0)];
    assert_eq!(view(&tx), (1, found, 274_432));
    assert_eq!(tx.plain.need(&four), Need::Send);

    let again = tx.frame(10_240).unwrap();
    let packets = vec![(0, 10_240, 0, 0, 1), (3, 160, 0, 0, 0), (3, 240, 0, 0, 0)];
    assert_eq!(view(&tx), (1, packets, 274_432));
    assert_eq!((again.psn, again.ar), (1, false));

    assert_eq!(arrivals(&mut rx, &[(15_240, again)]), []);
    assert_eq!(state(&rx), (4, 0, false, 16_240));
    let last = rx.ack_timer(16_240).unwrap();
    assert_eq!(last, reply(Kind::Back, 4, 10_240));

    assert_eq!(tx.reply(16_240, 21_240, last), Some(None));
    // A second copy of the final ACK must not complete the message again.
    assert_eq!(tx.reply(16_240, 21_241, last), Some(None));
    assert_eq!(view(&tx), (4, vec![], 274_432));
    assert_eq!(tx.plain.need(&four), Need::Finished);
}

/* 10. What is refused */

#[test]
fn what_is_refused() {
    let mut rx = Rx::new(cfg());
    assert_eq!(rx.data(5000, data(20, 0, false, false), 0), None);
    let mut short = data(0, 0, false, false);
    short.bytes = 999;
    assert_eq!(rx.data(5000, short, 0), None);
    let mut tx1 = tx(cfg(), &[fly(1000)]);
    let refused = tx1.reply(6000, 11_000, reply(Kind::Back, 2, 1000));
    assert_eq!(refused, None);
    let mut tx2 = Tx::with(cfg(), windows(sender(cfg(), &[fly(0)]), 65_536, 65_536));
    assert_eq!(tx2.frame(80), None);
}

/// No timer runs: nothing happens.
#[test]
fn no_timer_no_ack() {
    let mut rx = Rx::new(cfg());
    assert_eq!(on_ack_timer(&mut rx.code, 1_000_000), None);
}
