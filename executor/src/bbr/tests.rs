//! The worked cases of `proofs/Proof/Bbr/Examples.lean`, with their numbers. The numbered headings
//! are those of that file. The random events are in `tests/random.rs`.

mod joined;
mod kernel;
mod random;
mod reference;
mod sender;
mod tcp;

use self::reference::window_max;
use self::sender::Sender;
use self::tcp::{Mode, N, Range, is_lost};
use super::*;

const MS: u64 = 1_000_000;

/* 1. Rounding */

/// `bdp_exact`: what arrives in one min_rtt gives a rate, and rate times min_rtt gives it back.
#[test]
fn bdp_exact() {
    let mut state = 1;
    for _ in 0..100_000 {
        state = crate::splitmix::mix(state);
        let volume = state % 10_000_000;
        let rtt = crate::splitmix::mix(state) % SECOND + 1;
        let rate = mul_div(volume, SECOND, rtt);
        assert_eq!(mul_div_up(rate, rtt, SECOND), volume, "{volume} in {rtt}");
    }
}

#[test]
fn the_product_is_rounded_up() {
    let rate = mul_div(3000, SECOND, 7 * MS);
    let down = mul_div(428_571, 7 * MS, SECOND);
    let up = mul_div_up(428_571, 7 * MS, SECOND);
    assert_eq!((rate, down, up), (428_571, 2999, 3000));
}

#[test]
fn products_beyond_64_bits() {
    // 200 GB/s for one second, and results that no word holds.
    assert_eq!(mul_div(200 * SECOND, SECOND, SECOND), 200 * SECOND);
    assert_eq!(mul_div_up(200 * SECOND, SECOND, 3), u64::MAX);
    assert_eq!(mul_div_up(1 << 40, 1 << 43, SECOND), 9_671_406_556_917_034);
    assert_eq!(mul_div(1 << 40, 1 << 43, SECOND), 9_671_406_556_917_033);
    // The sum passes 2^64 although the product does not.
    assert_eq!(mul_div_up(u64::MAX, 1, u64::MAX), 1);
    assert_eq!((mul_div(5, 5, 0), mul_div_up(5, 5, 0)), (0, 0));
    assert_eq!(
        (mul_div(u64::MAX, 5, 0), mul_div_up(u64::MAX, 5, 0)),
        (0, 0)
    );
}

#[test]
fn two_percent_are_not_too_much() {
    let cases = [
        (2000, 100_000),
        (2001, 100_000),
        (0, 0),
        (1000, 50_000),
        (1000, 49_999),
    ];
    let too_high = cases.map(|(lost, tx)| is_inflight_too_high(lost, tx));
    assert_eq!(too_high, [false, true, false, false, true]);
}

#[test]
fn inflight_at_the_loss() {
    assert_eq!(inflight_at_loss(100_000, 3000, 1000), 98_979);
    assert_eq!(inflight_at_loss(10_000, 1000, 1000), 9183);
    assert_eq!(inflight_at_loss(2000, 5000, 1000), 0);
}

#[test]
fn the_tags_are_ascii() {
    assert_eq!(TAG_ROUNDS, u64::from_be_bytes(*b"BBR_RNDS"));
    assert_eq!(TAG_WAIT, u64::from_be_bytes(*b"BBR_WAIT"));
}

/* 2. The start, and pacing */

#[derive(Clone, Copy)]
enum Event {
    Ack(N, &'static [Range], u64, u64),
    Tick(u64),
    Timeout(u64),
}

use Event::{Ack, Tick, Timeout};

/// What each event sends: the first octet, and whether it was sent before.
fn sent(sender: &mut Sender, events: &[Event]) -> Vec<Vec<(N, bool)>> {
    events
        .iter()
        .map(|&event| {
            let out = match event {
                Ack(edge, blocks, echo, now) => sender.on_ack(edge, blocks, echo.into(), now),
                Tick(now) => sender.on_tick(now),
                Timeout(now) => sender.on_timeout(now),
            };
            out.iter().map(|g| (g.start, g.again)).collect()
        })
        .collect()
}

fn begin(smss: u64, total: u64, initial_rtt: Option<u64>) -> Sender {
    Sender::begin(7, 42, smss, total, initial_rtt, 0).0
}

fn start(total: u64) -> Sender {
    begin(1000, total, Some(27_700_000))
}

#[test]
fn the_initial_window() {
    let windows = [1000, 1460, 4096, 9000].map(|smss| begin(smss, 1, None).flow.cwnd);
    assert_eq!(windows, [10_000, 14_600, 14_600, 18_000]);
}

#[test]
fn the_first_pacing_rate() {
    assert_eq!(start(11_000).bbr.pacing_rate, 1_000_000);
    assert_eq!(begin(1000, 11_000, None).bbr.pacing_rate, 27_700_000);
}

#[test]
fn the_second_packet_without_and_with_an_rtt() {
    assert_eq!(begin(4096, 100_000, None).departure(), Some(101_281));
    assert_eq!(begin(4096, 100_000, Some(10_000)).departure(), Some(1013));
}

#[test]
fn one_packet_leaves_every_millisecond() {
    let (mut sender, out) = Sender::begin(7, 42, 1000, 11_000, Some(27_700_000), 0);
    assert_eq!(out.len(), 1);
    assert_eq!((out[0].start, out[0].size, out[0].again), (0, 1000, false));
    assert_eq!(sender.departure(), Some(MS));
    // A tick at any other time does nothing.
    let out = sent(
        &mut sender,
        &[Tick(MS - 1), Tick(MS), Tick(MS), Tick(2 * MS)],
    );
    assert_eq!(
        out,
        [vec![], vec![(1000, false)], vec![], vec![(2000, false)]]
    );
}

fn third() -> Bbr {
    Bbr {
        pacing_rate: 3_000_000,
        next_send: 0,
        ..start(11_000).bbr
    }
}

#[test]
fn the_pacing_clock_keeps_the_fraction() {
    let one = third().next_send_after(1000, 0);
    assert_eq!(one, 341_333_334);
    let due = [1, 2, 3].map(|n| {
        Bbr {
            next_send: n * one,
            ..third()
        }
        .departure()
    });
    assert_eq!(due, [333_334, 666_667, 1_000_001]);
}

#[test]
fn a_late_packet_starts_a_new_interval() {
    assert_eq!(third().next_send_after(1000, 500), 500 * 1024 + 341_333_334);
}

#[test]
fn a_new_rate_does_not_move_the_packet_that_waits() {
    let mut sender = start(11_000);
    sender.bbr.pacing_rate = 500_000_000;
    assert_eq!(sender.departure(), Some(MS));
}

/* 3. One lost packet through the whole sender */

fn full() -> Sender {
    let mut sender = start(11_000);
    let ten: Vec<Event> = (1..10).map(|k| Tick(k * MS)).collect();
    sent(&mut sender, &ten);
    sender
}

fn run(mut sender: Sender, events: &[Event]) -> Sender {
    sent(&mut sender, events);
    sender
}

#[test]
fn ten_packets_fill_the_window() {
    let full = full();
    assert_eq!((full.bbr.inflight, full.flow.cwnd), (10_000, 10_000));
    assert_eq!(full.departure(), None);
    assert_eq!(full.tcp.timer, Some(1_000_000_000));
    assert_eq!(full.bbr.cwnd_limited, 10_000);
    assert!(full.bbr.is_cwnd_limited());
}

fn ack0() -> Sender {
    run(full(), &[Ack(1000, &[], 0, 30 * MS)])
}

#[test]
fn the_first_ack() {
    let Sender {
        bbr, flow, packets, ..
    } = ack0();
    assert_eq!((bbr.max_bw, bbr.bw, bbr.round_count), (33_333, 33_333, 1));
    assert_eq!((bbr.round_start, bbr.next_round_delivered), (true, 1000));
    assert_eq!((bbr.extra_acked, bbr.full_bw), (1000, 33_333));
    assert_eq!((bbr.pacing_rate, flow.cwnd), (1_000_000, 11_000));
    assert_eq!(
        (bbr.min_rtt, bbr.lifetime_min_rtt),
        (27_700_000, 27_700_000)
    );
    let packet = packets.get(10);
    assert_eq!((packet.send_time, packet.first_send_time), (30 * MS, 0));
    assert_eq!((packet.delivered_time, packet.delivered), (30 * MS, 1000));
    assert_eq!((packet.lost, packet.tx_in_flight()), (0, 10_000));
    assert!(!packet.app_limited() && packet.in_flight() && !packet.again());
}

fn ack1() -> Sender {
    run(ack0(), &[Ack(2000, &[], MS, 31 * MS)])
}

#[test]
fn the_second_ack_finds_the_flow_application_limited() {
    let Sender { bbr, flow, .. } = ack1();
    assert_eq!((bbr.max_bw, bbr.app_limited), (64_516, 11_000));
    assert_eq!((bbr.round_start, flow.cwnd), (false, 12_000));
}

fn ack4() -> Sender {
    run(
        ack1(),
        &[
            Ack(2000, &[(3000, 4000)], 3 * MS, 33 * MS),
            Ack(2000, &[(3000, 5000)], 4 * MS, 34 * MS),
        ],
    )
}

#[test]
fn two_segments_above_are_no_loss() {
    let Sender { bbr, flow, tcp, .. } = ack4();
    assert_eq!(
        (bbr.max_bw, bbr.lost, tcp.mode()),
        (117_647, 0, Mode::Ordinary)
    );
    assert_eq!((flow.cwnd, bbr.inflight), (14_000, 7000));
}

const LOSS: Event = Ack(2000, &[(3000, 6000)], 5 * MS, 35 * MS);

fn ack5() -> Sender {
    run(ack4(), &[LOSS])
}

#[test]
fn the_third_finds_the_loss_and_the_packet_leaves_again() {
    assert_eq!(sent(&mut ack4(), &[LOSS]), [vec![(2000, true)]]);
    let Sender {
        bbr,
        flow,
        tcp,
        packets,
        ..
    } = ack5();
    assert_eq!((bbr.lost, bbr.inflight), (1000, 6000));
    assert_eq!((tcp.mode(), tcp.recover), (Mode::Recovery, 11_000));
    assert_eq!((bbr.is_loss_in_round, bbr.loss_events_in_round), (true, 1));
    assert_eq!((bbr.loss_round_delivered, bbr.prior_cwnd), (5000, 14_000));
    assert_eq!(flow.cwnd, 15_000);
    let packet = packets.get(2);
    assert_eq!(
        (packet.send_time, packet.first_send_time),
        (35 * MS, 5 * MS)
    );
    assert_eq!((packet.delivered_time, packet.delivered), (35 * MS, 5000));
    assert_eq!((packet.lost, packet.tx_in_flight()), (1000, 6000));
    assert!(packet.app_limited() && packet.again() && packet.in_flight());
}

const REST: [Event; 5] = [
    Ack(2000, &[(3000, 7000)], 6 * MS, 36 * MS),
    Ack(2000, &[(3000, 8000)], 7 * MS, 37 * MS),
    Ack(2000, &[(3000, 9000)], 8 * MS, 38 * MS),
    Ack(2000, &[(3000, 10_000)], 9 * MS, 39 * MS),
    Ack(2000, &[(3000, 11_000)], 30 * MS, 60 * MS),
];

fn ack10() -> Sender {
    run(ack5(), &REST)
}

#[test]
fn a_packet_that_was_sent_again_is_not_marked_again() {
    assert_eq!(sent(&mut ack5(), &REST), vec![vec![]; 5]);
    let bbr = ack10().bbr;
    assert_eq!((bbr.lost, bbr.inflight), (1000, 1000));
    assert_eq!((bbr.max_bw, bbr.round_count), (300_000, 2));
    assert_eq!(bbr.next_round_delivered, 10_000);
}

#[test]
fn the_recovery_ends() {
    let done = run(ack10(), &[Ack(11_000, &[], 35 * MS, 65 * MS)]);
    assert_eq!((done.tcp.mode(), done.tcp.timer), (Mode::Ordinary, None));
    let bbr = done.bbr;
    assert_eq!((bbr.delivered, bbr.inflight, bbr.waiting), (11_000, 0, 0));
    assert_eq!((bbr.loss_round_start, bbr.is_loss_in_round), (true, false));
    assert_eq!((bbr.max_bw, bbr.bw_shortterm), (300_000, INFINITE));
    assert_eq!(bbr.phase, Phase::Startup);
}

/* 4. The packet that was sent again is lost too */

fn expired() -> Sender {
    run(ack10(), &[Timeout(1035 * MS)])
}

#[test]
fn only_the_timer_finds_a_second_loss() {
    assert_eq!(ack10().tcp.timer, Some(1_035_000_000));
    let out = sent(&mut ack10(), &[Timeout(1034 * MS), Timeout(1035 * MS)]);
    assert_eq!(out, [vec![], vec![(2000, true)]]);
    let Sender { bbr, flow, tcp, .. } = expired();
    assert_eq!((bbr.lost, bbr.inflight, flow.cwnd), (2000, 1000, 1000));
    assert_eq!(
        (tcp.mode(), tcp.timer),
        (Mode::AfterTimeout, Some(3_035_000_000))
    );
    assert!(bbr.idle_restart);
    assert_eq!(
        (bbr.first_send_time, bbr.delivered_time),
        (1035 * MS, 1035 * MS)
    );
}

#[test]
fn the_window_comes_back_after_a_timeout() {
    assert_eq!(ack10().flow.cwnd, 20_000);
    let Sender { bbr, flow, tcp, .. } = run(expired(), &[Ack(11_000, &[], 1035 * MS, 1065 * MS)]);
    assert_eq!((tcp.mode(), bbr.delivered), (Mode::Ordinary, 11_000));
    assert_eq!((bbr.bdp_of(bbr.bw), bbr.extra_acked), (8310, 2000));
    assert_eq!((flow.cwnd, bbr.idle_restart), (20_000, false));
}

/* 5. A timeout while the first packets still arrive */

fn late() -> Sender {
    run(full(), &[Timeout(1000 * MS)])
}

const LATE: Event = Ack(1000, &[], 0, 1005 * MS);

#[test]
fn a_timeout_loses_all_ten() {
    let Sender { bbr, flow, .. } = late();
    assert_eq!((bbr.lost, bbr.inflight, flow.cwnd), (10_000, 1000, 1000));
    assert_eq!((bbr.loss_events_in_round, bbr.prior_cwnd), (10, 10_000));
}

#[test]
fn a_late_ack_gives_no_rate() {
    assert_eq!(sent(&mut late(), &[LATE]), [vec![(1000, true)]]);
    let Sender { bbr, flow, .. } = run(late(), &[LATE]);
    assert_eq!((bbr.max_bw, bbr.delivered), (0, 1000));
    assert_eq!((flow.cwnd, bbr.inflight), (4000, 1000));
}

#[test]
fn only_packets_in_flight_leave_the_count() {
    let bbr = run(late(), &[LATE, Ack(3000, &[], 2 * MS, 1005 * MS + 1)]).bbr;
    assert_eq!((bbr.delivered, bbr.inflight, bbr.lost), (3000, 0, 10_000));
}

/* 6. When a recovery starts */

#[test]
fn three_duplicates_are_a_loss_and_two_are_not() {
    let three: [&[Range]; 3] = [
        &[(1000, 3001)],
        &[(1000, 3000), (4000, 4001)],
        &[(1000, 2000), (3000, 4000), (5000, 5001)],
    ];
    assert_eq!(three.map(|ranges| is_lost(1000, ranges, 0)), [true; 3]);
    let two: [&[Range]; 2] = [&[(1000, 3000)], &[(1000, 2000), (3000, 4000)]];
    assert_eq!(two.map(|ranges| is_lost(1000, ranges, 0)), [false; 2]);
}

/* 7. The steps of the model */

/// SMSS 1000, min_rtt 10 ms and bw 10000000, so that the BDP is 100000 octets.
fn model() -> Bbr {
    Bbr {
        phase: Phase::Cruise,
        max_bw: 10_000_000,
        bw_current: 10_000_000,
        bw: 10_000_000,
        min_rtt: 10 * MS,
        full_bw_reached: true,
        bw_probe_wait: 2500 * MS,
        lifetime_min_rtt: 10 * MS,
        pacing_rate: 9_900_000,
        send_quantum: 9900,
        inflight: 100_000,
        ..Bbr::new(1000, None, 0)
    }
}

fn flow(cwnd: u64) -> Flow {
    Flow {
        seed: 7,
        key: 42,
        smss: 1000,
        total: 1_000_000_000,
        cwnd,
        recovering: false,
    }
}

fn base() -> Flow {
    flow(200_000)
}

#[test]
fn volumes() {
    let bbr = model();
    assert_eq!(bbr.bdp_of(bbr.bw), 100_000);
    assert_eq!(bbr.inflight_for(1000, bbr.bw), 100_000);
    assert_eq!(bbr.target_inflight(&base()), 100_000);
    assert_eq!(bbr.bdp_multiple(1000, 10_000_000, 200), 200_000);
    let up = Bbr {
        phase: Phase::Up,
        ..bbr
    };
    assert_eq!(up.quantization_budget(1000, 225_000), 227_000);
}

#[test]
fn the_offload_budget_decides_on_a_short_path() {
    let large = Bbr {
        send_quantum: 65_536,
        ..model()
    };
    assert_eq!(large.quantization_budget(1000, 100_000), 196_608);
    let bw = 5_000_000_000;
    let short = Bbr {
        bw,
        max_bw: bw,
        min_rtt: 10_000,
        ..large
    };
    assert_eq!(
        (short.bdp_of(bw), short.inflight_for(1000, bw)),
        (50_000, 196_608)
    );
    let least = Bbr {
        send_quantum: 2000,
        ..model()
    };
    assert_eq!(least.quantization_budget(1000, 0), 6000);
}

#[test]
fn the_quantum_is_one_millisecond_of_data() {
    let quanta = [9_900_000, 65_536_000, 65_537_000, 1_999_999, 100].map(|pacing_rate| {
        let mut bbr = Bbr {
            pacing_rate,
            ..model()
        };
        bbr.set_send_quantum(1000);
        bbr.send_quantum
    });
    assert_eq!(quanta, [9900, 65_536, 65_536, 2000, 2000]);
}

#[test]
fn the_pacing_rate_is_one_percent_below() {
    let phases = [
        Phase::Cruise,
        Phase::Down,
        Phase::Up,
        Phase::Drain,
        Phase::Startup,
    ];
    let rates = phases.map(|phase| {
        let mut bbr = model();
        bbr.set_pacing_rate_with_gain(phase.pacing_gain());
        bbr.pacing_rate
    });
    assert_eq!(
        rates,
        [9_900_000, 8_910_000, 12_375_000, 4_950_000, 27_423_000]
    );
    // Before the pipe was full once, the rate never goes down.
    let mut bbr = Bbr {
        full_bw_reached: false,
        ..model()
    };
    bbr.set_pacing_rate_with_gain(50);
    assert_eq!(bbr.pacing_rate, 9_900_000);
}

/* Is the pipe full? */

fn rate(rate: u64, app_limited: bool) -> Sample {
    Sample {
        has_data: true,
        rate,
        app_limited,
        ..Sample::default()
    }
}

fn growing(full_bw: u64, full_bw_count: u8) -> Bbr {
    Bbr {
        phase: Phase::Startup,
        full_bw_reached: false,
        round_start: true,
        full_bw,
        full_bw_count,
        ..model()
    }
}

fn grown(mut bbr: Bbr, sample: Sample) -> (u64, u8, bool) {
    bbr.check_full_bw_reached(&sample);
    (bbr.full_bw, bbr.full_bw_count, bbr.full_bw_reached)
}

#[test]
fn growth_of_a_quarter() {
    assert_eq!(
        grown(growing(1_000_000, 2), rate(1_250_000, false)),
        (1_250_000, 0, false)
    );
    assert_eq!(
        grown(growing(1_000_000, 1), rate(1_249_999, false)),
        (1_000_000, 2, false)
    );
    // Rounding can turn a tie into no growth.
    assert_eq!(grown(growing(333_333, 0), rate(416_666, false)).1, 1);
}

#[test]
fn the_third_round_without_growth_starts_drain() {
    let (mut bbr, sample) = (growing(1_000_000, 2), rate(1_249_999, false));
    bbr.check_full_bw_reached(&sample);
    bbr.check_startup_done(&base(), &sample);
    assert_eq!(
        (bbr.full_bw_now, bbr.full_bw_reached, bbr.phase),
        (true, true, Phase::Drain)
    );
}

#[test]
fn limited_samples_and_those_within_a_round_do_not_count() {
    assert_eq!(grown(growing(1_000_000, 2), rate(1, true)).1, 2);
    let within = Bbr {
        round_start: false,
        ..growing(1_000_000, 2)
    };
    assert_eq!(grown(within, rate(1, false)).1, 2);
}

fn after_loss(loss_events_in_round: u64, lost: u64) -> Bbr {
    let mut bbr = Bbr {
        loss_round_start: true,
        loss_events_in_round,
        inflight_latest: 120_000,
        ..growing(0, 0)
    };
    let sample = Sample {
        has_data: true,
        lost,
        tx_in_flight: 200_000,
        ..Sample::default()
    };
    bbr.check_startup_done(
        &Flow {
            recovering: true,
            ..base()
        },
        &sample,
    );
    bbr
}

#[test]
fn loss_ends_startup() {
    let bbr = after_loss(6, 6000);
    assert_eq!((bbr.phase, bbr.full_bw_reached), (Phase::Drain, true));
    assert_eq!(bbr.inflight_longterm, 120_000);
    assert_eq!(after_loss(5, 6000).phase, Phase::Startup);
    assert_eq!(after_loss(6, 4000).phase, Phase::Startup);
}

/* Drain and ProbeBW */

#[test]
fn drain_ends_at_the_bdp_or_in_the_fourth_round() {
    let cases = [(100_000, 5), (100_001, 5), (100_001, 8), (100_001, 9)];
    let phases = cases.map(|(inflight, round_count)| {
        let mut bbr = Bbr {
            phase: Phase::Drain,
            drain_start_round: 5,
            round_count,
            inflight,
            ..model()
        };
        bbr.check_drain_done(&base(), 50 * MS);
        bbr.phase
    });
    assert_eq!(
        phases,
        [Phase::Down, Phase::Drain, Phase::Drain, Phase::Down]
    );
}

#[test]
fn down_begins() {
    let mut bbr = model();
    bbr.start_probe_bw_down(&base(), 50 * MS);
    assert_eq!((bbr.phase, bbr.cycle_stamp), (Phase::Down, 50 * MS));
    assert_eq!((bbr.is_bw_probe_stopping, bbr.picks), (true, 1));
    assert_eq!(bbr.probe_up_acked_per_inc, INFINITE);
}

#[test]
fn the_draws_are_in_their_ranges() {
    let draws: Vec<(u64, u64)> = (0..8)
        .map(|picks| {
            let mut bbr = Bbr { picks, ..model() };
            bbr.pick_probe_wait(&base());
            (bbr.rounds_since_probe_up, bbr.bw_probe_wait)
        })
        .collect();
    assert!(
        draws
            .iter()
            .all(|d| d.0 <= 1 && (2 * SECOND..3 * SECOND).contains(&d.1))
    );
    assert!(draws.iter().any(|d| d.0 == 0) && draws.iter().any(|d| d.0 == 1));
    let waits: std::collections::BTreeSet<u64> = draws.iter().map(|d| d.1).collect();
    assert_eq!(waits.len(), 8);
}

#[test]
fn down_ends_below_the_headroom_and_the_bdp() {
    let cases = [
        (100_000, 85_000),
        (100_000, 85_001),
        (200_000, 100_000),
        (200_000, 100_001),
    ];
    let cruise = cases.map(|(inflight_longterm, inflight)| {
        Bbr {
            inflight_longterm,
            inflight,
            ..model()
        }
        .is_time_to_cruise(1000)
    });
    assert_eq!(cruise, [true, false, true, false]);
    let headroom = [6000, 5000, 4500].map(|inflight_longterm| {
        Bbr {
            inflight_longterm,
            ..model()
        }
        .inflight_with_headroom(1000)
    });
    assert_eq!(headroom, [5000, 4000, 4000]);
}

#[test]
fn time_to_probe() {
    let probe = |rounds_since_probe_up, now, cwnd| {
        Bbr {
            rounds_since_probe_up,
            ..model()
        }
        .is_time_to_probe_bw(&flow(cwnd), now)
    };
    assert!(!probe(0, 2500 * MS, 200_000));
    assert!(probe(0, 2500 * MS + 1, 200_000));
    assert!(!probe(62, 0, 200_000));
    assert!(probe(63, 0, 200_000));
    assert!(!probe(20, 0, 20_500));
    assert!(probe(21, 0, 20_500));
}

fn acked(tx_in_flight: u64) -> Sample {
    Sample {
        has_data: true,
        newly_acked: 1000,
        rate: 10_000_000,
        tx_in_flight,
        delivered: 100_000,
        ..Sample::default()
    }
}

/// `UpdateProbeBWCyclePhase` at time 0.
fn cycle(mut bbr: Bbr, cwnd: u64, sample: Sample, found: u64) -> Bbr {
    bbr.update_probe_bw_cycle_phase(&flow(cwnd), &sample, found, 0);
    bbr
}

#[test]
fn refill_forgets_the_short_term_model() {
    let bbr = Bbr {
        rounds_since_probe_up: 63,
        bw_shortterm: 9,
        inflight_shortterm: 9,
        inflight: 0,
        ..model()
    };
    let bbr = cycle(bbr, 200_000, acked(100_000), 0);
    assert_eq!((bbr.phase, bbr.bw_shortterm), (Phase::Refill, INFINITE));
    assert_eq!(bbr.inflight_shortterm, INFINITE);
}

#[test]
fn up_begins_one_round_later() {
    let bbr = Bbr {
        phase: Phase::Refill,
        round_start: true,
        ..model()
    };
    let sample = Sample {
        rate: 9_000_000,
        ..acked(100_000)
    };
    let bbr = cycle(bbr, 200_000, sample, 100_000);
    assert_eq!(
        (bbr.phase, bbr.check_probe_loss, bbr.full_bw),
        (Phase::Up, true, 9_000_000)
    );
    assert_eq!(
        (bbr.probe_up_acked_per_inc, bbr.bw_probe_up_rounds),
        (200_000, 1)
    );
}

#[test]
fn the_slope_doubles() {
    let slope = |bw_probe_up_rounds| {
        let mut bbr = Bbr {
            bw_probe_up_rounds,
            ..model()
        };
        bbr.raise_inflight_longterm_slope(&base());
        bbr
    };
    let per_increment = [1, 2, 7, 8, 30].map(|rounds| slope(rounds).probe_up_acked_per_inc);
    assert_eq!(per_increment, [100_000, 50_000, 1562, 1000, 1000]);
    assert_eq!(slope(30).bw_probe_up_rounds, 30);
}

fn up() -> Bbr {
    Bbr {
        phase: Phase::Up,
        inflight_longterm: 150_000,
        bw_probe_up_acked: 1500,
        probe_up_acked_per_inc: 1000,
        full_bw: 1,
        inflight: 149_000,
        cwnd_limited: 150_000,
        ..model()
    }
}

#[test]
fn a_full_window_raises_the_limit() {
    let bbr = cycle(up(), 150_000, acked(150_000), 150_000);
    assert_eq!((bbr.phase, bbr.inflight_longterm), (Phase::Up, 152_000));
    assert_eq!(bbr.bw_probe_up_acked, 500);
    // The window was not full.
    let bbr = Bbr {
        cwnd_limited: 0,
        delivered: 1,
        ..up()
    };
    let bbr = cycle(bbr, 150_000, acked(150_000), 150_000);
    assert_eq!(bbr.inflight_longterm, 150_000);
    // More was in flight without much loss.
    let bbr = Bbr {
        inflight_longterm: 90_000,
        inflight: 0,
        ..model()
    };
    assert_eq!(
        cycle(bbr, 90_000, acked(95_000), 0).inflight_longterm,
        95_000
    );
}

#[test]
fn up_ends_when_the_pipe_is_full() {
    let bbr = Bbr {
        phase: Phase::Up,
        full_bw_now: true,
        inflight: 150_000,
        ..model()
    };
    let bbr = cycle(bbr, 200_000, acked(150_000), 150_000);
    assert_eq!(bbr.phase, Phase::Down);
    assert!(!bbr.prev_probe_too_high && !bbr.prev_probe_precautionary);
}

#[test]
fn a_careful_probe_ends_early() {
    let careful = |found: u64| {
        let bbr = Bbr {
            prev_probe_too_high: true,
            inflight_longterm: 150_500,
            probe_up_acked_per_inc: 150_500,
            inflight: found - 1000,
            cwnd_limited: 0,
            ..up()
        };
        cycle(bbr, 150_500, acked(100_000), found)
    };
    let bbr = careful(150_000);
    assert_eq!(bbr.phase, Phase::Down);
    assert!(!bbr.prev_probe_too_high && bbr.prev_probe_precautionary);
    assert_eq!(careful(149_000).phase, Phase::Up);
}

#[test]
fn a_round_after_the_probe() {
    let stopping = |prev_probe_precautionary| Bbr {
        phase: Phase::Down,
        is_bw_probe_stopping: true,
        round_start: true,
        prev_probe_precautionary,
        ..model()
    };
    let bbr = cycle(stopping(true), 150_000, acked(100_000), 100_000);
    assert_eq!(bbr.phase, Phase::Refill);
    let bbr = cycle(stopping(false), 150_000, acked(100_000), 100_000);
    assert_eq!((bbr.phase, bbr.bw_previous), (Phase::Cruise, 10_000_000));
    assert_eq!((bbr.bw_current, bbr.max_bw), (0, 10_000_000));
}

/* Loss */

fn victim(tx_in_flight: u64, app_limited: bool) -> Packet {
    Packet {
        word: Packet::word(tx_in_flight, app_limited, false),
        ..Packet::default()
    }
}

fn probing(lost: u64) -> Bbr {
    Bbr {
        phase: Phase::Up,
        check_probe_loss: true,
        lost,
        ..model()
    }
}

#[test]
fn a_loss_while_up_probes() {
    let mut bbr = probing(1001);
    bbr.handle_lost_packet(&base(), &victim(100_000, false), 1000, 0);
    assert_eq!((bbr.phase, bbr.inflight_longterm), (Phase::Down, 99_998));
    assert!(bbr.prev_probe_too_high && !bbr.check_probe_loss);
    // The second loss of the same probe does not count.
    bbr.handle_lost_packet(&base(), &victim(100_000, false), 1000, 0);
    assert_eq!(
        (bbr.inflight_longterm, bbr.picks, bbr.is_loss_in_round),
        (99_998, 1, true)
    );
}

#[test]
fn exactly_two_percent_go_on() {
    let mut bbr = probing(1000);
    bbr.handle_lost_packet(&base(), &victim(100_000, false), 1000, 0);
    assert_eq!((bbr.phase, bbr.inflight_longterm), (Phase::Up, INFINITE));
    assert!(bbr.check_probe_loss);
}

#[test]
fn the_limit_after_a_loss() {
    let mut bbr = probing(1001);
    bbr.handle_lost_packet(&base(), &victim(20_000, false), 1000, 0);
    assert_eq!(bbr.inflight_longterm, 70_000);
    let mut bbr = probing(1001);
    bbr.handle_lost_packet(&base(), &victim(100_000, true), 1000, 0);
    assert_eq!((bbr.phase, bbr.inflight_longterm), (Phase::Down, INFINITE));
}

#[test]
fn a_loss_in_cruise() {
    let bounds = |bbr: Bbr| {
        let mut bbr = bbr;
        bbr.adapt_lower_bounds(&base());
        (bbr.bw_shortterm, bbr.inflight_shortterm)
    };
    let cruising = |bw_latest, inflight_latest| Bbr {
        loss_round_start: true,
        is_loss_in_round: true,
        bw_latest,
        inflight_latest,
        ..model()
    };
    assert_eq!(bounds(cruising(9_500_000, 95_000)), (9_500_000, 140_000));
    assert_eq!(bounds(cruising(5_000_000, 150_000)), (7_000_000, 150_000));
    let refill = Bbr {
        phase: Phase::Refill,
        ..cruising(1, 1)
    };
    assert_eq!(bounds(refill).0, INFINITE);
    assert_eq!(bounds(model()).0, INFINITE);
}

/* Filters */

#[test]
fn the_maximum_of_two_cycles() {
    let bandwidth = |bw_previous, bw_current, max_bw, sample| {
        let mut bbr = Bbr {
            bw_previous,
            bw_current,
            max_bw,
            ..model()
        };
        bbr.update_max_bw(&sample);
        (bbr.bw_current, bbr.max_bw)
    };
    assert_eq!(bandwidth(5, 7, 7, rate(9, true)), (9, 9));
    assert_eq!(bandwidth(5, 7, 7, rate(6, true)), (7, 7));
    assert_eq!(bandwidth(5, 0, 7, rate(3, false)), (3, 5));
    assert_eq!(bandwidth(0, 0, 7, rate(3, false)), (3, 3));
}

/// The list of the specification and the ring of the code.
#[test]
fn the_maximum_of_ten_rounds() {
    assert_eq!(window_max(&[(10, 3), (1, 9)], 10, 5, 10), [(10, 5), (1, 9)]);
    assert_eq!(
        window_max(&[(10, 3), (1, 9)], 11, 5, 10),
        [(11, 5), (10, 3)]
    );
    assert_eq!(window_max(&[(10, 3), (9, 9)], 11, 5, 1), [(11, 5)]);

    let ring = |values: &[(usize, u64)]| {
        let mut ring = [0; 10];
        for &(round, value) in values {
            ring[round % 10] = value;
        }
        ring
    };
    let filtered = |values, round_count, round_start, full_bw_reached| {
        let filter: [u64; 10] = ring(values);
        let mut bbr = Bbr {
            extra_acked_filter: filter,
            extra_acked: filter.into_iter().max().unwrap(),
            round_count,
            round_start,
            full_bw_reached,
            ..model()
        };
        bbr.filter_extra_acked(5);
        (bbr.extra_acked_filter, bbr.extra_acked)
    };
    let two = [(10, 3), (1, 9)];
    assert_eq!(
        filtered(&two, 10, false, true),
        (ring(&[(10, 5), (1, 9)]), 9)
    );
    assert_eq!(
        filtered(&two, 11, true, true),
        (ring(&[(11, 5), (10, 3)]), 5)
    );
    assert_eq!(
        filtered(&[(10, 3), (9, 9)], 11, true, false),
        (ring(&[(11, 5)]), 5)
    );
}

#[test]
fn aggregation() {
    let aggregated = |extra_acked_delivered| {
        let mut bbr = Bbr {
            extra_acked_delivered,
            ..model()
        };
        bbr.update_ack_aggregation(&base(), &acked(100_000), 10 * MS);
        (
            bbr.extra_acked_start,
            bbr.extra_acked_delivered,
            bbr.extra_acked,
        )
    };
    assert_eq!(aggregated(100_000), (10 * MS, 1000, 1000));
    assert_eq!(aggregated(100_001), (0, 101_001, 1001));
}

/* The window */

fn window(bbr: Bbr, cwnd: u64) -> u64 {
    let mut flow = flow(cwnd);
    bbr.set_cwnd(&mut flow, &acked(0));
    flow.cwnd
}

#[test]
fn the_window_after_the_pipe_was_full() {
    let windows = [150_000, 199_500, 250_000].map(|cwnd| window(model(), cwnd));
    assert_eq!(windows, [151_000, 200_000, 200_000]);
}

#[test]
fn the_window_in_startup() {
    let bbr = Bbr {
        phase: Phase::Startup,
        full_bw_reached: false,
        delivered: 1_000_000,
        ..model()
    };
    let windows = [199_999, 200_000, 250_000].map(|cwnd| window(bbr, cwnd));
    assert_eq!(windows, [200_999, 200_000, 250_000]);
}

#[test]
fn the_volume_caps() {
    let windows = [Phase::Down, Phase::Cruise, Phase::Drain].map(|phase| {
        let bbr = Bbr {
            phase,
            inflight_longterm: 100_000,
            inflight_shortterm: 180_000,
            ..model()
        };
        window(bbr, 200_000)
    });
    assert_eq!(windows, [100_000, 85_000, 180_000]);
}

/* ProbeRTT and restart from idle */

fn aged(rtt: u64, now: u64) -> (Bbr, Flow) {
    let mut bbr = Bbr {
        cycle_stamp: 9000 * MS,
        ..model()
    };
    let (mut flow, mut sample) = (
        base(),
        Sample {
            rtt,
            ..acked(100_000)
        },
    );
    // The specification gives the sample whole. Here the step computes it from the packet.
    sample.send_elapsed = 0;
    bbr.update_model_and_state(&mut flow, &sample, 100_000, now);
    bbr.set_pacing_rate_with_gain(bbr.phase.pacing_gain());
    bbr.set_send_quantum(flow.smss);
    bbr.set_cwnd(&mut flow, &sample);
    (bbr, flow)
}

#[test]
fn min_rtt_expires_after_ten_seconds() {
    assert_eq!(aged(10 * MS, 10_000 * MS).0.phase, Phase::Cruise);
    // An equal sample does not renew it, and a smaller one does.
    assert_eq!(aged(10 * MS, 5).0.min_rtt_stamp, 0);
    assert_eq!(aged(10 * MS - 1, 5).0.min_rtt_stamp, 5);
    let (bbr, flow) = aged(12 * MS, 10_000 * MS + 1);
    assert_eq!((bbr.phase, bbr.min_rtt), (Phase::ProbeRtt, 12 * MS));
    assert_eq!(
        (bbr.probe_rtt_cwnd, flow.cwnd, bbr.prior_cwnd),
        (50_000, 50_000, 200_000)
    );
    // C.inflight is above 50000, so the 200 ms have not started.
    assert!(!bbr.probe_rtt_timed);
}

fn held(stamp: Option<u64>, round_start: bool, now: u64) -> (Bbr, Flow) {
    let mut bbr = Bbr {
        phase: Phase::ProbeRtt,
        probe_rtt_cwnd: 50_000,
        prior_cwnd: 200_000,
        probe_rtt_timed: stamp.is_some(),
        probe_rtt_done_stamp: stamp.unwrap_or(0),
        round_start,
        inflight: 50_000,
        ..model()
    };
    let mut flow = flow(50_000);
    bbr.handle_probe_rtt(&mut flow, now);
    (bbr, flow)
}

#[test]
fn probe_rtt_lasts_200_ms_and_a_round() {
    let (bbr, _) = held(None, false, 7);
    assert!(bbr.probe_rtt_timed);
    assert_eq!(bbr.probe_rtt_done_stamp, 200 * MS + 7);
    let after = [(true, 100), (false, 101), (true, 101)].map(|(round, now)| {
        let (bbr, flow) = held(Some(100), round, now);
        (bbr.phase, flow.cwnd, bbr.min_rtt_stamp)
    });
    let stays = (Phase::ProbeRtt, 50_000, 0);
    assert_eq!(after, [stays, stays, (Phase::Cruise, 200_000, 101)]);
}

fn idle() -> Bbr {
    Bbr {
        phase: Phase::Down,
        app_limited: 1000,
        pacing_rate: 8_910_000,
        inflight: 0,
        ..model()
    }
}

fn woken(mut bbr: Bbr) -> (Bbr, Flow) {
    let mut flow = base();
    bbr.handle_restart_from_idle(&mut flow, 100 * MS);
    (bbr, flow)
}

#[test]
fn a_restart_from_idle() {
    let (bbr, flow) = woken(idle());
    assert_eq!(
        (bbr.idle_restart, bbr.pacing_rate, flow.cwnd),
        (true, 9_900_000, 200_000)
    );
    assert_eq!(bbr.extra_acked_start, 100 * MS);
    let next_send = bbr.next_send_after(1000, 100 * MS);
    assert_eq!(Bbr { next_send, ..bbr }.departure(), 100_101_011);
    let mut expired = Bbr {
        min_rtt_expired: true,
        ..bbr
    };
    expired.check_probe_rtt(&mut base(), &Sample::default(), 0);
    assert_eq!(expired.phase, Phase::Down);
    assert!(
        !woken(Bbr {
            app_limited: 0,
            ..idle()
        })
        .0
        .idle_restart
    );
    assert!(
        !woken(Bbr {
            inflight: 1000,
            ..idle()
        })
        .0
        .idle_restart
    );
}

/* 8. Segments are whole packets */

#[test]
fn the_rescue_segment_is_the_last_packet() {
    let mut tail = start(11_300);
    tail.tcp.una = 3000;
    tail.tcp.nxt = 11_300;
    tail.tcp.sacked = vec![(4000, 5000)];
    tail.tcp.high_rxt = 11_300;
    tail.tcp.rescue = 2000;
    tail.tcp.in_recovery = true;
    tail.tcp.recover = 11_300;
    let (_, segment) = tail.tcp.next().unwrap();
    assert_eq!(
        (segment.start, segment.size, segment.again),
        (10_300, 1000, true)
    );
    let packet = whole_packet(segment.start as u64, segment.size as u64, 1000);
    assert_eq!(packet, (11, 300));
}

/* Admission */

#[test]
fn numbers_outside_the_words_are_refused() {
    assert_eq!(accept(1, 0, None), Ok(()));
    assert_eq!(accept(1 << 24, 1 << 52, Some(1 << 43)), Ok(()));
    for smss in [0, (1 << 24) + 1] {
        assert_eq!(accept(smss, 1, None), Err(BbrRefusal::PacketSize));
    }
    assert_eq!(accept(1000, (1 << 52) + 1, None), Err(BbrRefusal::FlowSize));
    for rtt in [0, (1 << 43) + 1] {
        assert_eq!(accept(1000, 1, Some(rtt)), Err(BbrRefusal::InitialRtt));
    }
}

/* The records of the packets */

#[test]
fn a_record_keeps_each_flag_apart() {
    for (tx, app_limited, again) in [
        (0, false, true),
        (12_345, true, false),
        (1 << 56, true, true),
    ] {
        let mut packets = Packets::new();
        packets.reserve(1);
        packets.set(0, victim(tx, app_limited));
        if again {
            let word = Packet::word(tx, app_limited, true);
            packets.set(
                0,
                Packet {
                    word,
                    ..packets.get(0)
                },
            );
        }
        assert!(packets.get(0).in_flight());
        packets.set_lost(0);
        let packet = packets.get(0);
        assert!(packet.is_lost() && !packet.is_delivered() && !packet.in_flight());
        packets.set_delivered(0);
        let packet = packets.get(0);
        assert!(packet.is_delivered() && packet.is_lost() && !packet.in_flight());
        assert_eq!(packet.tx_in_flight(), tx);
        assert_eq!((packet.app_limited(), packet.again()), (app_limited, again));
    }
}

#[test]
fn the_store_grows_and_keeps_the_packets() {
    let mut packets = Packets::new();
    let mut first = 0;
    for index in 0..1000 {
        packets.reserve(index + 1 - first);
        packets.set(
            index,
            Packet {
                send_time: index,
                ..Packet::default()
            },
        );
        for kept in first..=index {
            assert_eq!(packets.get(kept).send_time, kept);
        }
        // SND.UNA moves at half the pace.
        first = index / 2;
    }
    assert_eq!(packets.capacity(), 512);
}

/// The sizes are part of the plan for the memory of a flow.
#[test]
fn sizes() {
    assert_eq!(size_of::<Packet>(), 48);
    assert_eq!(size_of::<Bbr>(), 432);
}
