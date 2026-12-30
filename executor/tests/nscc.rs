//! NSCC (R42): the worked cases of `proofs/Proof/Nscc/Examples.lean` in its order, then random
//! events and whole flows against a plain reference in wide integers.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::process::{self, Command};

use days_executor::nscc::{
    MAX_TIME_NS, NsccConfig, NsccRefusal, NsccSender, NsccState, QA_OFF, RoceNsccAckHeader, admits,
    can_send, count_received, default_qa_threshold_ns, default_target_ns, max_window, on_ack,
    on_inferred_loss, on_nack, on_send, on_unmark, rcvd_units, round_trip, waiting_bytes,
};
use days_executor::roce_selective::{
    RoceSelectiveAckHeader, RoceSelectiveReceiverAction as Action, RoceSelectiveReceiverState,
    RoceSelectiveSenderState, apply_selective_ack, apply_selective_nack, apply_selective_timeout,
    next_ordinal, receive_selective, ring_clear, ring_set, ring_test, size_of_ord, total_packets,
};
use days_executor::{
    DcqcnController, FlowId, PayloadId, RoceCongestionControl, RoceGenerator, RocePacer,
};

fn config(link_bps: u64, mtu: u64, base_rtt_ns: u64, trimming: bool) -> NsccConfig {
    NsccConfig::new(
        link_bps,
        mtu,
        base_rtt_ns,
        default_target_ns(base_rtt_ns, trimming),
        default_qa_threshold_ns(base_rtt_ns, trimming),
    )
    .unwrap()
}

/// Network A: 100 Gbit/s, 12 us, packets of 4000 bytes, switches that trim.
fn a() -> NsccConfig {
    config(100_000_000_000, 4_000, 12_000, true)
}

/// Network B: 400 Gbit/s, 8 us, packets of 4096 bytes, no trimming.
fn b() -> NsccConfig {
    config(400_000_000_000, 4_096, 8_000, false)
}

fn init() -> NsccState {
    NsccState::new(&a(), 0)
}

fn step(before: NsccState, event: impl FnOnce(&mut NsccState)) -> NsccState {
    let mut state = before;
    event(&mut state);
    state
}

/* 1. Parameters */

#[test]
fn parameters_of_network_a() {
    let a = a();
    assert_eq!((a.bdp_bytes, a.target_ns), (150_000, 9_000));
    assert_eq!(a.qa_threshold_ns, QA_OFF);
    assert_eq!(max_window(a.link_bps, a.mtu_bytes, 12_000), 225_000);
    assert_eq!((a.fair_increase, a.eta_bytes), (20_000, 600));
    assert_eq!(a.proportional_q16, 87_381);
}

#[test]
fn parameters_of_network_b() {
    let b = b();
    assert_eq!((b.bdp_bytes, b.target_ns), (400_000, 8_000));
    assert_eq!(b.qa_threshold_ns, 32_000);
    assert_eq!(max_window(b.link_bps, b.mtu_bytes, 8_000), 600_000);
    assert_eq!((b.fair_increase, b.eta_bytes), (54_613, 1_638));
    assert_eq!(b.proportional_q16, 238_609);
}

#[test]
fn the_largest_window_is_never_less_than_a_packet() {
    assert_eq!(max_window(100_000_000_000, 4_000, 200), 4_000);
}

/* 2. Start of a flow and the window */

#[test]
fn a_flow_starts_with_the_largest_window() {
    let state = NsccState::new(&a(), 1_000);
    assert_eq!((state.cwnd, state.max_wnd), (225_000, 225_000));
    assert_eq!((state.last_adjust_ns, state.last_dec_ns), (1_000, 1_000));
    assert_eq!((state.base_rtt_ns, state.inflight), (12_000, 0));
}

#[test]
fn inflight_and_a_packet_may_fill_the_window() {
    for (inflight, open) in [(221_000, true), (221_001, false)] {
        let state = NsccState { inflight, ..init() };
        assert_eq!(can_send(&a(), &state), open, "{inflight}");
    }
}

#[test]
fn a_window_of_one_packet_sends_when_nothing_is_on_its_way() {
    for (inflight, open) in [(0, true), (1, false), (-96, true)] {
        let state = NsccState {
            cwnd: 4_000,
            inflight,
            ..init()
        };
        assert_eq!(can_send(&a(), &state), open, "{inflight}");
    }
}

#[test]
fn a_packet_that_leaves_is_in_flight() {
    let after = step(init(), |s| on_send(s, 4_000));
    let expected = NsccState {
        inflight: 4_000,
        ..init()
    };
    assert_eq!(after, expected);
}

/* 3. What the receiver counts */

#[test]
fn received_bytes_count_in_units_of_256_rounded_up() {
    let units = [0, 1, 256, 257, 4_000].map(rcvd_units);
    assert_eq!(units, [0, 1, 1, 2, 16]);
}

#[test]
fn a_second_copy_does_not_count() {
    for (action, counted) in [
        (Action::Ack, 8_000),
        (Action::OutOfOrderAck, 8_000),
        (Action::DuplicateAck, 4_000),
        (Action::OutOfWindowDrop, 4_000),
        (Action::OldDuplicateDrop, 4_000),
    ] {
        assert_eq!(count_received(4_000, 4_000, action), counted);
    }
}

/* 4. The round trip */

#[test]
fn the_round_trip_leaves_out_the_service_time() {
    // It left at 1000, the ACK arrives at 16500, and the receiver held it for 500.
    let sample = round_trip(Some(0), false, 16_500, 1_500);
    assert_eq!(sample, Some(15_000));
}

#[test]
fn only_a_clear_copy_gives_a_round_trip() {
    let sample = |resends, retx| round_trip(resends, retx, 16_500, 1_500);
    assert_eq!(sample(Some(1), false), None);
    assert_eq!(sample(Some(1), true), Some(15_000));
    assert_eq!(sample(Some(2), true), None);
    assert_eq!(sample(Some(0), true), None);
    assert_eq!(sample(None, false), None);
    assert_eq!(sample(None, true), None);
}

#[test]
fn a_shorter_round_trip_lowers_the_limit_and_not_the_window() {
    // A marked ACK without news and a delay of 0 changes nothing else.
    let after = step(init(), |s| on_ack(&a(), s, 1, 0, true, Some(8_000)));
    assert_eq!((after.base_rtt_ns, after.max_wnd), (8_000, 150_000));
    assert_eq!(after.cwnd, 225_000);
    let after = step(init(), |s| on_ack(&a(), s, 1, 0, true, Some(12_000)));
    assert_eq!((after.base_rtt_ns, after.max_wnd), (12_000, 225_000));
}

/* 5. The four cases */

/// A sender in the middle of its flow.
fn mid() -> NsccState {
    NsccState {
        cwnd: 100_000,
        inflight: 50_000,
        qa_end_ns: 60_000,
        last_adjust_ns: 40_000,
        last_dec_ns: 40_000,
        ..init()
    }
}

/// The ACK at `now` of a packet of 4000 bytes, sent at `sent`; 16 units are 4096 bytes.
fn ack_of(before: NsccState, now: u64, sent: u64, marked: bool) -> NsccState {
    let round_trip = round_trip(Some(0), false, now, sent);
    step(before, |s| on_ack(&a(), s, now, 16, marked, round_trip))
}

/// What each of these ACKs changes besides the reaction.
fn counted(delay: u64, before: NsccState) -> NsccState {
    NsccState {
        inflight: 45_904,
        achieved_bytes: 4_096,
        received_bytes: 4_096,
        bytes_ignored: 4_096,
        prev_rcvd_units: 16,
        avg_delay_q16: 65_536 * delay / 80,
        ..before
    }
}

/// `mid` with an average delay of 18000.
fn slow() -> NsccState {
    NsccState {
        avg_delay_q16: 65_536 * 18_000,
        ..mid()
    }
}

#[test]
fn no_mark_below_the_target_is_a_proportional_increase() {
    let expected = NsccState {
        inc_bytes: 32_767_875,
        ..counted(3_000, mid())
    };
    assert_eq!(ack_of(mid(), 50_000, 35_000, false), expected);
}

#[test]
fn no_mark_at_the_target_is_a_fair_increase() {
    let expected = NsccState {
        inc_bytes: 81_920_000,
        ..counted(9_000, mid())
    };
    assert_eq!(ack_of(mid(), 50_000, 29_000, false), expected);
}

#[test]
fn one_nanosecond_below_the_target_is_still_proportional() {
    assert_eq!(ack_of(mid(), 50_000, 29_001, false).inc_bytes, 5_461);
}

#[test]
fn a_mark_below_the_target_does_nothing() {
    let after = ack_of(mid(), 50_000, 29_001, true);
    assert_eq!(after, counted(8_999, mid()));
}

#[test]
fn a_mark_at_a_long_delay_is_a_multiplicative_decrease() {
    let after = ack_of(slow(), 52_001, 22_001, true);
    assert_eq!((after.cwnd, after.last_dec_ns), (60_600, 52_001));
}

#[test]
fn exactly_one_base_round_trip_is_too_early_for_a_decrease() {
    assert_eq!(ack_of(slow(), 52_000, 22_000, true).cwnd, 100_600);
}

#[test]
fn a_short_average_delay_prevents_the_decrease() {
    assert_eq!(ack_of(mid(), 52_001, 22_001, true).cwnd, 100_600);
}

/// The decrease alone: the last adjustment is recent and the average stays, because the sample
/// is the average.
fn decreased(cwnd: u64, average: u64) -> u64 {
    let before = NsccState {
        cwnd,
        avg_delay_q16: 65_536 * average,
        last_adjust_ns: 90_000,
        qa_end_ns: 200_000,
        ..mid()
    };
    let trip = Some(12_000 + average);
    step(before, |s| on_ack(&a(), s, 100_000, 0, true, trip)).cwnd
}

#[test]
fn the_factor_of_a_decrease_is_at_least_a_half() {
    let cut = [18_000, 24_000, 36_000].map(|average| decreased(100_000, average));
    assert_eq!(cut, [60_000, 50_000, 50_000]);
}

#[test]
fn a_decrease_leaves_one_packet() {
    assert_eq!(decreased(5_000, 18_000), 4_000);
}

/* 6. Fast increase */

/// An unmarked ACK of 4096 new bytes, neither adjusted nor in quick adapt.
fn fast(before: NsccState, delay: u64) -> NsccState {
    let trip = Some(12_000 + delay);
    step(before, |s| on_ack(&a(), s, 50_000, 16, false, trip))
}

#[test]
fn a_window_of_bytes_without_delay_starts_the_fast_increase() {
    let after = fast(
        NsccState {
            fi_count: 98_000,
            ..mid()
        },
        999,
    );
    assert_eq!((after.fi_count, after.cwnd), (102_096, 101_024));
    assert_eq!((after.increase_mode, after.inc_bytes), (true, 0));
}

#[test]
fn exactly_a_window_of_bytes_does_not() {
    let after = fast(
        NsccState {
            fi_count: 95_904,
            ..mid()
        },
        0,
    );
    assert_eq!((after.fi_count, after.cwnd), (100_000, 100_000));
    assert!(!after.increase_mode);
}

#[test]
fn a_delay_of_one_microsecond_ends_the_fast_increase() {
    let before = NsccState {
        fi_count: 98_000,
        increase_mode: true,
        ..mid()
    };
    let after = fast(before, 1_000);
    let expected = NsccState {
        inc_bytes: 43_690_500,
        fi_count: 0,
        increase_mode: false,
        ..counted(1_000, before)
    };
    assert_eq!(after, expected);
}

#[test]
fn the_fast_increase_stops_at_the_largest_window() {
    let before = NsccState {
        cwnd: 224_500,
        increase_mode: true,
        ..mid()
    };
    assert_eq!(fast(before, 0).cwnd, 225_000);
}

/* 7. When the increase is applied */

#[test]
fn the_increase_is_applied_after_eight_packets() {
    let before = NsccState {
        received_bytes: 28_160,
        ..mid()
    };
    let expected = NsccState {
        cwnd: 100_327,
        received_bytes: 0,
        ..counted(3_000, mid())
    };
    assert_eq!(ack_of(before, 50_000, 35_000, false), expected);
}

#[test]
fn exactly_eight_packets_are_not_enough() {
    let before = NsccState {
        received_bytes: 27_904,
        ..mid()
    };
    assert_eq!(ack_of(before, 50_000, 35_000, false).cwnd, 100_000);
}

#[test]
fn the_increase_is_applied_after_a_base_round_trip_with_eta() {
    let expected = NsccState {
        cwnd: 101_419,
        received_bytes: 0,
        last_adjust_ns: 52_000,
        ..counted(9_000, mid())
    };
    assert_eq!(ack_of(mid(), 52_000, 31_000, false), expected);
}

/* 8. Quick adapt */

#[test]
fn the_first_look_only_starts_an_interval() {
    let before = NsccState {
        achieved_bytes: 4_096,
        trigger_qa: true,
        ..init()
    };
    let after = step(before, |s| on_nack(&a(), s, 13_000, 0, None));
    assert_eq!((after.qa_end_ns, after.achieved_bytes), (34_000, 0));
    assert_eq!((after.cwnd, after.bytes_to_ignore), (225_000, 0));
    assert!(after.trigger_qa);
}

/// A sender that got 8192 bytes through since the last look.
fn cut() -> NsccState {
    NsccState {
        achieved_bytes: 8_192,
        inc_bytes: 7,
        received_bytes: 8_192,
        ..mid()
    }
}

/// The NACK at `now` for its packet, sent at 45000.
fn trim(before: NsccState, now: u64) -> NsccState {
    let round_trip = round_trip(Some(0), false, now, 45_000);
    step(before, |s| on_nack(&a(), s, now, 4_000, round_trip))
}

#[test]
fn a_nack_at_the_end_of_the_interval_sets_the_window_to_what_got_through() {
    let expected = NsccState {
        cwnd: 8_192,
        inflight: 46_000,
        bytes_to_ignore: 46_000,
        bytes_ignored: 0,
        achieved_bytes: 0,
        qa_end_ns: 81_000,
        inc_bytes: 0,
        received_bytes: 0,
        avg_delay_q16: 65_536 * 12_000 / 80,
        ..cut()
    };
    assert_eq!(trim(cut(), 60_000), expected);
}

#[test]
fn one_nanosecond_earlier_the_window_falls_by_the_packet() {
    let expected = NsccState {
        cwnd: 96_000,
        inflight: 46_000,
        bytes_ignored: 4_000,
        trigger_qa: true,
        avg_delay_q16: 65_536 * 12_000 / 80,
        ..cut()
    };
    assert_eq!(trim(cut(), 59_999), expected);
}

#[test]
fn the_next_ack_finds_the_trigger() {
    let after = ack_of(trim(cut(), 59_999), 60_000, 45_000, false);
    assert_eq!(after.cwnd, 12_288);
}

#[test]
fn an_eighth_of_the_largest_window_passes_the_gate() {
    for (achieved_bytes, cwnd) in [(28_124, 28_124), (28_125, 100_000)] {
        let before = NsccState {
            achieved_bytes,
            ..mid()
        };
        // Without bytes, the window that is not set stays.
        let after = step(before, |s| on_nack(&a(), s, 60_000, 0, None));
        assert_eq!(after.cwnd, cwnd, "{achieved_bytes}");
    }
}

#[test]
fn marked_packets_that_were_on_their_way_are_ignored() {
    let before = |bytes_ignored| NsccState {
        bytes_to_ignore: 46_000,
        bytes_ignored,
        ..cut()
    };
    // An ACK without news: 18000 of delay, after the end of the interval.
    let ack = |bytes_ignored, now, marked| {
        step(before(bytes_ignored), |s| {
            on_ack(&a(), s, now, 0, marked, Some(30_000));
        })
    };
    let expected = NsccState {
        inc_bytes: 0,
        received_bytes: 0,
        avg_delay_q16: 65_536 * 18_000 / 80,
        ..before(45_999)
    };
    assert_eq!(ack(45_999, 62_000, true), expected);
    // Without a mark, or with all bytes ignored, the ACK counts: it applies the 7 bytes and `eta`.
    assert_eq!(ack(45_999, 59_999, false).cwnd, 100_600);
    assert_eq!(ack(46_000, 59_999, true).cwnd, 100_600);
}

#[test]
fn without_trimming_a_very_long_delay_is_enough() {
    let before = NsccState {
        qa_end_ns: 60_000,
        achieved_bytes: 2_560,
        last_adjust_ns: 59_000,
        ..NsccState::new(&b(), 0)
    };
    for (delay, cwnd) in [(32_001, 4_096), (32_000, 600_000)] {
        let trip = Some(8_000 + delay);
        let after = step(before, |s| on_ack(&b(), s, 60_000, 0, false, trip));
        assert_eq!(after.cwnd, cwnd, "{delay}");
    }
}

/* 9. Losses */

#[test]
fn a_nack_after_a_short_round_trip_lowers_the_base() {
    let after = trim(cut(), 53_000);
    assert_eq!((after.base_rtt_ns, after.max_wnd), (8_000, 150_000));
}

#[test]
fn an_inferred_loss_takes_its_packet_from_the_window() {
    let after = step(cut(), |s| on_inferred_loss(&a(), s, 4_000));
    let expected = NsccState {
        cwnd: 96_000,
        inflight: 46_000,
        bytes_ignored: 4_000,
        ..cut()
    };
    assert_eq!(after, expected);
}

#[test]
fn a_loss_leaves_one_packet() {
    let before = NsccState {
        cwnd: 6_000,
        ..cut()
    };
    let after = step(before, |s| on_inferred_loss(&a(), s, 4_000));
    assert_eq!(after.cwnd, 4_000);
}

/* 10. ACKs that say little */

#[test]
fn an_ack_without_a_round_trip_only_counts() {
    let trip = round_trip(Some(1), false, 60_000, 45_000);
    let after = step(mid(), |s| on_ack(&a(), s, 60_000, 16, true, trip));
    let expected = NsccState {
        avg_delay_q16: 0,
        ..counted(0, mid())
    };
    assert_eq!(after, expected);
}

#[test]
fn an_older_ack_counts_no_bytes_but_its_mark_and_delay() {
    let before = NsccState {
        prev_rcvd_units: 20,
        ..slow()
    };
    let after = ack_of(before, 52_001, 22_001, true);
    assert_eq!((after.inflight, after.cwnd), (50_000, 60_600));
    assert_eq!(after.prev_rcvd_units, 20);
}

/* 11. A flow of three packets, 9000 bytes, with a timeout and an ACK that comes after it */

const FLOW_BYTES: u64 = 9_000;

/// Recovery after three packets, some of which wait to be sent again.
fn waiting(repairs: &[u64]) -> RoceSelectiveSenderState {
    let mut state = RoceSelectiveSenderState::new(FlowId(0), 128, 7);
    state.high_ord = 3;
    for &ord in repairs {
        ring_set(&mut state.pending_repairs, ord);
        state.pending_repair_count += 1;
    }
    state
}

fn flow_sender(inflight: i64) -> NsccSender {
    let mut sender = NsccSender::new(FlowId(0), a(), 0, 128);
    sender.state.inflight = inflight;
    sender
}

/// The timeout at 20000 queues all three packets.
fn lost() -> NsccSender {
    let before = waiting_bytes(4_000, FLOW_BYTES, &waiting(&[]));
    let mut sender = flow_sender(9_000);
    sender.timeout(FLOW_BYTES, &waiting(&[0, 1, 2]), before);
    sender
}

/// The ACK of packet 1 at 20500: nothing below it has arrived, 16 units in all, no mark.
fn late(sender: &mut NsccSender, before: &[u64], after: &[u64]) {
    let reply = RoceSelectiveAckHeader {
        acknowledgment: 0,
        sack_bitmap: 2,
        trigger_offset: 1,
        sack_offset: 0,
        ce_echo: false,
    };
    // It left at 320, arrived at 400, and the ACK left at once.
    let header = RoceNsccAckHeader::new(&reply, 0, 4_000, 80, false)
        .depart(400)
        .unwrap();
    assert_eq!((header.time_ns(), header.rcvd_units), (320, 16));
    let before = sender.before_ack(FLOW_BYTES, &waiting(before), header);
    let mut selective = waiting(after);
    ring_set(&mut selective.acked, 1);
    sender.ack(FLOW_BYTES, &selective, before, header, 20_500);
}

#[test]
fn the_timeout_takes_the_whole_window_for_lost() {
    let expected = NsccState {
        cwnd: 216_000,
        inflight: 0,
        bytes_ignored: 9_000,
        ..init()
    };
    assert_eq!(lost().state, expected);
}

#[test]
fn a_packet_that_already_waits_is_not_lost_again() {
    let before = waiting_bytes(4_000, FLOW_BYTES, &waiting(&[0]));
    let mut sender = flow_sender(5_000);
    sender.timeout(FLOW_BYTES, &waiting(&[0, 1, 2]), before);
    assert_eq!(sender.state.inflight, 0);
}

#[test]
fn an_ack_after_the_timeout_gives_the_bytes_back() {
    let mut sender = lost();
    late(&mut sender, &[0, 1, 2], &[0, 2]);
    assert_eq!((sender.state.inflight, sender.state.cwnd), (-96, 216_620));
}

#[test]
fn without_the_timeout_there_is_nothing_to_give_back() {
    let mut sender = flow_sender(9_000);
    late(&mut sender, &[], &[]);
    assert_eq!(sender.state.inflight, 4_904);
}

#[test]
fn a_nack_takes_its_packet_for_lost() {
    // Recovery calls `nack` only if the packet did not wait already.
    let mut sender = flow_sender(9_000);
    sender.nack(FLOW_BYTES, 0, 0, false, 21_000);
    assert_eq!(sender.state.inflight, 5_000);
}

#[test]
fn a_packet_is_never_sent_again_once_or_more() {
    let mut sender = flow_sender(0);
    let counts = [false, true, true, true].map(|retransmission| {
        sender.frame(5, 4_000, retransmission);
        sender.resends(5)
    });
    assert_eq!(counts, [0, 1, 2, 2]);
    // The ring has 128 places. A new packet in the place of an old one starts at zero.
    sender.frame(5 + 128, 4_000, false);
    assert_eq!(sender.resends(5 + 128), 0);
    assert_eq!(sender.state.inflight, 20_000);
}

#[test]
fn retransmissions_wait_for_the_window_too() {
    let mut sender = lost();
    for (inflight, open) in [(0, true), (212_000, true), (212_001, false)] {
        sender.state.inflight = inflight;
        assert_eq!(can_send(&sender.config, &sender.state), open, "{inflight}");
    }
}

/* Admission */

#[test]
fn parameters_out_of_range_are_refused() {
    let new = NsccConfig::new;
    let link = 100_000_000_000;
    assert!(new(link, 4_000, 12_000, 9_000, QA_OFF).is_some());
    assert_eq!(new(link, 4_000, 12_000, 9_000, 0), None);
    for (link, mtu, base, target) in [
        (0, 4_000, 12_000, 9_000),
        (link, 0, 12_000, 9_000),
        (link, 1 << 32, 12_000, 9_000),
        (link, 4_000, 0, 9_000),
        (link, 4_000, 1 << 32, 9_000),
        (link, 4_000, 12_000, 0),
        (link, 4_000, 12_000, 1 << 32),
        // 1.5 BDP of 4 GiB and more.
        (link, 4_000, 229_064_923, 9_000),
        (u64::MAX, 4_000, 12_000, 9_000),
    ] {
        assert_eq!(new(link, mtu, base, target, QA_OFF), None);
    }
    assert!(new(link, 4_000, 229_064_922, 9_000, QA_OFF).is_some());
    let least = new(1, 1, 1, 1, 1).unwrap();
    assert_eq!(NsccState::new(&least, 0).cwnd, 1);
}

#[test]
fn the_largest_flows_at_800_gigabits() {
    for (base_rtt_ns, most, refusal) in [
        (10_000, 1_099_511_627_520, NsccRefusal::FlowSize),
        (100_000, 922_337_203_456, NsccRefusal::Products),
        (1_000_000, 10_133_099_008, NsccRefusal::Products),
    ] {
        let config =
            NsccConfig::new(800_000_000_000, 4096, base_rtt_ns, base_rtt_ns, QA_OFF).unwrap();
        assert_eq!(admits(&config, most), Ok(()));
        assert_eq!(admits(&config, most + 1), Err(refusal));
    }
}

#[test]
fn a_flow_that_the_ack_or_the_words_cannot_hold_is_refused() {
    let b = b();
    let most = u64::from(u32::MAX) * 256;
    assert_eq!(admits(&b, most), Ok(()));
    assert_eq!(admits(&b, most + 1), Err(NsccRefusal::FlowSize));
    let small = config(100_000_000_000, 100, 12_000, true);
    assert_eq!(admits(&small, u64::from(u32::MAX) * 100), Ok(()));
    let packets = admits(&small, u64::from(u32::MAX) * 100 + 1);
    assert_eq!(packets, Err(NsccRefusal::FlowSize));
    // A round trip of 25 ms at 800 Gbit/s has 2.5 GB on its way.
    let long = config(800_000_000_000, 4_096, 25_000_000, false);
    assert_eq!(admits(&long, 1 << 20), Ok(()));
    assert_eq!(admits(&long, 1 << 32), Err(NsccRefusal::Products));
    // The scale of today's largest networks: 1.6 Tbit/s, 100 us, a flow of 256 GB.
    let large = config(1_600_000_000_000, 9_000, 100_000, true);
    assert_eq!(admits(&large, 1 << 38), Ok(()));
}

/* The ACK */

#[test]
fn an_ack_keeps_what_the_receiver_says() {
    let mut draws = Draws(3);
    let mut offsets = (0, 0);
    for case in 0..20_000 {
        let mtu = draws.of(&[256, 1_500, 4_096]);
        let most = draws.of(&[1, 200, 40_000]);
        let packets = 1 + draws.below(most);
        let total = packets * mtu - draws.below(mtu);
        let reorder = draws.of(&[1, 64, 128, 32_640]);
        let mut receiver = RoceSelectiveReceiverState::new(FlowId(0), total, mtu, reorder, 64);
        receiver.expected_ord = draws.below(packets + 1);
        receiver.high_ord = receiver.expected_ord;
        receiver.expected_psn = (receiver.expected_ord * mtu).min(total);
        let mut rcvd = receiver.expected_psn;
        for _ in 0..4 {
            let reach = 2 * u64::from(reorder) + 2;
            let low = receiver.expected_ord.saturating_sub(u64::from(reorder) + 1);
            let ord = low + draws.below(reach.min(packets - low));
            let bytes = size_of_ord(mtu, total, ord);
            let ce = draws.below(2) == 0;
            let outcome = receive_selective(&mut receiver, ord * mtu, bytes, ce).unwrap();
            rcvd = count_received(rcvd, bytes, outcome.action);
            let Some(reply) = outcome.reply else { continue };
            offsets.0 = offsets.0.min(reply.trigger_offset);
            offsets.1 = offsets.1.max(reply.trigger_offset);
            let left = draws.below(MAX_TIME_NS / 2);
            let arrived = left + draws.below(MAX_TIME_NS / 4);
            let departs = arrived + draws.below(MAX_TIME_NS / 4);
            let retransmission = draws.below(2) == 0;
            let on_way = arrived - left;
            let expected = receiver.expected_ord;
            let ack = RoceNsccAckHeader::new(&reply, expected, rcvd, on_way, retransmission);
            assert!(ack.valid() && !ack.departed());
            assert_eq!(ack.selective(mtu, total), reply, "case {case}");
            let ack = ack.depart(departs).unwrap();
            assert!(ack.valid() && ack.departed());
            assert_eq!(ack.selective(mtu, total), reply, "case {case}");
            assert_eq!(ack.trigger_ord(), ord);
            assert_eq!(ack.time_ns(), left + (departs - arrived));
            assert_eq!(ack.ce_echo(), ce);
            assert_eq!(ack.retransmission(), retransmission);
            assert_eq!(u64::from(ack.rcvd_units), rcvd.div_ceil(256));
            assert_eq!(ack.depart(departs), None);
        }
    }
    assert!(offsets.0 < -32_000 && offsets.1 > 32_000, "{offsets:?}");
}

#[test]
fn the_words_of_the_ack_have_these_places() {
    let reply = RoceSelectiveAckHeader {
        acknowledgment: 3 * 4_000,
        sack_bitmap: 5,
        trigger_offset: -2,
        sack_offset: 0,
        ce_echo: true,
    };
    let ack = RoceNsccAckHeader::new(&reply, 3, 12_000, 7, true);
    assert_eq!((ack.sack_bitmap, ack.expected_ord), (5, 3));
    assert_eq!(ack.rcvd_units, 47);
    assert_eq!(ack.stamp, 0xfffe_0000_0000_0000 | 3 << 42 | 7);
    let gone = ack.depart(107).unwrap();
    assert_eq!(gone.stamp, 0xfffe_0000_0000_0000 | 7 << 41 | 100);
    assert_eq!(size_of::<RoceNsccAckHeader>(), 24);
    // It cannot leave before the packet has come, or after the last time.
    assert_eq!(ack.depart(6), None);
    assert_eq!(ack.depart(MAX_TIME_NS + 8), None);
    let odd = RoceNsccAckHeader {
        stamp: 1 << 44,
        ..ack
    };
    assert!(!odd.valid());
}

/* Random events */

/// SplitMix64.
struct Draws(u64);

impl Draws {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, bound: u64) -> u64 {
        self.next() % bound
    }

    fn of<T: Copy>(&mut self, values: &[T]) -> T {
        values[self.below(values.len() as u64) as usize]
    }
}

/// The specification in wide integers, function by function.
mod reference {
    use super::NsccState;

    #[derive(Clone, Copy, Debug)]
    pub struct Config {
        pub link: i128,
        pub mtu: i128,
        pub base: i128,
        pub target: i128,
        pub threshold: Option<i128>,
    }

    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct State {
        pub cwnd: i128,
        pub inflight: i128,
        pub base: i128,
        pub max_wnd: i128,
        pub achieved: i128,
        pub received: i128,
        pub fi_count: i128,
        pub trigger: bool,
        pub qa_end: i128,
        pub to_ignore: i128,
        pub ignored: i128,
        pub inc: i128,
        pub last_adjust: i128,
        pub increase_mode: bool,
        pub last_dec: i128,
        pub average: i128,
        pub units: i128,
    }

    /// Which branches a step took.
    #[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
    pub enum Seen {
        Base,
        NoRoundTrip,
        Old,
        Ignored,
        Renewed,
        AdaptedByDelay,
        AdaptedByTrigger,
        AdaptedByNack,
        AdaptedToOnePacket,
        Fair,
        Proportional,
        Fast,
        Decreased,
        Halved,
        DecreasedToOnePacket,
        Kept,
        Nothing,
        ByTime,
        ByBytes,
        AtTheLimit,
        LessByNack,
        LossToOnePacket,
        NegativeInflight,
    }

    impl Config {
        pub fn bdp(&self) -> i128 {
            self.link * self.base / 8_000_000_000
        }
        pub fn max_wnd(&self, base: i128) -> i128 {
            self.mtu.max(3 * self.link * base / 16_000_000_000)
        }
    }

    impl State {
        pub fn of(s: &NsccState) -> Self {
            Self {
                cwnd: s.cwnd.into(),
                inflight: s.inflight.into(),
                base: s.base_rtt_ns.into(),
                max_wnd: s.max_wnd.into(),
                achieved: s.achieved_bytes.into(),
                received: s.received_bytes.into(),
                fi_count: s.fi_count.into(),
                trigger: s.trigger_qa,
                qa_end: s.qa_end_ns.into(),
                to_ignore: s.bytes_to_ignore.into(),
                ignored: s.bytes_ignored.into(),
                inc: s.inc_bytes.into(),
                last_adjust: s.last_adjust_ns.into(),
                increase_mode: s.increase_mode,
                last_dec: s.last_dec_ns.into(),
                average: s.avg_delay_q16.into(),
                units: s.prev_rcvd_units.into(),
            }
        }

        fn base_rtt(&mut self, c: &Config, rtt: i128, seen: &mut Vec<Seen>) {
            if rtt < self.base {
                seen.push(Seen::Base);
                self.base = rtt;
                self.max_wnd = c.max_wnd(rtt);
            }
        }

        fn delay(&mut self, delay: i128) {
            self.average = (79 * self.average + 65_536 * delay) / 80;
        }

        fn quick_adapt(
            &mut self,
            c: &Config,
            now: i128,
            loss: bool,
            marked: bool,
            delay: i128,
            seen: &mut Vec<Seen>,
        ) -> bool {
            if self.ignored < self.to_ignore && marked {
                seen.push(Seen::Ignored);
                self.inc = 0;
                self.received = 0;
                return true;
            }
            if now < self.qa_end {
                return false;
            }
            let late = c.threshold.is_some_and(|threshold| delay > threshold);
            let adapt = self.qa_end != 0
                && (self.trigger || loss || late)
                && self.achieved < self.max_wnd / 8;
            if adapt {
                seen.push(if loss {
                    Seen::AdaptedByNack
                } else if self.trigger {
                    Seen::AdaptedByTrigger
                } else {
                    Seen::AdaptedByDelay
                });
                if self.achieved < c.mtu {
                    seen.push(Seen::AdaptedToOnePacket);
                }
                if self.inflight < 0 {
                    seen.push(Seen::NegativeInflight);
                }
                self.cwnd = self.achieved.max(c.mtu);
                self.to_ignore = self.inflight.max(0);
                self.ignored = 0;
                self.trigger = false;
                self.inc = 0;
                self.received = 0;
            } else {
                seen.push(Seen::Renewed);
            }
            self.achieved = 0;
            self.qa_end = now + self.base + c.target;
            adapt
        }

        pub fn ack(
            &mut self,
            c: &Config,
            now: i128,
            units: i128,
            marked: bool,
            rtt: Option<i128>,
            seen: &mut Vec<Seen>,
        ) {
            if units < self.units {
                seen.push(Seen::Old);
            }
            let newly = (units - self.units).max(0) * 256;
            self.units = self.units.max(units);
            self.inflight -= newly;
            self.ignored += newly;
            self.received += newly;
            self.achieved += newly;
            let Some(rtt) = rtt else {
                seen.push(Seen::NoRoundTrip);
                return;
            };
            self.base_rtt(c, rtt, seen);
            let delay = rtt - self.base;
            self.delay(delay);
            if self.quick_adapt(c, now, false, marked, delay, seen) {
                return;
            }
            match (marked, delay >= c.target) {
                (false, true) => {
                    seen.push(Seen::Fair);
                    self.inc += c.mtu * c.bdp() / 30_000 * newly;
                }
                (false, false) => {
                    if delay < 1_000 {
                        self.fi_count += newly;
                        if self.fi_count > self.cwnd || self.increase_mode {
                            seen.push(Seen::Fast);
                            self.cwnd = (self.cwnd + newly * c.bdp() / 600_000).min(self.max_wnd);
                            self.increase_mode = true;
                        }
                    } else {
                        self.fi_count = 0;
                        self.increase_mode = false;
                    }
                    if !self.increase_mode {
                        seen.push(Seen::Proportional);
                        let alpha = 65_536 * c.mtu * c.bdp() / 450_000_000;
                        self.inc += alpha * newly * (c.target - delay) / 65_536;
                    }
                }
                (true, true) => {
                    self.increase_mode = false;
                    self.fi_count = 0;
                    let average = self.average / 65_536;
                    if average > c.target && now - self.last_dec > self.base {
                        let part = self.cwnd * (average + 4 * c.target) / (5 * average);
                        seen.push(if part <= self.cwnd / 2 {
                            Seen::Halved
                        } else {
                            Seen::Decreased
                        });
                        if part.max(self.cwnd / 2) < c.mtu {
                            seen.push(Seen::DecreasedToOnePacket);
                        }
                        self.cwnd = part.max(self.cwnd / 2).max(c.mtu);
                        self.last_dec = now;
                    } else {
                        seen.push(Seen::Kept);
                    }
                }
                (true, false) => seen.push(Seen::Nothing),
            }
            let late = now - self.last_adjust >= c.base;
            if late || self.received > 8 * c.mtu {
                seen.push(if late { Seen::ByTime } else { Seen::ByBytes });
                self.cwnd += self.inc / self.cwnd;
                if late {
                    self.cwnd += c.mtu * c.bdp() / 1_000_000;
                    self.last_adjust = now;
                }
                if self.cwnd > self.max_wnd {
                    seen.push(Seen::AtTheLimit);
                }
                self.cwnd = self.cwnd.min(self.max_wnd);
                self.inc = 0;
                self.received = 0;
            }
        }

        pub fn nack(
            &mut self,
            c: &Config,
            now: i128,
            bytes: i128,
            rtt: Option<i128>,
            seen: &mut Vec<Seen>,
        ) {
            self.inflight -= bytes;
            if let Some(rtt) = rtt {
                self.base_rtt(c, rtt, seen);
            }
            self.delay(c.base);
            self.ignored += bytes;
            self.trigger = true;
            if !self.quick_adapt(c, now, true, true, 0, seen) {
                seen.push(Seen::LessByNack);
                self.cwnd = (self.cwnd - bytes).max(c.mtu);
            }
        }

        pub fn loss(&mut self, c: &Config, bytes: i128, seen: &mut Vec<Seen>) {
            if self.cwnd - bytes < c.mtu {
                seen.push(Seen::LossToOnePacket);
            }
            self.cwnd = (self.cwnd - bytes).max(c.mtu);
            self.ignored += bytes;
            self.inflight -= bytes;
        }
    }
}

use reference::Seen;

fn plain(c: &NsccConfig) -> reference::Config {
    reference::Config {
        link: c.link_bps.into(),
        mtu: c.mtu_bytes.into(),
        base: c.base_rtt_ns.into(),
        target: c.target_ns.into(),
        threshold: (c.qa_threshold_ns != QA_OFF).then(|| c.qa_threshold_ns.into()),
    }
}

/// Six networks, then two whose numbers are near the ends of their words.
fn networks() -> [(NsccConfig, u64); 8] {
    let small = 10_000_000_000;
    let new = |link, mtu, base, target, threshold| {
        NsccConfig::new(link, mtu, base, target, threshold).unwrap()
    };
    [
        (a(), 1 << 30),
        (b(), 1 << 30),
        (config(small, 1_500, 20_000, true), 1 << 30),
        (new(200_000_000_000, 1_000, 6_001, 7_333, 9_999), 1 << 30),
        (config(1_600_000_000_000, 9_000, 100_000, true), 1 << 38),
        (new(3_333_333_333, 64, 1_777, 500, 1), 1 << 30),
        (
            new(100_000_000_000, 4_000, 229_064_922, u32::MAX as u64 / 20, 1),
            1 << 18,
        ),
        (new(u64::MAX / 3, 4_000_000_000, 2, 3, QA_OFF), 1 << 8),
    ]
}

/// An event as five words: what it is, the time, its bytes or units, the mark, and the round trip.
type Event = [u64; 5];

/// The kernels write a round trip that is not known in this way.
const NO_ROUND_TRIP: u64 = u64::MAX;

/// Times and delays around the limits of the rules. `told` gets the state before each event, the
/// event, and the state after it.
fn random_flow(
    draws: &mut Draws,
    c: &NsccConfig,
    total: u64,
    seen: &mut Vec<Seen>,
    mut told: impl FnMut(&NsccState, Event, &NsccState),
) {
    let p = plain(c);
    let most = total.div_ceil(256);
    let mut now = draws.of(&[0, 1, 1_000_000, MAX_TIME_NS / 2]);
    let mut state = NsccState::new(c, now);
    let mut plain = reference::State::of(&state);
    for event in 0..200 {
        let gap = draws.of(&[2, 100, c.base_rtt_ns + 2, 3 * c.base_rtt_ns]);
        now += draws.below(gap);
        now = now.min(MAX_TIME_NS);
        if draws.below(20) == 0 {
            // One sample moves the average by 1/80 only.
            state.avg_delay_q16 = 65_536 * draws.below(4 * c.target_ns) + draws.below(65_536);
            plain.average = state.avg_delay_q16.into();
        }
        let full = draws.of(&[1, c.mtu_bytes, c.mtu_bytes, 1 + draws.0 % c.mtu_bytes]);
        let before = state;
        let words = match draws.below(20) {
            0 => {
                on_inferred_loss(c, &mut state, full);
                plain.loss(&p, full.into(), seen);
                [0, now, full, 0, 0]
            }
            1 | 2 => {
                let trip = [None, Some(draws.below(2 * c.base_rtt_ns))][draws.below(2) as usize];
                on_nack(c, &mut state, now, full, trip);
                plain.nack(&p, now.into(), full.into(), trip.map(Into::into), seen);
                [1, now, full, 1, trip.unwrap_or(NO_ROUND_TRIP)]
            }
            3..=6 => {
                on_send(&mut state, full);
                plain.inflight += i128::from(full);
                [2, now, full, 0, 0]
            }
            7 => {
                on_unmark(&mut state, full);
                plain.inflight += i128::from(full);
                [2, now, full, 0, 0]
            }
            _ => {
                let units = match draws.below(8) {
                    0 => state.prev_rcvd_units.saturating_sub(draws.below(3)),
                    1 => state.prev_rcvd_units + draws.below(40 * full.div_ceil(256)),
                    _ => state.prev_rcvd_units + full.div_ceil(256),
                }
                .min(most);
                let near = [
                    draws.below(1_002),
                    c.target_ns + draws.below(3) - 1,
                    draws.below(3 * c.target_ns),
                    c.qa_threshold_ns.min(1 << 40) + draws.below(3) - 1,
                    draws.below(draws.0 % MAX_TIME_NS + 1) / 1_000,
                ];
                let trip = match draws.below(12) {
                    0 => None,
                    1 => Some(
                        state.base_rtt_ns
                            - draws
                                .below(state.base_rtt_ns / 100 + 2)
                                .min(state.base_rtt_ns),
                    ),
                    _ => Some((state.base_rtt_ns + draws.of(&near)).min(MAX_TIME_NS)),
                };
                let marked = draws.below(5) < 2;
                on_ack(c, &mut state, now, units, marked, trip);
                plain.ack(
                    &p,
                    now.into(),
                    units.into(),
                    marked,
                    trip.map(Into::into),
                    seen,
                );
                [3, now, units, marked.into(), trip.unwrap_or(NO_ROUND_TRIP)]
            }
        };
        told(&before, words, &state);
        assert_eq!(
            reference::State::of(&state),
            plain,
            "event {event} of {c:?}"
        );
        let open = plain.inflight + p.mtu <= plain.cwnd;
        assert_eq!(can_send(c, &state), open);
    }
}

#[test]
fn random_events_agree_with_the_reference() {
    let mut draws = Draws(1);
    for (index, (c, total)) in networks().iter().enumerate() {
        let p = plain(c);
        assert_eq!(admits(c, *total), Ok(()), "network {index}");
        assert_eq!(i128::from(c.bdp_bytes), p.bdp());
        for _ in 0..200 {
            let rtt = draws.below(c.base_rtt_ns + 1);
            let window = max_window(c.link_bps, c.mtu_bytes, rtt);
            assert_eq!(i128::from(window), p.max_wnd(rtt.into()));
        }
        let mut seen = Vec::new();
        for _ in 0..500 {
            random_flow(&mut draws, c, *total, &mut seen, |_, _, _| ());
        }
        let mut count = BTreeMap::new();
        for branch in seen {
            *count.entry(branch).or_insert(0) += 1;
        }
        println!("network {index}: {count:?}");
        // Networks 0 to 4 are ordinary: each branch comes often there.
        if index < 5 {
            for branch in [
                Seen::Base,
                Seen::NoRoundTrip,
                Seen::Old,
                Seen::Ignored,
                Seen::Renewed,
                Seen::AdaptedByTrigger,
                Seen::AdaptedByNack,
                Seen::AdaptedToOnePacket,
                Seen::Fair,
                Seen::Proportional,
                Seen::Fast,
                Seen::Decreased,
                Seen::Halved,
                Seen::Kept,
                Seen::Nothing,
                Seen::ByTime,
                Seen::ByBytes,
                Seen::AtTheLimit,
                Seen::LessByNack,
                Seen::LossToOnePacket,
                Seen::NegativeInflight,
            ] {
                assert!(
                    count.get(&branch).copied().unwrap_or(0) > 5,
                    "{branch:?} of {index}"
                );
            }
            let by_delay = count.get(&Seen::AdaptedByDelay).copied().unwrap_or(0);
            assert_eq!(by_delay > 5, c.qa_threshold_ns != QA_OFF, "network {index}");
        }
    }
}

/* Whole flows: the sender and the receiver of selective recovery with NSCC beside them */

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Arrival {
    Data {
        ord: u64,
        sent_ns: u64,
        retransmission: bool,
    },
    Trimmed {
        ord: u64,
        sent_ns: u64,
        retransmission: bool,
    },
    /// The index of the ACK and the service time.
    Ack(usize, u64),
    Nack {
        ord: u64,
        sent_ns: u64,
        retransmission: bool,
    },
    Timeout(u64),
}

fn repairs(selective: &RoceSelectiveSenderState) -> BTreeSet<u64> {
    (selective.una_ord..selective.high_ord)
        .filter(|&ord| ring_test(&selective.pending_repairs, ord))
        .collect()
}

/// What happened in the flows.
#[derive(Clone, Copy, Debug, Default)]
struct Tally {
    acks: u64,
    late: u64,
    second_copies: u64,
    nacks: u64,
    ignored_nacks: u64,
    timeouts: u64,
    given_up: u64,
    finished: u64,
    lowest: i128,
}

/// One flow over a path that loses, trims, marks and reorders. The reference keeps the send times
/// and sets of packets, as the specification does.
fn whole_flow(draws: &mut Draws, c: &NsccConfig, reorder: u32, trims: bool, tally: &mut Tally) {
    let mtu = c.mtu_bytes;
    let packets = 1 + draws.below(300);
    let total = packets * mtu - draws.below(mtu);
    let start = draws.below(1_000);
    let rto = c.base_rtt_ns * draws.of(&[3, 8]) / 2;
    let mut generator = RoceGenerator {
        pacer: RocePacer {
            first_pacing_time_ns: start,
            pacing_interval_ns: 1,
            mtu_bytes: mtu,
            total_bytes: total,
        },
        controller: DcqcnController::fixed_rate(c.link_bps),
        pacing_timer_payload: PayloadId(0),
        next_psn: 0,
        snd_una: 0,
        rto_deadline_ns: 0,
        rto_ns: rto,
        window_bytes: 0,
        pacer_armed: true,
        variable_window: false,
        congestion_control: RoceCongestionControl::None,
    };
    let retries = draws.of(&[1, 7, 100]);
    let mut selective = RoceSelectiveSenderState::new(FlowId(0), reorder, retries);
    let mut receiver = RoceSelectiveReceiverState::new(FlowId(0), total, mtu, reorder, 64);
    let mut rcvd = 0;
    let mut sender = NsccSender::new(FlowId(0), *c, start, reorder);

    let p = plain(c);
    let mut plain = reference::State::of(&sender.state);
    let mut records = BTreeMap::<u64, (u64, u8)>::new();
    let mut acks = Vec::new();
    let mut on_way = BTreeSet::<(u64, u64, Arrival)>::new();
    let mut seen = Vec::new();
    let mut count = 0;
    let (mut free, mut last_ack) = (start, 0);
    let bad = draws.of(&[0, 2, 10]);
    let frame_ns = (mtu * 8_000_000_000).div_ceil(c.link_bps);
    let one_way = c.base_rtt_ns / 2;
    let samples = |record: Option<&(u64, u8)>, retx: bool, now: u64, service: u64| {
        let &(sent, resends) = record?;
        ((resends, retx) == (0, false) || (resends, retx) == (1, true))
            .then(|| i128::from(now - (sent + service)))
    };
    loop {
        // Send as long as the card is free before the next arrival.
        let next = on_way.first().map_or(MAX_TIME_NS, |first| first.0);
        let repair = selective.pending_repair_count > 0;
        let blocked = !repair && selective.high_ord - selective.una_ord >= u64::from(reorder);
        let ready = next_ordinal(&generator, &selective)
            .filter(|_| !blocked && can_send(c, &sender.state) && free <= next);
        if let Some(ord) = ready {
            let now = free;
            free += frame_ns;
            let bytes = size_of_ord(mtu, total, ord);
            if repair {
                assert!(ring_clear(&mut selective.pending_repairs, ord));
                selective.pending_repair_count -= 1;
                selective.repair_cursor = if selective.pending_repair_count == 0 {
                    selective.una_ord
                } else {
                    ord
                };
            } else {
                if selective.una_ord == selective.high_ord {
                    selective.timer_generation += 1;
                    selective.active_timer_generation = selective.timer_generation;
                    generator.rto_deadline_ns = now + rto;
                    count += 1;
                    let timeout = Arrival::Timeout(selective.timer_generation);
                    on_way.insert((now + rto, count, timeout));
                }
                selective.high_ord += 1;
            }
            sender.frame(ord, bytes, repair);
            plain.inflight += i128::from(bytes);
            let resends = records.get(&ord).map_or(0, |old| (old.1 + 1).min(2));
            records.insert(ord, (now, resends));
            assert_eq!(sender.resends(ord), resends);
            count += 1;
            let detour = draws.of(&[1, 2_000, 2 * c.target_ns]);
            let arrives = now + one_way + draws.below(detour);
            let (sent_ns, retransmission) = (now, repair);
            if draws.below(100) >= bad {
                let data = Arrival::Data {
                    ord,
                    sent_ns,
                    retransmission,
                };
                on_way.insert((arrives, count, data));
            } else if trims {
                let data = Arrival::Trimmed {
                    ord,
                    sent_ns,
                    retransmission,
                };
                on_way.insert((arrives, count, data));
            }
            continue;
        }
        let Some((now, _, arrival)) = on_way.pop_first() else {
            break;
        };
        free = free.max(now);
        let before = repairs(&selective);
        let mut arm = None;
        match arrival {
            Arrival::Data {
                ord,
                sent_ns,
                retransmission,
            } => {
                let bytes = size_of_ord(mtu, total, ord);
                let ce = now % 7 < 2;
                let outcome = receive_selective(&mut receiver, ord * mtu, bytes, ce).unwrap();
                rcvd = count_received(rcvd, bytes, outcome.action);
                if let Some(reply) = outcome.reply {
                    let service = draws.below(500);
                    let expected = receiver.expected_ord;
                    let ack = RoceNsccAckHeader::new(
                        &reply,
                        expected,
                        rcvd,
                        now - sent_ns,
                        retransmission,
                    );
                    acks.push((ack.depart(now + service).unwrap(), ord, rcvd));
                    if draws.below(100) >= bad {
                        // ACKs stay in order.
                        last_ack = (now + service + one_way).max(last_ack);
                        count += 1;
                        on_way.insert((last_ack, count, Arrival::Ack(acks.len() - 1, service)));
                    }
                }
            }
            Arrival::Trimmed {
                ord,
                sent_ns,
                retransmission,
            } => {
                last_ack = (now + one_way).max(last_ack);
                count += 1;
                let nack = Arrival::Nack {
                    ord,
                    sent_ns,
                    retransmission,
                };
                on_way.insert((last_ack, count, nack));
                if draws.below(4) == 0 {
                    count += 1;
                    on_way.insert((last_ack, count, nack));
                }
            }
            Arrival::Ack(index, service) => {
                let (header, trigger, rcvd) = acks[index];
                let ack = header.selective(mtu, total);
                let had = sender.before_ack(total, &selective, header);
                let update = apply_selective_ack(&mut generator, &mut selective, ack, now)
                    .unwrap()
                    .unwrap();
                sender.ack(total, &selective, had, header, now);
                tally.acks += 1;
                if !selective.exhausted {
                    let after = repairs(&selective);
                    let back = before.difference(&after);
                    let back: u64 = back.map(|&ord| size_of_ord(mtu, total, ord)).sum();
                    tally.late += u64::from(back > 0);
                    plain.inflight += i128::from(back);
                    let record = records.get(&trigger);
                    tally.second_copies += u64::from(record.is_none());
                    let trip = samples(record, header.retransmission(), now, service);
                    let units = i128::from(rcvd.div_ceil(256));
                    plain.ack(&p, now.into(), units, header.ce_echo(), trip, &mut seen);
                    records.retain(|&ord, _| {
                        ord >= selective.una_ord && !ring_test(&selective.acked, ord)
                    });
                }
                arm = update.armed_deadline_ns;
            }
            Arrival::Nack {
                ord,
                sent_ns,
                retransmission,
            } => {
                let update = apply_selective_nack(&mut generator, &mut selective, ord * mtu, now)
                    .unwrap()
                    .unwrap();
                if update.scheduled_repair {
                    sender.nack(total, ord, sent_ns, retransmission, now);
                    tally.nacks += 1;
                    let bytes = size_of_ord(mtu, total, ord);
                    let trip = samples(records.get(&ord), retransmission, now, 0);
                    plain.nack(&p, now.into(), bytes.into(), trip, &mut seen);
                } else {
                    tally.ignored_nacks += 1;
                }
                arm = update.armed_deadline_ns;
            }
            Arrival::Timeout(generation) => {
                if !selective.exhausted
                    && selective.una_ord < selective.high_ord
                    && generation == selective.active_timer_generation
                {
                    let had = waiting_bytes(mtu, total, &selective);
                    let sizes = before.iter().map(|&ord| size_of_ord(mtu, total, ord));
                    assert_eq!(had, sizes.sum::<u64>());
                    let update = apply_selective_timeout(&mut generator, &mut selective, now);
                    sender.timeout(total, &selective, had);
                    tally.timeouts += 1;
                    for &ord in repairs(&selective).difference(&before) {
                        let bytes = size_of_ord(mtu, total, ord);
                        plain.loss(&p, bytes.into(), &mut seen);
                    }
                    arm = update.unwrap().armed_deadline_ns;
                }
            }
        }
        if let Some(deadline) = arm {
            count += 1;
            let timeout = Arrival::Timeout(selective.timer_generation);
            on_way.insert((deadline, count, timeout));
        }
        assert_eq!(
            reference::State::of(&sender.state),
            plain,
            "{arrival:?} at {now}"
        );
        tally.lowest = tally.lowest.min(plain.inflight);
        // Never more than the packets that are on their way.
        let after = repairs(&selective);
        let ledger: i128 = records
            .keys()
            .filter(|ord| !after.contains(ord))
            .map(|&ord| i128::from(size_of_ord(mtu, total, ord)))
            .sum();
        assert!(
            selective.exhausted || plain.inflight <= ledger,
            "{arrival:?} at {now}"
        );
    }
    if selective.exhausted {
        tally.given_up += 1;
    } else {
        assert_eq!(selective.una_ord, total_packets(mtu, total));
        tally.finished += 1;
    }
}

#[test]
fn whole_flows_agree_with_the_reference() {
    let mut draws = Draws(2);
    for (index, (c, _)) in networks()[..5].iter().enumerate() {
        for trims in [false, true] {
            let mut tally = Tally::default();
            for _ in 0..60 {
                let reorder = draws.of(&[3, 64, 100, 4_096]);
                whole_flow(&mut draws, c, reorder, trims, &mut tally);
            }
            println!("network {index}, trimming {trims}: {tally:?}");
            assert!(tally.acks > 1_000 && tally.finished > 30 && tally.timeouts > 5);
            assert!(tally.late > 0 && tally.second_copies > 5);
            assert!(!trims || tally.nacks > 50 && tally.ignored_nacks > 5);
        }
    }
}

/* The text of the kernels */

fn state_words(s: &NsccState) -> [u64; 17] {
    [
        s.cwnd,
        s.inflight as u64,
        s.base_rtt_ns,
        s.max_wnd,
        s.achieved_bytes,
        s.received_bytes,
        s.fi_count,
        s.qa_end_ns,
        s.bytes_to_ignore,
        s.bytes_ignored,
        s.inc_bytes,
        s.last_adjust_ns,
        s.last_dec_ns,
        s.avg_delay_q16,
        s.prev_rcvd_units,
        s.trigger_qa.into(),
        s.increase_mode.into(),
    ]
}

fn config_words(c: &NsccConfig) -> [u64; 9] {
    [
        c.link_bps,
        c.mtu_bytes,
        c.base_rtt_ns,
        c.target_ns,
        c.qa_threshold_ns,
        c.bdp_bytes,
        c.fair_increase,
        c.proportional_q16,
        c.eta_bytes,
    ]
}

/// One line of numbers after a letter.
fn line(out: &mut String, letter: &str, words: impl IntoIterator<Item = u64>) {
    out.push_str(letter);
    for word in words {
        write!(out, " {word}").unwrap();
    }
    out.push('\n');
}

/// The program that reads the cases. It stands behind the text of the kernels.
const KERNEL_MAIN: &str = r#"
static ulong word() {
    unsigned long long x;
    if (std::scanf("%llu", &x) != 1) std::abort();
    return x;
}
static void show(ulong x) { std::printf(" %llu", (unsigned long long)x); }
int main() {
    char what;
    while (std::scanf(" %c", &what) == 1) {
        std::printf("=");
        if (what == 'e') {
            NsccConfig c;
            NsccState s;
            static_assert(sizeof(NsccConfig) == 72 && sizeof(NsccState) == 128, "layout");
            ulong *config = &c.link_bps;
            for (int i = 0; i < 9; i++) config[i] = word();
            ulong *state = &s.cwnd;
            for (int i = 0; i < 15; i++) state[i] = word();
            s.trigger_qa = (uint)word();
            s.increase_mode = (uint)word();
            ulong kind = word(), now = word(), amount = word(), marked = word(), trip = word();
            if (kind == 0) s = nscc_on_inferred_loss(c, s, amount);
            if (kind == 1) s = nscc_on_nack(c, s, now, amount, trip);
            if (kind == 2) s = nscc_add_inflight(s, amount);
            if (kind == 3) s = nscc_on_ack(c, s, now, amount, marked != 0, trip);
            for (int i = 0; i < 15; i++) show(state[i]);
            show(s.trigger_qa);
            show(s.increase_mode);
            show(nscc_can_send(c, s));
        } else if (what == 'w') {
            ulong count = word(), last = word(), mtu = word(), bytes = word();
            show(nscc_waiting_bytes(count, last != 0, mtu, bytes));
        } else if (what == 'r') {
            ulong resends = word(), again = word(), now = word(), sent = word();
            show(nscc_round_trip((uint)resends, again != 0, now, sent));
        } else {
            ulong expected = word(), offset = word(), way = word(), ce = word(), again = word();
            ulong stamp = nscc_stamp((uint)offset, way, ce != 0, again != 0);
            show(stamp);
            ulong now = word(), departed = nscc_depart(stamp, now);
            show(departed);
            show(departed == 0 ? 0 : nscc_depart(departed, now));
            show(nscc_trigger_ord((uint)expected, stamp));
        }
        std::printf("\n");
    }
}
"#;

/// The kernels have this text. It is compiled as C++, and each answer is compared with that of the
/// Rust.
#[test]
fn the_text_of_the_kernels_agrees() {
    let (input, expected) = kernel_cases();
    let program = format!(
        "#include <cstdint>\n#include <cstdio>\n#include <cstdlib>\n\
         using uint = uint32_t;\nusing ulong = uint64_t;\n#define DAYS_NSCC 1\n\
         #define NSCC_MULHI(a, b) (ulong)((unsigned __int128)(a) * (b) >> 64)\n{}\n{KERNEL_MAIN}",
        include_str!("../src/kernels/nscc.inc")
    );
    let base = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("nscc_{}", process::id()));
    let source = base.with_extension("cpp");
    fs::write(&source, program).unwrap();
    let compiler = std::env::var("CXX").unwrap_or_else(|_| "c++".to_owned());
    let built = Command::new(&compiler)
        .args(["-std=c++17", "-O1", "-Wall", "-Werror", "-o"])
        .args([&base, &source])
        .status()
        .unwrap_or_else(|error| panic!("{compiler}: {error}"));
    assert!(built.success(), "{}", source.display());
    let given = base.with_extension("in");
    fs::write(&given, &input).unwrap();
    let output = Command::new(&base)
        .stdin(fs::File::open(&given).unwrap())
        .output()
        .unwrap();
    assert!(output.status.success());
    let output = String::from_utf8(output.stdout).unwrap();
    assert_eq!(output.lines().count(), expected.lines().count());
    for ((case, got), want) in input.lines().zip(output.lines()).zip(expected.lines()) {
        assert_eq!(got, want, "{case}");
    }
    for file in [&base, &source, &given] {
        fs::remove_file(file).unwrap();
    }
}

/// Lines for the program, and what the Rust answers.
fn kernel_cases() -> (String, String) {
    let mut draws = Draws(5);
    let (mut input, mut expected) = (String::new(), String::new());
    for (c, total) in &networks() {
        for _ in 0..60 {
            random_flow(
                &mut draws,
                c,
                *total,
                &mut Vec::new(),
                |before, event, after| {
                    let given = config_words(c).into_iter().chain(state_words(before));
                    line(&mut input, "e", given.chain(event));
                    let open = can_send(c, after).into();
                    line(
                        &mut expected,
                        "=",
                        state_words(after).into_iter().chain([open]),
                    );
                },
            );
        }
    }
    for _ in 0..20_000 {
        waiting_case(&mut draws, &mut input, &mut expected);
        round_trip_case(&mut draws, &mut input, &mut expected);
        ack_case(&mut draws, &mut input, &mut expected);
    }
    (input, expected)
}

fn waiting_case(draws: &mut Draws, input: &mut String, expected: &mut String) {
    let mtu = draws.of(&[1, 64, 4_096, 9_000]);
    let packets = 1 + draws.below(60);
    let total = (packets - 1) * mtu + 1 + draws.below(mtu);
    let waits: Vec<u64> = (0..packets).filter(|_| draws.below(3) == 0).collect();
    let state = RoceSelectiveSenderState {
        high_ord: packets,
        ..waiting(&waits)
    };
    let last = waits.last() == Some(&(packets - 1));
    let bytes = size_of_ord(mtu, total, packets - 1);
    line(input, "w", [waits.len() as u64, last.into(), mtu, bytes]);
    line(expected, "=", [waiting_bytes(mtu, total, &state)]);
}

fn round_trip_case(draws: &mut Draws, input: &mut String, expected: &mut String) {
    let resends = [Some(0), Some(1), Some(2), None][draws.below(4) as usize];
    let again = draws.below(2) == 1;
    let (now, sent) = (draws.below(100), draws.below(100));
    let count = resends.map_or(3, u64::from);
    line(input, "r", [count, again.into(), now, sent]);
    let trip = round_trip(resends, again, now, sent);
    line(expected, "=", [trip.unwrap_or(NO_ROUND_TRIP)]);
}

fn ack_case(draws: &mut Draws, input: &mut String, expected: &mut String) {
    let any = draws.below(65_536) as u16;
    let offset = draws.of(&[any, any, 0, 1, 0x7fff, 0x8000, 0xffff]) as i16;
    let way = draws.of(&[0, 1, 5_000, MAX_TIME_NS]);
    let now = draws.of(&[
        0,
        1,
        5_000,
        9_999,
        MAX_TIME_NS,
        MAX_TIME_NS + 1,
        2 * MAX_TIME_NS + 1,
    ]);
    let (ce_echo, again) = (draws.below(2) == 1, draws.below(2) == 1);
    let ord = draws.of(&[0, 1, 40_000, u64::from(u32::MAX)]);
    let reply = RoceSelectiveAckHeader {
        acknowledgment: 0,
        sack_bitmap: 0,
        trigger_offset: offset.into(),
        sack_offset: 0,
        ce_echo,
    };
    let ack = RoceNsccAckHeader::new(&reply, ord, 0, way, again);
    let words = [
        ord,
        u64::from(offset as u16),
        way,
        ce_echo.into(),
        again.into(),
        now,
    ];
    line(input, "a", words);
    let sent = ack.depart(now);
    let gone = sent.map_or(0, |a| a.stamp);
    let twice = sent.and_then(|a| a.depart(now)).map_or(0, |a| a.stamp);
    assert_eq!(twice, 0);
    line(expected, "=", [ack.stamp, gone, twice, ack.trigger_ord()]);
}
