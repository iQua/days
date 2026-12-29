//! Losses from Proof/Tcp/Examples.lean. All byte offsets are exclusive.
use days_executor::{CUBIC_WINDOW_SCALE as S, TcpCongestionControl as Control, TcpPhase};

const MSS: u64 = 1000;

fn controllers() -> [Control; 3] {
    [Control::reno(MSS), Control::cubic(MSS), Control::dctcp(MSS)]
}

fn recovery(mut c: Control, duplicates: u64) -> Control {
    match &mut c {
        Control::Reno(r) | Control::Dctcp(r, _) => r.cwnd_bytes = 20_000,
        Control::Cubic(s) => s.cwnd_scaled = 20 * S,
    }
    if let Control::Dctcp(_, w) = &mut c {
        w.alpha = 32768;
        w.window_end = 20_000;
    }
    for d in 1..=duplicates {
        if c.on_duplicate_ack(20_000, d) {
            assert_eq!(d, 3);
            c.set_recovery_high_sequence(20_000);
        }
    }
    c
}

fn expiry(mut c: Control, flight: u64, high: u64) -> Control {
    c.on_timeout(flight, 1, high);
    c.set_recovery_high_sequence(high);
    c
}

fn check(c: Control, flight: u64, high: u64, bytes: u64, scaled: u64, prior: u64) {
    let mut expected = c;
    match &mut expected {
        Control::Reno(r) | Control::Dctcp(r, _) => {
            r.cwnd_bytes = MSS;
            r.ssthresh_bytes = bytes;
            r.phase = TcpPhase::SlowStart;
            r.duplicate_acks = 0;
            r.ca_credit = 0;
        }
        Control::Cubic(s) => {
            s.cwnd_scaled = S;
            s.ssthresh_scaled = scaled;
            s.phase = TcpPhase::SlowStart;
            s.duplicate_acks = 0;
            s.w_max_scaled = 0;
            s.w_last_max_scaled = prior * S;
            s.w_est_scaled = 0;
            s.epoch_start_ns = u64::MAX;
            s.k_ns = 0;
        }
    }
    expected.set_recovery_high_sequence(high);
    assert_eq!(expiry(c, flight, high), expected, "before {c:?}");
}

#[test]
fn lost_fast_retransmission_ignores_inflation() {
    for c in controllers() {
        check(recovery(c, 3), 20_000, 20_000, 5000, 9_800_000_000, 14);
        check(recovery(c, 50), 60_000, 60_000, 5000, 9_800_000_000, 14);
    }
}

#[test]
fn partial_ack_keeps_fast_recovery_even_at_one_segment() {
    for mut c in controllers().map(|c| recovery(c, 3)) {
        c.on_ack(15_000, 1, 1, 20_000, 15_000, true);
        assert_eq!(
            c.cwnd_bytes(MSS),
            if matches!(c, Control::Cubic(_)) {
                3000
            } else {
                1000
            }
        );
        check(c, 5000, 20_000, 2500, 3_500_000_000, 14);
    }
}

#[test]
fn cubic_limits_the_flight_in_whole_bytes() {
    let mut c = Control::cubic(MSS);
    if let Control::Cubic(s) = &mut c {
        s.cwnd_scaled = 10 * S;
        s.duplicate_acks = 2;
    }
    assert!(c.on_duplicate_ack(9999, 1));
    c.set_recovery_high_sequence(9999);
    assert_eq!(c.ssthresh_scaled(), 6_999_300_000);
    let after = expiry(c, 9999, 9999);
    assert_eq!(after.ssthresh_scaled(), 4_899_300_000);
    assert_eq!(after.w_last_max_scaled(), 6_999_300_000);
}

#[test]
fn advancing_ack_after_a_timeout_changes_the_missing_segment() {
    for c in controllers() {
        let mut after = expiry(recovery(c, 50), 60_000, 60_000);
        after.on_ack(1000, 1, 1, 60_000, 1000, true);
        check(after, 59_000, 60_000, 2000, 2 * S, 2);
    }
}

fn window(mut c: Control, cwnd: u64, threshold: u64, recover: u64) -> Control {
    let phase = if cwnd < threshold {
        TcpPhase::SlowStart
    } else {
        TcpPhase::CongestionAvoidance
    };
    match &mut c {
        Control::Reno(r) | Control::Dctcp(r, _) => {
            r.phase = phase;
            r.cwnd_bytes = cwnd * MSS;
            r.ssthresh_bytes = threshold * MSS;
        }
        Control::Cubic(s) => {
            s.phase = phase;
            s.cwnd_scaled = cwnd * S;
            s.ssthresh_scaled = threshold * S;
        }
    }
    if let Control::Dctcp(_, w) = &mut c {
        w.window_end = recover;
    }
    c.set_recovery_high_sequence(recover);
    c
}

fn third_duplicate(mut c: Control, flight: u64, high: u64) -> Control {
    for n in 1..=3 {
        assert_eq!(c.on_duplicate_ack(flight, n), n == 3);
    }
    c.set_recovery_high_sequence(high);
    c
}

#[test]
fn fast_retransmit_after_recovery_cuts_the_deflated_window() {
    let mut r = Control::reno(MSS);
    if let Control::Reno(s) = &mut r {
        s.phase = TcpPhase::CongestionAvoidance;
        s.cwnd_bytes = 32_500;
        s.ssthresh_bytes = 32_500;
    }
    let r = third_duplicate(r, 434_000, 534_000);
    assert_eq!((r.ssthresh_bytes(), r.cwnd_bytes(MSS)), (16_250, 19_250));

    let mut c = Control::cubic(MSS);
    if let Control::Cubic(s) = &mut c {
        s.phase = TcpPhase::CongestionAvoidance;
        s.cwnd_scaled = 46_200_000_000;
        s.ssthresh_scaled = s.cwnd_scaled;
        s.w_max_scaled = 66_870_000_000;
    }
    let c = third_duplicate(c, 129_000, 229_000);
    assert_eq!(
        (c.ssthresh_scaled(), c.cwnd_scaled()),
        (32_340_000_000, 35_340_000_000)
    );
    assert_eq!(
        (c.w_last_max_scaled(), c.w_max_scaled()),
        (46_200_000_000, 39_270_000_000)
    );
}

#[test]
fn cubic_rounds_down_only_the_flight_bound() {
    let mut c = Control::cubic(MSS);
    if let Control::Cubic(s) = &mut c {
        s.phase = TcpPhase::CongestionAvoidance;
        s.cwnd_scaled = 6_999_300_000;
        s.ssthresh_scaled = s.cwnd_scaled;
    }
    for loss in [third_duplicate(c, 7000, 27_000), expiry(c, 7000, 27_000)] {
        assert_eq!(loss.ssthresh_scaled(), 4_899_300_000);
        assert_eq!(loss.w_last_max_scaled(), 6_999_300_000);
    }
}

#[test]
fn flight_up_to_the_window_counts_in_full_at_either_loss() {
    for c in controllers().map(|c| window(c, 10, 65, 0)) {
        for (flight, bytes, scaled) in [(7000, 3500, 4_900_000_000), (10_000, 5000, 7 * S)] {
            let fast = third_duplicate(c, flight, flight);
            if matches!(c, Control::Cubic(_)) {
                assert_eq!(fast.ssthresh_scaled(), scaled);
            } else {
                assert_eq!(fast.ssthresh_bytes(), bytes);
            }
            check(c, flight, flight, bytes, scaled, 10);
        }
    }
}

#[test]
fn dctcp_loss_after_marks_cuts_the_smaller_window() {
    let mut c = window(Control::dctcp(MSS), 20, 65, 0);
    c.on_ack(1000, 1, 1, 20_000, 1000, true);
    assert_eq!((c.cwnd_bytes(MSS), c.ssthresh_bytes()), (10_000, 10_000));
    let fast = third_duplicate(c, 19_000, 20_000);
    assert_eq!((fast.ssthresh_bytes(), fast.cwnd_bytes(MSS)), (5000, 8000));
    check(c, 19_000, 20_000, 5000, 0, 0);
}

#[test]
fn cubic_epoch_above_fast_convergence_peak_has_zero_k() {
    let mut c = window(Control::cubic(MSS), 2, 2, 0);
    if let Control::Cubic(s) = &mut c {
        s.w_max_scaled = 3 * S;
    }
    let mut c = third_duplicate(c, 4000, 4000);
    c.on_new_ack(4000, 4, 1, 4000, 4000);
    assert_eq!(
        (c.cwnd_scaled(), c.w_max_scaled(), c.cubic_k_ns()),
        (2 * S, 1_700_000_000, 0)
    );
}

#[test]
fn ordinary_timeout_bounds_the_flight() {
    for c in controllers() {
        check(
            window(c, 63, 63, 0),
            1_490_000,
            1_490_000,
            31_500,
            44_100_000_000,
            63,
        );
    }
}

#[test]
fn below_recover_bounds_flight_and_prevents_a_rise() {
    for c in controllers() {
        check(
            window(c, 6, 9, 20_000),
            15_000,
            20_000,
            3000,
            4_200_000_000,
            6,
        );
        check(window(c, 8, 3, 20_000), 8000, 27_000, 3000, 3 * S, 8);
    }
}

#[test]
fn same_segment_holds_the_threshold_even_after_duplicates() {
    for c in controllers() {
        let mut after = expiry(recovery(c, 50), 60_000, 60_000);
        check(after, 60_000, 60_000, 5000, 9_800_000_000, 14);
        assert!(!after.on_duplicate_ack(60_000, 1));
        check(after, 60_000, 60_000, 5000, 9_800_000_000, 14);
    }
}

#[test]
fn cubic_remembers_the_pre_inflation_window_through_two_expiries() {
    let mut c = recovery(Control::cubic(MSS), 1000);
    assert_eq!(c.cwnd_scaled(), 1014 * S);
    for _ in 0..2 {
        c = expiry(c, 1_014_000, 1_014_000);
        assert_eq!(c.w_last_max_scaled(), 14 * S);
        assert_eq!(c.ssthresh_scaled(), 9_800_000_000);
    }
}

#[test]
fn ordinary_timeout_can_raise_the_threshold() {
    for c in controllers() {
        check(window(c, 10, 3, 20_000), 10_000, 30_000, 5000, 7 * S, 10);
        check(c, MSS, MSS, 2000, 2 * S, 1);
    }
}

#[test]
fn full_ack_at_recover_is_ordinary() {
    for mut c in controllers().map(|c| recovery(c, 50)) {
        c.on_new_ack(20_000, 1, 1, 60_000, 20_000);
        assert_eq!(c.recovery_high_sequence(), 20_000);
        check(c, 40_000, 60_000, 5000, 9_800_000_000, 14);
    }
}

#[test]
fn imported_sub_nanosegment_ack_can_leave_the_same_controller() {
    let mut c = Control::cubic(2_000_000_000);
    if let Control::Cubic(s) = &mut c {
        s.cwnd_scaled = 11 * S;
        s.srtt_ns = 1;
    }
    let high = 20_000_000_001;
    let mut advanced = expiry(c, high, high);
    advanced.on_new_ack(1, 1, 1, high, 1);
    assert_eq!(advanced, expiry(c, high - 1, high));
    assert_eq!(
        (advanced.cwnd_scaled(), advanced.ssthresh_scaled()),
        (S, 7 * S)
    );
}

// Compare both loss signals in mixed event streams with the specification, in the
// controller's native units. Divide before applying CUBIC's beta.
#[test]
fn random_losses_match_the_window_rule() {
    let mut seed = 97053_u64;
    let mut draw = |n: u64| {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        (seed >> 16) % n
    };
    for mut c in controllers() {
        let cubic = matches!(c, Control::Cubic(_));
        let one = if cubic { S } else { MSS };
        let cut = |flight: u64| {
            if cubic {
                (flight * S / MSS).min(2_000_000 * S) * 7 / 10
            } else {
                flight / 2
            }
            .max(2 * one)
        };
        let mut una = 0;
        let mut high = 0_u64;
        let mut counts = [0; 5];
        for now in 1..=50_000 {
            high = high.max(una + 1 + draw(32 * MSS));
            let flight = high - una;
            match draw(10) {
                0..=4 => {
                    let before = c;
                    if c.on_duplicate_ack(flight, now) {
                        counts[4] += 1;
                        let expected = cut(flight.min(before.cwnd_scaled() * MSS / S));
                        if cubic {
                            assert_eq!(c.ssthresh_scaled(), expected);
                            assert_eq!(c.w_last_max_scaled(), before.cwnd_scaled());
                        } else {
                            assert_eq!(c.ssthresh_bytes(), expected);
                        }
                        c.set_recovery_high_sequence(high);
                    }
                }
                5..=7 => {
                    let acked = 1 + draw(flight);
                    una += acked;
                    c.on_ack(acked, now, 1, flight, una, draw(2) == 0);
                }
                _ => {
                    let (cwnd, old) = if cubic {
                        (c.cwnd_scaled(), c.ssthresh_scaled())
                    } else {
                        (c.cwnd_bytes(MSS), c.ssthresh_bytes())
                    };
                    let bound = |w: u64| old.min(cut(flight.min(w * MSS / one)));
                    let (case, threshold, prior) = if c.phase() == TcpPhase::FastRecovery {
                        (0, bound(old), old)
                    } else if una < c.recovery_high_sequence() {
                        if c.phase() == TcpPhase::SlowStart && cwnd == one {
                            (2, old, c.w_last_max_scaled())
                        } else {
                            (1, bound(cwnd), cwnd)
                        }
                    } else {
                        (3, cut(flight.min(cwnd * MSS / one)), cwnd)
                    };
                    counts[case] += 1;
                    c = expiry(c, flight, high);
                    if cubic {
                        assert_eq!(
                            (c.ssthresh_scaled(), c.w_last_max_scaled()),
                            (threshold, prior)
                        );
                    } else {
                        assert_eq!(c.ssthresh_bytes(), threshold);
                    }
                }
            }
        }
        assert!(counts.iter().all(|&n| n > 0), "{counts:?}");
    }
}
