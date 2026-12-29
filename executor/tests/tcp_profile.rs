//! Controller-level vectors for the Days NewReno / RFC 9438 fixed-point profile.
use days_executor::{
    CUBIC_WINDOW_SCALE as S, FlowGeneratorState, TcpCongestionControl as Control, TcpGenerator,
    TcpPhase::{CongestionAvoidance, FastRecovery, SlowStart},
};

const MSS: u64 = 512;

#[test]
fn tcp_state_fits_the_existing_generator_budget() {
    assert!(size_of::<Control>() <= 104);
    assert!(size_of::<TcpGenerator>() <= 256);
    assert!(size_of::<FlowGeneratorState>() <= 344);
}

#[test]
fn equality_selects_avoidance_including_at_construction() {
    assert_eq!(Control::reno(32_767).phase(), SlowStart);
    assert_eq!(Control::reno(32_768).phase(), CongestionAvoidance);
    assert_eq!(Control::cubic(65_534).phase(), SlowStart);
    assert_eq!(Control::cubic(65_535).phase(), CongestionAvoidance);
    assert_eq!(Control::cubic(65_536).phase(), CongestionAvoidance);
    let mss = 65_535 / 3;
    for mut control in [Control::reno(mss), Control::cubic(mss)] {
        for i in 1..=(3 - control.cwnd_bytes(mss) / mss) {
            assert_eq!(control.phase(), SlowStart);
            control.on_new_ack(mss, i, 1, mss, i * mss);
        }
        assert_eq!(control.cwnd_bytes(mss), 65_535);
        assert_eq!(control.phase(), CongestionAvoidance);
    }
}

#[test]
fn slow_start_counts_fractional_and_cumulative_bytes() {
    for mut control in [Control::reno(MSS), Control::cubic(MSS)] {
        let window = control.cwnd_bytes(MSS);
        control.on_new_ack(128, 1, 1, window, 128);
        assert_eq!(control.cwnd_bytes(MSS), window + 128);
        control.on_new_ack(640, 2, 1, 640, 768);
        assert_eq!(control.cwnd_bytes(MSS), window + 640);
    }
}

fn duplicates(control: &mut Control, flight: u64, enter: bool) {
    for i in 1..=3 {
        assert_eq!(control.on_duplicate_ack(flight, i), enter && i == 3);
    }
}

#[test]
fn partial_ack_deflates_and_duplicate_inflation_resumes_immediately() {
    for mut c in [Control::reno(MSS), Control::cubic(MSS)] {
        duplicates(&mut c, 10 * MSS, true);
        c.set_recovery_high_sequence(10 * MSS);
        let threshold = c.ssthresh_scaled();
        assert_eq!(c.cwnd_scaled(), threshold + 3 * S);
        c.on_new_ack(MSS / 2, 4, 1, 10 * MSS, MSS / 2);
        assert_eq!(c.cwnd_scaled(), threshold + 5 * S / 2);
        c.on_new_ack(5 * MSS / 2, 5, 1, 19 * MSS / 2, 3 * MSS);
        assert_eq!(c.cwnd_scaled(), threshold + S);
        for i in 1..=4 {
            assert!(!c.on_duplicate_ack(7 * MSS, 5 + i));
            assert_eq!(c.phase(), FastRecovery);
            assert_eq!(c.recovery_high_sequence(), 10 * MSS);
            assert_eq!(c.cwnd_scaled(), threshold + (1 + i) * S);
        }
        c.on_new_ack(7 * MSS, 10, 1, 10 * MSS, 10 * MSS);
        assert_eq!(c.phase(), CongestionAvoidance);
        assert_eq!(c.cwnd_scaled(), threshold);
        // A full ACK at the exclusive boundary exits recovery. Only one *beyond*
        // the boundary permits a new fast retransmit (RFC 6582 section 3.2).
        duplicates(&mut c, 3 * MSS, false);
        c.on_new_ack(1, 11, 1, 3 * MSS, 10 * MSS + 1);
        duplicates(&mut c, 3 * MSS - 1, true);
    }
}

#[test]
fn cubic_restarts_at_the_recovered_window_and_counts_acked_bytes() {
    let mut c = Control::cubic(MSS);
    for i in 1..=9 {
        c.on_new_ack(MSS, i, 1, i * MSS, i * MSS);
    }
    c.on_fast_retransmit(8 * MSS, 10);
    c.set_recovery_high_sequence(17 * MSS);
    assert_eq!(c.epoch_start_ns(), None);
    assert_eq!(c.ssthresh_scaled(), 5_600_000_000);
    c.on_new_ack(8 * MSS, 50_000_000_000, 1, 8 * MSS, 17 * MSS);
    assert_eq!(c.epoch_start_ns(), Some(50_000_000_000));
    let k = u128::from(c.cubic_k_ns());
    // (10 - 5.6) / 0.4 = 11 seconds cubed.
    let radicand = 11 * 10_u128.pow(27);
    assert!(k.pow(3) <= radicand && (k + 1).pow(3) > radicand);
    c.on_new_ack(3 * MSS / 2, 50_000_000_001, 1, 4 * MSS, 37 * MSS / 2);
    // W_est = 5.6 + (9/17) * 1.5 / 5.6.
    assert_eq!(c.cwnd_scaled(), 5_600_000_000 + 135 * S / 952);
}

#[test]
fn cubic_fast_convergence_compares_with_the_adjusted_peak() {
    let mut c = Control::cubic(MSS);
    for (peak, expected) in [(20, 20 * S), (16, 136 * S / 10), (15, 15 * S)] {
        let Control::Cubic(ref mut state) = c else {
            unreachable!()
        };
        state.cwnd_scaled = peak * S;
        c.on_fast_retransmit(peak * MSS, 1);
        assert_eq!(c.w_max_scaled(), expected);
        assert_eq!(c.w_last_max_scaled(), peak * S);
        c.on_recovery_exit();
    }
}

#[test]
fn cubic_floor_and_post_timeout_epoch_have_zero_k() {
    let mut c = Control::cubic(MSS);
    c.on_fast_retransmit(MSS, 1);
    assert_eq!(c.ssthresh_scaled(), 2 * S);
    c.on_recovery_exit();
    assert_eq!(c.cwnd_scaled(), 2 * S);
    c.on_timeout(MSS, 2, MSS);
    assert_eq!(c.epoch_start_ns(), None);
    assert_eq!(c.cwnd_scaled(), S);
    c.on_new_ack(MSS, 3, 1, MSS, MSS);
    assert_eq!(c.phase(), CongestionAvoidance);
    assert_eq!(c.epoch_start_ns(), Some(3));
    assert_eq!(c.w_max_scaled(), 2 * S);
    assert_eq!(c.cubic_k_ns(), 0);
}

#[test]
fn timeout_guards_the_old_flight_until_progress_beyond_it() {
    for mut c in [Control::reno(MSS), Control::cubic(MSS)] {
        c.on_timeout(4 * MSS, 1, 4 * MSS);
        c.set_recovery_high_sequence(4 * MSS);
        let threshold = c.ssthresh_scaled();
        for i in 1..=4 {
            c.on_new_ack(MSS, i * 10, 1, 4 * MSS, i * MSS);
            duplicates(&mut c, 3 * MSS, false);
            assert_eq!(c.ssthresh_scaled(), threshold);
            assert_eq!(c.recovery_high_sequence(), 4 * MSS);
        }
        c.on_new_ack(MSS, 50, 1, 4 * MSS, 5 * MSS);
        duplicates(&mut c, 3 * MSS, true);
    }
}

#[test]
fn cubic_friendly_gain_returns_to_one_after_the_prior_window() {
    let mut c = Control::cubic(MSS);
    for i in 1..=3 {
        c.on_new_ack(MSS, i, 1, i * MSS, i * MSS);
    }
    c.on_fast_retransmit(4 * MSS, 4);
    c.set_recovery_high_sequence(7 * MSS);
    c.on_new_ack(4 * MSS, 5, 1, 4 * MSS, 7 * MSS);
    let mut estimate = 28 * S / 10;
    for i in 1..=10 {
        let (num, den) = if estimate < 4 * S { (9, 17) } else { (1, 1) };
        estimate += num * S * S / (den * estimate);
        c.on_new_ack(MSS, 5 + i, 1, 2 * MSS, (7 + i) * MSS);
        assert_eq!(c.cwnd_scaled(), estimate);
    }
    assert!(estimate > 4 * S);
}
