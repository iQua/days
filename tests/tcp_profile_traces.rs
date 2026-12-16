//! Fresh star topologies from the RC-31–33 audit. Check the entire ACK history,
//! including events shifted by an earlier change in congestion control.
use days::scenario::compile_config;
use days_executor::{
    Backend, CUBIC_WINDOW_SCALE as S, CpuConfig, FlowGeneratorKind, ObservationMode::Full,
    PacketKind, RunImage, RunResult, SimulationImage, TcpCongestionControl, TcpPhase,
    TcpTransitionInput, ValidatedImage, run_cpu_with_observations, run_scalar_with_observations,
    tcp_transitions_csv, validate,
};

fn star(algorithm: &str, sources: usize, rate: u64, capacity: usize, mss: u64) -> SimulationImage {
    let hosts: Vec<_> = (0..=sources).collect();
    let edges: Vec<_> = hosts.iter().map(|&src| [src, sources + 1]).collect();
    let mut config = format!(
        r#"
seed = 16
edges = {edges:?}
hosts = {hosts:?}
duration = 80.0
[switch]
port_rate = {rate}
capacity = {capacity}
discipline = "FIFO"
drop = "TailDrop"
"#
    );
    for src in 0..sources {
        config.push_str(&format!(
            r#"
[[flow]]
flow_type = "TCP"
graph = [[{src}, {sources}]]
[flow.traffic]
initial_delay = 0.0
size = 102400
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = {mss}, high = {mss} }}
[flow.traffic.tcp]
cc_algorithm = "{algorithm}"
"#
        ));
    }
    compile(&config)
}

fn compile(config: &str) -> SimulationImage {
    let file = tempfile::Builder::new().suffix(".toml").tempfile().unwrap();
    std::fs::write(file.path(), config).unwrap();
    compile_config(file.path()).unwrap()
}

fn check_backends(image: &SimulationImage, cut: Option<u64>) -> RunResult {
    for backend in [
        Backend::Scalar,
        Backend::Cpu { workers: 1 },
        Backend::Cpu { workers: 2 },
        Backend::Metal,
        Backend::Cuda,
    ] {
        validate(image, backend).unwrap();
        let cached = RunImage::from(ValidatedImage::new(image.clone(), backend).unwrap());
        cached.validate_for(backend).unwrap();
    }
    let scalar = run_scalar_with_observations(image, cut, Full).unwrap();
    for workers in [1, 2] {
        let config = CpuConfig {
            workers,
            ..Default::default()
        };
        assert_eq!(
            run_cpu_with_observations(image, cut, config, Full)
                .unwrap()
                .result,
            scalar
        );
    }
    #[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
    {
        let mut expected = scalar.clone();
        expected.diagnostics = None;
        #[cfg(all(feature = "metal", target_vendor = "apple"))]
        assert_eq!(
            days_executor::run_metal_with_observations(image, cut, Default::default(), Full)
                .unwrap()
                .result,
            expected
        );
        #[cfg(feature = "cuda")]
        assert_eq!(
            days_executor::run_cuda_with_observations(image, cut, Default::default(), Full)
                .unwrap()
                .result,
            expected
        );
    }
    scalar
}

#[test]
fn fresh_tcp_histories_and_restarts() {
    for (algorithm, sources, rate, capacity) in [
        ("Reno", 3, 1_000_000_000, 12),
        ("CUBIC", 3, 1_000_000_000, 10),
        ("CUBIC", 2, 1_000_000_000, 8),
        ("CUBIC", 1, 22_000, 200),
    ] {
        let image = star(algorithm, sources, rate, capacity, 512);
        let run = check_backends(&image, None);
        let rows = &run.diagnostics.as_ref().unwrap().tcp_transitions;
        let csv = tcp_transitions_csv(rows).unwrap();
        assert_eq!(csv.lines().count(), rows.len() + 1);
        if let Some(path) = std::env::var_os("DAYS_TCP_TRACE_DIR") {
            std::fs::write(
                std::path::PathBuf::from(path).join(format!("{algorithm}-{sources}.csv")),
                csv,
            )
            .unwrap();
        }
        if algorithm == "CUBIC" {
            // These flows are an integral number of SMSS. A fractional increase
            // in the estimate must not turn into an extra tiny data packet.
            for packet in &run.observed_packets {
                if matches!(packet.kind, PacketKind::TcpData(h) if !h.retransmission) {
                    assert_eq!(packet.size_bytes, 512);
                }
            }
        }
        assert!(!rows.is_empty());
        let mut cut = None;
        for row in rows {
            let (before, after) = (row.before, row.after);
            match row.input {
                TcpTransitionInput::NewAck {
                    acknowledged_bytes, ..
                } if before.phase() == TcpPhase::SlowStart => {
                    assert!(after.cwnd_scaled() <= before.cwnd_scaled() + S);
                    if sources == 2 && acknowledged_bytes > row.mss_bytes {
                        cut.get_or_insert(row.key.time_ns + 1);
                    }
                }
                TcpTransitionInput::NewAck { acknowledgment, .. }
                    if before.phase() == TcpPhase::FastRecovery
                        && acknowledgment < before.recovery_high_sequence() =>
                {
                    assert_eq!(after.phase(), TcpPhase::FastRecovery);
                    assert!(run.observed_packets.iter().any(|p| p.flow == row.flow
                        && matches!(p.kind, PacketKind::TcpData(h) if h.retransmission
                            && h.sequence == acknowledgment && h.sent_time_ns == row.key.time_ns)));
                    assert_eq!(
                        after.recovery_high_sequence(),
                        before.recovery_high_sequence()
                    );
                    cut.get_or_insert(row.key.time_ns + 1);
                }
                TcpTransitionInput::DuplicateAck { .. }
                    if before.phase() == TcpPhase::FastRecovery =>
                {
                    assert_eq!(after.ssthresh_scaled(), before.ssthresh_scaled());
                    assert_eq!(
                        after.recovery_high_sequence(),
                        before.recovery_high_sequence()
                    );
                    assert_eq!(after.cwnd_scaled(), before.cwnd_scaled() + S);
                }
                TcpTransitionInput::Timeout {
                    recovery_high_sequence,
                    ..
                } => {
                    assert_ne!(recovery_high_sequence, 0);
                    assert_eq!(after.recovery_high_sequence(), recovery_high_sequence);
                    assert_eq!(after.epoch_start_ns(), None);
                }
                TcpTransitionInput::NewAck { .. }
                    if sources == 1 && before.phase() == TcpPhase::CongestionAvoidance =>
                {
                    assert!(
                        (before.cwnd_scaled()..=before.cwnd_scaled() + S / 2)
                            .contains(&after.cwnd_scaled())
                    );
                    cut.get_or_insert(row.key.time_ns + 1);
                }
                _ => {}
            }
        }
        let cut =
            cut.expect("must reach partial recovery, cumulative startup or long-RTT avoidance");
        let prefix = check_backends(&image, Some(cut));
        let saved = SimulationImage {
            host_states: prefix.host_states,
            switch_states: prefix.switch_states,
            initial_packets: prefix.resident_packets,
            initial_events: prefix.pending_events,
            ..image
        };
        let suffix = check_backends(&saved, None);
        assert_eq!(suffix.host_states, run.host_states);
        assert_eq!(suffix.switch_states, run.switch_states);
        assert_eq!(suffix.resident_packets, run.resident_packets);
        assert_eq!(suffix.pending_events, run.pending_events);
    }
}

#[test]
fn staged_cubic_enters_avoidance_and_drains() {
    let config =
        include_str!("../configs/rail/rail_mini_tcp_allgather.toml").replace("TCPReno", "CUBIC");
    let image = compile(&config);
    let run = check_backends(&image, None);
    assert!(run.pending_events.is_empty());
    assert!(
        run.diagnostics
            .unwrap()
            .tcp_transitions
            .iter()
            .any(|row| row.before.phase() == TcpPhase::CongestionAvoidance
                && row.after.ca_credit() > 0)
    );
}

#[test]
fn cubic_estimate_fits_the_device_row() {
    let mut image = star("CUBIC", 1, 1_000_000_000, 200, 512);
    for estimate in [2_000_000 * S, 2_000_000 * S + 1] {
        let FlowGeneratorKind::Tcp(tcp) = &mut image.host_states[0].generators[0].kind else {
            unreachable!()
        };
        let TcpCongestionControl::Cubic(c) = &mut tcp.control else {
            unreachable!()
        };
        c.w_est_scaled = estimate;
        if estimate == 2_000_000 * S {
            check_backends(&image, Some(0));
        } else {
            for backend in [
                Backend::Scalar,
                Backend::Cpu { workers: 2 },
                Backend::Metal,
                Backend::Cuda,
            ] {
                let err = validate(&image, backend).unwrap_err();
                assert!(err.to_string().contains("CUBIC window outside"));
                assert_eq!(
                    ValidatedImage::new(image.clone(), backend).unwrap_err(),
                    err
                );
            }
        }
    }
}

#[test]
fn threshold_equality_and_short_tail_on_compiled_flows() {
    for (algorithm, mss) in [
        ("Reno", 21_845),
        ("CUBIC", 21_845),
        ("Reno", 40_000),
        ("CUBIC", 65_535),
    ] {
        let run = check_backends(&star(algorithm, 1, 1_000_000_000, 200, mss), None);
        let rows = run.diagnostics.unwrap().tcp_transitions;
        let first = rows
            .iter()
            .find(|r| r.before.cwnd_bytes(mss) >= 65_535)
            .unwrap();
        assert_eq!(first.before.phase(), TcpPhase::CongestionAvoidance);
        assert!(first.after.cwnd_bytes(mss) >= first.before.cwnd_bytes(mss));
        assert!(matches!(
            rows.last().unwrap().input,
            TcpTransitionInput::NewAck {
                acknowledgment: 102_400,
                ..
            }
        ));
        assert!(run.pending_events.is_empty());
    }
}
