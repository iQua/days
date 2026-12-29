//! RFC 8257 over the same TCP byte stream and queues as Reno.
use days::scenario::compile_config;
use days_executor::{
    Backend, CpuConfig, DCTCP_SCALE, EcnCodepoint, Event, FlowDescriptor, FlowGeneratorKind,
    FlowGeneratorState, ObservationMode, PacketDescriptor, PacketKind, SimulationImage,
    TcpAckHeader, TcpCongestionControl, TcpGenerator, TcpReceiverState, TcpTransitionRecord,
    run_cpu, run_cpu_with_observations, run_scalar, run_scalar_with_observations,
};

const EXAMPLE: &str = "configs/dctcp.toml";

#[test]
#[cfg(target_pointer_width = "64")]
fn dctcp_fits_the_existing_packet_and_controller_budgets() {
    let image = compile_config(EXAMPLE).expect("DCTCP must fit the existing image");
    let tcp = image
        .host_states
        .iter()
        .flat_map(|h| &h.generators)
        .find_map(|g| match g.kind {
            FlowGeneratorKind::Tcp(tcp) => Some(tcp),
            _ => None,
        })
        .unwrap();
    assert_eq!(tcp.control.label(), "DCTCP");
    assert_eq!(size_of::<Event>(), 56);
    assert_eq!(size_of::<PacketDescriptor>(), 64);
    assert_eq!(size_of::<PacketKind>(), 32);
    assert_eq!(size_of::<TcpAckHeader>(), 24);
    assert_eq!(size_of::<FlowDescriptor>(), 80);
    assert_eq!(size_of::<TcpReceiverState>(), 48);
    assert_eq!(size_of::<TcpCongestionControl>(), 104);
    assert_eq!(size_of::<TcpGenerator>(), 256);
    assert_eq!(size_of::<FlowGeneratorState>(), 344);
    assert_eq!(size_of::<TcpTransitionRecord>(), 304);
}

#[test]
fn dctcp_echoes_each_mark_and_reduces_once_at_a_strict_window_boundary() {
    let image = compile_config(EXAMPLE).unwrap();
    let full = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    let records = &full.diagnostics.as_ref().unwrap().tcp_transitions;
    assert_eq!(records.len(), 9);
    assert_eq!(records[0].before.cwnd_bytes(1000), 2000);
    assert_eq!(records[0].after.cwnd_bytes(1000), 1000);
    // Its ACK has ECE and lies inside the window: no growth, no second cut.
    assert_eq!(records[1].after.cwnd_bytes(1000), 1000);
    assert_eq!(records[2].after.cwnd_bytes(1000), 1000);
    let expected = run_scalar(&image, None).unwrap();
    assert_eq!(expected.summary.received_bytes, 8500);
    assert!(expected.pending_events.is_empty());
    for workers in [1, 16] {
        let cfg = CpuConfig {
            workers,
            ..CpuConfig::default()
        };
        assert_eq!(run_cpu(&image, None, cfg).unwrap().result, expected);
    }
}

fn checkpoint(image: &SimulationImage, at: u64) -> SimulationImage {
    let prefix = run_scalar(image, Some(at)).unwrap();
    SimulationImage {
        host_states: prefix.host_states,
        switch_states: prefix.switch_states,
        initial_packets: prefix.resident_packets,
        initial_events: prefix.pending_events,
        ..image.clone()
    }
}

fn controller(image: &mut SimulationImage) -> &mut TcpCongestionControl {
    let FlowGeneratorKind::Tcp(ref mut tcp) = image.host_states[0].generators[0].kind else {
        panic!("expected a TCP source")
    };
    &mut tcp.control
}

#[test]
fn dctcp_restarts_with_ece_in_transit_and_with_an_open_window() {
    let image = compile_config(EXAMPLE).unwrap();
    let direct = run_scalar(&image, None).unwrap();
    let ece = checkpoint(&image, 30_960);
    assert!(ece.initial_packets.iter().any(|p| {
        matches!(p.kind, PacketKind::TcpAck(_))
            && p.ecn_marked
            && p.ecn_codepoint() == EcnCodepoint::NotEct
    }));
    let mut open = checkpoint(&ece, 38_961);
    let TcpCongestionControl::Dctcp(_, w) = controller(&mut open) else {
        unreachable!()
    };
    assert_eq!(
        (w.alpha, w.window_end, w.bytes_acked, w.bytes_marked),
        (65_536, 2_000, 1_000, 1_000)
    );
    for cut in [&ece, &open] {
        days_executor::validate(cut, Backend::Scalar).unwrap();
        let resumed = run_scalar(cut, None).unwrap();
        assert_eq!(resumed.host_states, direct.host_states);
        assert_eq!(resumed.switch_states, direct.switch_states);
        assert_eq!(resumed.pending_events, direct.pending_events);
        assert_eq!(resumed.resident_packets, direct.resident_packets);
        for workers in [1, 16] {
            let cfg = CpuConfig {
                workers,
                ..CpuConfig::default()
            };
            assert_eq!(run_cpu(cut, None, cfg).unwrap().result, resumed);
        }
    }
}

#[test]
fn dctcp_rejects_inconsistent_imported_counters_and_endpoints() {
    let image = compile_config(EXAMPLE).unwrap();
    let open = checkpoint(&image, 38_961);
    fn refused(image: &SimulationImage) {
        for backend in [
            Backend::Scalar,
            Backend::Cpu { workers: 1 },
            Backend::Metal,
            Backend::Cuda,
        ] {
            let err = days_executor::validate(image, backend)
                .unwrap_err()
                .to_string();
            assert!(err.contains("DCTCP"), "{backend:?} {err}");
        }
    }
    for invalid in 0..5 {
        let mut bad = open.clone();
        let TcpCongestionControl::Dctcp(_, w) = controller(&mut bad) else {
            unreachable!()
        };
        match invalid {
            0 => w.alpha = DCTCP_SCALE + 1,
            1 => w.bytes_marked = w.bytes_acked + 1,
            2 => w.bytes_acked = 2001,
            3 => w.window_end = 1999,
            _ => w.window_end = 4001,
        }
        refused(&bad);
    }
    let mut missing = image.clone();
    missing.flows[0].dctcp = false;
    refused(&missing);
    let mut spurious = image;
    *controller(&mut spurious) = TcpCongestionControl::reno(1000);
    refused(&spurious);
    let mut plain = compile_config("configs/ci/executor_smoke.toml").unwrap();
    plain.flows[0].dctcp = true;
    refused(&plain);
}

#[test]
fn dctcp_counts_crossing_bytes_and_never_reduces_twice_for_loss() {
    let mut cc = TcpCongestionControl::dctcp(1000);
    cc.on_ack(1000, 1, 1, 2000, 1000, false);
    cc.on_ack(1000, 2, 1, 3000, 2000, true);
    let TcpCongestionControl::Dctcp(before, w) = cc else {
        unreachable!()
    };
    assert_eq!(w.alpha, 61440);
    assert_eq!((w.bytes_acked, w.bytes_marked), (1000, 1000));
    assert_eq!(before.cwnd_bytes, 3000);
    for i in 1..=3 {
        assert_eq!(cc.on_duplicate_ack(4000, 2 + i), i == 3);
    }
    cc.set_recovery_high_sequence(6000);
    assert!(matches!(cc, TcpCongestionControl::Dctcp(_, same) if same == w));
    cc.on_ack(4000, 6, 1, 4000, 6000, false);
    let TcpCongestionControl::Dctcp(after, closed) = cc else {
        unreachable!()
    };
    assert_eq!(after.cwnd_bytes, 2000);
    assert_eq!(closed.alpha, 57600 + 819);
    assert_eq!(
        (closed.window_end, closed.bytes_acked, closed.bytes_marked),
        (6000, 0, 0)
    );
    cc.on_timeout(2000, 7, 8000);
    assert_eq!(cc.cwnd_bytes(1000), 1000);
    assert!(matches!(cc, TcpCongestionControl::Dctcp(_, same) if same == closed));
}

/// RFC 3168, section 6.1.2: "The sending TCP SHOULD NOT increase the congestion window in response
/// to the receipt of an ECN-Echo ACK packet." The cut waits for the end of the observation window.
#[test]
fn dctcp_does_not_grow_its_window_on_an_ack_with_ece() {
    let mut cc = TcpCongestionControl::dctcp(1000);
    cc.on_ack(1000, 1, 1, 2000, 1000, false);
    assert_eq!(cc.cwnd_bytes(1000), 3000);
    assert!(!cc.on_duplicate_ack(3000, 2));
    // Inside the window that ends at 2000: with ECE no growth, but the bytes count.
    cc.on_ack(500, 3, 1, 3000, 1500, true);
    let TcpCongestionControl::Dctcp(reno, window) = cc else {
        unreachable!()
    };
    assert_eq!((reno.cwnd_bytes, reno.duplicate_acks), (3000, 0));
    assert_eq!((window.bytes_acked, window.bytes_marked), (500, 500));
    // The next ACK of the same window has no ECE and grows it as usual.
    cc.on_ack(500, 4, 1, 2500, 2000, false);
    assert_eq!(cc.cwnd_bytes(1000), 3500);
}

#[test]
fn dctcp_reset_rounding_and_wide_products_are_exact() {
    for (alpha, next) in [(15, 0), (16, 15), (17, 16), (DCTCP_SCALE, 61440)] {
        let mut cc = TcpCongestionControl::dctcp(1);
        let TcpCongestionControl::Dctcp(_, ref mut w) = cc else {
            unreachable!()
        };
        w.alpha = alpha;
        cc.on_ack(1, 1, 1, 1, 1, false);
        assert!(matches!(cc, TcpCongestionControl::Dctcp(_, w) if w.alpha == next));
    }
    let mut cc = TcpCongestionControl::dctcp(1);
    let TcpCongestionControl::Dctcp(ref mut r, _) = cc else {
        unreachable!()
    };
    r.cwnd_bytes = u64::MAX;
    cc.on_ack(u64::MAX, 1, 1, u64::MAX, u64::MAX, true);
    assert!(
        matches!(cc, TcpCongestionControl::Dctcp(_, w) if w.alpha == DCTCP_SCALE && w.window_end == u64::MAX)
    );
    assert_eq!(cc.cwnd_bytes(1), u64::MAX / 2);
}

#[test]
fn mixed_trace_preserves_ordinary_tcp_and_extends_only_dctcp_rows() {
    let source = std::fs::read_to_string(EXAMPLE).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("mixed.toml");
    let (_, flow) = source.split_once("[[flow]]").unwrap();
    let reno = flow.replace("DCTCP", "TCPReno");
    let cubic = flow.replace("DCTCP", "CUBIC");
    std::fs::write(&path, format!("{source}\n[[flow]]{reno}\n[[flow]]{cubic}")).unwrap();
    let image = compile_config(path.to_str().unwrap()).unwrap();
    let full = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    for workers in [1, 16] {
        let config = CpuConfig {
            workers,
            ..CpuConfig::default()
        };
        let cpu = run_cpu_with_observations(&image, None, config, ObservationMode::Full).unwrap();
        assert_eq!(cpu.result, full);
    }
    let rows = full.diagnostics.unwrap().tcp_transitions;
    let mut legacy = Vec::new();
    let mut echoes = Vec::new();
    for p in full.observed_packets {
        if matches!(p.kind, PacketKind::TcpAck(_)) {
            assert_eq!(p.ecn_codepoint(), EcnCodepoint::NotEct);
            if image.flows[p.flow.0 as usize].dctcp {
                echoes.push(p.ecn_marked);
            } else {
                assert!(!p.ecn_marked);
            }
        }
    }
    assert!(echoes.contains(&true));
    assert!(echoes.contains(&false));
    let csv = days_executor::tcp_transitions_csv(&rows).unwrap();
    let mut lines = csv.lines();
    assert!(lines.next().unwrap().ends_with("after_bytes_marked"));
    assert_eq!(rows.len(), 27);
    assert_eq!(lines.clone().count(), rows.len());
    for (row, line) in rows.iter().zip(lines) {
        let fields: Vec<_> = line.split(',').collect();
        assert_eq!(fields.len(), 49);
        let diagnostic = format!("{:#?}", row.input);
        if let TcpCongestionControl::Dctcp(_, w) = row.after {
            assert!(matches!(fields[40], "0" | "1"));
            assert!(diagnostic.contains(&format!("ece: {},", fields[40] == "1")));
            assert_eq!(fields[45], w.alpha.to_string());
            assert_eq!(fields[46], w.window_end.to_string());
            assert_eq!(fields[47], w.bytes_acked.to_string());
            assert_eq!(fields[48], w.bytes_marked.to_string());
        } else {
            assert!(diagnostic.starts_with("NewAck {"));
            assert!(!diagnostic.contains("ece:"), "{diagnostic}");
            assert!(fields[40..].iter().all(|f| f.is_empty()));
            legacy.push(*row);
        }
    }
    for label in ["Reno", "CUBIC"] {
        assert_eq!(
            legacy.iter().filter(|r| r.before.label() == label).count(),
            9
        );
    }
    let plain = days_executor::tcp_transitions_csv(&legacy).unwrap();
    assert!(plain.lines().all(|line| line.split(',').count() == 40));
}
