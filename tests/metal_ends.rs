#![cfg(all(feature = "metal", target_vendor = "apple"))]

use days::scenario::compile_config;
use days_executor::scalar::run_scalar_with_event_count;
use days_executor::{
    EventKind, FlowGeneratorKind, MetalConfig, MetalExecutor, NodeId, NodeKind, ObservationMode,
    SimulationImage, run_scalar, run_scalar_rounds_with_observations,
};

#[test]
fn folded_and_explicit_service_count_the_same_model_events() {
    // Reuse an executor initialized for telemetry across plain and PFC images.
    let hpcc = compile_config("configs/roce/hpcc_int.toml").unwrap();
    let metal = MetalExecutor::for_image(&hpcc).unwrap();
    for name in [
        "leanguard/sched_fifo",
        "leanguard/tcp_reno",
        "dctcp",
        "leanguard/sched_sp",
        "leanguard/fifo_pfc",
    ] {
        let image = compile_config(format!("configs/{name}.toml")).unwrap();
        for mode in [ObservationMode::Summary, ObservationMode::Full] {
            let mut oracle = run_scalar_rounds_with_observations(&image, None, mode).unwrap();
            oracle.result.diagnostics = None;
            let events: u64 = oracle.rounds.iter().map(|r| r.events_processed).sum();
            assert!(oracle.result.summary.departed_packets > 0);
            for streams_enabled in [false, true] {
                let config = MetalConfig {
                    streams_enabled,
                    ..MetalConfig::default()
                };
                let run = metal
                    .run_with_observations(&image, None, config, mode)
                    .unwrap();
                assert_eq!(run.result, oracle.result);
                assert!(run.rounds <= oracle.rounds.len() as u64);
                assert_eq!(run.transitions, events, "{name} {mode:?}");
            }
        }
    }
}

#[test]
fn a_host_start_takes_its_sequence_between_two_tied_timeouts() {
    // A 1,000-byte segment occupies host 0 for 8,000 ns. Arm one timer
    // before service starts and another during service, both due at its end.
    let mut parts = include_str!("../configs/leanguard/tcp_reno.toml").split("[[flow]]");
    let topology = parts.next().unwrap();
    let first = parts.next().unwrap();
    let second = first
        .replace("graph = [[0, 4]]", "graph = [[0, 1]]")
        .replace("initial_delay = 0.0", "initial_delay = 0.000004");
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(
        file.path(),
        format!("{topology}[[flow]]{first}[[flow]]{second}"),
    )
    .unwrap();
    let mut image = compile_config(file.path()).unwrap();
    image.stop_time_ns = 30_000;
    let end = 8_000;
    for g in &mut image.host_states[0].generators {
        let FlowGeneratorKind::Tcp(tcp) = &mut g.kind else {
            unreachable!()
        };
        tcp.rto_ns = end - g.next_emission.departure_time_ns;
    }
    let before = run_scalar(&image, Some(end)).unwrap();
    let tied: Vec<_> = before
        .pending_events
        .iter()
        .filter(|e| e.target == NodeId(0) && e.key.time_ns == end)
        .map(|e| e.kind)
        .collect();
    assert_eq!(
        tied,
        [
            EventKind::RetransmissionTimeout,
            EventKind::TxComplete,
            EventKind::RetransmissionTimeout
        ]
    );
    let metal = MetalExecutor::new().unwrap();
    for cut in [Some(end), Some(end + 1), None] {
        let (expected, events) = run_scalar_with_event_count(&image, cut).unwrap();
        for streams_enabled in [false, true] {
            let config = MetalConfig {
                streams_enabled,
                max_transitions_per_lp_per_round: 1,
                ..MetalConfig::default()
            };
            let run = metal.run(&image, cut, config).unwrap();
            assert_eq!(run.result, expected);
            assert_eq!(u128::from(run.transitions), events);
        }
    }
}

#[test]
fn a_cut_through_fifo_service_keeps_the_real_end_and_resumes() {
    let metal = MetalExecutor::new().unwrap();
    let image = compile_config("configs/leanguard/sched_fifo.toml").unwrap();
    // At one byte/ns the first 500-byte packet takes two hops. The next
    // arrival from its source ties the switch end.
    let first_end = 1_000 + image.links[image.flows[1].route[0].0 as usize].propagation_ns;
    for cut in [first_end - 1, first_end, first_end + 1] {
        let (expected, events) = run_scalar_with_event_count(&image, Some(cut)).unwrap();
        assert_eq!(
            expected.pending_events.iter().any(|e| {
                e.kind == EventKind::TxComplete
                    && e.key.time_ns == first_end
                    && image.nodes[e.target.0 as usize].kind == NodeKind::Switch
            }),
            cut <= first_end
        );
        for streams_enabled in [false, true] {
            let config = MetalConfig {
                streams_enabled,
                max_transitions_per_lp_per_round: 1,
                ..MetalConfig::default()
            };
            let run = metal.run(&image, Some(cut), config).unwrap();
            assert_eq!(u128::from(run.transitions), events);
            let prefix = run.result;
            assert_eq!(prefix, expected);
            let resumed = SimulationImage {
                host_states: prefix.host_states,
                switch_states: prefix.switch_states,
                initial_packets: prefix.resident_packets,
                initial_events: prefix.pending_events,
                ..image.clone()
            };
            let run = metal.run(&resumed, None, config).unwrap();
            let (suffix, suffix_events) = run_scalar_with_event_count(&resumed, None).unwrap();
            assert_eq!(run.result, suffix);
            assert_eq!(u128::from(run.transitions), suffix_events);
        }
    }
}
