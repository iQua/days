//! Extreme timer presence and device publication at a safe horizon.
use days::scenario::compile_config;
use days_executor::{
    Backend, CpuConfig, EventKind, FlowGeneratorKind, GeneratorTermination, NodeId,
    ObservationMode, PayloadId, RunResult, SimulationImage, ValidatedImage,
    run_cpu_with_observations, run_scalar_with_observations, validate,
};

fn request_then_compute(bytes: u64) -> SimulationImage {
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(
        file.path(),
        format!(
            r#"
seed = 21
duration = 0.000002
edges = [[0, 1]]
hosts = [0, 1]

[switch]
port_rate = 8000000000
capacity = 100
discipline = "FIFO"
drop = "TailDrop"

[[collective]]
name = "request"
collective_type = "SendRecv"
flow_type = "RoCE"
flow_count = 2
sources = [0, 1]

[collective.traffic]
initial_delay = 0.0
size = {bytes}
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 64, high = 64 }}

[collective.traffic.roce]
congestion_control = "none"
retransmit_timeout_ns = 192
ack_size_bytes = 64

[[compute]]
name = "work"
hosts = [0, 1]
duration_ns = 1000
after = "request"
"#
        ),
    )
    .unwrap();
    compile_config(file.path()).unwrap()
}

fn check(image: &SimulationImage, cut: Option<u64>, mode: ObservationMode) -> RunResult {
    let mut scalar = run_scalar_with_observations(image, cut, mode).unwrap();
    for workers in [1, 2] {
        let config = CpuConfig {
            workers,
            ..Default::default()
        };
        let cpu = run_cpu_with_observations(image, cut, config, mode).unwrap();
        assert_eq!(cpu.result, scalar);
    }
    scalar.diagnostics = None;
    #[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
    for streams_enabled in [false, true] {
        #[cfg(feature = "cuda")]
        let cuda = days_executor::run_cuda_with_observations(
            image,
            cut,
            days_executor::CudaConfig {
                streams_enabled,
                ..Default::default()
            },
            mode,
        )
        .unwrap();
        #[cfg(feature = "cuda")]
        assert_eq!(cuda.result, scalar);
        #[cfg(all(feature = "metal", target_vendor = "apple"))]
        let metal = days_executor::run_metal_with_observations(
            image,
            cut,
            days_executor::MetalConfig {
                streams_enabled,
                ..Default::default()
            },
            mode,
        )
        .unwrap();
        #[cfg(all(feature = "metal", target_vendor = "apple"))]
        assert_eq!(metal.result, scalar);
    }
    scalar
}

// Keep the raw Scalar endpoint observations even when admission refuses the
// image. Repeat with just the timeout shifted to leave room for service.
fn check_timer(
    image: &SimulationImage,
    cut: Option<u64>,
    mode: ObservationMode,
    admitted: bool,
) -> RunResult {
    for backend in [
        Backend::Scalar,
        Backend::Cpu { workers: 1 },
        Backend::Cpu { workers: 2 },
        Backend::Metal,
        Backend::Cuda,
    ] {
        if admitted {
            validate(image, backend).unwrap();
            ValidatedImage::new(image.clone(), backend).unwrap();
        } else {
            let error = validate(image, backend).unwrap_err();
            assert!(
                error.to_string().contains("service and timer horizon"),
                "{backend:?}: {error}"
            );
            assert_eq!(
                ValidatedImage::new(image.clone(), backend).unwrap_err(),
                error
            );
        }
    }
    if admitted {
        check(image, cut, mode)
    } else {
        run_scalar_with_observations(image, cut, mode).unwrap()
    }
}

#[test]
fn armed_roce_deadlines_survive_the_last_two_nanoseconds() {
    for deadline in [u64::MAX - 1, u64::MAX] {
        for shift in [0, 1_000_000] {
            let rto = deadline - shift;
            let mut image = request_then_compute(64);
            image.stop_time_ns = 0;
            let FlowGeneratorKind::Roce(qp) = &mut image.host_states[0].generators[0].kind else {
                unreachable!()
            };
            qp.rto_ns = rto;
            let prefix = check_timer(&image, None, ObservationMode::Summary, shift > 0);
            let mut timers = prefix
                .pending_events
                .iter()
                .filter(|e| e.kind == EventKind::RetransmissionTimeout);
            assert_eq!(timers.next().unwrap().key.time_ns, rto);
            assert_eq!(timers.next(), None);
            image.host_states = prefix.host_states;
            image.switch_states = prefix.switch_states;
            image.initial_events = prefix.pending_events;
            image.initial_packets = prefix.resident_packets;
            let restored = check_timer(&image, None, ObservationMode::Full, shift > 0);
            assert_eq!(restored.pending_events, image.initial_events);
        }
    }
}

#[test]
fn advancing_ack_replaces_the_old_timeout_with_a_max_deadline() {
    // The first of two data packets is acknowledged at 384 ns. The second is
    // still outstanding, so the ACK removes the initial timer and installs one.
    for shift in [0, 1_000_000] {
        let mut image = request_then_compute(128);
        image.stop_time_ns = 384;
        let FlowGeneratorKind::Roce(qp) = &mut image.host_states[0].generators[0].kind else {
            unreachable!()
        };
        let deadline = u64::MAX - shift;
        qp.rto_ns = deadline - 384;
        for (cut, expected) in [(Some(384), deadline - 384), (None, deadline)] {
            let result = check_timer(&image, cut, ObservationMode::Full, shift > 0);
            let deadlines: Vec<_> = result
                .pending_events
                .iter()
                .filter(|event| event.kind == EventKind::RetransmissionTimeout)
                .map(|event| event.key.time_ns)
                .collect();
            assert_eq!(deadlines, [expected]);
        }
    }
}

#[test]
fn simultaneous_completing_ack_and_duplicate_credit_their_own_successors() {
    let image = request_then_compute(64);
    // The second copy of the data leaves at the deadline, 192 ns, and travels as long as the ACK.
    let before = check(&image, Some(384), ObservationMode::Full);
    let arrivals: Vec<_> = before
        .pending_events
        .iter()
        .filter(|e| e.kind == EventKind::RemoteArrival && e.key.time_ns == 384)
        .map(|e| (e.target, e.payload))
        .collect();
    assert_eq!(arrivals.len(), 2);
    assert!(arrivals.contains(&(NodeId(0), PayloadId(1))));
    assert!(arrivals.contains(&(NodeId(1), PayloadId(12))));
    check(&image, Some(385), ObservationMode::Full);
    assert!(
        check(&image, None, ObservationMode::Full)
            .pending_events
            .is_empty()
    );
}

#[test]
fn an_empty_lp_and_repeated_summary_finalize_preserve_the_frontier() {
    let image = compile_config("configs/ci/executor_smoke.toml").unwrap();
    assert!(image.initial_events.iter().all(|e| e.target != NodeId(2)));
    for _ in 0..4 {
        let result = check(&image, None, ObservationMode::Summary);
        assert!(result.pending_events.is_empty());
        #[cfg(any(
            feature = "cuda-test-hooks",
            all(feature = "metal-test-hooks", target_vendor = "apple")
        ))]
        {
            let rows = days_executor::take_merge_audit_for_testing().unwrap();
            assert_eq!(rows.len(), image.nodes.len());
            assert!(rows.iter().all(|r| r.invocations > 1 && r.mismatches == 0));
            assert!(rows.iter().any(|r| r.appended > 0));
        }
    }
}

#[test]
fn last_duration_emission_needs_no_successor_on_devices() {
    let mut image = compile_config("configs/ci/executor_smoke.toml").unwrap();
    let generator = &mut image.host_states[0].generators[0];
    let FlowGeneratorKind::Constant(source) = &mut generator.kind else {
        unreachable!()
    };
    image.initial_events[0].key.time_ns = 1;
    generator.next_emission.departure_time_ns = 1;
    source.first_departure_ns = 1;
    source.interval_ns = u64::MAX;
    source.termination = GeneratorTermination::DurationNs(2);
    let result = check(&image, None, ObservationMode::Full);
    assert_eq!(result.host_states[0].generators[0].packets_emitted, 1);
}

#[test]
fn fresh_images_and_producer_cuts_have_no_pending_tx_ready() {
    for path in [
        "configs/leanguard/ecmp_fattree_short.toml", // TCP
        "configs/leanguard/aqm_roce_acks.toml",
        "configs/leanguard/fifo_pfc.toml",
    ] {
        let mut image = compile_config(path).unwrap();
        for _ in 0..40 {
            // Save just past one event time, including every local
            // continuation at that instant. Restore all four tables.
            let Some(event) = image.initial_events.first() else {
                break;
            };
            assert!(
                image
                    .initial_events
                    .iter()
                    .all(|e| e.kind != EventKind::TxReady),
                "{path}"
            );
            let cut = Some(event.key.time_ns + 1);
            let scalar = days_executor::run_scalar(&image, cut).unwrap();
            for workers in [1, 2] {
                let config = CpuConfig {
                    workers,
                    ..CpuConfig::default()
                };
                let cpu = days_executor::run_cpu(&image, cut, config).unwrap();
                assert_eq!(cpu.result, scalar, "{path} at {cut:?}, CPU {workers}");
            }
            image.host_states = scalar.host_states;
            image.switch_states = scalar.switch_states;
            image.initial_events = scalar.pending_events;
            image.initial_packets = scalar.resident_packets;
            for backend in [
                Backend::Scalar,
                Backend::Cpu { workers: 1 },
                Backend::Cpu { workers: 2 },
                Backend::Metal,
                Backend::Cuda,
            ] {
                validate(&image, backend).unwrap();
                ValidatedImage::new(image.clone(), backend).unwrap();
            }
        }
    }
}
