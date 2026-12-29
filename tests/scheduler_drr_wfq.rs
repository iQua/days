//! Service order and complete state on fresh, compiled scheduler scenarios.

use std::fmt::Write;

use days::scenario::compile_config;
use days_executor::{
    Backend, CpuConfig, ObservationMode, RunResult, SimulationImage, run_cpu_with_observations,
    run_scalar_with_observations, size_default_device_plan, validate,
};

fn check_hosts(image: &SimulationImage, cut: Option<u64>) -> RunResult {
    let mode = ObservationMode::Full;
    let scalar = run_scalar_with_observations(image, cut, mode).unwrap();
    for workers in [1, 2] {
        let config = CpuConfig {
            workers,
            ..CpuConfig::default()
        };
        let cpu = run_cpu_with_observations(image, cut, config, mode).unwrap();
        assert_eq!(cpu.result, scalar, "CPU with {workers} workers");
    }
    scalar
}

fn check_wfq(image: &SimulationImage) -> RunResult {
    let scalar = check_hosts(image, None);
    let refusal = "WFQ requires exact unbounded arithmetic";
    for device in [Backend::Metal, Backend::Cuda] {
        let error = validate(image, device).unwrap_err();
        assert!(error.to_string().contains(refusal), "{error}");
    }
    let error = size_default_device_plan(image).unwrap_err();
    assert!(error.to_string().contains(refusal), "{error}");
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    assert!(matches!(
        days_executor::run_metal(image, None, Default::default()),
        Err(days_executor::MetalError::Validation(reason)) if reason.contains(refusal)
    ));
    #[cfg(feature = "cuda")]
    assert!(matches!(
        days_executor::run_cuda(image, None, Default::default()),
        Err(days_executor::CudaError::Validation(reason)) if reason.contains(refusal)
    ));
    scalar
}

fn check_drr(image: &SimulationImage, cut: Option<u64>) -> RunResult {
    let mut scalar = check_hosts(image, cut);
    // Devices omit only the diagnostic planes. Keep all observations and pending events.
    scalar.diagnostics = None;
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    for streams_enabled in [false, true] {
        let config = days_executor::MetalConfig {
            streams_enabled,
            ..Default::default()
        };
        let metal =
            days_executor::run_metal_with_observations(image, cut, config, ObservationMode::Full)
                .unwrap();
        assert_eq!(metal.result, scalar, "Metal streams={streams_enabled}");
    }
    #[cfg(feature = "cuda")]
    {
        let cuda = days_executor::run_cuda_with_observations(
            image,
            cut,
            Default::default(),
            ObservationMode::Full,
        )
        .unwrap();
        assert_eq!(cuda.result, scalar);
    }
    scalar
}

fn star_departures(discipline: &str, classes: usize, packets: &[(u64, u64)]) -> Vec<u64> {
    let sink = packets.len();
    let hosts: Vec<_> = (0..=sink).collect();
    let edges: Vec<_> = hosts.iter().map(|&host| [host, sink + 1]).collect();
    let weights = vec![1; classes];
    let mut config = format!(
        r#"seed = 16
edges = {edges:?}
hosts = {hosts:?}
duration = 0.00002

[switch]
port_rate = 8000000000
capacity = 100
weights = {weights:?}
discipline = "{discipline}"
drop = "TailDrop"
"#
    );
    for (source, &(size, offset)) in packets.iter().enumerate() {
        // At 1 byte/ns, offset each source by its two size-dependent delays.
        let start_ns = 3_000 + offset - 2 * size;
        writeln!(
            config,
            r#"
[[flow]]
flow_type = "PacketDistribution"
graph = [[{source}, {sink}]]
[flow.traffic]
size = {size}
initial_delay = 0.{start_ns:09}
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "Uniform", low = {size}, high = {size} }}"#
        )
        .unwrap();
    }
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("star.toml");
    std::fs::write(&path, config).unwrap();
    let image = compile_config(path).unwrap();
    let run = match discipline {
        "WFQ" => check_wfq(&image),
        "DRR" => check_drr(&image, None),
        _ => unreachable!(),
    };
    assert_eq!(run.summary.received_packets, packets.len() as u128);

    departure_order(run)
}

fn departure_order(run: RunResult) -> Vec<u64> {
    // Each packet departs first from its source and then from the shared switch.
    let mut packets = run.observed_packets;
    packets.sort_by_key(|packet| {
        run.departures
            .iter()
            .rposition(|departure| departure.payload == packet.id)
            .unwrap()
    });
    packets.iter().map(|packet| packet.flow.0).collect()
}

#[test]
fn drr_star_refill_starts_with_a_fresh_quantum() {
    let packets = [(100, 0), (1500, 0), (800, 500), (1500, 600), (800, 501)];
    assert_eq!(star_departures("DRR", 2, &packets), [0, 1, 2, 3, 4]);
}

#[test]
fn drr_eight_to_one_serves_the_late_class_after_one_visit() {
    let image = compile_config("tests/fixtures/drr_eight_to_one.toml").unwrap();
    let order = departure_order(check_drr(&image, None));
    // 12,000 bytes buy eight large packets, 1,500 buy three small ones.
    assert_eq!(
        order.iter().map(|id| id % 2).collect::<Vec<_>>(),
        [
            0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0
        ]
    );
}

#[test]
fn drr_credit_peek_matches_service_at_a_cut_and_at_drain() {
    let image = compile_config("tests/fixtures/drr_credit.toml").unwrap();
    assert!(!check_drr(&image, Some(12_000)).pending_events.is_empty());
    assert_eq!(check_drr(&image, None).summary.received_packets, 30);
}

#[test]
fn wfq_star_keeps_the_first_class_fluidly_active() {
    let packets = [(100, 0), (300, 0), (350, 0), (250, 250)];
    // The fourth packet finishes at 250/3 + 250, ahead of the third at 350.
    assert_eq!(star_departures("WFQ", 4, &packets), [0, 1, 3, 2]);
}

#[test]
fn drr_extreme_quantum_matches_scalar_before_and_after_refill() {
    let image = compile_config("tests/fixtures/drr_refill.toml").unwrap();
    assert!(!check_drr(&image, Some(4_000)).pending_events.is_empty());
    assert_eq!(check_drr(&image, None).summary.received_packets, 3);
}

#[test]
fn compiled_wfq_fixtures_match_scalar_on_cpu_and_refuse_device_execution() {
    for fixture in ["sched_wfq", "wfq_pfc", "wfq_incast"] {
        let image = compile_config(format!("configs/leanguard/{fixture}.toml")).unwrap();
        assert!(check_wfq(&image).summary.received_packets > 0, "{fixture}");
    }
}
