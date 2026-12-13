//! Service order and complete state on fresh, compiled scheduler scenarios.

use std::fmt::Write;

use days::scenario::compile_config;
use days_executor::{
    CpuConfig, ObservationMode, RunResult, SimulationImage, run_cpu_with_observations,
    run_scalar_with_observations,
};

fn check_backends(image: &SimulationImage, cut: Option<u64>) -> RunResult {
    let mode = ObservationMode::Full;
    let mut scalar = run_scalar_with_observations(image, cut, mode).unwrap();
    for workers in [1, 2] {
        let config = CpuConfig {
            workers,
            ..CpuConfig::default()
        };
        let cpu = run_cpu_with_observations(image, cut, config, mode).unwrap();
        assert_eq!(cpu.result, scalar, "CPU with {workers} workers");
    }
    // Devices omit only the diagnostic planes. Keep all observations and pending events.
    scalar.diagnostics = None;
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    for streams_enabled in [false, true] {
        let config = days_executor::MetalConfig {
            streams_enabled,
            ..Default::default()
        };
        let metal = days_executor::run_metal_with_observations(image, cut, config, mode).unwrap();
        assert_eq!(metal.result, scalar, "Metal streams={streams_enabled}");
    }
    #[cfg(feature = "cuda")]
    {
        let cuda = days_executor::run_cuda_with_observations(image, cut, Default::default(), mode)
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
    let run = check_backends(&image, None);
    assert_eq!(run.summary.received_packets, packets.len() as u128);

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
fn wfq_star_keeps_the_first_class_fluidly_active() {
    let packets = [(100, 0), (300, 0), (350, 0), (250, 250)];
    // The fourth packet finishes at 250/3 + 250, ahead of the third at 350.
    assert_eq!(star_departures("WFQ", 4, &packets), [0, 1, 3, 2]);
}

#[test]
fn drr_extreme_quantum_matches_scalar_before_and_after_refill() {
    let image = compile_config("tests/p21_a1-core_drr.toml").unwrap();
    assert!(
        !check_backends(&image, Some(4_000))
            .pending_events
            .is_empty()
    );
    assert_eq!(check_backends(&image, None).summary.received_packets, 3);
}
