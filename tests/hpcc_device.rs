//! Device backend (Metal / CUDA) byte-identity tests for INT-based HPCC (Protocol row R30).

#![cfg(any(all(feature = "metal", target_vendor = "apple"), feature = "cuda"))]

use std::fs;
use std::path::PathBuf;

use days::scenario::compile_config;
use days_executor::{
    Backend, CpuConfig, FlowGeneratorKind, ObservationMode, RunResult, SimulationImage, run_cpu,
    run_scalar, run_scalar_with_observations, validate,
};

fn compile_toml(name: &str, text: &str) -> SimulationImage {
    let path: PathBuf = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("hpcc_dev_{name}_{}.toml", std::process::id()));
    fs::write(&path, text).expect("write temp HPCC scenario");
    let image = compile_config(&path).expect("HPCC scenario lowers");
    let _ = fs::remove_file(&path);
    image
}

fn checkpoint_from(image: &SimulationImage, cut: &RunResult) -> SimulationImage {
    SimulationImage {
        seed: image.seed,
        stop_time_ns: image.stop_time_ns,
        nodes: image.nodes.clone(),
        links: image.links.clone(),
        channels: image.channels.clone(),
        flows: image.flows.clone(),
        stage_joins: image.stage_joins.clone(),
        stage_streams: image.stage_streams.clone(),
        seeded_all_to_alls: image.seeded_all_to_alls.clone(),
        host_states: cut.host_states.clone(),
        switch_states: cut.switch_states.clone(),
        initial_packets: cut.resident_packets.clone(),
        initial_events: cut.pending_events.clone(),
        spray: None,
    }
}

fn assert_all_backends_identical(image: &SimulationImage, horizon: Option<u64>) -> RunResult {
    validate(image, Backend::Scalar).expect("scalar validation passes");
    let scalar = run_scalar(image, horizon).expect("scalar succeeds");
    let mut scalar_full = run_scalar_with_observations(image, horizon, ObservationMode::Full)
        .expect("scalar full succeeds");
    scalar_full.diagnostics = None;
    let cpu4 = run_cpu(
        image,
        horizon,
        CpuConfig {
            workers: 4,
            ..CpuConfig::default()
        },
    )
    .expect("cpu-4 succeeds");
    assert_eq!(scalar, cpu4.result, "Scalar vs CPU-4 mismatch");

    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    {
        validate(image, Backend::Metal).expect("metal validation passes");
        let metal_streams = days_executor::metal::run_metal(
            image,
            horizon,
            days_executor::metal::MetalConfig::default(),
        )
        .expect("metal (streams) succeeds");
        assert_eq!(
            scalar, metal_streams.result,
            "Scalar vs Metal (streams) Summary mismatch"
        );

        let metal_full = days_executor::metal::run_metal_with_observations(
            image,
            horizon,
            days_executor::metal::MetalConfig::default(),
            ObservationMode::Full,
        )
        .expect("metal (streams) full succeeds");
        assert_eq!(
            scalar_full, metal_full.result,
            "Scalar Full vs Metal Full mismatch"
        );

        let metal_heap = days_executor::metal::run_metal(
            image,
            horizon,
            days_executor::metal::MetalConfig {
                streams_enabled: false,
                ..days_executor::metal::MetalConfig::default()
            },
        )
        .expect("metal (heap) succeeds");
        assert_eq!(
            scalar, metal_heap.result,
            "Scalar vs Metal (heap) Summary mismatch"
        );
    }

    #[cfg(feature = "cuda")]
    {
        validate(image, Backend::Cuda).expect("cuda validation passes");
        let cuda_streams = days_executor::cuda::run_cuda(
            image,
            horizon,
            days_executor::cuda::CudaConfig::default(),
        )
        .expect("cuda (streams) succeeds");
        assert_eq!(
            scalar, cuda_streams.result,
            "Scalar vs CUDA (streams) Summary mismatch"
        );

        let cuda_full = days_executor::cuda::run_cuda_with_observations(
            image,
            horizon,
            days_executor::cuda::CudaConfig::default(),
            ObservationMode::Full,
        )
        .expect("cuda (streams) full succeeds");
        assert_eq!(
            scalar_full, cuda_full.result,
            "Scalar Full vs CUDA Full mismatch"
        );

        let cuda_heap = days_executor::cuda::run_cuda(
            image,
            horizon,
            days_executor::cuda::CudaConfig {
                streams_enabled: false,
                ..days_executor::cuda::CudaConfig::default()
            },
        )
        .expect("cuda (heap) succeeds");
        assert_eq!(
            scalar, cuda_heap.result,
            "Scalar vs CUDA (heap) Summary mismatch"
        );
    }

    scalar
}

#[test]
fn device_two_bottleneck_handoff_and_cross_traffic() {
    let toml = r#"
seed = 30
edges = [[0, 4], [2, 4], [4, 5], [5, 1], [5, 3], [6, 5]]
hosts = [0, 1, 2, 3, 6]
duration = 0.002

[switch]
port_rate = 10000000000
capacity = 256
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "None"
propagation_ns = 1000

[[flow]]
flow_type = "RoCE"
priority = 0
graph = [[0, 1]]

[flow.traffic]
initial_delay = 0.0
size = 200000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.roce]
congestion_control = "hpcc"
retransmit_timeout_ns = 500000
ack_every_packets = 1
nack_interval_ns = 50000
ack_size_bytes = 64

[flow.traffic.hpcc]
base_rtt_ns = 6000
target_ppm = 950000
ai_bytes = 500
max_stage = 5
min_rate_bps = 100000000
max_rate_bps = 10000000000
int_bytes_per_hop = 8

[[flow]]
flow_type = "PacketDistribution"
priority = 0
graph = [[2, 3]]

[flow.traffic]
initial_delay = 0.00001
duration = 0.00015
arr_dist = { type = "Uniform", low = 0.0000009, high = 0.0000009 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[[flow]]
flow_type = "PacketDistribution"
priority = 0
graph = [[6, 1]]

[flow.traffic]
initial_delay = 0.00020
duration = 0.00015
arr_dist = { type = "Uniform", low = 0.0000009, high = 0.0000009 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
"#;
    let image = compile_toml("two_bottleneck", toml);
    assert_all_backends_identical(&image, Some(100_000));
    assert_all_backends_identical(&image, Some(260_000));
    let done = assert_all_backends_identical(&image, None);
    let FlowGeneratorKind::Hpcc(g) = done.host_states[0].generators[0].kind else {
        panic!("expected Hpcc");
    };
    assert_eq!(g.snd_una, 200_000);
}

#[test]
fn device_loss_recovery_nack_and_rto() {
    let toml = r#"
seed = 32
edges = [[0, 2], [3, 2], [2, 1]]
hosts = [0, 1, 3]
duration = 0.005

[switch]
port_rate = 1000000000
capacity = 2
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "None"
propagation_ns = 1000

[[flow]]
flow_type = "RoCE"
priority = 0
graph = [[0, 1]]

[flow.traffic]
initial_delay = 0.0
size = 30000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.roce]
congestion_control = "hpcc"
retransmit_timeout_ns = 100000
ack_every_packets = 1
nack_interval_ns = 20000
ack_size_bytes = 64

[flow.traffic.hpcc]
base_rtt_ns = 100000
target_ppm = 950000
ai_bytes = 1000
max_stage = 5
min_rate_bps = 100000000
max_rate_bps = 1000000000
int_bytes_per_hop = 8

[[flow]]
flow_type = "PacketDistribution"
priority = 0
graph = [[3, 1]]

[flow.traffic]
initial_delay = 0.0
duration = 0.0002
arr_dist = { type = "Uniform", low = 0.000008, high = 0.000008 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
"#;
    let image = compile_toml("loss", toml);
    let done = assert_all_backends_identical(&image, None);
    assert!(done.summary.dropped_packets > 0);
}

#[test]
fn device_pfc_and_credit_coexistence() {
    let pfc_toml = r#"
seed = 33
edges = [[0, 2], [2, 1]]
hosts = [0, 1]
duration = 0.002

[switch]
port_rate = 10000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "Pfc"
propagation_ns = 1000

[link.pfc]
host_links = true
buffer_capacity = [64000, 0, 0, 0, 0, 0, 0, 0]
xoff = [16000, 0, 0, 0, 0, 0, 0, 0]
xon = [8000, 0, 0, 0, 0, 0, 0, 0]

[[flow]]
flow_type = "RoCE"
priority = 0
graph = [[0, 1]]

[flow.traffic]
initial_delay = 0.0
size = 40000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.roce]
congestion_control = "hpcc"
retransmit_timeout_ns = 500000
ack_every_packets = 1
nack_interval_ns = 50000
ack_size_bytes = 64

[flow.traffic.hpcc]
base_rtt_ns = 4000
target_ppm = 950000
ai_bytes = 500
max_stage = 5
min_rate_bps = 100000000
max_rate_bps = 10000000000
int_bytes_per_hop = 8
"#;
    let pfc_img = compile_toml("pfc_hpcc", pfc_toml);
    assert_all_backends_identical(&pfc_img, None);

    let credit_toml = r#"
seed = 34
edges = [[0, 2], [2, 1]]
hosts = [0, 1]
duration = 0.002

[switch]
port_rate = 10000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "Credit"
propagation_ns = 1000

[link.credit]
initial_credits = 8
unit_bytes = 1024
coalesce_units = 2

[[flow]]
flow_type = "RoCE"
priority = 0
graph = [[0, 1]]

[flow.traffic]
initial_delay = 0.0
size = 40000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.roce]
congestion_control = "hpcc"
retransmit_timeout_ns = 500000
ack_every_packets = 1
nack_interval_ns = 50000
ack_size_bytes = 64

[flow.traffic.hpcc]
base_rtt_ns = 4000
target_ppm = 950000
ai_bytes = 500
max_stage = 5
min_rate_bps = 100000000
max_rate_bps = 10000000000
int_bytes_per_hop = 8
"#;
    let credit_img = compile_toml("credit_hpcc", credit_toml);
    assert_all_backends_identical(&credit_img, None);
}

#[test]
fn device_checkpoint_cut_and_resume_round_trip() {
    let toml = r#"
seed = 35
edges = [[0, 2], [2, 3], [3, 1]]
hosts = [0, 1]
duration = 0.002

[switch]
port_rate = 10000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "None"
propagation_ns = 1000

[[flow]]
flow_type = "RoCE"
priority = 0
graph = [[0, 1]]

[flow.traffic]
initial_delay = 0.0
size = 50000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.roce]
congestion_control = "hpcc"
retransmit_timeout_ns = 500000
ack_every_packets = 1
nack_interval_ns = 50000
ack_size_bytes = 64

[flow.traffic.hpcc]
base_rtt_ns = 8000
target_ppm = 950000
ai_bytes = 500
max_stage = 5
min_rate_bps = 100000000
max_rate_bps = 10000000000
int_bytes_per_hop = 12
"#;
    let image = compile_toml("checkpoint", toml);
    let full = assert_all_backends_identical(&image, None);
    for cut_ns in [5_000_u64, 15_000, 35_000, 60_000] {
        let cut = assert_all_backends_identical(&image, Some(cut_ns));
        let resumed_img = checkpoint_from(&image, &cut);
        let resumed = assert_all_backends_identical(&resumed_img, None);
        assert_eq!(
            resumed.host_states, full.host_states,
            "host states mismatch after device resume from {cut_ns} ns"
        );
        assert_eq!(
            resumed.switch_states, full.switch_states,
            "switch states mismatch after device resume from {cut_ns} ns"
        );
        assert_eq!(
            resumed.resident_packets, full.resident_packets,
            "resident packets mismatch after device resume from {cut_ns} ns"
        );
        assert_eq!(
            resumed.pending_events, full.pending_events,
            "pending events mismatch after device resume from {cut_ns} ns"
        );
    }
}

#[test]
fn device_ecn_ramp_coexistence() {
    let toml = r#"
seed = 36
edges = [[0, 2], [3, 2], [2, 1]]
hosts = [0, 1, 3]
duration = 0.002

[switch]
port_rate = 1000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"
ecn_capacity_bytes = 64000
ecn = { kmin_bytes = 2000, kmax_bytes = 8000, pmax = 0.5 }

[link]
mode = "None"
propagation_ns = 1000

[[flow]]
flow_type = "RoCE"
priority = 0
graph = [[0, 1]]

[flow.traffic]
initial_delay = 0.0
size = 20000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.roce]
congestion_control = "hpcc"
retransmit_timeout_ns = 500000
ack_every_packets = 1
nack_interval_ns = 50000
ack_size_bytes = 64

[flow.traffic.hpcc]
base_rtt_ns = 50000
target_ppm = 950000
ai_bytes = 1000
max_stage = 5
min_rate_bps = 100000000
max_rate_bps = 1000000000
int_bytes_per_hop = 8

[[flow]]
flow_type = "PacketDistribution"
priority = 0
graph = [[3, 1]]

[flow.traffic]
initial_delay = 0.0
duration = 0.0001
arr_dist = { type = "Uniform", low = 0.000005, high = 0.000005 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
"#;
    let image = compile_toml("ecn_ramp", toml);
    assert_all_backends_identical(&image, None);
}
