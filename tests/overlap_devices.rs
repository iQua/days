//! Compare the complete state of single-stage (PP1) overlap runs with Scalar.
//! Metal and CUDA cover uniform and seeded routing. Metal also covers Inkling mini.
//! The CUDA test and the Inkling mini test are ignored by default.
#![cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]

use std::fs;

use days::scenario::compile_config_validated;
use days::topos::route::RouteWorkers;
use days_executor::{
    Backend, GeneratorStatus, ObservationMode, RunResult, SimulationImage,
    run_scalar_with_observations,
};

fn overlap_fixture(seeded: bool) -> String {
    let routing = if seeded {
        "expert_routing = \"imbalanced\"\nimbalanced = { seed = 7, zipf = 1 }\n"
    } else {
        ""
    };
    format!(
        r#"seed = 7
duration = 2.0

[topology]
category = "SpectrumX"

[topology.spectrum_x]
gpus = 8
gpus_per_server = 2
nics_per_asw = 2
psws = 2
gpu_type = "H100"
nic_rate_bps = 100000000000
uplink_rate_bps = 400000000000
nvlink_rate_bps = 2400000000000
link_delay_ns = 500
nvlink_delay_ns = 25

[routing]
policy = "SimAiEcmp"

[switch]
capacity = 3729
discipline = "FIFO"
drop = "TailDrop"
ecn_capacity_bytes = 33_554_432
ecn_by_rate = [
    {{ rate_bps = 100000000000, kmin_bytes = 400_000, kmax_bytes = 1_600_000, pmax = 0.2 }},
    {{ rate_bps = 400000000000, kmin_bytes = 800_000, kmax_bytes = 3_200_000, pmax = 0.2 }},
]

[link]
mode = "Pfc"

[link.pfc]
host_links = true
by_tier = [
    {{ tier = "asw", xoff = [0, 0, 0, 4168818, 0, 0, 0, 0], xon = [0, 0, 0, 4165746, 0, 0, 0, 0] }},
    {{ tier = "psw", xoff = [0, 0, 0, 4154756, 0, 0, 0, 0], xon = [0, 0, 0, 4151684, 0, 0, 0, 0] }},
]
headroom_by_rate = [
    {{ rate_bps = 100000000000, bytes = 30574 }},
    {{ rate_bps = 400000000000, bytes = 75000 }},
]

[workload.template]
kind = "moe_training"
schedule = "overlap"
layers = [
  {{ first = 0, count = 1, kind = "dense" }},
  {{ first = 1, count = 2, kind = "moe" }},
]
distinct_parameters = 2_097_152
routed_expert_parameters = 1_048_576
tp_replicas = {{ sum = 4096, average = 0, other = 0 }}
hidden = 1024
vocab = 1024
experts = 4
top_k = 2
sequence_length = 128
micro_batch = 1
global_batch = 8
activation_bytes = 2
parameter_bytes = 2
gradient_bytes = 4
compute_ns = 20_000
{routing}optimizer = {{ profile = "megatron_distributed_optimizer", model_dtype = "bf16", loss_scaling = "none", clip_grad = 1.0, step = "steady", check_success = true, report_grad_norm = true, log_zeros = false }}
loss = {{ cross_entropy = "unfused", per_token_normalization = false }}
parallelism = {{ tp = 2, ep = 2, pp = 1, dp = 4 }}

[workload.template.transport]
flow_type = "RoCE"
priority = 3

[workload.template.transport.traffic]
initial_delay = 0.0
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 9000, high = 9000 }}

[workload.template.transport.traffic.dcqcn]
max_rate_gbps = 100.0
pacing_interval_ns = 720

[workload.template.transport.traffic.roce]
retransmit_timeout_ns = 0
feedback_priority = 3
ack_size_bytes = 60
window_bytes = 72500
variable_window = true
"#
    )
}

fn check(
    label: &str,
    text: &str,
    backend: Backend,
    run: impl FnOnce(&SimulationImage) -> RunResult,
) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("overlap-device.toml");
    fs::write(&path, text).unwrap();
    let (validated, _) = compile_config_validated(path, RouteWorkers::serial(), backend).unwrap();
    let image = validated.into_image();
    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Summary).unwrap();
    assert!(
        scalar.pending_events.is_empty(),
        "{label}: Scalar left pending events"
    );
    assert!(
        scalar.host_states.iter().all(|host| {
            host.generators_with_stages()
                .all(|(g, s)| s.is_none() || g.next_emission.status == GeneratorStatus::Finished)
        }),
        "{label}: Scalar left unfinished stages"
    );
    let device = run(&image);
    assert_eq!(
        device, scalar,
        "{label}: {backend:?} complete state diverged from Scalar"
    );
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn overlap_uniform_and_seeded_metal_finish_in_the_scalar_state() {
    for (label, seeded) in [("uniform_ga2", false), ("seeded_ga2", true)] {
        check(label, &overlap_fixture(seeded), Backend::Metal, |image| {
            let config = days_executor::MetalConfig {
                capacity_caps: days::STOCK_CAPACITY_CAPS,
                ..Default::default()
            };
            days_executor::run_metal_with_observations(
                image,
                None,
                config,
                ObservationMode::Summary,
            )
            .unwrap()
            .result
        });
    }
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
#[ignore = "release gate: four-rank Inkling overlap on Metal"]
fn overlap_inkling_mini_metal_finishes_in_the_scalar_state() {
    let text = include_str!("../configs/workloads/inkling-mini.toml").replacen(
        "[workload.template]\n",
        "[workload.template]\nschedule = \"overlap\"\n",
        1,
    );
    check("inkling_mini_overlap", &text, Backend::Metal, |image| {
        let config = days_executor::MetalConfig {
            capacity_caps: days::STOCK_CAPACITY_CAPS,
            ..Default::default()
        };
        days_executor::run_metal_with_observations(image, None, config, ObservationMode::Summary)
            .unwrap()
            .result
    });
}

#[cfg(feature = "cuda")]
#[test]
#[ignore = "orchestrator GPU gate: PP1 overlap uniform and seeded on CUDA"]
fn overlap_uniform_and_seeded_cuda_finish_in_the_scalar_state() {
    for (label, seeded) in [("uniform_ga2", false), ("seeded_ga2", true)] {
        check(label, &overlap_fixture(seeded), Backend::Cuda, |image| {
            let config = days_executor::CudaConfig {
                capacity_caps: days::STOCK_CAPACITY_CAPS,
                ..Default::default()
            };
            days_executor::run_cuda_with_observations(image, None, config, ObservationMode::Summary)
                .unwrap()
                .result
        });
    }
}
