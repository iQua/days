//! Feedback cannot restart a window-parked RoCE pacer before its pacing floor. An ACK or
//! NACK at or before the floor preserves the grid. If the window still binds, the pacer
//! stays parked unless a variable-window rate change is due by the floor. A feedback
//! restart after the floor anchors a new grid at the feedback time.
//!
//! Compare Metal and CUDA with Scalar on `dcqcn_mlx_window`, `roce_ack_first`, a lossy
//! windowed flow with timeouts, and cases covering feedback timing, PFC overlap,
//! variable windows and restored checkpoints.

#![cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]

use std::fs;
use std::path::{Path, PathBuf};

use days::scenario::compile_config;
use days_executor::{
    Backend, EventKind, FlowGeneratorKind, GeneratorStatus, ObservationMode, RunResult,
    SimulationImage, run_scalar_with_observations, validate,
};
use tempfile::TempDir;

fn repo_path(relative: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(relative)
}

fn lower_toml(name: &str, toml: &str) -> SimulationImage {
    let directory = TempDir::new().unwrap();
    let path = directory.path().join(name);
    fs::write(&path, toml).unwrap();
    compile_config(&path).unwrap_or_else(|error| panic!("{name} must lower: {error}"))
}

fn checkpoint_image(original: &SimulationImage, checkpoint: &RunResult) -> SimulationImage {
    let mut image = original.clone();
    image.host_states.clone_from(&checkpoint.host_states);
    image.switch_states.clone_from(&checkpoint.switch_states);
    image
        .initial_packets
        .clone_from(&checkpoint.resident_packets);
    image.initial_events.clone_from(&checkpoint.pending_events);
    image
}

fn scalar(image: &SimulationImage, horizon: Option<u64>, mode: ObservationMode) -> RunResult {
    let mut expected =
        run_scalar_with_observations(image, horizon, mode).expect("scalar oracle must run");
    expected.diagnostics = None;
    expected
}

fn single_qp_toml(
    propagation_ns: u64,
    size_bytes: u64,
    pacing_interval_ns: u64,
    window_bytes: u64,
    rto_ns: u64,
) -> String {
    format!(
        r#"seed = 42
edges = [[0, 1], [1, 2]]
hosts = [0, 2]
duration = 0.01

[switch]
port_rate = 1000000000
capacity = 1000
discipline = "FIFO"
drop = "TailDrop"

[link]
propagation_ns = {propagation_ns}

[[flow]]
flow_type = "RoCE"
priority = 3
graph = [[0, 2]]

[flow.traffic]
initial_delay = 0.0
size = {size_bytes}
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}

[flow.traffic.dcqcn]
rate_gbps = 1.0
min_rate_gbps = 0.01
max_rate_gbps = 1.0
g = 0.00390625
ai_rate_gbps = 0.005
hai_rate_gbps = 0.05
rp_timer_ns = 50000
pacing_interval_ns = {pacing_interval_ns}

[flow.traffic.roce]
retransmit_timeout_ns = {rto_ns}
window_bytes = {window_bytes}
"#
    )
}

fn lossy_window_image() -> SimulationImage {
    let text = fs::read_to_string(repo_path("configs/roce/roce_gbn_lossy.toml")).unwrap();
    let windowed = text.replace(
        "retransmit_timeout_ns = 1000000\n",
        "retransmit_timeout_ns = 100000\nwindow_bytes = 8000\n",
    );
    assert_ne!(windowed, text);
    lower_toml("roce_gbn_lossy_window.toml", &windowed)
}

fn pause_overlap_image() -> SimulationImage {
    let toml = r#"seed = 42
edges = [[0, 1], [1, 2]]
hosts = [0, 1, 2]
duration = 0.01

[switch]
port_rate = 1000000000
capacity = 300
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "Pfc"
propagation_ns = 0

[link.pfc]
host_links = true
buffer_capacity = [0, 0, 0, 100000, 0, 0, 0, 0]
xoff = [0, 0, 0, 2000, 0, 0, 0, 0]
xon = [0, 0, 0, 1000, 0, 0, 0, 0]

[[flow]]
flow_type = "RoCE"
priority = 3
graph = [[2, 0]]

[flow.traffic]
initial_delay = 0.0
size = 6000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.dcqcn]
rate_gbps = 1.0
min_rate_gbps = 0.01
max_rate_gbps = 1.0
g = 0.00390625
ai_rate_gbps = 0.005
hai_rate_gbps = 0.05
rp_timer_ns = 50000
pacing_interval_ns = 8000

[flow.traffic.roce]
retransmit_timeout_ns = 0
feedback_priority = 0

[[flow]]
flow_type = "RoCE"
priority = 3
graph = [[1, 0]]

[flow.traffic]
initial_delay = 0.000016
size = 3000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.dcqcn]
rate_gbps = 1.0
min_rate_gbps = 0.01
max_rate_gbps = 1.0
g = 0.00390625
ai_rate_gbps = 0.005
hai_rate_gbps = 0.05
rp_timer_ns = 50000
pacing_interval_ns = 8000

[flow.traffic.roce]
retransmit_timeout_ns = 0
feedback_priority = 0

[[flow]]
flow_type = "RoCE"
priority = 3
graph = [[1, 0]]

[flow.traffic]
initial_delay = 0.000016
size = 3000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.dcqcn]
rate_gbps = 1.0
min_rate_gbps = 0.01
max_rate_gbps = 1.0
g = 0.00390625
ai_rate_gbps = 0.005
hai_rate_gbps = 0.05
rp_timer_ns = 50000
pacing_interval_ns = 35000

[flow.traffic.roce]
retransmit_timeout_ns = 0
feedback_priority = 0
window_bytes = 1000
"#;
    lower_toml("device_pause_across_floor.toml", toml)
}

fn due_guard_images() -> Vec<(String, SimulationImage)> {
    let due_closing = r#"seed = 42
edges = [[0, 1], [1, 2]]
hosts = [0, 2]
duration = 0.01

[switch]
port_rate = 1000000000
capacity = 1000
discipline = "FIFO"
drop = "TailDrop"
ecn_capacity_bytes = 1000000
ecn = { kmin_bytes = 1, kmax_bytes = 1, pmax = 1 }

[link]
propagation_ns = 0

[[flow]]
flow_type = "RoCE"
priority = 3
graph = [[0, 2]]

[flow.traffic]
initial_delay = 0.0
size = 6000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.dcqcn]
rate_gbps = 1.0
min_rate_gbps = 0.01
max_rate_gbps = 1.0
g = 0.5
ai_rate_gbps = 0.25
hai_rate_gbps = 0.25
alpha_resume_interval_ns = 1000
rate_decrease_interval_ns = 1000
rp_timer_ns = 5000
pacing_interval_ns = 50000

[flow.traffic.roce]
retransmit_timeout_ns = 0
window_bytes = 1000
variable_window = true
"#;
    let post_on_feedback = r#"seed = 42
edges = [[0, 1], [1, 2], [1, 3], [1, 4]]
hosts = [0, 2, 3, 4]
duration = 0.01

[switch]
port_rate = 1000000000
capacity = 1000
discipline = "FIFO"
drop = "TailDrop"
ecn_capacity_bytes = 1000000
ecn = { kmin_bytes = 1001, kmax_bytes = 1001, pmax = 1 }

[link]
propagation_ns = 0

[[flow]]
flow_type = "RoCE"
priority = 3
graph = [[0, 2]]

[flow.traffic]
initial_delay = 0.0
size = 4000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.dcqcn]
rate_gbps = 1.0
min_rate_gbps = 0.01
max_rate_gbps = 1.0
g = 0.5
ai_rate_gbps = 0.25
hai_rate_gbps = 0.25
alpha_resume_interval_ns = 1000
rate_decrease_interval_ns = 1000
rp_timer_ns = 1000
pacing_interval_ns = 30000

[flow.traffic.roce]
retransmit_timeout_ns = 20000
window_bytes = 1000
variable_window = true

[[flow]]
flow_type = "PacketDistribution"
priority = 0
graph = [[3, 2]]

[flow.traffic]
initial_delay = 0.000028
size = 1000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[[flow]]
flow_type = "PacketDistribution"
priority = 0
graph = [[4, 2]]

[flow.traffic]
initial_delay = 0.000028
size = 1000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
"#;
    vec![
        (
            "due_closing".to_owned(),
            lower_toml("device_due_closing.toml", due_closing),
        ),
        (
            "post_on_feedback".to_owned(),
            lower_toml("device_post_on_feedback.toml", post_on_feedback),
        ),
    ]
}

fn still_window_bound_checkpoint() -> SimulationImage {
    let base = lower_toml(
        "device_still_window_bound_base.toml",
        &single_qp_toml(0, 5_000, 10_000, 3_000, 0),
    );
    let prefix =
        run_scalar_with_observations(&base, Some(25_000), ObservationMode::Summary).unwrap();
    let mut checkpoint = checkpoint_image(&base, &prefix);
    let generator = checkpoint
        .host_states
        .iter_mut()
        .flat_map(|state| &mut state.generators)
        .find(|generator| matches!(generator.kind, FlowGeneratorKind::Roce(_)))
        .unwrap();
    let FlowGeneratorKind::Roce(mut roce) = generator.kind else {
        unreachable!()
    };
    roce.window_bytes = 1_000;
    roce.pacer_armed = false;
    roce.window_parked = true;
    generator.next_emission.departure_time_ns = 40_000;
    generator.next_emission.status = GeneratorStatus::Blocked;
    generator.kind = FlowGeneratorKind::Roce(roce);
    checkpoint
        .initial_events
        .retain(|event| event.kind != EventKind::PacingTimer);
    validate(&checkpoint, Backend::Scalar).expect("checkpoint with a full send window validates");
    checkpoint
}

fn pacing_floor_images() -> Vec<(String, SimulationImage)> {
    let before_floor = lower_toml(
        "device_before_floor.toml",
        &single_qp_toml(0, 4_000, 40_000, 1_000, 0),
    );
    let before_floor_ckpt = {
        let prefix =
            run_scalar_with_observations(&before_floor, Some(1_000), ObservationMode::Summary)
                .unwrap();
        checkpoint_image(&before_floor, &prefix)
    };
    let after_floor = lower_toml(
        "device_after_floor.toml",
        &single_qp_toml(0, 4_000, 8_000, 1_000, 0),
    );
    let after_floor_ckpt = {
        let prefix =
            run_scalar_with_observations(&after_floor, Some(1_000), ObservationMode::Summary)
                .unwrap();
        checkpoint_image(&after_floor, &prefix)
    };
    let mut images = vec![
        (
            "dcqcn_mlx_window".to_owned(),
            compile_config(repo_path("configs/dcqcn_controller/dcqcn_mlx_window.toml")).unwrap(),
        ),
        (
            "roce_ack_first".to_owned(),
            compile_config(repo_path("configs/host_priority/roce_ack_first.toml")).unwrap(),
        ),
        ("lossy_window".to_owned(), lossy_window_image()),
        ("before_floor".to_owned(), before_floor),
        ("before_floor@1000".to_owned(), before_floor_ckpt),
        (
            "at_floor".to_owned(),
            lower_toml(
                "device_at_floor.toml",
                &single_qp_toml(0, 4_000, 34_048, 1_000, 0),
            ),
        ),
        ("after_floor".to_owned(), after_floor),
        ("after_floor@1000".to_owned(), after_floor_ckpt),
        (
            "timeout_in_interval".to_owned(),
            lower_toml(
                "device_timeout_in_interval.toml",
                &single_qp_toml(0, 3_000, 10_000, 1_000, 5_000),
            ),
        ),
        (
            "timeout_eq_floor_self".to_owned(),
            lower_toml(
                "device_timeout_eq_floor_self.toml",
                &single_qp_toml(0, 3_000, 10_000, 1_000, 10_000),
            ),
        ),
        (
            "timeout_eq_floor_pre".to_owned(),
            lower_toml(
                "device_timeout_eq_floor_pre.toml",
                &single_qp_toml(10_000, 4_000, 8_000, 2_000, 16_000),
            ),
        ),
        ("pause_overlap".to_owned(), pause_overlap_image()),
        (
            "still_window_bound_checkpoint".to_owned(),
            still_window_bound_checkpoint(),
        ),
    ];
    images.extend(due_guard_images());
    images
}

#[cfg(feature = "cuda")]
mod cuda {
    use days_executor::{CudaConfig, ObservationMode, run_cuda_with_observations};

    use super::{pacing_floor_images, scalar};

    #[test]
    fn cuda_pacing_floor_fixtures_match_scalar() {
        for (name, image) in pacing_floor_images() {
            for mode in [ObservationMode::Full, ObservationMode::Summary] {
                let expected = scalar(&image, None, mode);
                for (streams_enabled, round_threads_per_block) in [(true, 256), (false, 32)] {
                    let actual = run_cuda_with_observations(
                        &image,
                        None,
                        CudaConfig {
                            streams_enabled,
                            round_threads_per_block,
                            ..CudaConfig::default()
                        },
                        mode,
                    )
                    .unwrap_or_else(|error| {
                        panic!("{name} {mode:?} streams={streams_enabled}: {error}")
                    });
                    assert!(
                        actual.result == expected,
                        "{name} {mode:?} streams={streams_enabled} \
                         threads={round_threads_per_block}: CUDA differs from Scalar"
                    );
                }
            }
        }
    }
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
mod metal {
    use days_executor::{MetalConfig, ObservationMode, run_metal_with_observations};

    use super::{pacing_floor_images, scalar};

    #[test]
    fn metal_pacing_floor_fixtures_match_scalar() {
        for (name, image) in pacing_floor_images() {
            for mode in [ObservationMode::Full, ObservationMode::Summary] {
                let expected = scalar(&image, None, mode);
                for (streams_enabled, round_threads_per_threadgroup) in [(true, 256), (false, 32)] {
                    let actual = run_metal_with_observations(
                        &image,
                        None,
                        MetalConfig {
                            streams_enabled,
                            round_threads_per_threadgroup,
                            ..MetalConfig::default()
                        },
                        mode,
                    )
                    .unwrap_or_else(|error| {
                        panic!("{name} {mode:?} streams={streams_enabled}: {error}")
                    });
                    assert!(
                        actual.result == expected,
                        "{name} {mode:?} streams={streams_enabled} \
                         threads={round_threads_per_threadgroup}: Metal differs from Scalar"
                    );
                }
            }
        }
    }
}
