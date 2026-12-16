//! Each run selects the plain or mechanisms round kernel from the image.
//!
//! The DCQCN and PFC fixtures and their checkpoints require mechanisms. Forcing the plain
//! kernel on these images must return `MechanismsKernelRequired` before launch, even after
//! a generator finishes. The benchmarks and plain scheduler images select the plain kernel.
//! Forcing mechanisms on a plain scheduler image must preserve the Scalar result.

#![cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]

use std::fs;
use std::path::PathBuf;

use days::scenario::compile_config;
use days_executor::{
    Backend, GeneratorStatus, ObservationMode, RoundKernel, RunResult, SimulationImage,
    run_scalar_with_observations, validate,
};

const MECHANISM_FIXTURES: [&str; 9] = [
    "dcqcn/dcqcn_10s_zero_xoff.toml",
    "dcqcn/dcqcn_1s_zero_xoff.toml",
    "dcqcn/dcqcn_2s_zero_xoff.toml",
    "dcqcn/dcqcn_multi_zero_xoff.toml",
    "dcqcn/dcqcn_simple_zero_xoff.toml",
    "dcqcn/dcqcn_single_flow_pfc.toml",
    "dcqcn/dcqcn_single_flow.toml",
    "dcqcn/leanguard_dcqcn_zero_xoff.toml",
    "pfc/leanguard_pfc_executable.toml",
];

/// TCP, constant-rate and lookahead benchmarks that require no optional mechanisms.
const PLAIN_CELLS: [&str; 6] = [
    "configs/benchmarks/evaluation/tcp_reno_wide_k32_q200.toml",
    "configs/benchmarks/evaluation/cbr_k32_load_01.toml",
    "configs/benchmarks/evaluation/cbr_k32_load_10.toml",
    "configs/benchmarks/evaluation/cbr_k32_load_30.toml",
    "configs/benchmarks/evaluation/cbr_k32_load_60.toml",
    "configs/benchmarks/lookahead/tcp_closed_frontier_k32.toml",
];

const DISCIPLINES: [&str; 4] = ["FIFO", "SP", "DRR", "WRR"];

fn lower(relative: &str) -> SimulationImage {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(relative);
    compile_config(&path).unwrap_or_else(|error| panic!("{} must lower: {error}", path.display()))
}

fn fixture(name: &str) -> SimulationImage {
    lower(&format!("configs/{name}"))
}

/// A three-source incast under `discipline`, without PFC or DCQCN: every scheduler path whose PFC
/// branch the plain build compiles out (DRR and WRR class scans, SP) runs.
fn scheduler_image(discipline: &str) -> SimulationImage {
    let directory = tempfile::TempDir::new().expect("temporary directory");
    let path = directory.path().join("plain_incast.toml");
    let flow = |source: u32, priority: u8, size: u64, delay: &str| {
        format!(
            r#"
[[flow]]
flow_type = "PacketDistribution"
priority = {priority}
graph = [[{source}, 3]]

[flow.traffic]
initial_delay = {delay}
size = {size}
arr_dist = {{ type = "Uniform", low = 0.000001, high = 0.000001 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}
"#
        )
    };
    let config = format!(
        r#"
seed = 14
edges = [[0, 2], [1, 2], [2, 3]]
hosts = [0, 1, 2, 3]
duration = 0.001

[switch]
port_rate = 1_000_000_000
capacity = 40
weights = [3, 1, 2]
priorities = [3, 2, 1]
discipline = "{discipline}"
drop = "TailDrop"
{}{}{}{}"#,
        flow(0, 3, 100_000, "0.0"),
        flow(1, 1, 100_000, "0.000002"),
        flow(0, 0, 60_000, "0.000001"),
        flow(2, 3, 60_000, "0.000003"),
    );
    fs::write(&path, config).expect("scenario must be written");
    compile_config(&path).unwrap_or_else(|error| panic!("{discipline} incast must lower: {error}"))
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

/// The Scalar oracle's result, for the device tests that run only under the test hooks.
#[cfg(any(
    all(feature = "metal-test-hooks", target_vendor = "apple"),
    feature = "cuda-test-hooks"
))]
fn scalar(image: &SimulationImage, horizon: Option<u64>) -> RunResult {
    let mut expected = run_scalar_with_observations(image, horizon, ObservationMode::Full)
        .expect("scalar oracle must run");
    expected.diagnostics = None;
    expected
}

/// Removing the PFC link section isolates the plain-kernel check for DCQCN generator rows
/// and receiver markers. The plan must still be refused without a PFC region.
fn without_pfc(name: &str) -> Option<SimulationImage> {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("configs")
        .join(name);
    let source = fs::read_to_string(&path).expect("fixture must be readable");
    let mut kept = Vec::new();
    let mut in_pfc_table = false;
    let mut had_pfc = false;
    for line in source.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with('[') {
            in_pfc_table = trimmed == "[link.pfc]";
        }
        if in_pfc_table || trimmed == r#"mode = "Pfc""# {
            had_pfc = true;
            continue;
        }
        kept.push(line);
    }
    if !had_pfc {
        return None;
    }
    let directory = tempfile::TempDir::new().expect("temporary directory");
    let stripped = directory.path().join(path.file_name().unwrap());
    fs::write(&stripped, kept.join("\n")).expect("scenario must be written");
    let image = compile_config(&stripped)
        .unwrap_or_else(|error| panic!("{name} without PFC must lower: {error}"));
    assert!(!image_has_pfc_state(&image), "{name}");
    validate(&image, Backend::Scalar)
        .unwrap_or_else(|error| panic!("{name} without PFC must validate: {error}"));
    Some(image)
}

/// Include the nine DCQCN and PFC fixtures and a stripped variant of each DCQCN fixture
/// that declares PFC.
fn fail_closed_fixtures() -> Vec<(String, SimulationImage)> {
    let mut images = Vec::new();
    for name in MECHANISM_FIXTURES {
        let image = fixture(name);
        if name.starts_with("dcqcn/") {
            if let Some(stripped) = without_pfc(name) {
                images.push((format!("{name} without PFC"), stripped));
            }
        }
        images.push((name.to_owned(), image));
    }
    images
}

#[test]
fn dcqcn_only_variants_exercise_the_plan_check_without_a_pfc_region() {
    let dcqcn_only = fail_closed_fixtures()
        .into_iter()
        .filter(|(_, image)| !image_has_pfc_state(image))
        .map(|(name, _)| name)
        .collect::<Vec<_>>();
    // dcqcn_single_flow has no PFC state; each of the seven DCQCN fixtures with PFC contributes a variant.
    assert_eq!(dcqcn_only.len(), 8, "{dcqcn_only:?}");
}

fn image_has_pfc_state(image: &SimulationImage) -> bool {
    image
        .switch_states
        .iter()
        .flat_map(|state| &state.queues)
        .any(|queue| queue.pfc.is_some())
}

/// Each DCQCN and PFC fixture and each stripped variant contributes its initial image and
/// seven Scalar checkpoints spaced one eighth of the run apart.
fn mechanism_images() -> Vec<(String, SimulationImage)> {
    let mut images = Vec::new();
    for (name, image) in fail_closed_fixtures() {
        for step in 1..8 {
            let horizon = image.stop_time_ns / 8 * step;
            let prefix = run_scalar_with_observations(&image, Some(horizon), ObservationMode::Full)
                .expect("checkpoint prefix must run");
            images.push((
                format!("{name}@{horizon}"),
                checkpoint_image(&image, &prefix),
            ));
        }
        images.push((name, image));
    }
    images
}

#[test]
fn every_dcqcn_pfc_fixture_and_checkpoint_selects_the_mechanisms_round_kernel() {
    for (name, image) in mechanism_images() {
        assert_eq!(
            RoundKernel::for_image(&image),
            RoundKernel::Mechanisms,
            "{name}"
        );
    }
}

#[test]
fn evaluation_cells_and_plain_scheduler_images_select_the_plain_round_kernel() {
    for relative in PLAIN_CELLS {
        assert_eq!(
            RoundKernel::for_image(&lower(relative)),
            RoundKernel::Plain,
            "{relative}"
        );
    }
    let wfq = scheduler_image("WFQ");
    for device in [Backend::Metal, Backend::Cuda] {
        let error = validate(&wfq, device).unwrap_err();
        assert!(
            error
                .to_string()
                .contains("WFQ requires exact unbounded arithmetic"),
            "{error}"
        );
    }
    for discipline in DISCIPLINES {
        assert_eq!(
            RoundKernel::for_image(&scheduler_image(discipline)),
            RoundKernel::Plain,
            "{discipline}"
        );
    }
}

/// A notification point can still receive CE-marked data and emit a CNP after the last
/// pacing tick. The checkpoint retains the receiver state, so kernel selection must keep
/// DCQCN enabled even when no generator timer remains.
#[test]
fn dcqcn_tail_checkpoints_select_the_mechanisms_round_kernel() {
    for (fixture_name, image) in [
        ("dcqcn_single_flow", fixture("dcqcn/dcqcn_single_flow.toml")),
        ("dcqcn_single_flow bottleneck", single_flow_bottleneck(None)),
    ] {
        let tails = dcqcn_checkpoints(&image, CheckpointPhase::GeneratorFinished);
        assert!(
            !tails.is_empty(),
            "{fixture_name} must have a finished-generator tail"
        );
        for (horizon, tail) in &tails {
            assert_eq!(
                RoundKernel::for_image(tail),
                RoundKernel::Mechanisms,
                "{fixture_name}@{horizon}"
            );
        }
    }
}

/// A receiver can also emit a CNP between pacing ticks. Sample the lengthened bottleneck
/// at packet arrivals and 1 ns before them while the generator is `Scheduled` and data is
/// in flight.
#[test]
fn active_dcqcn_generator_checkpoints_select_the_mechanisms_round_kernel() {
    let image = single_flow_bottleneck(Some("size = 200_000"));
    let active = dcqcn_checkpoints(&image, CheckpointPhase::GeneratorActive);
    // The variant keeps its generator active across most of its arrivals.
    assert!(
        active.len() >= 100,
        "only {} active-generator checkpoints",
        active.len()
    );
    for (horizon, checkpoint) in &active {
        assert_eq!(
            RoundKernel::for_image(checkpoint),
            RoundKernel::Mechanisms,
            "@{horizon}"
        );
    }
}

/// `dcqcn_single_flow` behind a 1 Gbps bottleneck with a one-packet (1,000 B) ECN step: CE-marked data keeps
/// arriving at the notification point, between the 10 Gbps generator's ticks and after it
/// finishes. `flow_size` replaces the flow's 20,000 B `size` line, to lengthen the active phase.
fn single_flow_bottleneck(flow_size: Option<&str>) -> SimulationImage {
    let path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("configs/dcqcn/dcqcn_single_flow.toml");
    let source = fs::read_to_string(&path).expect("fixture must be readable");
    let mut variant = source
        .replace("port_rate = 100_000_000_000", "port_rate = 1_000_000_000")
        .replace("capacity = 1\n", "capacity = 100\n")
        .replace(
            "ecn_capacity_bytes = 1_000\n",
            "ecn_capacity_bytes = 100_000\n",
        );
    if let Some(size) = flow_size {
        assert!(variant.contains("size = 20_000"));
        variant = variant.replace("size = 20_000", size);
    }
    assert_ne!(variant, source, "the variant must change the fixture");
    let directory = tempfile::TempDir::new().expect("temporary directory");
    let stripped = directory.path().join("single_flow_bottleneck.toml");
    fs::write(&stripped, variant).expect("scenario must be written");
    compile_config(&stripped).unwrap_or_else(|error| panic!("the variant must lower: {error}"))
}

/// Which DCQCN checkpoints [`dcqcn_checkpoints`] keeps.
#[derive(Clone, Copy, PartialEq, Eq)]
enum CheckpointPhase {
    /// A DCQCN generator is still `Scheduled`: windows between its pacing ticks.
    GeneratorActive,
    /// No generator has a pacing timer left: windows after its last tick.
    GeneratorFinished,
}

/// Checkpoints of `image` taken at each packet arrival of its Scalar run (and, for the active
/// phase, 1 ns before it), keeping those in `phase` with DCQCN data still in flight.
fn dcqcn_checkpoints(
    image: &SimulationImage,
    phase: CheckpointPhase,
) -> Vec<(u64, SimulationImage)> {
    let full = run_scalar_with_observations(image, None, ObservationMode::Full)
        .expect("scalar oracle must run");
    let mut horizons = full
        .arrivals
        .iter()
        .flat_map(|arrival| match phase {
            CheckpointPhase::GeneratorActive => {
                vec![arrival.time_ns.saturating_sub(1), arrival.time_ns]
            }
            CheckpointPhase::GeneratorFinished => vec![arrival.time_ns],
        })
        .collect::<Vec<_>>();
    horizons.sort_unstable();
    horizons.dedup();
    horizons
        .into_iter()
        .filter_map(|horizon| {
            let prefix = run_scalar_with_observations(image, Some(horizon), ObservationMode::Full)
                .expect("checkpoint prefix must run");
            let mut statuses = prefix
                .host_states
                .iter()
                .flat_map(|state| &state.generators)
                .map(|generator| generator.next_emission.status);
            let in_phase = match phase {
                CheckpointPhase::GeneratorActive => {
                    statuses.any(|status| status == GeneratorStatus::Scheduled)
                }
                CheckpointPhase::GeneratorFinished => statuses.all(|status| {
                    !matches!(
                        status,
                        GeneratorStatus::Scheduled | GeneratorStatus::Blocked
                    )
                }),
            };
            let data_in_flight = prefix
                .resident_packets
                .iter()
                .any(|packet| packet.kind.is_data());
            if in_phase && data_in_flight {
                Some((horizon, checkpoint_image(image, &prefix)))
            } else {
                None
            }
        })
        .collect()
}

/// Extend the DCQCN and PFC images and checkpoints with the finished-generator tails of
/// `dcqcn_single_flow` and its bottleneck variant, plus 104 active-generator checkpoints of the
/// lengthened bottleneck. The host must refuse every forced plain launch in this set.
#[cfg(any(
    all(feature = "metal-test-hooks", target_vendor = "apple"),
    feature = "cuda-test-hooks"
))]
fn refused_images() -> Vec<(String, SimulationImage)> {
    let mut images = mechanism_images();
    for (name, image) in [
        ("dcqcn_single_flow", fixture("dcqcn/dcqcn_single_flow.toml")),
        ("dcqcn_single_flow bottleneck", single_flow_bottleneck(None)),
    ] {
        for (horizon, tail) in dcqcn_checkpoints(&image, CheckpointPhase::GeneratorFinished) {
            images.push((format!("{name} tail@{horizon}"), tail));
        }
    }
    let lengthened = single_flow_bottleneck(Some("size = 200_000"));
    let active = dcqcn_checkpoints(&lengthened, CheckpointPhase::GeneratorActive);
    assert_eq!(
        active.len(),
        104,
        "the active-generator checkpoint set (P16 Mellanox form)"
    );
    for (horizon, checkpoint) in active {
        images.push((
            format!("dcqcn_single_flow lengthened active@{horizon}"),
            checkpoint,
        ));
    }
    images
}

#[cfg(all(feature = "metal-test-hooks", target_vendor = "apple"))]
mod metal {
    use days_executor::{
        MetalConfig, MetalError, ObservationMode, RoundKernel, run_metal_with_observations,
    };

    use super::{DISCIPLINES, refused_images, scalar, scheduler_image};

    fn forced(round_kernel: RoundKernel, round_threads_per_threadgroup: usize) -> MetalConfig {
        MetalConfig {
            round_threads_per_threadgroup,
            round_kernel_override: Some(round_kernel),
            ..MetalConfig::default()
        }
    }

    /// The host refuses the plain kernel on every image with DCQCN or PFC state, before launch:
    /// the plain kernel carries no device-side stop, so `MechanismsKernelRequired` can only come
    /// from the host's check of the encoded plan before upload.
    #[test]
    fn metal_plain_round_kernel_is_refused_before_launch_on_every_mechanism_image() {
        for (name, image) in refused_images() {
            match run_metal_with_observations(
                &image,
                None,
                forced(RoundKernel::Plain, 32),
                ObservationMode::Full,
            ) {
                Err(MetalError::MechanismsKernelRequired { .. }) => {}
                other => panic!("{name}: expected a refusal, got {other:?}"),
            }
        }
    }

    #[test]
    fn metal_mechanisms_round_kernel_reproduces_plain_images() {
        for discipline in DISCIPLINES {
            let image = scheduler_image(discipline);
            let expected = scalar(&image, None);
            for round_threads in [32, 256] {
                let selected = run_metal_with_observations(
                    &image,
                    None,
                    MetalConfig {
                        round_threads_per_threadgroup: round_threads,
                        ..MetalConfig::default()
                    },
                    ObservationMode::Full,
                )
                .unwrap_or_else(|error| panic!("{discipline}: {error}"));
                assert_eq!(selected.round_kernel, RoundKernel::Plain);
                assert_eq!(selected.result, expected, "{discipline} plain");
                let mechanisms = run_metal_with_observations(
                    &image,
                    None,
                    forced(RoundKernel::Mechanisms, round_threads),
                    ObservationMode::Full,
                )
                .unwrap_or_else(|error| panic!("{discipline}: {error}"));
                assert_eq!(mechanisms.round_kernel, RoundKernel::Mechanisms);
                assert_eq!(mechanisms.result, expected, "{discipline} mechanisms");
            }
        }
    }
}

#[cfg(feature = "cuda-test-hooks")]
mod cuda {
    use days_executor::{
        CudaConfig, CudaError, CudaExecutor, ObservationMode, RoundKernel,
        run_cuda_with_observations,
    };

    use super::{DISCIPLINES, fixture, lower, refused_images, scalar, scheduler_image};

    const TRACKED_MERGE: &str = "days_exchange_merge_tracked";

    /// The default attempt DAG, then the readback gather and the alternate merge entry.
    fn module_kernels(round: &'static str) -> Vec<&'static str> {
        vec![
            "days_horizon_sweep",
            "days_horizon",
            "days_round_reset",
            "days_round_prepare",
            round,
            "days_round_control_sweep",
            "days_round_control",
            "days_exchange_prefix",
            "days_exchange_scatter",
            "days_exchange_merge",
            "days_round_finalize_sweep",
            "days_round_finalize",
            "days_compact_gather",
            TRACKED_MERGE,
        ]
    }

    /// Each CUDA module contains one round kernel and all shared kernels. A run launches
    /// kernels only from its selected module. The mixed-array probe loads the other module
    /// itself. Streams write directly into rings and skip both staged-exchange kernels.
    #[test]
    fn cuda_each_run_launches_one_complete_round_module() {
        let executor = CudaExecutor::on_device(0).expect("CUDA device 0");
        let plain = module_kernels("days_round");
        let mechanisms = module_kernels("days_round_mechanisms");
        assert_eq!(
            executor.round_module_kernels_for_testing(RoundKernel::Plain),
            plain,
            "the plain module holds the complete DAG and its alternate merge"
        );
        let mut held = executor.round_module_kernels_for_testing(RoundKernel::Mechanisms);
        // The probe lists the attempt kernels in DAG order with the plain round kernel's slot
        // first; put the mechanisms round kernel back in its slot for the comparison.
        if let Some(position) = held
            .iter()
            .position(|name| *name == "days_round_mechanisms")
        {
            let name = held.remove(position);
            held.insert(4, name);
        }
        assert_eq!(
            held, mechanisms,
            "the mechanisms module holds exactly its kernels"
        );

        // The record identifies each launched handle, not the selection: an attempt array that
        // borrows slots from the other module, as a mixed-module regression would, is recorded as
        // exactly that.
        for build in [RoundKernel::Plain, RoundKernel::Mechanisms] {
            let other = match build {
                RoundKernel::Plain => RoundKernel::Mechanisms,
                RoundKernel::Mechanisms => RoundKernel::Plain,
            };
            let own = match build {
                RoundKernel::Plain => &plain,
                RoundKernel::Mechanisms => &mechanisms,
            };
            let theirs = match build {
                RoundKernel::Plain => &mechanisms,
                RoundKernel::Mechanisms => &plain,
            };
            for borrowed in [vec![0], vec![4], vec![0, 5, 11]] {
                let expected = (0..12)
                    .map(|index| {
                        if borrowed.contains(&index) {
                            (other, theirs[index])
                        } else {
                            (build, own[index])
                        }
                    })
                    .collect::<Vec<_>>();
                assert_eq!(
                    executor.launch_record_for_testing(build, &borrowed),
                    expected,
                    "{build:?} with slots {borrowed:?} borrowed from the {other:?} module"
                );
            }
        }

        // One-record caps force retries. The record describes the final attempt. Use a queue
        // pair with both a pacing tick and a retransmission timeout to overflow the heap.
        // In `dcqcn_single_flow` the controller updates lazily and only the pacing timer is live.
        let retrying = CudaConfig {
            max_channel_events_per_stream: Some(1),
            max_fel_events_per_lp: Some(1),
            ..CudaConfig::default()
        };
        for (name, image, build, forced_build, config, retries) in [
            (
                "FIFO incast",
                scheduler_image("FIFO"),
                RoundKernel::Plain,
                None,
                CudaConfig::default(),
                false,
            ),
            (
                "dcqcn_single_flow",
                fixture("dcqcn/dcqcn_single_flow.toml"),
                RoundKernel::Mechanisms,
                None,
                CudaConfig::default(),
                false,
            ),
            (
                "FIFO incast forced onto mechanisms",
                scheduler_image("FIFO"),
                RoundKernel::Mechanisms,
                Some(RoundKernel::Mechanisms),
                CudaConfig::default(),
                false,
            ),
            (
                "FIFO incast after capacity retries",
                scheduler_image("FIFO"),
                RoundKernel::Plain,
                None,
                retrying,
                true,
            ),
            (
                "roce_timeout after capacity retries",
                lower("configs/roce/roce_timeout.toml"),
                RoundKernel::Mechanisms,
                None,
                retrying,
                true,
            ),
        ] {
            let run = run_cuda_with_observations(
                &image,
                None,
                CudaConfig {
                    round_kernel_override: forced_build,
                    ..config
                },
                ObservationMode::Full,
            )
            .unwrap_or_else(|error| panic!("{name}: {error}"));
            assert_eq!(run.round_kernel, build, "{name}");
            if retries {
                assert!(
                    !run.capacity_retry_trace.is_empty(),
                    "{name}: the capped run must retry capacity"
                );
            }
            let expected = match build {
                RoundKernel::Plain => &plain,
                RoundKernel::Mechanisms => &mechanisms,
            };
            // Readback observes the final attempt, including any floors learned during retries.
            let tracked = days_executor::channel_high_water_words_read_for_testing() != 0;
            assert_eq!(
                run.launched_kernels,
                expected
                    .iter()
                    .copied()
                    .filter_map(|kernel| match kernel {
                        "days_exchange_prefix" | "days_exchange_scatter" | TRACKED_MERGE => None,
                        "days_exchange_merge" if tracked => Some((build, TRACKED_MERGE)),
                        _ => Some((build, kernel)),
                    })
                    .collect::<Vec<_>>(),
                "{name}: every launched kernel comes from the {build:?} module"
            );
        }
    }

    /// Exactly one round module may be loaded in the context at graph capture, including
    /// after capacity retries or a previous run with a different round kernel.
    #[test]
    fn cuda_each_run_captures_its_graph_with_one_round_module_loaded() {
        let executor = CudaExecutor::on_device(0).expect("CUDA device 0");
        // One-record caps force capacity retries: the module is held across every attempt, and
        // the count is the final attempt's.
        let retrying = CudaConfig {
            max_channel_events_per_stream: Some(1),
            max_fel_events_per_lp: Some(1),
            ..CudaConfig::default()
        };
        // Both orders of consecutive builds on one executor: a module left loaded by the previous
        // run would be counted by the next.
        for (name, image, build, config, retries) in [
            (
                "FIFO incast",
                scheduler_image("FIFO"),
                RoundKernel::Plain,
                CudaConfig::default(),
                false,
            ),
            (
                "dcqcn_single_flow",
                fixture("dcqcn/dcqcn_single_flow.toml"),
                RoundKernel::Mechanisms,
                CudaConfig::default(),
                false,
            ),
            (
                "FIFO incast forced onto mechanisms",
                scheduler_image("FIFO"),
                RoundKernel::Mechanisms,
                forced(RoundKernel::Mechanisms, 256),
                false,
            ),
            (
                "FIFO incast after capacity retries",
                scheduler_image("FIFO"),
                RoundKernel::Plain,
                retrying,
                true,
            ),
            (
                "roce_timeout after capacity retries",
                lower("configs/roce/roce_timeout.toml"),
                RoundKernel::Mechanisms,
                retrying,
                true,
            ),
        ] {
            let run = executor
                .run_with_observations(&image, None, config, ObservationMode::Full)
                .unwrap_or_else(|error| panic!("{name}: {error}"));
            assert_eq!(run.round_kernel, build, "{name}");
            if retries {
                assert!(
                    !run.capacity_retry_trace.is_empty(),
                    "{name}: the capped run must retry capacity"
                );
            }
            assert_eq!(
                run.round_modules_at_capture, 1,
                "{name}: only the {build:?} module is loaded while the run captures its graph"
            );
            // The warm start plans the converged capacity at once; it owns one module too.
            let warm = executor
                .run_with_observations_warm_started(
                    &image,
                    None,
                    config,
                    ObservationMode::Full,
                    &run.capacity_warm_start,
                )
                .unwrap_or_else(|error| panic!("{name} warm-started: {error}"));
            assert_eq!(warm.result, run.result, "{name} warm-started");
            assert_eq!(
                warm.round_modules_at_capture, 1,
                "{name} warm-started: only the {build:?} module is loaded at capture"
            );
        }
    }

    /// Load the module before planning and hold it across retries. Each recorded attempt
    /// plans, allocates buffers, captures the graph and launches it before the final unload.
    /// A capacity refusal during planning can trigger a retry without recording an attempt.
    #[test]
    fn cuda_each_run_loads_its_round_module_before_it_plans() {
        use days_executor::cuda::take_cuda_run_steps_for_testing;
        const ATTEMPT: [&str; 4] = [
            "planned",
            "buffers_allocated",
            "graph_captured",
            "graph_launched",
        ];
        let executor = CudaExecutor::on_device(0).expect("CUDA device 0");
        let retrying = CudaConfig {
            max_channel_events_per_stream: Some(1),
            max_fel_events_per_lp: Some(1),
            ..CudaConfig::default()
        };
        for (name, image, config) in [
            (
                "FIFO incast",
                scheduler_image("FIFO"),
                CudaConfig::default(),
            ),
            (
                "dcqcn_single_flow",
                fixture("dcqcn/dcqcn_single_flow.toml"),
                CudaConfig::default(),
            ),
            (
                "FIFO incast after capacity retries",
                scheduler_image("FIFO"),
                retrying,
            ),
            (
                "roce_timeout after capacity retries",
                lower("configs/roce/roce_timeout.toml"),
                retrying,
            ),
        ] {
            take_cuda_run_steps_for_testing();
            let run = executor
                .run_with_observations(&image, None, config, ObservationMode::Full)
                .unwrap_or_else(|error| panic!("{name}: {error}"));
            let steps = take_cuda_run_steps_for_testing();
            let (Some((&"module_loaded", rest)), Some(&"module_unloaded")) =
                (steps.split_first(), steps.last())
            else {
                panic!("{name}: one module load first and one unload last: {steps:?}");
            };
            let attempts = &rest[..rest.len() - 1];
            assert!(
                !attempts.is_empty()
                    && attempts.len().is_multiple_of(ATTEMPT.len())
                    && attempts
                        .chunks(ATTEMPT.len())
                        .all(|attempt| attempt == ATTEMPT),
                "{name}: every recorded attempt plans, uploads, captures and launches, with the \
                 module held throughout: {steps:?}"
            );
            assert!(
                attempts.len() / ATTEMPT.len() <= run.capacity_retry_trace.len() + 1,
                "{name}: at most one recorded attempt per retry plus the final one: {steps:?}"
            );
        }
    }

    /// Every run on the same executor reports its own module load time, including repeated
    /// runs of the same build. Use `--nocapture` to see the timing records.
    #[test]
    fn cuda_each_run_reports_its_round_module_load_time() {
        let executor = CudaExecutor::on_device(0).expect("CUDA device 0");
        for repeat in 0..3 {
            for (name, image, build) in [
                ("FIFO incast", scheduler_image("FIFO"), RoundKernel::Plain),
                (
                    "dcqcn_single_flow",
                    fixture("dcqcn/dcqcn_single_flow.toml"),
                    RoundKernel::Mechanisms,
                ),
            ] {
                let run = executor
                    .run_with_observations(
                        &image,
                        None,
                        CudaConfig::default(),
                        ObservationMode::Full,
                    )
                    .unwrap_or_else(|error| panic!("{name}: {error}"));
                assert_eq!(run.round_kernel, build, "{name}");
                assert!(run.module_load_ns > 0, "{name}: the run loaded its module");
                println!(
                    "record=p14_round_module_load repeat={repeat} round_kernel={build:?} \
                     module_load_ns={} graph_capture_ns={} retries={}",
                    run.module_load_ns,
                    run.graph_capture_ns,
                    run.capacity_retry_trace.len()
                );
            }
        }
    }

    fn forced(round_kernel: RoundKernel, round_threads_per_block: usize) -> CudaConfig {
        CudaConfig {
            round_threads_per_block,
            round_kernel_override: Some(round_kernel),
            ..CudaConfig::default()
        }
    }

    /// The host refuses the plain kernel on every image with DCQCN or PFC state, before launch:
    /// the plain kernel carries no device-side stop, so `MechanismsKernelRequired` can only come
    /// from the host's check of the encoded plan before upload.
    ///
    /// A refused run still loads its module before planning and unloads it before returning.
    /// It allocates no buffers, captures no graph and launches nothing.
    #[test]
    fn cuda_plain_round_kernel_is_refused_before_launch_on_every_mechanism_image() {
        use days_executor::cuda::take_cuda_run_steps_for_testing;
        for (name, image) in refused_images() {
            take_cuda_run_steps_for_testing();
            match run_cuda_with_observations(
                &image,
                None,
                forced(RoundKernel::Plain, 32),
                ObservationMode::Full,
            ) {
                Err(CudaError::MechanismsKernelRequired { .. }) => {}
                other => panic!("{name}: expected a refusal, got {other:?}"),
            }
            assert_eq!(
                take_cuda_run_steps_for_testing(),
                ["module_loaded", "planned", "module_unloaded"],
                "{name}: a refused run unloads its module and launches nothing"
            );
        }
    }

    #[test]
    fn cuda_mechanisms_round_kernel_reproduces_plain_images() {
        for discipline in DISCIPLINES {
            let image = scheduler_image(discipline);
            let expected = scalar(&image, None);
            for round_threads in [32, 256] {
                let selected = run_cuda_with_observations(
                    &image,
                    None,
                    CudaConfig {
                        round_threads_per_block: round_threads,
                        ..CudaConfig::default()
                    },
                    ObservationMode::Full,
                )
                .unwrap_or_else(|error| panic!("{discipline}: {error}"));
                assert_eq!(selected.round_kernel, RoundKernel::Plain);
                assert_eq!(selected.result, expected, "{discipline} plain");
                let mechanisms = run_cuda_with_observations(
                    &image,
                    None,
                    forced(RoundKernel::Mechanisms, round_threads),
                    ObservationMode::Full,
                )
                .unwrap_or_else(|error| panic!("{discipline}: {error}"));
                assert_eq!(mechanisms.round_kernel, RoundKernel::Mechanisms);
                assert_eq!(mechanisms.result, expected, "{discipline} mechanisms");
            }
        }
    }
}
