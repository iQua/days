//! Device DCQCN controllers on RoCE queue pairs must reproduce Scalar's complete state.
//! Resume with marked ACKs in flight and rate changes pending, including feedback
//! coincident with a controller timer under PFC.

#![cfg(any(
    feature = "cuda",
    feature = "cuda-planner-test",
    all(feature = "metal", target_vendor = "apple")
))]

use std::path::PathBuf;

use days::scenario::compile_config;
use days_executor::{
    FlowGeneratorKind, ObservationMode, PacketDescriptor, PacketKind, RunResult, SimulationImage,
    run_scalar_with_observations,
};

fn lower(name: &str) -> SimulationImage {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("configs")
        .join(name);
    compile_config(&path).unwrap_or_else(|error| panic!("{} must lower: {error}", path.display()))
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

fn scalar(image: &SimulationImage, horizon: Option<u64>) -> RunResult {
    let mut expected = run_scalar_with_observations(image, horizon, ObservationMode::Full)
        .expect("scalar oracle must run");
    assert!(expected.diagnostics.is_some());
    expected.diagnostics = None;
    expected
}

/// Replay the first 4 ms of the long trace from several cuts, including 146 us
/// between the first two congestion echoes. At 3 ms all four controllers in
/// each timer-coincidence fixture are armed.
fn dcqcn_images() -> Vec<(String, SimulationImage)> {
    let one_second = lower("leanguard/dcqcn_active_100k.toml");
    let mut multi = one_second.clone();
    multi.stop_time_ns = 4_000_000;
    let mut images = Vec::new();
    for (name, image, cuts) in [
        (
            "dcqcn_single_flow",
            lower("leanguard/testgen/dcqcn_single_flow.toml"),
            &[600, 1_000, 4_000, 8_000, 25_000, 75_000][..],
        ),
        (
            "dcqcn_multi",
            multi,
            &[146_000, 500_000, 1_000_000, 1_500_000],
        ),
        (
            "dcqcn_mlx_coincident_qp",
            lower("dcqcn_controller/dcqcn_mlx_coincident_qp.toml"),
            &[3_000_000],
        ),
        (
            "dcqcn_mlx_coincident_grid_qp",
            lower("dcqcn_controller/dcqcn_mlx_coincident_grid_qp.toml"),
            &[3_000_000],
        ),
    ] {
        for &horizon in cuts {
            let prefix =
                run_scalar_with_observations(&image, Some(horizon), ObservationMode::Summary)
                    .expect("checkpoint prefix must run");
            images.push((
                format!("{name}@{horizon}"),
                checkpoint_image(&image, &prefix),
            ));
        }
        images.push((name.to_owned(), image));
    }
    images.push(("dcqcn_1s".to_owned(), one_second));
    images
}

#[test]
fn dcqcn_fixtures_exercise_ecn_echoes_and_pending_decreases() {
    let images = dcqcn_images();
    for (name, image) in &images {
        days_executor::validate(image, days_executor::Backend::Scalar)
            .unwrap_or_else(|error| panic!("{name} must validate: {error}"));
        let switch_pfc = image
            .switch_states
            .iter()
            .flat_map(|s| &s.queues)
            .any(|q| q.pfc.is_some());
        assert_eq!(switch_pfc, name.starts_with("dcqcn_mlx_"), "{name}");
    }
    let marked_ack = |p: &PacketDescriptor| matches!(p.kind, PacketKind::RoceAck(a) if a.ce_echo);
    let pending_decrease = |image: &SimulationImage| {
        image
            .host_states
            .iter()
            .flat_map(|host| &host.generators)
            .any(|g| {
                matches!(g.kind, FlowGeneratorKind::Roce(pair)
                if pair.controller.armed && pair.controller.decrease_pending)
            })
    };
    for fixture in [
        "dcqcn_single_flow",
        "dcqcn_multi",
        "dcqcn_mlx_coincident_qp",
        "dcqcn_mlx_coincident_grid_qp",
    ] {
        assert!(
            images.iter().any(|(name, image)| {
                name.starts_with(fixture)
                    && image.initial_packets.iter().any(marked_ack)
                    && pending_decrease(image)
            }),
            "{fixture} must resume with an ECN echo and a pending decrease"
        );
    }
    let (_, multi) = images
        .iter()
        .find(|(name, _)| name == "dcqcn_multi")
        .unwrap();
    let echoes = scalar(multi, None)
        .observed_packets
        .iter()
        .filter(|packet| marked_ack(packet))
        .count();
    // At 4 ms, 384 marked ACKs have reached the senders and two are in flight.
    assert_eq!(echoes, 386, "the multi-hop path must stay feedback-heavy");
}

/// At 6.42 ms, a queue pair in `roce_gbn_lossy` has an armed controller, pacing tick and
/// retransmission timeout. The two timer records force a retry with a one-record fallback
/// heap. The late checkpoint keeps the replay short.
fn armed_queue_pair_checkpoint() -> SimulationImage {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("configs/roce/roce_gbn_lossy.toml");
    let image = compile_config(&path).expect("the lossy queue-pair fixture lowers");
    let prefix = run_scalar_with_observations(&image, Some(6_420_000), ObservationMode::Full)
        .expect("checkpoint prefix must run");
    assert!(
        prefix
            .host_states
            .iter()
            .flat_map(|state| &state.generators)
            .any(|generator| {
                matches!(generator.kind, FlowGeneratorKind::Roce(roce)
                    if roce.controller.armed && roce.pacer_armed && roce.rto_deadline_ns != 0)
            }),
        "the checkpoint has an armed controller beside an armed timeout"
    );
    checkpoint_image(&image, &prefix)
}

/// Queue-pair data, ACKs and timers must have the same capacities in both planner modes.
#[cfg(all(feature = "test", any(feature = "cuda", feature = "cuda-planner-test")))]
#[test]
fn cuda_dcqcn_planner_is_bit_equal_to_legacy_planning() {
    use days_executor::{CudaConfig, assert_cuda_planner_bit_equal_for_testing};
    let mut images = dcqcn_images();
    images.push(("armed queue pair".to_owned(), armed_queue_pair_checkpoint()));
    for (name, image) in images {
        for streams_enabled in [true, false] {
            for observation_mode in [ObservationMode::Summary, ObservationMode::Full] {
                assert_cuda_planner_bit_equal_for_testing(
                    &image,
                    None,
                    CudaConfig {
                        streams_enabled,
                        ..CudaConfig::default()
                    },
                    observation_mode,
                )
                .unwrap_or_else(|error| {
                    panic!("{name} streams={streams_enabled} {observation_mode:?}: {error}")
                });
            }
        }
    }
}

#[cfg(feature = "cuda")]
mod cuda {
    use days_executor::{CudaArena, CudaConfig, ObservationMode, run_cuda_with_observations};

    use super::{armed_queue_pair_checkpoint, dcqcn_images, scalar};

    #[test]
    fn cuda_dcqcn_fixtures_and_checkpoints_match_scalar() {
        for (name, image) in dcqcn_images() {
            let heavy = name == "dcqcn_1s";
            for horizon in [None, Some(image.stop_time_ns / 2)] {
                let expected = scalar(&image, horizon);
                let configs: &[(bool, usize)] = if heavy {
                    &[(true, 256)]
                } else {
                    &[(true, 256), (true, 32), (false, 32)]
                };
                for &(streams_enabled, round_threads_per_block) in configs {
                    let actual = run_cuda_with_observations(
                        &image,
                        horizon,
                        CudaConfig {
                            streams_enabled,
                            round_threads_per_block,
                            ..CudaConfig::default()
                        },
                        ObservationMode::Full,
                    )
                    .unwrap_or_else(|error| {
                        panic!(
                            "{name} horizon={horizon:?} streams={streams_enabled} \
                             threads={round_threads_per_block}: {error}"
                        )
                    });
                    assert_eq!(
                        actual.result, expected,
                        "{name} horizon={horizon:?} streams={streams_enabled} \
                         threads={round_threads_per_block}"
                    );
                }
            }
        }
    }

    /// Growing the fallback heap to accommodate both timers must preserve the full Scalar
    /// result, including the armed controller.
    #[test]
    fn cuda_armed_controller_survives_a_fallback_heap_capacity_retry() {
        let image = armed_queue_pair_checkpoint();
        let expected = scalar(&image, None);
        let run = run_cuda_with_observations(
            &image,
            None,
            CudaConfig {
                max_fel_events_per_lp: Some(1),
                ..CudaConfig::default()
            },
            ObservationMode::Full,
        )
        .expect("the retried run must succeed");
        assert!(
            run.capacity_retry_trace
                .iter()
                .any(|record| record.arena == CudaArena::Fel),
            "the one-record heap must fault and grow: {:?}",
            run.capacity_retry_trace
        );
        assert_eq!(run.result, expected);
    }
}

/// The Metal planner's DCQCN terms agree between the precomputed and legacy capacity modes.
#[cfg(all(feature = "test", feature = "metal", target_vendor = "apple"))]
#[test]
fn metal_dcqcn_planner_is_bit_equal_to_legacy_planning() {
    use days_executor::{MetalConfig, assert_metal_planner_bit_equal_for_testing};
    let mut images = dcqcn_images();
    images.push(("armed queue pair".to_owned(), armed_queue_pair_checkpoint()));
    for (name, image) in images {
        for streams_enabled in [true, false] {
            for observation_mode in [ObservationMode::Summary, ObservationMode::Full] {
                assert_metal_planner_bit_equal_for_testing(
                    &image,
                    None,
                    MetalConfig {
                        streams_enabled,
                        ..MetalConfig::default()
                    },
                    observation_mode,
                )
                .unwrap_or_else(|error| {
                    panic!("{name} streams={streams_enabled} {observation_mode:?}: {error}")
                });
            }
        }
    }
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
mod metal {
    use days_executor::{MetalArena, MetalConfig, ObservationMode, run_metal_with_observations};

    use super::{armed_queue_pair_checkpoint, dcqcn_images, scalar};

    #[test]
    fn metal_dcqcn_fixtures_and_checkpoints_match_scalar() {
        for (name, image) in dcqcn_images() {
            let heavy = name == "dcqcn_1s";
            for horizon in [None, Some(image.stop_time_ns / 2)] {
                let expected = scalar(&image, horizon);
                let configs: &[(bool, usize)] = if heavy {
                    &[(true, 256)]
                } else {
                    &[(true, 256), (true, 32), (false, 32)]
                };
                for &(streams_enabled, round_threads_per_threadgroup) in configs {
                    let actual = run_metal_with_observations(
                        &image,
                        horizon,
                        MetalConfig {
                            streams_enabled,
                            round_threads_per_threadgroup,
                            ..MetalConfig::default()
                        },
                        ObservationMode::Full,
                    )
                    .unwrap_or_else(|error| {
                        panic!(
                            "{name} horizon={horizon:?} streams={streams_enabled} \
                             threads={round_threads_per_threadgroup}: {error}"
                        )
                    });
                    assert_eq!(
                        actual.result, expected,
                        "{name} horizon={horizon:?} streams={streams_enabled} \
                         threads={round_threads_per_threadgroup}"
                    );
                }
            }
        }
    }

    /// The Metal twin of the CUDA fallback-heap retry test.
    #[test]
    fn metal_armed_controller_survives_a_fallback_heap_capacity_retry() {
        let image = armed_queue_pair_checkpoint();
        let expected = scalar(&image, None);
        let run = run_metal_with_observations(
            &image,
            None,
            MetalConfig {
                max_fel_events_per_lp: Some(1),
                ..MetalConfig::default()
            },
            ObservationMode::Full,
        )
        .expect("the retried run must succeed");
        assert!(
            run.capacity_retry_trace
                .iter()
                .any(|record| record.arena == MetalArena::Fel),
            "the one-record heap must fault and grow: {:?}",
            run.capacity_retry_trace
        );
        assert_eq!(run.result, expected);
    }
}
