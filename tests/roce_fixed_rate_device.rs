//! Fixed-rate RoCE queue pairs ignore ECN feedback at the sender. Their receivers still
//! echo congestion marks, and loss recovery still runs when the timeout is enabled.
//!
//! Compare Metal and CUDA with Scalar at the midpoint and stop time of the `configs/roce_fixed_rate/`
//! fixtures and their checkpoints. Check both full and summary observations, excluding
//! Scalar's transition diagnostics because the devices omit them.

#![cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]

use std::path::PathBuf;

use days::scenario::compile_config;
use days_executor::{
    FlowGeneratorKind, ObservationMode, RoceCongestionControl, RunResult, SimulationImage,
    run_scalar_with_observations,
};

const FIXTURES: &[&str] = &[
    "roce_fixed_rate_marked.toml",
    "roce_fixed_rate_unmarked.toml",
    "roce_fixed_rate_mixed.toml",
    "roce_fixed_rate_gbn_lossy.toml",
    "roce_fixed_rate_ring_lossless.toml",
];

fn lower(name: &str) -> SimulationImage {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("configs/roce_fixed_rate")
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

fn scalar(image: &SimulationImage, horizon: Option<u64>, mode: ObservationMode) -> RunResult {
    let mut expected =
        run_scalar_with_observations(image, horizon, mode).expect("scalar oracle must run");
    expected.diagnostics = None;
    expected
}

/// Include checkpoints of the marked, mixed and lossy fixtures at 0.6 and 1.4 ms to exercise
/// pending timeouts, armed and parked pacers and ECN feedback in flight.
fn images() -> Vec<(String, SimulationImage)> {
    let mut images = FIXTURES
        .iter()
        .map(|name| (name.trim_end_matches(".toml").to_owned(), lower(name)))
        .collect::<Vec<_>>();
    for name in [
        "roce_fixed_rate_marked.toml",
        "roce_fixed_rate_mixed.toml",
        "roce_fixed_rate_gbn_lossy.toml",
    ] {
        let image = lower(name);
        for horizon in [600_000, 1_400_000] {
            let prefix = run_scalar_with_observations(&image, Some(horizon), ObservationMode::Full)
                .expect("checkpoint prefix must run");
            images.push((
                format!("{}@{horizon}", name.trim_end_matches(".toml")),
                checkpoint_image(&image, &prefix),
            ));
        }
    }
    images
}

/// Every image contains a fixed-rate pair and at least one image carries a CE-echoing ACK.
#[test]
fn images_hold_nocc_pairs_and_echoes_in_flight() {
    let images = images();
    for (name, image) in &images {
        assert!(
            image
                .host_states
                .iter()
                .flat_map(|state| &state.generators)
                .any(
                    |generator| matches!(generator.kind, FlowGeneratorKind::Roce(roce)
                    if roce.congestion_control == RoceCongestionControl::None)
                ),
            "{name}: no pair without congestion control"
        );
    }
    let echo_in_flight = images.iter().any(|(_, image)| {
        image.initial_packets.iter().any(|packet| {
            matches!(packet.kind, days_executor::PacketKind::RoceAck(header) if header.ce_echo)
        })
    });
    assert!(
        echo_in_flight,
        "some checkpoint must carry a CE-echoing ACK"
    );
}

const MODES: [ObservationMode; 2] = [ObservationMode::Full, ObservationMode::Summary];

#[cfg(feature = "cuda")]
mod cuda {
    use days_executor::{CudaConfig, run_cuda_with_observations};

    use super::{MODES, images, scalar};

    #[test]
    fn cuda_nocc_fixtures_and_checkpoints_match_scalar() {
        for (name, image) in images() {
            for horizon in [None, Some(image.stop_time_ns / 2)] {
                for mode in MODES {
                    let expected = scalar(&image, horizon, mode);
                    for (streams_enabled, round_threads_per_block) in [(true, 256), (false, 32)] {
                        let actual = run_cuda_with_observations(
                            &image,
                            horizon,
                            CudaConfig {
                                streams_enabled,
                                round_threads_per_block,
                                ..CudaConfig::default()
                            },
                            mode,
                        )
                        .unwrap_or_else(|error| {
                            panic!("{name} horizon={horizon:?} {mode:?} streams={streams_enabled}: {error}")
                        });
                        assert!(
                            actual.result == expected,
                            "{name} horizon={horizon:?} {mode:?} streams={streams_enabled} \
                             threads={round_threads_per_block}: CUDA differs from Scalar"
                        );
                    }
                }
            }
        }
    }
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
mod metal {
    use days_executor::{MetalConfig, run_metal_with_observations};

    use super::{MODES, images, scalar};

    #[test]
    fn metal_nocc_fixtures_and_checkpoints_match_scalar() {
        for (name, image) in images() {
            for horizon in [None, Some(image.stop_time_ns / 2)] {
                for mode in MODES {
                    let expected = scalar(&image, horizon, mode);
                    for (streams_enabled, round_threads_per_threadgroup) in
                        [(true, 256), (false, 32)]
                    {
                        let actual = run_metal_with_observations(
                            &image,
                            horizon,
                            MetalConfig {
                                streams_enabled,
                                round_threads_per_threadgroup,
                                ..MetalConfig::default()
                            },
                            mode,
                        )
                        .unwrap_or_else(|error| {
                            panic!("{name} horizon={horizon:?} {mode:?} streams={streams_enabled}: {error}")
                        });
                        assert!(
                            actual.result == expected,
                            "{name} horizon={horizon:?} {mode:?} streams={streams_enabled} \
                             threads={round_threads_per_threadgroup}: Metal differs from Scalar"
                        );
                    }
                }
            }
        }
    }
}
