//! Host NICs prioritize RoCE ACKs and NACKs. A new control packet goes
//! immediately after the leading run of these packets with keys less than or equal to its own.
//! The senders of RoCE data wait for the card outside the queue, and control packets go first.
//!
//! Checkpoints from a bidirectional pair and an incast exercise queue restoration and senders
//! that wait. Validation also accepts a queue with data ahead of control packets.
//! In that case the leading run is empty, so a new ACK goes to the head.
//!
//! Compare the device results with Scalar at the midpoint and stop time in both full and
//! summary modes, excluding Scalar's transition diagnostics because the devices omit them.

#![cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]

use days::scenario::compile_config;
use days_executor::{
    Backend, ObservationMode, PacketKind, RunResult, SimulationImage, run_scalar_with_observations,
    validate,
};

/// Host 0 acknowledges two DCQCN pairs while its own 4,000-byte packets queue.
fn incast() -> SimulationImage {
    let text = concat!(
        include_str!("../configs/leanguard/testgen/aqm_ecn_step.toml"),
        r#"
[[flow]]
flow_type = "PacketDistribution"
graph = [[0, 1]]

[flow.traffic]
initial_delay = 0.0
size = 20_000
arr_dist = { type = "Uniform", low = 0.000016, high = 0.000016 }
pkt_size_dist = { type = "DiscreteUniform", low = 4000, high = 4000 }
"#
    );
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("incast.toml");
    std::fs::write(&path, text).unwrap();
    compile_config(path).unwrap()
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

/// A control packet waits in a host queue ahead of data: of a packet of the queue that is not one,
/// or of a RoCE sender that waits for the card.
fn control_ahead_of_data(checkpoint: &RunResult) -> bool {
    let control = |payload| {
        checkpoint
            .resident_packets
            .iter()
            .find(|packet| packet.id == payload)
            .is_some_and(|packet| packet.kind.is_roce_control())
    };
    checkpoint.host_states.iter().any(|state| {
        let senders = state.pfc.as_deref().is_some_and(|card| {
            let mut classes = card.waiting.iter();
            classes.any(|class| !class.is_empty())
        });
        let mut queue = state.queue.iter().map(|payload| control(*payload));
        queue.any(|is_control| is_control) && (senders || queue.any(|is_control| !is_control))
    })
}

/// At 105 us host 0 has two ACKs ahead of queued data. Move data to the head so
/// the leading run of ACKs is empty. A tail scan would put the next ACK behind it.
fn data_first_image(image: &SimulationImage) -> SimulationImage {
    let cut = scalar(image, Some(105_000), ObservationMode::Summary);
    let mut moved = checkpoint_image(image, &cut);
    let queue = &mut moved.host_states[0].queue;
    let kind = |id| {
        cut.resident_packets
            .iter()
            .find(|p| p.id == id)
            .unwrap()
            .kind
    };
    assert!(matches!(kind(queue[0]), PacketKind::RoceAck(_)));
    assert!(matches!(kind(queue[1]), PacketKind::RoceAck(_)));
    let data = queue.remove(2).unwrap();
    assert_eq!(kind(data), PacketKind::Data);
    queue.push_front(data);
    validate(&moved, Backend::Scalar).expect("validation accepts the reordered queue");

    let later = scalar(&moved, Some(113_000), ObservationMode::Summary);
    let queue = &later.host_states[0].queue;
    assert_eq!(queue[1], data, "the new ACK precedes the restored data");
    assert!(!moved.host_states[0].queue.contains(&queue[0]));
    assert!(
        later
            .resident_packets
            .iter()
            .any(|packet| packet.id == queue[0] && matches!(packet.kind, PacketKind::RoceAck(_)))
    );
    moved
}

/// For each fixture, include the original and the first two checkpoints on a 500 ns grid
/// with control ahead of data. Add one reordered checkpoint.
fn images() -> Vec<(String, SimulationImage)> {
    let pairs = compile_config("configs/host_priority/roce_ack_first.toml").unwrap();
    let mixed = incast();
    let mut images = vec![(
        "incast@105000-data-first".to_owned(),
        data_first_image(&mixed),
    )];
    for (name, image) in [("roce_ack_first", pairs), ("incast", mixed)] {
        let mut found = 0;
        let mut horizon = 500;
        while found < 2 && horizon < image.stop_time_ns {
            let prefix =
                run_scalar_with_observations(&image, Some(horizon), ObservationMode::Summary)
                    .expect("checkpoint prefix must run");
            if control_ahead_of_data(&prefix) {
                images.push((
                    format!("{name}@{horizon}"),
                    checkpoint_image(&image, &prefix),
                ));
                found += 1;
            }
            horizon += 500;
        }
        assert_eq!(
            found, 2,
            "{name}: a checkpoint holds a control packet ahead of data"
        );
        images.push((name.to_owned(), image));
    }
    images
}

#[test]
fn checkpoints_hold_control_packets_ahead_of_data() {
    let images = images();
    assert_eq!(images.len(), 7);
    assert!(images.iter().any(|(_, image)| {
        image
            .initial_packets
            .iter()
            .any(|packet| matches!(packet.kind, PacketKind::RoceAck(header) if header.ce_echo))
    }));
}

const MODES: [ObservationMode; 2] = [ObservationMode::Full, ObservationMode::Summary];

#[cfg(feature = "cuda")]
mod cuda {
    use days_executor::{CudaConfig, run_cuda_with_observations};

    use super::{MODES, images, scalar};

    #[test]
    fn cuda_ack_first_fixtures_and_checkpoints_match_scalar() {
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
    fn metal_ack_first_fixtures_and_checkpoints_match_scalar() {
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
