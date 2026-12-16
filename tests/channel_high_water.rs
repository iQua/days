//! Channel occupancy peaks on a three-ring FIFO route. A clipped plan publishes
//! observed peaks even without a retry. Restoring enough capacity skips tracking.
#![cfg(all(
    feature = "test",
    any(feature = "cuda", all(feature = "metal", target_vendor = "apple"))
))]

use days_executor::{
    CapacityWarmStart, ChannelStreamCapacityLevel, DeviceCapacityCaps, ObservationMode, RunResult,
    SimulationImage, channel_high_water_words_read_for_testing, run_scalar,
};

fn packet_train(packets: usize) -> SimulationImage {
    let config = format!(
        r#"
seed = 1
duration = 0.001
model_host_attachment = true
edges = [[0, 1]]
hosts = [0, 1]

[switch]
port_rate = 100_000_000_000
capacity = 100
discipline = "FIFO"
drop = "TailDrop"

[link]
propagation_ns = 1000

[[flow]]
flow_type = "PacketDistribution"
graph = [[0, 1]]

[flow.traffic]
initial_delay = 0.0
size = {bytes}
arr_dist = {{ type = "Uniform", low = 0.000000001, high = 0.000000001 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 100, high = 100 }}
"#,
        bytes = packets * 100
    );
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(file.path(), config).unwrap();
    days::scenario::compile_config(file.path()).expect("packet train must lower")
}

struct Outcome {
    result: RunResult,
    retries: usize,
    warm_start: CapacityWarmStart,
    capacities: Vec<ChannelStreamCapacityLevel>,
}

type Run = fn(&SimulationImage, Option<usize>, &CapacityWarmStart) -> Outcome;

fn three_rings(capacity: usize) -> [ChannelStreamCapacityLevel; 1] {
    [ChannelStreamCapacityLevel {
        capacity,
        stream_count: 3,
    }]
}

fn oracle(image: &SimulationImage) -> RunResult {
    let mut result = run_scalar(image, None).unwrap();
    result.diagnostics = None;
    result
}

fn check_warm_replay(run: Run) {
    let image = packet_train(3);
    let expected = oracle(&image);
    let empty = CapacityWarmStart::default();

    let uncapped = run(&image, None, &empty);
    assert_eq!(uncapped.capacities, three_rings(5));
    assert_eq!(uncapped.result, expected);
    assert_eq!(channel_high_water_words_read_for_testing(), 0);

    let cold = run(&image, Some(2), &empty);
    assert!(cold.retries > 0);
    assert_eq!(cold.result, expected);
    assert_eq!(
        cold.warm_start.channel_events_by_stream,
        [(0, 6), (1, 6), (2, 6)]
    );

    let warm = run(&image, Some(2), &cold.warm_start);
    assert_eq!(warm.result, expected);
    assert_eq!(warm.retries, 0);
    assert_eq!(warm.capacities, three_rings(6));
    assert_eq!(warm.warm_start, cold.warm_start);
    assert_eq!(
        channel_high_water_words_read_for_testing(),
        0,
        "restored rings cover all three derived capacities"
    );
}

fn check_published_peaks(run: Run) {
    let image = packet_train(1);
    let clipped = run(&image, Some(2), &CapacityWarmStart::default());
    assert_eq!(clipped.result, oracle(&image));
    assert_eq!(clipped.capacities, three_rings(2));
    assert_eq!(clipped.retries, 0);
    assert_eq!(
        clipped.warm_start.channel_events_by_stream,
        [(0, 1), (1, 1), (2, 1)]
    );
    assert_eq!(channel_high_water_words_read_for_testing(), 3);
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
mod metal {
    use super::*;
    use days_executor::{MetalConfig, MetalExecutor};

    fn run(image: &SimulationImage, cap: Option<usize>, warm: &CapacityWarmStart) -> Outcome {
        let config = MetalConfig {
            capacity_caps: DeviceCapacityCaps {
                channel_events_per_stream: cap,
                ..Default::default()
            },
            ..Default::default()
        };
        let run = MetalExecutor::new()
            .unwrap()
            .run_with_observations_warm_started(image, None, config, ObservationMode::Summary, warm)
            .unwrap();
        Outcome {
            result: run.result,
            retries: run.capacity_retry_trace.len(),
            warm_start: run.capacity_warm_start,
            capacities: run.channel_stream_capacity_distribution,
        }
    }

    #[test]
    fn fully_restored_warm_replay_skips_channel_tracking() {
        check_warm_replay(run);
    }

    #[test]
    fn zero_retry_run_publishes_channel_peaks() {
        check_published_peaks(run);
    }
}

#[cfg(feature = "cuda")]
mod cuda {
    use super::*;
    use days_executor::{CudaConfig, CudaExecutor};

    fn run<const TRACKED: bool>(
        image: &SimulationImage,
        cap: Option<usize>,
        warm: &CapacityWarmStart,
    ) -> Outcome {
        let config = CudaConfig {
            capacity_caps: DeviceCapacityCaps {
                channel_events_per_stream: cap,
                ..Default::default()
            },
            ..Default::default()
        };
        let run = CudaExecutor::new()
            .unwrap()
            .run_with_observations_warm_started(image, None, config, ObservationMode::Summary, warm)
            .unwrap();
        #[cfg(feature = "cuda-test-hooks")]
        {
            let expected = if TRACKED {
                "days_exchange_merge_tracked"
            } else {
                "days_exchange_merge"
            };
            assert_eq!(
                run.launched_kernels
                    .iter()
                    .copied()
                    .filter(|(_, name)| name.starts_with("days_exchange_merge"))
                    .collect::<Vec<_>>(),
                [(run.round_kernel, expected)],
                "captured merge for the successful packet-train plan"
            );
        }
        Outcome {
            result: run.result,
            retries: run.capacity_retry_trace.len(),
            warm_start: run.capacity_warm_start,
            capacities: run.channel_stream_capacity_distribution,
        }
    }

    #[test]
    fn fully_restored_warm_replay_skips_channel_tracking() {
        // The uncapped plan and both successful six-slot plans cover all five derived slots.
        check_warm_replay(run::<false>);
    }

    #[test]
    fn zero_retry_run_publishes_channel_peaks() {
        // The two-slot rings clip the derived three-slot capacity without triggering a retry.
        check_published_peaks(run::<true>);
    }
}
