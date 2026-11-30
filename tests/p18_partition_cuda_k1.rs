//! P18 stage 2b: a partitioned run at k = 1 on a CUDA device is today's CUDA run (design §7 stage
//! 2: "k = 1: the same module, kernel list and graph wave").
//!
//! **Source pins.** `run_partitioned`'s k = 1 branch calls `run_cuda_with_observations` with the
//! caller's arguments; no map policy, runner, frame or partitioned module is reached. The CUDA run
//! path itself never names the partitioned module, which only the device runner loads.
//!
//! **Budget** (test hooks): the k = 1 partitioned run takes exactly the run steps of a direct CUDA
//! run (one round module loaded, planned, uploaded, captured, launched, unloaded), and returns the
//! same complete state. The kernel list and the graph wave of that run are pinned by the existing
//! device suites; the plain and mechanisms modules' SASS by the G12 comparison against the base.
#![cfg(feature = "cuda-test-hooks")]

use std::path::Path;

use days::scenario::compile_config;
use days_executor::cuda::take_cuda_run_steps_for_testing;
use days_executor::partition::{
    PartitionKind, PartitionPolicy, PartitionedConfig, PartitionedResult, run_partitioned,
};
use days_executor::{CudaConfig, ObservationMode, run_cuda_with_observations};

fn branch<'source>(source: &'source str, start: &str, end: &str) -> &'source str {
    let from = source.find(start).expect("the branch exists");
    let branch = &source[from..];
    &branch[..branch.find(end).expect("the branch closes") + end.len()]
}

#[test]
fn k1_on_a_device_is_todays_cuda_run() {
    let run = include_str!("../executor/src/partition/run.rs");
    let k1 = branch(run, "    if partitions == 1 {\n", "\n        };\n");
    let device = branch(
        k1,
        "PartitionKind::Cuda { config: cuda } => {",
        "\n            }\n",
    );
    assert!(
        device.contains("crate::cuda::run_cuda_with_observations(")
            && device.contains("exclusive_horizon_ns,\n                    cuda,\n                    observation_mode,"),
        "k = 1 on a device runs today's CUDA path:\n{device}"
    );
    for absent in [
        "PartitionMap::compute",
        "attempt(",
        "PeerLinks",
        "run_device_partitions",
        "DeviceRetry",
        "config.timing",
    ] {
        assert!(!k1.contains(absent), "the k = 1 branch reaches {absent}");
    }
    let cuda = include_str!("../executor/src/cuda.rs");
    let path = branch(
        cuda,
        "    pub fn run_with_observations_warm_started<'image>(",
        "\n    }\n}\n",
    );
    for absent in ["partitioned", "Partition", "new_partitioned"] {
        assert!(!path.contains(absent), "the CUDA run path names {absent}");
    }

    let image = compile_config(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("configs/benchmarks/baseline/fattree_k4_f8_st.toml"),
    )
    .expect("the k = 4 fat tree lowers");
    let config = CudaConfig::default();
    take_cuda_run_steps_for_testing();
    let direct = run_cuda_with_observations(&image, None, config, ObservationMode::Summary)
        .expect("the CUDA run succeeds");
    let direct_steps = take_cuda_run_steps_for_testing();
    let partitioned = run_partitioned(
        &image,
        None,
        &PartitionedConfig {
            kinds: vec![PartitionKind::Cuda { config }],
            policy: PartitionPolicy::Lpt,
            hint: None,
            round_records: false,
            timing: true,
            cross_channel_capacity: None,
        },
        ObservationMode::Summary,
    )
    .expect("the k = 1 run succeeds");
    let partitioned_steps = take_cuda_run_steps_for_testing();
    println!("record=p18_partition_cuda_k1 steps={direct_steps:?}");
    assert_eq!(partitioned_steps, direct_steps);
    assert_eq!(
        direct_steps
            .iter()
            .filter(|step| **step == "module_loaded")
            .count(),
        1
    );
    assert_eq!(partitioned.totals.rounds, direct.rounds);
    assert_eq!(partitioned.totals.events, u128::from(direct.transitions));
    assert_eq!(partitioned.totals.partition_clocks.capacity(), 0);
    let PartitionedResult::Whole(result) = partitioned.result else {
        panic!("k = 1 is whole");
    };
    assert!(*result == direct.result);
}
