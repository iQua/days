//! Concurrent partitioned runs with opposite placements must both finish and match Scalar.
#![cfg(feature = "cuda")]

use std::path::Path;
use std::sync::{Arc, Barrier, mpsc};
use std::thread;
use std::time::Duration;

use days::scenario::compile_config;
use days_executor::partition::{
    PartitionKind, PartitionPolicy, PartitionedConfig, run_partitioned,
};
use days_executor::{CudaConfig, ObservationMode, cuda_device_count, run_scalar_with_observations};

#[test]
fn concurrent_runs_with_reversed_ordinals_match_scalar() {
    let devices = cuda_device_count().expect("CUDA device count");
    if devices < 2 {
        println!("record=p18_partition_cuda_concurrent_skip devices={devices} required=2");
        assert!(
            std::env::var_os("DAYS_REQUIRE_MULTI_GPU").is_none(),
            "DAYS_REQUIRE_MULTI_GPU is set, but only {devices} CUDA device(s) are available"
        );
        return;
    }
    let image = Arc::new(
        compile_config(
            Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/leanguard/tcp_reno.toml"),
        )
        .expect("TCP Reno lowers"),
    );
    let mode = ObservationMode::Full;
    let mut scalar = run_scalar_with_observations(&image, None, mode).expect("Scalar runs");
    scalar.diagnostics = None;

    for attempt in 1..=8 {
        let start = Arc::new(Barrier::new(2));
        let (done, finished) = mpsc::channel();
        let callers = [[0, 1], [1, 0]].map(|ordinals| {
            let image = Arc::clone(&image);
            let start = Arc::clone(&start);
            let done = done.clone();
            thread::spawn(move || {
                let config = PartitionedConfig {
                    kinds: ordinals
                        .map(|device_index| PartitionKind::Cuda {
                            config: CudaConfig {
                                device_index,
                                ..CudaConfig::default()
                            },
                        })
                        .to_vec(),
                    policy: PartitionPolicy::Lpt,
                    hint: None,
                    round_records: false,
                    timing: false,
                    cross_channel_capacity: None,
                };
                start.wait();
                let result = run_partitioned(&image, None, &config, mode)
                    .and_then(|run| run.result.into_run_result(&image));
                done.send((ordinals, result))
                    .expect("test receives both results");
            })
        });
        drop(done);
        // On timeout the handles detach. Joining a deadlocked caller would hang this test binary.
        for _ in &callers {
            let (ordinals, result) = finished
                .recv_timeout(Duration::from_secs(90))
                .unwrap_or_else(|error| {
                    panic!("attempt {attempt} waiting for CUDA callers: {error}")
                });
            let result =
                result.unwrap_or_else(|error| panic!("attempt {attempt} {ordinals:?}: {error}"));
            assert!(
                result == scalar,
                "attempt {attempt} {ordinals:?} differs from Scalar"
            );
        }
        for caller in callers {
            caller.join().expect("CUDA caller exits");
        }
    }
}
