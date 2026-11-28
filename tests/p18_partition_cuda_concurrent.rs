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
    if cuda_device_count().expect("CUDA device count") < 2 {
        eprintln!("requires two CUDA devices");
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
