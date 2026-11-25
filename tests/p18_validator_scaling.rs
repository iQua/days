//! A fourfold larger PFC checkpoint must take fewer than eight times as many instructions
//! to validate. A per-resident scan of the growing host queue exceeds this bound.
#![cfg(all(target_os = "macos", target_arch = "aarch64"))]

use std::path::Path;

use days::scenario::compile_config;
use days_executor::{
    Backend, ObservationMode, SimulationImage, ValidatedImage, run_scalar_with_observations,
};

fn instructions() -> u64 {
    unsafe extern "C" {
        fn proc_pid_rusage(pid: i32, flavor: i32, buffer: *mut u64) -> i32;
    }
    const RUSAGE_INFO_V4: i32 = 4;
    let mut usage = [0_u64; 64];
    // SAFETY: the buffer is aligned and larger than Darwin's rusage_info_v4.
    let status = unsafe {
        proc_pid_rusage(
            std::process::id() as i32,
            RUSAGE_INFO_V4,
            usage.as_mut_ptr(),
        )
    };
    assert_eq!(status, 0);
    // A 16-byte UUID and 29 u64 fields precede ri_instructions.
    usage[31]
}

fn checkpoint(base: &SimulationImage, horizon_ns: u64) -> SimulationImage {
    let run = run_scalar_with_observations(base, Some(horizon_ns), ObservationMode::Summary)
        .expect("Scalar checkpoint");
    let mut image = base.clone();
    image.initial_packets = run.resident_packets;
    image.initial_events = run.pending_events;
    image.host_states = run.host_states;
    image.switch_states = run.switch_states;
    image
}

fn validation_instructions(image: SimulationImage) -> u64 {
    let before = instructions();
    let validated = ValidatedImage::new(image, Backend::Cuda).expect("checkpoint resumes");
    let count = instructions() - before;
    drop(validated);
    count
}

#[test]
fn validation_scales_with_the_checkpoint_queue() {
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/p18_validator_backlog.toml");
    let base = compile_config(fixture).expect("PFC backlog scenario");
    let small = checkpoint(&base, 10_000);
    let large = checkpoint(&base, 40_000);
    let small_queued = small.host_states[0].queue.len();
    let large_queued = large.host_states[0].queue.len();
    assert!(small_queued > 900 && (3 * small_queued..=4 * small_queued).contains(&large_queued));
    let small_count = validation_instructions(small);
    let large_count = validation_instructions(large);
    assert!(
        small_count > 0 && large_count < 8 * small_count,
        "validation of {small_queued} and {large_queued} waiting packets used {small_count} and {large_count} instructions"
    );
}
