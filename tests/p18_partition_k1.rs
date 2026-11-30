//! P18 stage 2a: a partitioned run at k = 1 is today's CPU run, at today's cost (design §7
//! stage 2: "k = 1: today's CPU path, unchanged").
//!
//! **Source pin.** `run_partitioned`'s k = 1 branch calls `run_cpu_with_observations` with the
//! caller's arguments and returns; no map policy, runner, frame or peer link is reached.
//!
//! **Budget.** On the k = 4 fat tree with one worker that parks at once (no spin loop, so the
//! counts are nearly deterministic), `run_partitioned` at k = 1 against `run_cpu_with_observations`
//! in the same process:
//! - allocations on the calling thread (thread-local counter): at most `MAX_EXTRA_ALLOCATIONS`
//!   more, the wrapper's own (the one-partition map, the seeded-event count, the boxed result).
//!   The minimum of five runs of each is compared, since the coordinator's count moves by a few
//!   with thread timing;
//! - on macOS, process instructions (`proc_pid_rusage`): the minimum of five runs at most 1%
//!   above `run_cpu`'s.
//!
//! Run: `cargo test -p days --features test --test p18_partition_k1` (one test, so nothing else in
//! the binary runs while the process counters are read).
#![allow(unsafe_code)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::path::Path;

use days::scenario::compile_config;
use days_executor::partition::{PartitionPolicy, PartitionedConfig, run_partitioned};
use days_executor::{CpuConfig, ObservationMode, SimulationImage, run_cpu_with_observations};

struct ThreadCountingAllocator;

thread_local! {
    static ALLOCATIONS: Cell<u64> = const { Cell::new(0) };
}

fn record_allocation() {
    let _ = ALLOCATIONS.try_with(|count| count.set(count.get().wrapping_add(1)));
}

fn allocations() -> u64 {
    ALLOCATIONS.with(Cell::get)
}

// SAFETY: every method forwards to `System` unchanged and only adds bookkeeping.
unsafe impl GlobalAlloc for ThreadCountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: forwarded with the caller's layout.
        let pointer = unsafe { System.alloc(layout) };
        if !pointer.is_null() {
            record_allocation();
        }
        pointer
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        // SAFETY: forwarded with the caller's layout.
        let pointer = unsafe { System.alloc_zeroed(layout) };
        if !pointer.is_null() {
            record_allocation();
        }
        pointer
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        // SAFETY: forwarded with the caller's pointer and layout.
        unsafe { System.dealloc(pointer, layout) }
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        // SAFETY: forwarded with the caller's pointer, layout and size.
        let moved = unsafe { System.realloc(pointer, layout, new_size) };
        if !moved.is_null() {
            record_allocation();
        }
        moved
    }
}

#[global_allocator]
static GLOBAL: ThreadCountingAllocator = ThreadCountingAllocator;

/// The one-partition map's owner list, the seeded-event count and the boxed result.
const MAX_EXTRA_ALLOCATIONS: u64 = 3;

#[cfg(target_os = "macos")]
fn instructions() -> u64 {
    const RUSAGE_INFO_V4: i32 = 4;
    unsafe extern "C" {
        fn proc_pid_rusage(pid: i32, flavor: i32, buffer: *mut u64) -> i32;
    }
    let mut buffer = [0_u64; 64];
    // SAFETY: the buffer is larger than `rusage_info_v4`.
    let rc = unsafe {
        proc_pid_rusage(
            std::process::id() as i32,
            RUSAGE_INFO_V4,
            buffer.as_mut_ptr(),
        )
    };
    assert_eq!(rc, 0, "proc_pid_rusage failed");
    // A 16-byte uuid, then 29 u64 fields before `ri_instructions`.
    buffer[2 + 29]
}

#[cfg(not(target_os = "macos"))]
fn instructions() -> u64 {
    0
}

fn image() -> SimulationImage {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("configs/benchmarks/baseline/fattree_k4_f8_st.toml");
    compile_config(&path).expect("the k = 4 fat tree lowers")
}

#[test]
fn k1_is_todays_cpu_run_at_todays_cost() {
    let source = include_str!("../executor/src/partition/run.rs");
    let start = source
        .find("    if partitions == 1 {\n")
        .expect("run_partitioned has a k = 1 branch");
    let branch = &source[start..];
    let branch = &branch[..branch.find("\n    }\n").expect("the branch closes") + 6];
    assert!(
        branch.contains(
            "run_cpu_with_observations(image, exclusive_horizon_ns, cpu, observation_mode)?"
        ),
        "k = 1 runs today's CPU path:\n{branch}"
    );
    for absent in [
        "PartitionMap::compute",
        "attempt(",
        "PeerLinks",
        "run_cpu_partition",
        "validate_partition_config",
        "config.timing",
    ] {
        assert!(
            !branch.contains(absent),
            "the k = 1 branch reaches {absent}"
        );
    }

    let image = image();
    let cpu = CpuConfig {
        workers: 1,
        spin_before_park: 0,
        ..CpuConfig::default()
    };
    let mut config = PartitionedConfig::cpu(1, PartitionPolicy::Lpt, cpu);
    config.timing = true;
    let measure = |run: &dyn Fn()| {
        let (allocations_before, instructions_before) = (allocations(), instructions());
        run();
        (
            allocations() - allocations_before,
            instructions() - instructions_before,
        )
    };
    let direct = || {
        run_cpu_with_observations(&image, None, cpu, ObservationMode::Summary)
            .expect("the CPU run succeeds");
    };
    let partitioned = || {
        let run = run_partitioned(&image, None, &config, ObservationMode::Summary)
            .expect("the k = 1 run succeeds");
        assert_eq!(run.totals.partition_clocks.capacity(), 0);
    };
    direct();
    partitioned();
    let (mut direct_min, mut partitioned_min) = ((u64::MAX, u64::MAX), (u64::MAX, u64::MAX));
    for _ in 0..5 {
        let (allocations, instructions) = measure(&direct);
        direct_min = (
            direct_min.0.min(allocations),
            direct_min.1.min(instructions),
        );
        let (allocations, instructions) = measure(&partitioned);
        partitioned_min = (
            partitioned_min.0.min(allocations),
            partitioned_min.1.min(instructions),
        );
    }
    println!(
        "record=p18_partition_k1 direct_allocations={} partitioned_allocations={} \
         direct_instructions={} partitioned_instructions={}",
        direct_min.0, partitioned_min.0, direct_min.1, partitioned_min.1
    );
    assert!(
        partitioned_min.0 <= direct_min.0 + MAX_EXTRA_ALLOCATIONS,
        "k = 1 allocates {} on the calling thread, run_cpu {}",
        partitioned_min.0,
        direct_min.0
    );
    if cfg!(target_os = "macos") {
        assert!(
            u128::from(partitioned_min.1) * 100 <= u128::from(direct_min.1) * 101,
            "k = 1 takes {} instructions, run_cpu {}",
            partitioned_min.1,
            direct_min.1
        );
    }
}
