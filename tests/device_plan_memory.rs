//! Host plans keep only the lengths of the planes that start empty. The backend clears
//! the allocated buffers in place, except the stream rings on Metal, which need no clearing.
//!
//! This binary's global allocator counts live heap bytes on the run's thread. The
//! `planner-test-hooks` callback in `days_executor::phase_marks` measures the host plan
//! as the increase between `validated` and `planned`. Device bytes are the sum of the
//! `device_alloc` marks before `uploaded`.
//!
//! Use the planner's sizing report to account for the all-zero planes under the stock
//! capacity caps. The host plan plus those planes must fit within the device plan's
//! size plus 4 MiB of overhead.
//!
//! Run `cargo test --release -p days-sh --features test,metal --test device_plan_memory` on
//! macOS or use `--features test,cuda` on a CUDA host.
#![cfg(all(
    feature = "test",
    any(feature = "cuda", all(feature = "metal", target_vendor = "apple"))
))]
#![allow(unsafe_code)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::path::PathBuf;

use days::scenario::compile_config;
use days_executor::{ObservationMode, SimulationImage};

struct ThreadCountingAllocator;

thread_local! {
    static LIVE_BYTES: Cell<isize> = const { Cell::new(0) };
    static AT_VALIDATED: Cell<isize> = const { Cell::new(0) };
    static AT_PLANNED: Cell<isize> = const { Cell::new(0) };
    static DEVICE_BYTES: Cell<usize> = const { Cell::new(0) };
    static UPLOADED: Cell<bool> = const { Cell::new(false) };
}

fn record(delta: isize) {
    let _ = LIVE_BYTES.try_with(|live| live.set(live.get().wrapping_add(delta)));
}

// SAFETY: every method forwards to `System` unchanged and only adds bookkeeping.
unsafe impl GlobalAlloc for ThreadCountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: forwarded with the caller's layout.
        let pointer = unsafe { System.alloc(layout) };
        if !pointer.is_null() {
            record(layout.size() as isize);
        }
        pointer
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        // SAFETY: forwarded with the caller's layout.
        let pointer = unsafe { System.alloc_zeroed(layout) };
        if !pointer.is_null() {
            record(layout.size() as isize);
        }
        pointer
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        // SAFETY: forwarded with the caller's pointer and layout.
        unsafe { System.dealloc(pointer, layout) };
        record(-(layout.size() as isize));
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        // SAFETY: forwarded with the caller's pointer, layout and size.
        let resized = unsafe { System.realloc(pointer, layout, new_size) };
        if !resized.is_null() {
            record(new_size as isize - layout.size() as isize);
        }
        resized
    }
}

#[global_allocator]
static ALLOCATOR: ThreadCountingAllocator = ThreadCountingAllocator;

fn phase(name: &'static str, device_bytes: usize) {
    let live = LIVE_BYTES.with(Cell::get);
    match name {
        "validated" => AT_VALIDATED.set(live),
        "planned" => AT_PLANNED.set(live),
        "uploaded" => UPLOADED.set(true),
        "device_alloc" if !UPLOADED.get() => DEVICE_BYTES.set(DEVICE_BYTES.get() + device_bytes),
        _ => {}
    }
}

fn gpt13b() -> SimulationImage {
    let path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/aicb/gpt13b-simai.toml");
    compile_config(&path).expect("GPT-13B scenario lowers")
}

/// `(host plan bytes, device plan bytes)` of one run of `run`.
fn plan_bytes(run: impl FnOnce()) -> (u64, u64) {
    days_executor::phase_marks::set_phase_hook_for_testing(Some(phase));
    run();
    days_executor::phase_marks::set_phase_hook_for_testing(None);
    let host = AT_PLANNED.with(Cell::get) - AT_VALIDATED.with(Cell::get);
    (
        u64::try_from(host).expect("planning does not shrink the heap"),
        DEVICE_BYTES.with(Cell::get) as u64,
    )
}

/// The planes a device plan holds all zero at upload.
const ZERO_PLANES: [&str; 10] = [
    "outbox",
    "worklist",
    "summary",
    "observed",
    "departures",
    "arrivals",
    "lp_state",
    "remote_staging",
    "merge_cursors",
    "stream_records",
];

fn zero_bytes(report: &days_executor::DeviceSizingReport) -> u64 {
    report
        .planes
        .iter()
        .filter(|plane| ZERO_PLANES.contains(&plane.name))
        .map(|plane| plane.bytes as u64)
        .sum()
}

fn check(backend: &str, (host, device): (u64, u64), zero: u64) {
    println!(
        "record=device_plan_memory backend={backend} fixture=b4 host_plan_bytes={host} \
         device_plan_bytes={device} all_zero_plane_bytes={zero}"
    );
    assert!(device > 0, "{backend}: the run uploaded its plan");
    assert!(
        host + zero <= device + (4 << 20),
        "{backend}: the host plan holds {host} B beside {zero} B of all-zero planes, against a \
         {device} B device plan: an all-zero plane is built on the host again"
    );
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn a_metal_plan_holds_no_all_zero_plane_on_the_host() {
    use days_executor::{MetalConfig, MetalExecutor};
    let image = gpt13b();
    let executor = MetalExecutor::new().expect("Metal executor");
    let config = MetalConfig {
        capacity_caps: days::STOCK_CAPACITY_CAPS,
        ..MetalConfig::default()
    };
    let report = days_executor::size_metal_plan_for_testing(
        &image,
        Some(29_000_000),
        config,
        ObservationMode::Summary,
    )
    .expect("GPT-13B plans on Metal");
    check(
        "metal",
        plan_bytes(|| {
            executor
                .run_with_observations(&image, Some(29_000_000), config, ObservationMode::Summary)
                .expect("Metal runs GPT-13B");
        }),
        zero_bytes(&report),
    );
}

#[cfg(feature = "cuda")]
#[test]
fn a_cuda_plan_holds_no_all_zero_plane_on_the_host() {
    use days_executor::{CudaConfig, CudaExecutor};
    let image = gpt13b();
    let executor = CudaExecutor::new().expect("CUDA executor");
    let config = CudaConfig {
        capacity_caps: days::STOCK_CAPACITY_CAPS,
        ..CudaConfig::default()
    };
    let report = days_executor::size_cuda_plan_for_testing(
        &image,
        Some(29_000_000),
        config,
        ObservationMode::Summary,
    )
    .expect("GPT-13B plans on CUDA");
    check(
        "cuda",
        plan_bytes(|| {
            executor
                .run_with_observations(&image, Some(29_000_000), config, ObservationMode::Summary)
                .expect("CUDA runs GPT-13B");
        }),
        zero_bytes(&report),
    );
}
