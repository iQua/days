//! Bound peak and retained heap use per flow when lowering a stage-heavy MoE workload.
//!
//! `tests/fixtures/aicb/reduced-moe-simai.toml` has 4,128 flows with all-to-all joins,
//! SimAI ECMP routes and RoCE queue pairs. Serial routing keeps the work on the thread
//! monitored by this binary's allocator. The peak includes validation. Retained bytes
//! are measured after lowering returns, while the image is still live.
//!
//! The canonical flow table doubles as the ID index. A binary search resolves each
//! 32-byte predecessor key to its flow's position in the sorted table. A separate map
//! cloning every flow key would add about 250 bytes per flow and exceed the peak budget.
//! Sizing each host's tables before filling them limits the space retained by the image.
//!
//! Run `cargo test -p days --test lowering_transient_budget` in the default matrix.
#![allow(unsafe_code)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::path::PathBuf;

use days::scenario::compile_config_with_route_workers;
use days::topos::route::RouteWorkers;

/// Live and peak heap bytes allocated by the current thread.
struct ThreadCountingAllocator;

thread_local! {
    static LIVE_BYTES: Cell<isize> = const { Cell::new(0) };
    static PEAK_BYTES: Cell<isize> = const { Cell::new(0) };
}

fn record(delta: isize) {
    let _ = LIVE_BYTES.try_with(|live| {
        let now = live.get().wrapping_add(delta);
        live.set(now);
        let _ = PEAK_BYTES.try_with(|peak| {
            if now > peak.get() {
                peak.set(now);
            }
        });
    });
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

const FIXTURE: &str = "tests/fixtures/aicb/reduced-moe-simai.toml";
const FLOWS: u64 = 4_128;
/// Measured peak per flow fell from 2,988 to 1,369 bytes with compact lowering.
const MAX_PEAK_BYTES_PER_FLOW: u64 = 1_500;
/// Measured retained bytes per flow fell from 1,320 to 792.
const MAX_RETAINED_BYTES_PER_FLOW: u64 = 840;

#[test]
fn a_stage_heavy_lowering_peaks_near_its_image() {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(FIXTURE);
    let baseline = LIVE_BYTES.with(Cell::get);
    PEAK_BYTES.with(|peak| peak.set(baseline));
    let image = compile_config_with_route_workers(&path, RouteWorkers::serial())
        .unwrap_or_else(|error| panic!("lower {FIXTURE}: {error}"));
    let peak = u64::try_from(PEAK_BYTES.with(Cell::get) - baseline).expect("peak >= baseline");
    let retained = u64::try_from(LIVE_BYTES.with(Cell::get) - baseline).expect("retained >= 0");
    let flows = image.flows.len() as u64;
    assert_eq!(flows, FLOWS, "{FIXTURE}: flow count");
    drop(image);
    let (peak_per_flow, retained_per_flow) = (peak / flows, retained / flows);
    println!(
        "record=p18_lowering_transient fixture={FIXTURE} flows={flows} peak_bytes={peak} \
         retained_bytes={retained} peak_bytes_per_flow={peak_per_flow} \
         retained_bytes_per_flow={retained_per_flow} max_peak_bytes_per_flow={MAX_PEAK_BYTES_PER_FLOW} \
         max_retained_bytes_per_flow={MAX_RETAINED_BYTES_PER_FLOW}"
    );
    assert!(
        peak_per_flow <= MAX_PEAK_BYTES_PER_FLOW,
        "lowering peaks at {peak_per_flow} B per flow, above {MAX_PEAK_BYTES_PER_FLOW} B: a \
         per-flow lowering transient (an id map, route maps, receiver scratch, full predecessor \
         keys) came back"
    );
    assert!(
        retained_per_flow <= MAX_RETAINED_BYTES_PER_FLOW,
        "the image retains {retained_per_flow} B per flow, above {MAX_RETAINED_BYTES_PER_FLOW} B: a \
         per-host table carries growth slack again"
    );
}
