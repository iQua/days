//! A small decision must not clone historical stages or rebuild fabric declarations.
#![cfg(feature = "serving")]

mod serving_helpers;

use days::serving::graft::Graft;
use days_executor::{Backend, validate};
use serving_helpers::{MINI, kv};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

struct Counting;
thread_local! {
    static COUNTERS: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
}
fn record(bytes: usize) {
    let _ = COUNTERS.try_with(|c| {
        let (n, b) = c.get();
        c.set((n + 1, b + bytes));
    });
}

// SAFETY: forward the exact allocation requests to System and count on the test thread.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        record(layout.size());
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        record(size);
        unsafe { System.realloc(ptr, layout, size) }
    }
}
#[global_allocator]
static ALLOCATOR: Counting = Counting;

#[test]
fn a_graft_only_lowers_the_incoming_work() {
    let mut run = Graft::new(MINI, None, &[], 9000, 1000).unwrap();
    let standalone = run.lower_fragment(&kv(0, 4, 9040, 1)).unwrap();
    COUNTERS.with(|c| c.set((0, 0)));
    validate(&standalone, Backend::Scalar).unwrap();
    let (validation_calls, validation_bytes) = COUNTERS.with(Cell::get);
    println!("validation allocations={validation_calls} bytes={validation_bytes}");
    let mut samples = Vec::new();
    for stream in 1..=128 {
        let w = kv(0, 4, 9040, stream);
        COUNTERS.with(|c| c.set((0, 0)));
        run.graft(1000, &w).unwrap();
        let snapshot = COUNTERS.with(Cell::get);
        if [1, 16, 128].contains(&stream) {
            println!(
                "stream={stream} allocations={} bytes={}",
                snapshot.0, snapshot.1
            );
            samples.push(snapshot);
        }
    }
    // The receiver slice grows with the number of queue pairs. Flow, event and stage
    // buffers grow geometrically. Historical generators must not be cloned or revalidated.
    let (calls, bytes) = samples[1];
    let (later_calls, later_bytes) = samples[2];
    assert!(later_calls <= calls + 16);
    assert!(later_bytes <= bytes + 40_000);
    // Charge the mandatory validation separately. The remaining 60 kB covers the
    // transport TOML, three stages and their channels. Copying even this tiny
    // fabric's switch and PFC tables every time exceeds that allowance.
    assert!(calls <= validation_calls + 160);
    assert!(bytes <= validation_bytes + 60_000);
}
