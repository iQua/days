//! Scalar allocation budgets for the future-event list and packet store.
//!
//! The binary heap reuses its event buffer. Large packet stores reuse vacant slab slots
//! through a free list and look up payloads in an open-addressing index. An empty slab
//! releases its storage. The budgets catch repeated allocation on the event path.
//!
//! Count allocations and reallocations on the calling thread for a complete Scalar run
//! of `configs/roce_fixed_rate/roce_fixed_rate_gbn_lossy.toml`. With ACKs ahead of queued host data, this lossy
//! RoCE fixture has 22,192 departures and measured 87 allocations. The budgets come
//! from the following comparison at 21,615 departures, with equal counts in debug
//! and release builds.
//!
//! | Future-event list | Packet store | Allocations |
//! |---|---|---:|
//! | Ordered map (`5c7629ff`) | Ordered map | 8,659 |
//! | Binary heap | Ordered map | 901 |
//! | Binary heap | Indexed slab | 103 |
//!
//! The first limit distinguishes the heap from the ordered map. The tighter limit
//! also requires the improvement from the slab.
//!
//! Run `cargo test -p days --test host_event_storage_budgets` in any profile.
#![allow(unsafe_code)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::path::Path;

use days::scenario::compile_config_with_route_workers;
use days::topos::route::RouteWorkers;
use days_executor::run_scalar;

/// Allocations made by the current thread.
///
/// The counter is thread-local, so tests that run beside these in the same binary cannot perturb
/// it; nothing is shared between threads. A reallocation counts as an allocation.
struct ThreadCountingAllocator;

thread_local! {
    static ALLOCATIONS: Cell<u64> = const { Cell::new(0) };
}

fn count_allocation() {
    let _ = ALLOCATIONS.try_with(|count| count.set(count.get().wrapping_add(1)));
}

unsafe impl GlobalAlloc for ThreadCountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        count_allocation();
        unsafe { System.alloc(layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        count_allocation();
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        unsafe { System.dealloc(pointer, layout) }
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        count_allocation();
        unsafe { System.realloc(pointer, layout, new_size) }
    }
}

#[global_allocator]
static ALLOCATOR: ThreadCountingAllocator = ThreadCountingAllocator;

const FIXTURE: &str = "configs/roce_fixed_rate/roce_fixed_rate_gbn_lossy.toml";

/// The departed packets and the allocations of a whole Scalar run of `FIXTURE` on this thread.
fn scalar_run_allocations() -> (u128, u64) {
    let image = compile_config_with_route_workers(
        Path::new(env!("CARGO_MANIFEST_DIR")).join(FIXTURE),
        RouteWorkers::serial(),
    )
    .expect("the fixture lowers");
    let before = ALLOCATIONS.with(Cell::get);
    let result = run_scalar(&image, None).expect("the Scalar run succeeds");
    let allocations = ALLOCATIONS.with(Cell::get) - before;
    let departed = result.summary.departed_packets;
    drop(result);
    println!(
        "record=p17_fp2_scalar_run_allocations fixture={FIXTURE} departed_packets={departed} \
         allocations={allocations}"
    );
    assert_eq!(departed, 22_192, "the fixture's run changed");
    (departed, allocations)
}

/// The cap with a heap future-event list: its measured 901, plus about 1,100 of headroom for
/// unrelated allocations, far below the 8,659 of a B-tree future-event list, which allocates and
/// frees nodes as events pass through it.
const MAX_ALLOCATIONS_WITH_A_HEAP_FUTURE_EVENT_LIST: u64 = 2_000;

/// The cap with a slab packet store as well: its measured 103, plus about 100 of headroom, far
/// below the 901 of a B-tree packet store, which allocates and frees nodes as packets pass
/// through it.
const MAX_ALLOCATIONS_WITH_A_SLAB_PACKET_STORE: u64 = 200;

/// The future-event list allocates when it reaches a new high-water size, not per event.
#[test]
fn the_future_event_list_does_not_allocate_per_event() {
    let (departed, allocations) = scalar_run_allocations();
    assert!(
        allocations <= MAX_ALLOCATIONS_WITH_A_HEAP_FUTURE_EVENT_LIST,
        "a Scalar run of {FIXTURE} ({departed} departed packets) made {allocations} allocations, \
         above the cap of {MAX_ALLOCATIONS_WITH_A_HEAP_FUTURE_EVENT_LIST}: keep the future-event \
         list in one heap buffer"
    );
}

/// Reusing packet slots keeps allocation counts low as packets enter and leave the store.
#[test]
fn the_packet_store_does_not_allocate_per_packet() {
    let (departed, allocations) = scalar_run_allocations();
    assert!(
        allocations <= MAX_ALLOCATIONS_WITH_A_SLAB_PACKET_STORE,
        "a Scalar run of {FIXTURE} ({departed} departed packets) made {allocations} allocations, \
         above the cap of {MAX_ALLOCATIONS_WITH_A_SLAB_PACKET_STORE}: keep the packet store in a \
         slab with a free list"
    );
}

/// A mid-run horizon of `FIXTURE` at which 28 events and 16 packets are pending.
const MID_RUN_HORIZON_NS: u64 = 20_000;

/// A Scalar result holds its pending events and resident packets without spare capacity.
///
/// Draining the heap into its own buffer can leave a result holding the peak event
/// capacity. At `cca76c16`, the wide k = 32 TCP CUBIC run retained 524,288 empty
/// 56-byte slots (28 MiB). Check both a resumable checkpoint and the finished run.
/// The companion test `cpu_host_lp_heap_budget::scalar_result_host_states_carry_no_spare_capacity`
/// checks the host-state table.
#[test]
fn a_scalar_result_carries_no_spare_capacity() {
    let image = compile_config_with_route_workers(
        Path::new(env!("CARGO_MANIFEST_DIR")).join(FIXTURE),
        RouteWorkers::serial(),
    )
    .expect("the fixture lowers");
    for horizon in [Some(MID_RUN_HORIZON_NS), None] {
        let result = run_scalar(&image, horizon).expect("the Scalar run succeeds");
        println!(
            "record=p17_fp2_scalar_result_capacity fixture={FIXTURE} horizon={horizon:?} \
             pending_len={} pending_capacity={} resident_len={} resident_capacity={}",
            result.pending_events.len(),
            result.pending_events.capacity(),
            result.resident_packets.len(),
            result.resident_packets.capacity()
        );
        if horizon.is_some() {
            assert!(
                !result.pending_events.is_empty() && !result.resident_packets.is_empty(),
                "the mid-run horizon leaves events and packets pending"
            );
        }
        assert_eq!(
            result.pending_events.capacity(),
            result.pending_events.len(),
            "horizon {horizon:?}: the Scalar result's pending events keep spare capacity"
        );
        assert_eq!(
            result.resident_packets.capacity(),
            result.resident_packets.len(),
            "horizon {horizon:?}: the Scalar result's resident packets keep spare capacity"
        );
    }
}
