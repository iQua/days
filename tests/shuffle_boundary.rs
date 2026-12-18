//! Exercise the distinct-source shuffle limit without allocating a 64 GiB host list.
#![cfg(target_pointer_width = "64")]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

use days::topos::build::{TopologyError, build_graph_with_profile_from_str};

struct Capped;
#[global_allocator]
static ALLOCATOR: Capped = Capped;
thread_local! { static REFUSED: Cell<bool> = const { Cell::new(false) }; }

// SAFETY: Large requests fail. All other allocations use System with the original layout.
unsafe impl GlobalAlloc for Capped {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if layout.size() >= 1 << 30 {
            REFUSED.set(true);
            return std::ptr::null_mut();
        }
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[test]
fn reject_oversized_uniform_grids_before_reserving_hosts() {
    // 51 groups of 5 routers. At 16,843,009 hosts per router the total is u32::MAX.
    let build = |hosts| {
        build_graph_with_profile_from_str(&format!(
            r#"
[topology]
category = "Dragonfly"
[topology.dragonfly]
routers_per_group = 5
global_ports_per_router = 10
hosts_per_router = {hosts}
"#
        ))
    };
    assert!(build(16_843_008).is_err());
    assert!(REFUSED.take());
    for hosts in [16_843_009, 16_843_010] {
        let err = build(hosts).unwrap_err();
        assert!(!REFUSED.take(), "attempted to allocate the host list");
        assert!(matches!(err, TopologyError::NumericOverflow(_)));
    }
}
