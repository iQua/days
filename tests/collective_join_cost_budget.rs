//! Allocation budgets for TCP and RoCE rings without counted joins.
//!
//! Run each ring alone and between two compute groups. The `stage_joins` table must
//! have zero length and capacity. Lowering, validation, Scalar runs and Metal planning
//! must stay within the measured allocation counts for each image.
//!
//! The thread-local allocator counts successful fresh allocations, excluding reallocations
//! and worker-thread calls. The 1 ns CPU run measures startup. Its calling-thread count
//! varies with scheduling (227–230 and 233–234 in the baseline), so it is reported without
//! a cap. The other limits have no slack. Recheck the baseline when a toolchain change
//! affects container allocations.
//!
//! Run `cargo test -p days --test collective_join_cost_budget` in any profile.
//! Add `--features test,metal` on Apple platforms for the Metal planner budgets.
#![allow(unsafe_code)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::atomic::{AtomicU64, Ordering};

use days::scenario::compile_config_with_route_workers;
use days::topos::route::RouteWorkers;
use days_executor::{
    Backend, CpuConfig, ObservationMode, SimulationImage, run_cpu, run_scalar_with_observations,
    validate,
};

struct ThreadCountingAllocator;

thread_local! {
    static ALLOCATIONS: Cell<u64> = const { Cell::new(0) };
}

fn allocations() -> u64 {
    ALLOCATIONS.with(Cell::get)
}

fn record_allocation() {
    let _ = ALLOCATIONS.try_with(|count| count.set(count.get().wrapping_add(1)));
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
        unsafe { System.dealloc(pointer, layout) };
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        // SAFETY: forwarded with the caller's pointer, layout and size.
        unsafe { System.realloc(pointer, layout, new_size) }
    }
}

#[global_allocator]
static ALLOCATOR: ThreadCountingAllocator = ThreadCountingAllocator;

/// A ring on four hosts of one switch, between two compute groups when `computes`; `transport`
/// is the traffic's transport tables.
fn scenario(flow_type: &str, transport: &str, computes: bool) -> String {
    let text = format!(
        r#"
seed = 26
edges = [[0, 4], [1, 4], [2, 4], [3, 4]]
hosts = [0, 1, 2, 3]
duration = 0.05

[switch]
port_rate = 8000000000
capacity = 200
discipline = "FIFO"
drop = "TailDrop"

[[compute]]
name = "fwd"
hosts = [0, 1, 2, 3]
duration_ns = 2000

[[collective]]
name = "ring"
collective_type = "RingAllReduce"
flow_type = "{flow_type}"
flow_count = 4
sources = [0, 1, 2, 3]
sinks = [1, 2, 3, 0]
after = "fwd"

[collective.traffic]
initial_delay = 0.0
size = 12000
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 500, high = 500 }}
{transport}
[[compute]]
name = "bwd"
hosts = [0, 1, 2, 3]
duration_ns = 1000
after = "ring"
"#
    );
    if computes {
        text
    } else {
        let ring = text.find("[[collective]]").expect("a collective");
        let end = text
            .find("[[compute]]\nname = \"bwd\"")
            .expect("a successor");
        let (head, rest) = text.split_at(ring);
        let head = &head[..head.find("[[compute]]").expect("a predecessor")];
        format!(
            "{head}{}",
            rest[..end - ring].replace("after = \"fwd\"\n", "")
        )
    }
}

const TCP: &str = "\n[collective.traffic.tcp]\ncc_algorithm = \"TCPReno\"\n";
const ROCE: &str = "\n[collective.traffic.dcqcn]\nmax_rate_gbps = 8.0\npacing_interval_ns = 500\n\n[collective.traffic.roce]\nretransmit_timeout_ns = 1000000\n";

/// Allocations of each phase: lowering, validation, Scalar (Full), Scalar (Summary), CPU LP
/// construction.
fn phases(label: &str, config: &str) -> ([u64; 5], SimulationImage) {
    static ID: AtomicU64 = AtomicU64::new(0);
    let path = std::env::temp_dir().join(format!(
        "days-collective-join-cost-{label}-{}-{}.toml",
        std::process::id(),
        ID.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::write(&path, config).expect("write fixture");
    let mut counts = [0; 5];
    let before = allocations();
    let image = compile_config_with_route_workers(&path, RouteWorkers::serial()).expect("lowers");
    counts[0] = allocations() - before;
    std::fs::remove_file(&path).expect("remove fixture");
    let before = allocations();
    validate(&image, Backend::Scalar).expect("validates");
    counts[1] = allocations() - before;
    for (slot, mode) in [(2, ObservationMode::Full), (3, ObservationMode::Summary)] {
        let before = allocations();
        let result = run_scalar_with_observations(&image, None, mode).expect("runs");
        counts[slot] = allocations() - before;
        drop(result);
    }
    let before = allocations();
    let result = run_cpu(
        &image,
        Some(1),
        CpuConfig {
            workers: 1,
            ..CpuConfig::default()
        },
    )
    .expect("runs");
    counts[4] = allocations() - before;
    drop(result);
    (counts, image)
}

/// Caps measured at `669e16b` for lowering, validation, Scalar full and summary
/// runs, and Metal planning in a release build, in that order.
fn cases() -> [(&'static str, String, [u64; 5]); 4] {
    [
        (
            "tcp-ring",
            scenario("TCP", TCP, true),
            [786, 170, 2125, 2072, 311],
        ),
        (
            "roce-ring",
            scenario("RoCE", ROCE, true),
            [837, 174, 1132, 1080, 319],
        ),
        (
            "tcp-ring-alone",
            scenario("TCP", TCP, false),
            [675, 178, 2053, 2000, 326],
        ),
        (
            "roce-ring-alone",
            scenario("RoCE", ROCE, false),
            [713, 169, 1056, 1004, 314],
        ),
    ]
}

#[test]
fn ordinary_collectives_stay_within_join_allocation_budget() {
    for (label, config, base) in cases() {
        let (counts, image) = phases(label, &config);
        println!(
            "{label}: allocations [lower, validate, scalar full, scalar summary, cpu] = {counts:?}"
        );
        assert!(image.stage_joins.is_empty() && image.stage_joins.capacity() == 0);
        for (phase, (count, cap)) in ["lower", "validate", "scalar-full", "scalar-summary"]
            .iter()
            .zip(counts.iter().zip(base))
        {
            assert!(
                *count <= cap,
                "{label} {phase} used {count} allocations, exceeding the budget of {cap}"
            );
        }
    }
}

/// With debug assertions, Metal planning used one extra allocation per image at both
/// `a305455` and `da74da4`. The caps follow `cases()` order.
#[cfg(all(feature = "test", feature = "metal", target_vendor = "apple"))]
const METAL_PLAN_DEBUG: [u64; 4] = [312, 320, 327, 315];

/// Apply the Metal planner's profile-specific budget to each ring in summary mode.
#[cfg(all(feature = "test", feature = "metal", target_vendor = "apple"))]
#[test]
fn ordinary_collective_plans_stay_within_join_allocation_budget() {
    for (case, (label, config, base)) in cases().into_iter().enumerate() {
        // `cfg(debug_assertions)`: the debug build's own measured cap, release's otherwise.
        let cap = if cfg!(debug_assertions) {
            METAL_PLAN_DEBUG[case]
        } else {
            base[4]
        };
        let (_, image) = phases(label, &config);
        let before = allocations();
        let report = days_executor::size_metal_plan_for_testing(
            &image,
            None,
            days_executor::MetalConfig::default(),
            ObservationMode::Summary,
        )
        .expect("plans");
        let count = allocations() - before;
        drop(report);
        println!("{label}: Metal plan allocations = {count}");
        assert!(
            count <= cap,
            "{label} Metal plan used {count} allocations, exceeding the budget of {cap}"
        );
    }
}
