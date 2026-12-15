//! Lane FAB-A performance budgets (red-first):
//! - `RailProfile` and `TopologyProfile` keep their `main` sizes (`size_of`).
//! - Feature-off (`port` / omitted) lowering allocates no more heap blocks or bytes than `main`.
//! - Feature-on (`load`) all-to-all lowering scales near-linearly in its stage count.
#![allow(unsafe_code)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::fs;
use std::path::PathBuf;

use days::scenario::compile_config_with_route_workers;
use days::topos::build::TopologyProfile;
use days::topos::rail::RailProfile;
use days::topos::route::RouteWorkers;

struct ThreadCountingAllocator;

thread_local! {
    static ALLOCS: Cell<u64> = const { Cell::new(0) };
    static ALLOCATED_BYTES: Cell<u64> = const { Cell::new(0) };
    static LIVE_BYTES: Cell<isize> = const { Cell::new(0) };
    static PEAK_BYTES: Cell<isize> = const { Cell::new(0) };
}

fn record_alloc(bytes: usize) {
    let _ = ALLOCS.try_with(|c| c.set(c.get().wrapping_add(1)));
    let _ = ALLOCATED_BYTES.try_with(|t| t.set(t.get().wrapping_add(bytes as u64)));
    record_live(bytes as isize);
}

fn record_live(delta: isize) {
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

// SAFETY: forwards to System unchanged and only tracks per-thread counters.
unsafe impl GlobalAlloc for ThreadCountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let ptr = unsafe { System.alloc(layout) };
        if !ptr.is_null() {
            record_alloc(layout.size());
        }
        ptr
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        let ptr = unsafe { System.alloc_zeroed(layout) };
        if !ptr.is_null() {
            record_alloc(layout.size());
        }
        ptr
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) };
        record_live(-(layout.size() as isize));
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let resized = unsafe { System.realloc(ptr, layout, new_size) };
        if !resized.is_null() {
            let _ = ALLOCS.try_with(|c| c.set(c.get().wrapping_add(1)));
            let _ = ALLOCATED_BYTES.try_with(|t| t.set(t.get().wrapping_add(new_size as u64)));
            record_live(new_size as isize - layout.size() as isize);
        }
        resized
    }
}

#[global_allocator]
static ALLOCATOR: ThreadCountingAllocator = ThreadCountingAllocator;

struct LoweringHeap {
    allocs: u64,
    allocated_bytes: u64,
    peak_bytes: u64,
    flows: usize,
}

fn measure_lowering(path: &std::path::Path) -> LoweringHeap {
    let baseline = LIVE_BYTES.with(Cell::get);
    PEAK_BYTES.with(|p| p.set(baseline));
    let allocs_before = ALLOCS.with(Cell::get);
    let bytes_before = ALLOCATED_BYTES.with(Cell::get);
    let image = compile_config_with_route_workers(path, RouteWorkers::serial())
        .unwrap_or_else(|err| panic!("lower {}: {err}", path.display()));
    let peak = u64::try_from(PEAK_BYTES.with(Cell::get) - baseline).expect("peak >= baseline");
    let allocs = ALLOCS.with(Cell::get) - allocs_before;
    let allocated_bytes = ALLOCATED_BYTES.with(Cell::get) - bytes_before;
    let flows = image.flows.len();
    drop(image);
    LoweringHeap {
        allocs,
        allocated_bytes,
        peak_bytes: peak,
        flows,
    }
}

fn seeded_single_domain_a2a(ranks: u64, model: &str) -> String {
    let hosts: String = (0..ranks)
        .map(|i| i.to_string())
        .collect::<Vec<_>>()
        .join(", ");
    let tokens = 128_u64;
    let topk = 4_u64;
    let bpc = 4_608_u64;
    let size = tokens * topk * bpc;
    format!(
        r#"seed = 7
duration = 0.05

[topology]
category = "SpectrumX"

[topology.spectrum_x]
gpus = {ranks}
gpus_per_server = {ranks}
nics_per_asw = 1
psws = 1
gpu_type = "Rubin"
nic_rate_bps = 1_600_000_000_000
uplink_rate_bps = 1_600_000_000_000
nvlink_rate_bps = 12_000_000_000_000
link_delay_ns = 500
nvlink_delay_ns = 25
nvlink_delay_model = "{model}"

[routing]
policy = "SimAiEcmp"

[switch]
capacity = 400
discipline = "FIFO"
drop = "TailDrop"

[[collective]]
name = "ep"
collective_type = "AllToAll"
flow_type = "RoCE"
flow_count = {ranks}
sources = [{hosts}]

[collective.alltoall]
seed = 11
matrix = 0
group = 0
experts = {ranks}
topk = {topk}
tokens = {tokens}
bytes_per_copy = {bpc}
skew = "Zipf1"

[collective.traffic]
initial_delay = 0.0
size = {size}
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 9000, high = 9000 }}

[collective.traffic.dcqcn]
max_rate_gbps = 1600.0
pacing_interval_ns = 45

[collective.traffic.roce]
retransmit_timeout_ns = 1000000
"#
    )
}

#[test]
fn rail_profile_and_topology_profile_keep_main_sizes() {
    let rail_size = std::mem::size_of::<RailProfile>();
    let topo_size = std::mem::size_of::<TopologyProfile>();
    println!("record=fab_a_sizes rail_profile={rail_size} topology_profile={topo_size}");
    assert!(
        rail_size <= 64,
        "RailProfile grew past main's 64 B: {rail_size}"
    );
    assert!(
        topo_size <= 72,
        "TopologyProfile grew past main's 72 B: {topo_size}"
    );
}

#[test]
fn feature_off_lowering_keeps_main_allocation_budget() {
    // Baseline measured on main (910d4f40) for tests/fixtures/aicb/reduced-moe-imbalanced.toml:
    // allocs = 33,057; allocated_bytes = 11,108,985; peak_bytes = 5,703,123.
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/aicb/reduced-moe-imbalanced.toml");
    let measured = measure_lowering(&path);
    println!(
        "record=fab_a_zero_cost fixture=reduced-moe-imbalanced flows={} allocs={} \
         allocated_bytes={} peak_bytes={}",
        measured.flows, measured.allocs, measured.allocated_bytes, measured.peak_bytes
    );
    // Tight cap: within 1% of main's exact counters (catches any per-flow or per-stage allocation).
    assert!(
        measured.allocs <= 33_388,
        "feature-off allocs {} exceeded main cap 33,388",
        measured.allocs
    );
    assert!(
        measured.allocated_bytes <= 11_220_075,
        "feature-off allocated_bytes {} exceeded main cap 11,220,075",
        measured.allocated_bytes
    );
    assert!(
        measured.peak_bytes <= 5_760_155,
        "feature-off peak_bytes {} exceeded main cap 5,760,155",
        measured.peak_bytes
    );
}

#[test]
fn load_model_all_to_all_lowering_scales_linearly_in_stages() {
    let dir = tempfile::tempdir().expect("temp dir");
    let small_path = dir.path().join("load-8.toml");
    let large_path = dir.path().join("load-32.toml");
    fs::write(&small_path, seeded_single_domain_a2a(8, "load")).unwrap();
    fs::write(&large_path, seeded_single_domain_a2a(32, "load")).unwrap();

    let small = measure_lowering(&small_path);
    let large = measure_lowering(&large_path);
    let stage_ratio = large.flows as f64 / small.flows as f64;
    let rank_ratio = 32.0_f64 / 8.0_f64;
    // Geometric midpoint between linear-in-stages (stage_ratio) and stages * ranks.
    let max_ratio = stage_ratio * rank_ratio.sqrt();
    let alloc_ratio = large.allocated_bytes as f64 / small.allocated_bytes as f64;
    let peak_ratio = large.peak_bytes as f64 / small.peak_bytes as f64;
    println!(
        "record=fab_a_load_scaling small_flows={} large_flows={} stage_ratio={stage_ratio:.2} \
         alloc_ratio={alloc_ratio:.2} peak_ratio={peak_ratio:.2} max_ratio={max_ratio:.2}",
        small.flows, large.flows
    );
    assert!(
        alloc_ratio < max_ratio,
        "load lowering allocated bytes ratio {alloc_ratio:.2} >= {max_ratio:.2}"
    );
    assert!(
        peak_ratio < max_ratio,
        "load lowering peak bytes ratio {peak_ratio:.2} >= {max_ratio:.2}"
    );
}
