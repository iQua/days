//! Heap use, allocation work and lowering time should grow linearly with the number of
//! collective stages.
//!
//! One ring all-reduce over `n` ranks lowers to `2n(n - 1)` stages. Two operations can turn
//! quadratic growth into cubic growth.
//! * Copying the rank-length source and sink lists into each stage key also makes key
//!   comparisons and predecessor lookups depend on the rank count.
//! * Searching the star topology for each stage visits every leaf even though all stages
//!   on a rank share a single endpoint pair.
//!
//! The contract is a scaling ratio between two sizes, 32 and 256 ranks: 1,984 and 130,560 stages,
//! a 65.8x stage step for an 8x rank step. Linear-in-stages growth gives 65.8x; stages x ranks
//! gives 526x. [`max_ratio`] is their geometric midpoint, 186x, the convention of
//! `tests/host_scaling_budget.rs`. Fixed per-stage costs (flow inputs, routes, generator state)
//! dilute a super-linear term at small rank counts, which is why the small size is not smaller.
//!
//! Every case lowers with `RouteWorkers::serial()`, which computes routes inline on the calling
//! thread and lowers the same image bytes as every other route budget (`RouteWorkers`). Parallel
//! route workers divide per-flow work by the core count, which would hide a per-flow super-linear
//! term and make the ratio depend on the machine.
//!
//! * **Memory** runs in the default test matrix and is deterministic: a pure function of the code
//!   and the scenario. This binary's global allocator counts, on the lowering thread only, the peak
//!   of live heap bytes and the cumulative bytes allocated. Serial routes put every allocation of
//!   the lowering on that thread, and no other test in the binary can perturb the thread-local
//!   counts. The cumulative count tracks work that allocates as it goes, such as route searches.
//! * **Time** is lowering wall time, the minimum of a few repetitions at each size. It is noisy on a
//!   shared machine, so it is an explicit case.
//!
//! How to run each case:
//! * memory (deterministic; default matrix, any profile):
//!   `cargo test -p days --test collective_lowering_budget`
//! * time (explicit; release, one test thread so the memory case cannot share the CPU):
//!   `cargo test --release -p days --test collective_lowering_budget -- --ignored --test-threads=1`
//! * path identity (default matrix): `serial_route_lowering_is_the_compile_config_image` checks
//!   that the serial-route image equals `compile_config`'s for both budget scenarios.
//! * both, as a scaling job runs them:
//!   `cargo test --release -p days --test collective_lowering_budget -- --include-ignored --test-threads=1`
#![allow(unsafe_code)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use days::scenario::{compile_config, compile_config_with_route_workers};
use days::topos::route::RouteWorkers;

/// Live and peak heap bytes allocated by the current thread.
///
/// The counters are thread-local, so tests that run beside this one in the same binary cannot
/// perturb them, and nothing is shared between threads.
struct ThreadCountingAllocator;

thread_local! {
    static LIVE_BYTES: Cell<isize> = const { Cell::new(0) };
    static PEAK_BYTES: Cell<isize> = const { Cell::new(0) };
    static ALLOCATED_BYTES: Cell<usize> = const { Cell::new(0) };
    static ALLOCATIONS: Cell<u64> = const { Cell::new(0) };
}

fn record_allocation(bytes: usize) {
    let _ = ALLOCATED_BYTES.try_with(|total| total.set(total.get().wrapping_add(bytes)));
    let _ = ALLOCATIONS.try_with(|count| count.set(count.get().wrapping_add(1)));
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
            record_allocation(layout.size());
        }
        pointer
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        // SAFETY: forwarded with the caller's layout.
        let pointer = unsafe { System.alloc_zeroed(layout) };
        if !pointer.is_null() {
            record(layout.size() as isize);
            record_allocation(layout.size());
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
            record_allocation(new_size);
        }
        resized
    }
}

#[global_allocator]
static ALLOCATOR: ThreadCountingAllocator = ThreadCountingAllocator;

/// One ring all-reduce over `ranks` hosts on a single switch: `2 * ranks * (ranks - 1)` TCP stages.
///
/// The same scenario as `tests/host_scaling_budget.rs`'s ring case. Each test passes its own
/// `test` label, so tests running in parallel never write the same file.
fn ring_all_reduce_scenario(test: &str, ranks: u64) -> PathBuf {
    let switch = ranks;
    let edges = (0..ranks)
        .map(|host| format!("[{host}, {switch}]"))
        .collect::<Vec<_>>()
        .join(", ");
    let hosts = (0..ranks)
        .map(|host| host.to_string())
        .collect::<Vec<_>>()
        .join(", ");
    let sinks = (0..ranks)
        .map(|host| ((host + 1) % ranks).to_string())
        .collect::<Vec<_>>()
        .join(", ");
    let config = format!(
        r#"
seed = 26
edges = [{edges}]
hosts = [{hosts}]
duration = 0.05

[switch]
port_rate = 8000000000
capacity = 100
discipline = "FIFO"
drop = "TailDrop"

[[collective]]
collective_type = "RingAllReduce"
flow_type = "TCP"
flow_count = {ranks}
sources = [{hosts}]
sinks = [{sinks}]

[collective.traffic]
initial_delay = 0.0
size = {size}
arr_dist = {{ type = "Uniform", low = 0.000001, high = 0.000001 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 500, high = 500 }}

[collective.traffic.tcp]
cc_algorithm = "TCPReno"
"#,
        size = ranks * 1_000,
    );
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!(
        "collective_lowering_budget_{test}_ring_{ranks}_ranks.toml"
    ));
    fs::write(&path, config).expect("write the ring scenario");
    path
}

/// Each RoCE ring stage lowers to one queue pair with two timer tokens and one receiver.
fn roce_ring_all_reduce_scenario(test: &str, ranks: u64) -> PathBuf {
    let tcp = ring_all_reduce_scenario(test, ranks);
    let config = fs::read_to_string(&tcp)
        .expect("read the ring scenario")
        .replace("flow_type = \"TCP\"", "flow_type = \"RoCE\"")
        .replace(
            "[collective.traffic.tcp]\ncc_algorithm = \"TCPReno\"\n",
            r#"[collective.traffic.dcqcn]
rate_gbps = 8.0
min_rate_gbps = 0.01
max_rate_gbps = 8.0
g = 0.00390625
ai_rate_gbps = 0.04
hai_rate_gbps = 0.4
rp_timer_ns = 50000
pacing_interval_ns = 500

[collective.traffic.roce]
retransmit_timeout_ns = 1000000
"#,
        );
    assert!(
        config.contains("flow_type = \"RoCE\"") && config.contains("[collective.traffic.roce]")
    );
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!(
        "collective_lowering_budget_{test}_roce_ring_{ranks}_ranks.toml"
    ));
    fs::write(&path, config).expect("write the RoCE ring scenario");
    path
}

fn stages(ranks: u64) -> u64 {
    2 * ranks * (ranks - 1)
}

/// Heap use of one serial lowering.
struct HeapUse {
    /// Allocations and reallocations made.
    allocations: u64,
    /// Peak live bytes above the bytes live when the lowering starts.
    peak_bytes: u64,
    /// Bytes requested by every allocation and reallocation, freed or not.
    allocated_bytes: u64,
}

fn lowering_heap_use(ranks: u64) -> HeapUse {
    lowering_heap_use_of(ranks, ring_all_reduce_scenario("heap", ranks))
}

fn lowering_heap_use_of(ranks: u64, path: PathBuf) -> HeapUse {
    stage_heap_use(ranks, path, stages(ranks))
}

fn stage_heap_use(ranks: u64, path: PathBuf, expected: u64) -> HeapUse {
    let baseline = LIVE_BYTES.with(Cell::get);
    PEAK_BYTES.with(|peak| peak.set(baseline));
    let allocated_before = ALLOCATED_BYTES.with(Cell::get);
    let allocations_before = ALLOCATIONS.with(Cell::get);
    let image = compile_config_with_route_workers(&path, RouteWorkers::serial())
        .unwrap_or_else(|error| panic!("lower {ranks} ranks: {error}"));
    let peak = PEAK_BYTES.with(Cell::get);
    let allocated = ALLOCATED_BYTES.with(Cell::get) - allocated_before;
    let allocations = ALLOCATIONS.with(Cell::get) - allocations_before;
    let generators = image
        .host_states
        .iter()
        .flat_map(|state| &state.stages)
        .flatten()
        .count() as u64;
    assert_eq!(generators, expected, "{ranks} ranks: stage count");
    drop(image);
    HeapUse {
        allocations,
        peak_bytes: u64::try_from(peak - baseline).expect("the peak is at least the baseline"),
        allocated_bytes: allocated as u64,
    }
}

const SMALL_RANKS: u64 = 32;
const LARGE_RANKS: u64 = 256;
const TIME_REPETITIONS: usize = 3;

/// Geometric midpoint of the linear-in-stages ratio and the stages x ranks ratio.
fn max_ratio() -> f64 {
    let stage_ratio = stages(LARGE_RANKS) as f64 / stages(SMALL_RANKS) as f64;
    let rank_ratio = LARGE_RANKS as f64 / SMALL_RANKS as f64;
    stage_ratio * rank_ratio.sqrt()
}

/// Records one phase's ratio and returns a failure message when it reaches [`max_ratio`].
fn check(label: &str, unit: &str, small: f64, large: f64) -> Option<String> {
    let ratio = large / small;
    let max_ratio = max_ratio();
    println!(
        "record=collective_lowering_budget phase={label} small_ranks={SMALL_RANKS} \
         large_ranks={LARGE_RANKS} small_stages={} large_stages={} small_{unit}={small:.0} \
         large_{unit}={large:.0} ratio={ratio:.3} max_ratio={max_ratio:.3}",
        stages(SMALL_RANKS),
        stages(LARGE_RANKS),
    );
    (ratio >= max_ratio).then(|| {
        format!(
            "{label}: {LARGE_RANKS}/{SMALL_RANKS}-rank ratio {ratio:.1} >= {max_ratio:.1} \
             ({small:.0} -> {large:.0} {unit}); collective lowering is super-linear in its stage \
             count"
        )
    })
}

#[test]
fn collective_lowering_heap_scales_linearly_in_stages() {
    let small = lowering_heap_use(SMALL_RANKS);
    let large = lowering_heap_use(LARGE_RANKS);
    let failures = [
        check(
            "lowering_peak_heap",
            "bytes",
            small.peak_bytes as f64,
            large.peak_bytes as f64,
        ),
        check(
            "lowering_allocated",
            "bytes",
            small.allocated_bytes as f64,
            large.allocated_bytes as f64,
        ),
    ]
    .into_iter()
    .flatten()
    .collect::<Vec<_>>();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// RoCE stages share the image's packet table for timer tokens. Each receiving host has
/// one receiver slice, so the number of stages should drive heap growth.
#[test]
fn roce_collective_lowering_heap_scales_linearly_in_stages() {
    let heap =
        |ranks: u64| lowering_heap_use_of(ranks, roce_ring_all_reduce_scenario("roce-heap", ranks));
    let (small, large) = (heap(SMALL_RANKS), heap(LARGE_RANKS));
    // No allocation per stage beyond TCP's. A RoCE stage's two timer tokens are resident packets,
    // which validation keeps in its ordered maps (node growth, about one allocation per several
    // entries), so the RoCE ring's extra allocations over the TCP ring stay below one per stage
    // and do not grow per stage with the ranks; a heap block per stage would cost at least one.
    let (tcp_small, tcp_large) = (
        lowering_heap_use(SMALL_RANKS),
        lowering_heap_use(LARGE_RANKS),
    );
    let per_stage = |roce: &HeapUse, tcp: &HeapUse, ranks: u64| {
        (roce.allocations as f64 - tcp.allocations as f64) / stages(ranks) as f64
    };
    let (small_per_stage, large_per_stage) = (
        per_stage(&small, &tcp_small, SMALL_RANKS),
        per_stage(&large, &tcp_large, LARGE_RANKS),
    );
    println!(
        "record=collective_lowering_budget phase=roce_extra_allocations_per_stage \
         small_ranks={SMALL_RANKS} large_ranks={LARGE_RANKS} small={small_per_stage:.3} \
         large={large_per_stage:.3}"
    );
    assert!(
        large_per_stage < 1.0 && large_per_stage <= small_per_stage * 1.5,
        "RoCE stages allocate per stage: {small_per_stage:.3} -> {large_per_stage:.3} extra \
         allocations per stage over TCP from {SMALL_RANKS} to {LARGE_RANKS} ranks"
    );
    let failures = [
        check(
            "roce_lowering_peak_heap",
            "bytes",
            small.peak_bytes as f64,
            large.peak_bytes as f64,
        ),
        check(
            "roce_lowering_allocated",
            "bytes",
            small.allocated_bytes as f64,
            large.allocated_bytes as f64,
        ),
    ]
    .into_iter()
    .flatten()
    .collect::<Vec<_>>();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// Minimum serial-route lowering wall time over [`TIME_REPETITIONS`] lowerings.
fn lowering_time(ranks: u64) -> Duration {
    let path = ring_all_reduce_scenario("time", ranks);
    (0..TIME_REPETITIONS)
        .map(|_| {
            let started = Instant::now();
            let image = compile_config_with_route_workers(&path, RouteWorkers::serial())
                .unwrap_or_else(|error| panic!("lower {ranks} ranks: {error}"));
            let elapsed = started.elapsed();
            drop(image);
            elapsed
        })
        .min()
        .expect("at least one repetition")
}

#[test]
#[ignore = "collective lowering time budget requires --release --test-threads=1"]
fn collective_lowering_time_scales_linearly_in_stages() {
    let small = lowering_time(SMALL_RANKS);
    let large = lowering_time(LARGE_RANKS);
    if let Some(failure) = check(
        "lowering_time",
        "ns",
        small.as_nanos() as f64,
        large.as_nanos() as f64,
    ) {
        panic!("{failure}");
    }
}

/// The measured path is production's: for each budget scenario, the serial-route lowering the
/// cases above measure produces the same image as `compile_config`, which uses the host's route
/// workers.
#[test]
fn serial_route_lowering_is_the_compile_config_image() {
    for ranks in [SMALL_RANKS, LARGE_RANKS] {
        let path = ring_all_reduce_scenario("path_identity", ranks);
        let production =
            compile_config(&path).unwrap_or_else(|error| panic!("lower {ranks} ranks: {error}"));
        let measured = compile_config_with_route_workers(&path, RouteWorkers::serial())
            .unwrap_or_else(|error| panic!("lower {ranks} ranks serially: {error}"));
        assert!(
            production == measured,
            "{ranks} ranks: the serial-route image differs from compile_config's"
        );
    }
}

/// Two complementary trees cost four messages per non-root rank. Eight times as many
/// ranks must stay well below the quadratic cost of copying a rank order per stage.
#[test]
fn tree_lowering_heap_scales_linearly_in_ranks() {
    let heap = |n| {
        let path = ring_all_reduce_scenario("tree-heap", n);
        let text = fs::read_to_string(&path)
            .unwrap()
            .replace("RingAllReduce", "TreeAllReduce");
        let lines: Vec<_> = text.lines().filter(|l| !l.starts_with("sinks =")).collect();
        fs::write(&path, lines.join("\n")).unwrap();
        stage_heap_use(n, path, 4 * (n - 1))
    };
    let small = heap(SMALL_RANKS);
    let large = heap(LARGE_RANKS);
    for (label, a, b) in [
        ("allocations", small.allocations, large.allocations),
        ("bytes", small.allocated_bytes, large.allocated_bytes),
        ("peak", small.peak_bytes, large.peak_bytes),
    ] {
        eprintln!("tree {label} {a} -> {b}");
        assert!(b <= 16 * a, "tree {label} {a} -> {b}");
    }
}

/// Eight times as many ranks and 8/5 as many exchanges per rank.
#[test]
fn recursive_lowering_heap_scales_with_exchange_count() {
    let heap = |n: u64| {
        let path = ring_all_reduce_scenario("recursive-heap", n);
        let toml = fs::read_to_string(&path)
            .unwrap()
            .replace("RingAllReduce", "RecursiveAllReduce");
        let lines: Vec<_> = toml.lines().filter(|l| !l.starts_with("sinks =")).collect();
        fs::write(&path, lines.join("\n")).unwrap();
        stage_heap_use(n, path, 2 * n * u64::from(n.ilog2()))
    };
    let small = heap(SMALL_RANKS);
    let large = heap(LARGE_RANKS);
    for (label, a, b) in [
        ("allocations", small.allocations, large.allocations),
        ("bytes", small.allocated_bytes, large.allocated_bytes),
        ("peak", small.peak_bytes, large.peak_bytes),
    ] {
        eprintln!("recursive {label} {a} -> {b}");
        assert!(b <= 20 * a, "recursive {label} {a} -> {b}");
    }
}

/// Four lanes on 8 and 64 servers. Limit heap growth per transfer in
/// particular to catch any clone of a rank list in the inner loop.
#[test]
fn hierarchical_lowering_heap_scales_with_transfer_count() {
    let heap = |n| {
        let path = ring_all_reduce_scenario("hierarchical-heap", n);
        let servers = n / 4;
        let text = include_str!("fixtures/hierarchy_rail.toml")
            .replace("gpus = 8", &format!("gpus = {n}"))
            .replace("gpus_per_server = 2", "gpus_per_server = 4")
            .replace("nics_per_asw = 2", "nics_per_asw = 8")
            .replace("flow_count = 8", &format!("flow_count = {n}"))
            .replace("size = 8000", &format!("size = {}", n * 1000))
            .replace("[2, 4]", &format!("[4, {servers}]"));
        fs::write(&path, text).unwrap();
        stage_heap_use(n, path, 2 * n * (3 + servers - 1))
    };
    let small = heap(SMALL_RANKS);
    let large = heap(LARGE_RANKS);
    for (label, a, b) in [
        ("allocations", small.allocations, large.allocations),
        ("bytes", small.allocated_bytes, large.allocated_bytes),
        ("peak", small.peak_bytes, large.peak_bytes),
    ] {
        eprintln!("hierarchical {label} {a} -> {b}");
        // 52.8 times as many stages. Allow 25% extra per stage.
        assert!(b <= 66 * a, "hierarchical {label} {a} -> {b}");
    }
}

/// A forward and a reverse order give each channel a different terminal.
/// Eight times as many ranks must stay well below quadratic heap growth.
#[test]
fn broadcast_heap_scales_with_channel_hops() {
    let heap = |n| {
        let path = ring_all_reduce_scenario("broadcast-heap", n);
        let ranks = (0..n).collect::<Vec<_>>();
        let reverse = (0..n).rev().collect::<Vec<_>>();
        let text = fs::read_to_string(&path)
            .unwrap()
            .replace("RingAllReduce", "Broadcast");
        let mut text = text
            .lines()
            .filter(|s| !s.starts_with("sinks ="))
            .collect::<Vec<_>>()
            .join("\n");
        text = text.replace(
            "[collective.traffic]",
            &format!("root_rank = 7\nchannels = [{ranks:?}, {reverse:?}]\n[collective.traffic]"),
        );
        fs::write(&path, text).unwrap();
        stage_heap_use(n, path, 2 * (n - 1))
    };
    let small = heap(SMALL_RANKS);
    let large = heap(LARGE_RANKS);
    for (label, a, b) in [
        ("allocations", small.allocations, large.allocations),
        ("bytes", small.allocated_bytes, large.allocated_bytes),
        ("peak", small.peak_bytes, large.peak_bytes),
    ] {
        eprintln!("broadcast {label} {a} -> {b}");
        assert!(b <= 14 * a, "broadcast {label} {a} -> {b}");
    }
}

/// Eight times as many stripes on the same switch. The one reduction
/// and six notifications per stripe must not copy a stripe table.
#[test]
fn nvls_heap_grows_with_nonempty_stripes() {
    let heap = |k| {
        let path = ring_all_reduce_scenario("nvls-heap", k);
        let text = include_str!("fixtures/nvls_witness.toml")
            .replace("size = 151073", &format!("size = {}", 65536 * k));
        fs::write(&path, text).unwrap();
        stage_heap_use(4, path, 7 * k + 8)
    };
    let small = heap(32);
    let large = heap(256);
    for (label, a, b) in [
        ("allocations", small.allocations, large.allocations),
        ("bytes", small.allocated_bytes, large.allocated_bytes),
        ("peak", small.peak_bytes, large.peak_bytes),
    ] {
        eprintln!("nvls {label} {a} -> {b}");
        assert!(b <= 10 * a, "nvls {label} {a} -> {b}");
    }
}

#[test]
fn sizing_skips_unused_indexes_for_pending_notifications() {
    use days_executor::{PacketKind, SimulationImage, run_scalar, size_default_device_plan};

    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/nvls_witness.toml");
    let mut image = compile_config(&path).unwrap();
    let cut = run_scalar(&image, Some(2001)).unwrap();
    image.host_states = cut.host_states;
    image.switch_states = cut.switch_states;
    image.initial_packets = cut.resident_packets;
    image.initial_events = cut.pending_events;
    days_executor::validate(&image, days_executor::Backend::Scalar).unwrap();
    assert_eq!(image.initial_packets.len(), 12);
    assert!(
        image
            .initial_packets
            .iter()
            .all(|p| p.kind == PacketKind::StageNotify)
    );
    let project = |image: &SimulationImage| {
        let start = ALLOCATIONS.with(Cell::get);
        let report = size_default_device_plan(image).unwrap();
        (report, ALLOCATIONS.with(Cell::get) - start)
    };
    // Direct sizing control only. The events already account for the local
    // notification tokens, which never occupy a switch queue.
    let with_tokens = project(&image);
    image.initial_packets.clear();
    let without_tokens = project(&image);
    assert_eq!(with_tokens.0, without_tokens.0);
    assert_eq!(with_tokens.1, without_tokens.1);
    // These timers occupy slots. With no TCP data, Rate or DCQCN sources,
    // sizing needs neither the live-payload nor the pacing-token index.
    let events = image.initial_events.len();
    assert!(
        events > 0
            && image
                .initial_events
                .iter()
                .all(|e| e.kind == days_executor::EventKind::PacingTimer)
    );
    image.initial_events.clear();
    let without_events = project(&image);
    assert_eq!(
        without_tokens.0.event_arenas.fallback_heap_event_slots,
        without_events.0.event_arenas.fallback_heap_event_slots + events
    );
    eprintln!(
        "record=nvls_sizing_allocations tokens={} timers={} control={}",
        with_tokens.1, without_tokens.1, without_events.1
    );
    assert_eq!(without_tokens.1, without_events.1);
}
