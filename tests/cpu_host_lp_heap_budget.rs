//! Bound heap use for open-loop hosts with one generator and no stages.
//!
//! A CPU host LP keeps its state and stage index in one `HostEntry` allocation. Scalar
//! keeps the states and indices in separate tables so it can return the state table
//! without copying it. Both stage indices store a single flow lookup entry inline.
//!
//! Compare two k=8 fat trees with 2 and 4 hosts per edge switch (64 and 128 hosts).
//! Subtracting the smaller run's counts removes fixed costs and isolates the cost of
//! 64 more hosts, each with one flow. The 1 ns exclusive horizon includes events at
//! time zero. Counts cover construction through result assembly on the calling thread.
//! Worker threads, concurrent tests and dropping the result fall outside that window.
//!
//! The CPU cap starts at 882 allocations and allows one `generators_by_flow` block
//! per added host plus half a block per host for toolchain differences. That gives
//! 882 + 64 + 32 = 978. Allocating both the list and a separate index vector per
//! host would raise the count to 1,010. The Scalar tests also bound bytes, frees
//! and spare capacity in the returned table.
//!
//! Run: `cargo test -p days-sh --test cpu_host_lp_heap_budget` (default matrix, any profile).
#![allow(unsafe_code)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::fs;
use std::path::{Path, PathBuf};

use days::scenario::compile_config_with_route_workers;
use days::topos::route::RouteWorkers;
use days_executor::{CpuConfig, StaticPartitionPolicy, run_cpu, run_scalar};

/// Allocations made by the current thread, the bytes it obtained from the allocator, and the
/// blocks it freed.
///
/// The counters are thread-local, so tests that run beside this one in the same binary, and the
/// CPU executor's worker thread, cannot perturb them; nothing is shared between threads. Bytes
/// obtained are the sizes of fresh allocations plus the new sizes of reallocations: a block
/// resized in place is counted again, since its contents may be moved or compacted.
struct ThreadCountingAllocator;

thread_local! {
    static ALLOCATIONS: Cell<u64> = const { Cell::new(0) };
    static BYTES_OBTAINED: Cell<u64> = const { Cell::new(0) };
    static FREES: Cell<u64> = const { Cell::new(0) };
}

fn record_allocation(bytes: usize) {
    let _ = ALLOCATIONS.try_with(|count| count.set(count.get().wrapping_add(1)));
    record_bytes(bytes);
}

fn record_bytes(bytes: usize) {
    let _ = BYTES_OBTAINED.try_with(|total| total.set(total.get().wrapping_add(bytes as u64)));
}

fn record_free() {
    let _ = FREES.try_with(|count| count.set(count.get().wrapping_add(1)));
}

fn frees() -> u64 {
    FREES.with(Cell::get)
}

fn allocations() -> u64 {
    ALLOCATIONS.with(Cell::get)
}

fn bytes_obtained() -> u64 {
    BYTES_OBTAINED.with(Cell::get)
}

// SAFETY: every method forwards to `System` unchanged and only adds bookkeeping.
unsafe impl GlobalAlloc for ThreadCountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: forwarded with the caller's layout.
        let pointer = unsafe { System.alloc(layout) };
        if !pointer.is_null() {
            record_allocation(layout.size());
        }
        pointer
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        // SAFETY: forwarded with the caller's layout.
        let pointer = unsafe { System.alloc_zeroed(layout) };
        if !pointer.is_null() {
            record_allocation(layout.size());
        }
        pointer
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        // SAFETY: forwarded with the caller's pointer and layout.
        unsafe { System.dealloc(pointer, layout) };
        record_free();
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        // SAFETY: forwarded with the caller's pointer, layout and size.
        let resized = unsafe { System.realloc(pointer, layout, new_size) };
        if !resized.is_null() {
            record_bytes(new_size);
        }
        resized
    }
}

#[global_allocator]
static ALLOCATOR: ThreadCountingAllocator = ThreadCountingAllocator;

const OPEN_LOOP_FIXTURE: &str = "configs/benchmarks/evaluation/open_loop_k32_load_10.toml";
/// Fat-tree arity of the derived scenarios; `K * K / 2` edge switches.
const K: u64 = 8;
const EDGE_SWITCHES: u64 = K * K / 2;
/// Hosts per edge switch of the smaller and the larger scenario.
const SMALL_HOSTS_PER_EDGE: u64 = 2;
const LARGE_HOSTS_PER_EDGE: u64 = 4;

/// Hosts the larger scenario adds.
const ADDED_HOSTS: u64 = EDGE_SWITCHES * (LARGE_HOSTS_PER_EDGE - SMALL_HOSTS_PER_EDGE);

/// Measured CPU allocation difference for the 64 additional hosts.
const MAIN_MARGINAL_ALLOCATIONS: u64 = 882;
/// Allow one allocation per host for `generators_by_flow`. A single entry fits inline.
const STAGE_INDEX_ALLOCATIONS_PER_HOST: u64 = 1;
/// Headroom for container drift: half an allocation per added host, below the one per host that
/// a separate per-LP index vector costs.
const HEADROOM_ALLOCATIONS: u64 = ADDED_HOSTS / 2;
/// The cap on the marginal allocations of the added hosts: 978.
const MAX_MARGINAL_ALLOCATIONS: u64 = MAIN_MARGINAL_ALLOCATIONS
    + ADDED_HOSTS * STAGE_INDEX_ALLOCATIONS_PER_HOST
    + HEADROOM_ALLOCATIONS;

/// Write a k=8 open-loop fat tree with one flow per host. Each test and process
/// gets a private path so parallel readers never see another test's rewrite.
fn open_loop_k8(test: &str, hosts_per_edge: u64) -> PathBuf {
    let text = fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join(OPEN_LOOP_FIXTURE))
        .expect("read the open-loop fixture");
    let substitutions = [
        ("\nk = 32\n", format!("\nk = {K}\n")),
        (
            "\nhosts_per_edge = 16\n",
            format!("\nhosts_per_edge = {hosts_per_edge}\n"),
        ),
        (
            "\nflow_count = 8192\n",
            format!("\nflow_count = {}\n", EDGE_SWITCHES * hosts_per_edge),
        ),
    ];
    let text = substitutions.iter().fold(text, |text, (from, to)| {
        assert_eq!(text.matches(from).count(), 1, "{from:?}");
        text.replace(from, to)
    });
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!(
        "cpu_host_lp_heap_budget_{test}_k{K}_h{hosts_per_edge}_{}.toml",
        std::process::id()
    ));
    fs::write(&path, text).expect("write the derived open-loop scenario");
    path
}

/// Calling-thread allocations during a one-worker CPU run through time zero.
fn cpu_run_allocations(hosts_per_edge: u64) -> u64 {
    let path = open_loop_k8("allocations", hosts_per_edge);
    let image = compile_config_with_route_workers(&path, RouteWorkers::serial())
        .expect("the derived open-loop scenario lowers");
    let _ = fs::remove_file(&path);
    let config = CpuConfig {
        workers: 1,
        ..CpuConfig::default()
    };
    let before = allocations();
    let run = run_cpu(&image, Some(1), config).expect("the CPU run succeeds");
    let after = allocations();
    drop(run);
    after - before
}

#[test]
fn cpu_host_lp_allocates_no_more_than_a_scalar_host() {
    let small = cpu_run_allocations(SMALL_HOSTS_PER_EDGE);
    let large = cpu_run_allocations(LARGE_HOSTS_PER_EDGE);
    let marginal = large - small;
    println!(
        "record=cpu_host_lp_heap_budget small={small} large={large} added_hosts={ADDED_HOSTS} \
         marginal={marginal} cap={MAX_MARGINAL_ALLOCATIONS}"
    );
    assert!(
        marginal <= MAX_MARGINAL_ALLOCATIONS,
        "{ADDED_HOSTS} more host LPs made {marginal} more allocations, above the cap of \
         {MAX_MARGINAL_ALLOCATIONS}: keep a host's stage index in the host's own entry"
    );
}

/// A single worker can rank LPs in their existing storage. Allow one u128
/// estimate per node and 1 KiB for fixed differences from Modulo.
#[test]
fn a_single_worker_reuses_lp_storage() {
    let path = open_loop_k8("placement", LARGE_HOSTS_PER_EDGE);
    let image = compile_config_with_route_workers(&path, RouteWorkers::serial()).unwrap();
    fs::remove_file(path).unwrap();
    let measure = |static_partition| {
        let config = CpuConfig {
            workers: 1,
            static_partition,
            ..CpuConfig::default()
        };
        let before = bytes_obtained();
        let run = run_cpu(&image, Some(1), config).unwrap();
        (bytes_obtained() - before, run.result)
    };
    // Pay one-time thread setup before comparing the two policies.
    drop(measure(StaticPartitionPolicy::Modulo));
    let (modulo, expected) = measure(StaticPartitionPolicy::Modulo);
    let (route, actual) = measure(StaticPartitionPolicy::RouteLoad);
    assert_eq!(actual, expected);
    assert_eq!(actual, run_scalar(&image, Some(1)).unwrap());
    let table = (image.nodes.len() * size_of::<u128>()) as u64;
    println!("record=cpu_single_owner modulo={modulo} route={route} load_table={table}");
    assert!(route <= modulo + table + 1024);
}

/// The Scalar result must retain no spare capacity in its host-state table.
/// Collecting the states in place from larger entries can retain their backing
/// buffer, wasting 120 bytes per host (about 983 kB for 8,192 hosts).
#[test]
fn scalar_result_host_states_carry_no_spare_capacity() {
    let path = open_loop_k8("capacity", SMALL_HOSTS_PER_EDGE);
    let image = compile_config_with_route_workers(&path, RouteWorkers::serial())
        .expect("the derived open-loop scenario lowers");
    let _ = fs::remove_file(&path);
    let result = run_scalar(&image, Some(1)).expect("the Scalar run succeeds");
    assert_eq!(result.host_states.len(), image.host_states.len());
    assert_eq!(
        result.host_states.capacity(),
        result.host_states.len(),
        "the Scalar result's host states keep spare capacity"
    );
}

/// Measured Scalar byte difference for all 64 added hosts when the result reuses
/// the table cloned from the image.
const HEAD_MARGINAL_SCALAR_BYTES: u64 = 213_048;
/// Allow 100 bytes per added host for container differences. Copying the whole
/// `HostState` per host would exceed this allowance.
const HEADROOM_SCALAR_BYTES: u64 = ADDED_HOSTS * 100;
/// The cap on the bytes the Scalar run obtains for the added hosts: 219,448.
const MAX_MARGINAL_SCALAR_BYTES: u64 = HEAD_MARGINAL_SCALAR_BYTES + HEADROOM_SCALAR_BYTES;

/// Calling-thread bytes allocated or reallocated during a Scalar run through time zero.
fn scalar_run_bytes(hosts_per_edge: u64) -> u64 {
    let path = open_loop_k8("scalar_bytes", hosts_per_edge);
    let image = compile_config_with_route_workers(&path, RouteWorkers::serial())
        .expect("the derived open-loop scenario lowers");
    let _ = fs::remove_file(&path);
    let before = bytes_obtained();
    let result = run_scalar(&image, Some(1)).expect("the Scalar run succeeds");
    let after = bytes_obtained();
    drop(result);
    after - before
}

/// Scalar hands the cloned host-state table back to the caller without copying it.
/// Count both fresh allocations and the new size of every reallocated block,
/// including in-place resizes. The cap is 213,048 + 64 × 100 = 219,448 bytes.
/// Measurements with a fresh exact table (225,848 bytes) or in-place compaction
/// (233,448 bytes) both exceed it.
#[test]
fn scalar_run_hands_back_its_host_states_without_a_copy() {
    let small = scalar_run_bytes(SMALL_HOSTS_PER_EDGE);
    let large = scalar_run_bytes(LARGE_HOSTS_PER_EDGE);
    let marginal = large - small;
    println!(
        "record=scalar_run_bytes small={small} large={large} added_hosts={ADDED_HOSTS} \
         marginal={marginal} cap={MAX_MARGINAL_SCALAR_BYTES}"
    );
    assert!(
        marginal <= MAX_MARGINAL_SCALAR_BYTES,
        "{ADDED_HOSTS} more hosts made the Scalar run obtain {marginal} more bytes, above the cap \
         of {MAX_MARGINAL_SCALAR_BYTES}: hand back the cloned host-state table, not a copy"
    );
}

/// Measured Scalar allocation and free counts attributable to 64 added hosts.
const MAIN_MARGINAL_SCALAR_ALLOCATIONS: u64 = 347;
const MAIN_MARGINAL_SCALAR_FREES: u64 = 155;
/// Allow half a block per added host in each count. A heap-backed index would
/// allocate and free one block per host.
const MAX_MARGINAL_SCALAR_ALLOCATIONS: u64 = MAIN_MARGINAL_SCALAR_ALLOCATIONS + ADDED_HOSTS / 2;
const MAX_MARGINAL_SCALAR_FREES: u64 = MAIN_MARGINAL_SCALAR_FREES + ADDED_HOSTS / 2;

/// Count allocations and frees through time zero. Drop the result after counting.
fn scalar_run_blocks(hosts_per_edge: u64) -> (u64, u64) {
    let path = open_loop_k8("scalar_blocks", hosts_per_edge);
    let image = compile_config_with_route_workers(&path, RouteWorkers::serial())
        .expect("the derived open-loop scenario lowers");
    let _ = fs::remove_file(&path);
    let (allocations_before, frees_before) = (allocations(), frees());
    let result = run_scalar(&image, Some(1)).expect("the Scalar run succeeds");
    let (allocations_after, frees_after) = (allocations(), frees());
    drop(result);
    (
        allocations_after - allocations_before,
        frees_after - frees_before,
    )
}

/// A stageless Scalar host keeps its single generator entry inline. A separate
/// block for that entry would add one allocation and one free per host during
/// `run_scalar`, or 8,192 of each on the full k=32 fixture.
///
/// For 64 added hosts, the baseline includes the events at time zero. Allowing
/// 32 extra blocks puts the caps at 379 allocations and 187 frees.
#[test]
fn scalar_stageless_host_index_takes_no_heap_blocks() {
    let (small_allocations, small_frees) = scalar_run_blocks(SMALL_HOSTS_PER_EDGE);
    let (large_allocations, large_frees) = scalar_run_blocks(LARGE_HOSTS_PER_EDGE);
    let allocations = large_allocations - small_allocations;
    let frees = large_frees - small_frees;
    println!(
        "record=scalar_run_blocks small_allocations={small_allocations} \
         large_allocations={large_allocations} small_frees={small_frees} large_frees={large_frees} \
         added_hosts={ADDED_HOSTS} marginal_allocations={allocations} marginal_frees={frees} \
         cap_allocations={MAX_MARGINAL_SCALAR_ALLOCATIONS} cap_frees={MAX_MARGINAL_SCALAR_FREES}"
    );
    assert!(
        allocations <= MAX_MARGINAL_SCALAR_ALLOCATIONS && frees <= MAX_MARGINAL_SCALAR_FREES,
        "{ADDED_HOSTS} more stageless hosts made the Scalar run allocate {allocations} and free \
         {frees} more blocks, above the caps of {MAX_MARGINAL_SCALAR_ALLOCATIONS} and \
         {MAX_MARGINAL_SCALAR_FREES}: hold a one-entry stage-index list inline"
    );
}
