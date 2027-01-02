//! The rounds of the CPU workers allocate next to nothing.
//!
//! A worker fills the batches that it merged before, so in balanced traffic no round
//! needs a new buffer. A worker that only sends has nothing to reuse and allocates one
//! buffer per batch. The owner keeps a bounded number of the buffers it gets.
//!
//! Compare exclusive horizons of 1 ms and 2 ms, about 1,000 rounds apart. Two
//! workers handle bidirectional traffic on a k = 4 fat tree. Four workers with
//! modulo placement handle the one-way chain from host 0 through a switch to host 2.
//!
//! Run `cargo test -p days-sh --features test --test cpu_worker_allocations`.
#![cfg(feature = "test")]

use std::alloc::{GlobalAlloc, Layout, System};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use days::scenario::compile_config_with_route_workers;
use days::topos::route::RouteWorkers;
use days_executor::{CpuConfig, SimulationImage, StaticPartitionPolicy, run_cpu};

/// Counts the allocations of the process that can hold a buffer: a worker that goes to sleep
/// allocates a list of 96 bytes for its two channels. This file has one test, so nothing else runs.
struct Counting;

const LEAST_BUFFER_BYTES: usize = 256;

static ALLOCATIONS: AtomicU64 = AtomicU64::new(0);

fn count(bytes: usize) {
    if bytes >= LEAST_BUFFER_BYTES {
        ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
    }
}

// SAFETY: every method forwards to `System` unchanged and only adds a count.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        count(layout.size());
        // SAFETY: forwarded with the caller's layout.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        // SAFETY: forwarded with the caller's pointer and layout.
        unsafe { System.dealloc(pointer, layout) }
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        count(new_size);
        // SAFETY: forwarded with the caller's pointer, layout and size.
        unsafe { System.realloc(pointer, layout, new_size) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

const OPEN_LOOP_20MS_FIXTURE: &str =
    "configs/benchmarks/evaluation/open_loop_20ms_k32_load_30.toml";

const ONE_WAY_CHAIN: &str = r#"
seed = 18
edges = [[0, 1], [1, 2]]
hosts = [0, 2]
duration = 0.004
threading = "single"
log_path = "logs/cpu/one_way_chain"

[switch]
port_rate = 10000000000
capacity = 1000
weights = [1]
discipline = "FIFO"
drop = "TailDrop"

[link]
propagation_ns = 1000

[[flow]]
flow_type = "PacketDistribution"
graph = [[0, 2]]

[flow.traffic]
initial_delay = 0.0
size = 100000000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 512, high = 512 }
"#;

fn write_scenario(name: &str, text: &str) -> PathBuf {
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!(
        "cpu_worker_allocations_{name}_{}.toml",
        std::process::id()
    ));
    fs::write(&path, text).expect("write the scenario");
    path
}

fn lower(name: &str, text: &str) -> SimulationImage {
    let path = write_scenario(name, text);
    let image = compile_config_with_route_workers(&path, RouteWorkers::serial())
        .expect("the scenario lowers");
    let _ = fs::remove_file(&path);
    image
}

fn open_loop_20ms_k4() -> SimulationImage {
    let text =
        fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join(OPEN_LOOP_20MS_FIXTURE))
            .expect("read the 20 ms open-loop fixture");
    let text = [
        ("\nk = 32\n", "\nk = 4\n"),
        ("\nhosts_per_edge = 16\n", "\nhosts_per_edge = 2\n"),
        ("\nflow_count = 8192\n", "\nflow_count = 16\n"),
    ]
    .iter()
    .fold(text, |text, (from, to)| {
        assert_eq!(text.matches(from).count(), 1, "{from:?}");
        text.replace(from, to)
    });
    lower("open_loop_20ms_k4", &text)
}

/// The allocations and batches of the rounds between 1 ms and 2 ms.
fn between(label: &str, image: &SimulationImage, config: CpuConfig) -> (u64, u64, u64) {
    let [short, long] = [1_000_000, 2_000_000].map(|horizon_ns| {
        let before = ALLOCATIONS.load(Ordering::Relaxed);
        let run = run_cpu(image, Some(horizon_ns), config).expect("the CPU run succeeds");
        let allocations = ALLOCATIONS.load(Ordering::Relaxed) - before;
        let totals = run.totals;
        (
            allocations,
            totals.rounds,
            totals.owner_batch_messages as u64,
        )
    });
    let rounds = long.1 - short.1;
    let batches = long.2 - short.2;
    let allocations = long.0.saturating_sub(short.0);
    println!("{label}: {rounds} rounds, {batches} batches, {allocations} allocations");
    (rounds, batches, allocations)
}

#[test]
fn rounds_reuse_their_batch_buffers() {
    let (rounds, batches, allocations) = between(
        "20 ms open-loop k4, 2 workers",
        &open_loop_20ms_k4(),
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
    );
    assert!(rounds > 500 && batches > rounds);
    // The channel allocates a block for every 31 batches.
    assert!(allocations < batches / 20);
    let (rounds, batches, allocations) = between(
        "one-way chain, 4 workers",
        &lower("one_way_chain", ONE_WAY_CHAIN),
        CpuConfig {
            workers: 4,
            static_partition: StaticPartitionPolicy::Modulo,
            ..CpuConfig::default()
        },
    );
    assert!(rounds > 500);
    assert!(allocations <= 2 * batches);
}
