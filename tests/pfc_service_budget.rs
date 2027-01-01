//! Bound packet lookups and allocations for FIFO, SP and round-robin PFC queues.
//!
//! A FIFO queue builds its per-class order at the first pause. It can then locate the first
//! eligible packet without scanning the queue. On the HPCC incast
//! (`configs/roce/hpcc_incast64_dragonfly.toml`), scanning the whole queue at each decision
//! would read about 173 million entries across 256,000 decisions.
//!
//! `run_scalar_counting_pfc_service_for_testing` counts `TxReady` decisions and packet
//! lookups for PFC class or incoming link. Reads during transmission completion and PFC
//! control handling count toward the same budget of two reads per decision on average.
//! The allocator counts allocations and reallocations on the calling thread throughout
//! the Scalar run, including work outside PFC service.
//!
//! Static priority and WFQ search from the head when a class is paused. DRR and WRR select
//! from the full eligible list. `tests/pfc_service_identity.rs` checks the results of all
//! five disciplines against frozen fingerprints.
//!
//! Run `cargo test -p days-sh --features test --test pfc_service_budget` in debug or release.
//! Add `--release -- --ignored` for the release-only HPCC case.
#![cfg(feature = "test")]
#![allow(unsafe_code)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::path::Path;

use days::scenario::compile_config;
use days_executor::scalar::{PfcServiceCounts, run_scalar_counting_pfc_service_for_testing};
use days_executor::{
    Backend, ObservationMode, SchedulerKind, SimulationImage, run_scalar_with_observations,
    validate,
};

struct ThreadCountingAllocator;

thread_local! {
    static ALLOCATIONS: Cell<u64> = const { Cell::new(0) };
}

unsafe impl GlobalAlloc for ThreadCountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let _ = ALLOCATIONS.try_with(|count| count.set(count.get().wrapping_add(1)));
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        unsafe { System.dealloc(pointer, layout) }
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let _ = ALLOCATIONS.try_with(|count| count.set(count.get().wrapping_add(1)));
        unsafe { System.realloc(pointer, layout, new_size) }
    }
}

#[global_allocator]
static ALLOCATOR: ThreadCountingAllocator = ThreadCountingAllocator;

fn allocations() -> u64 {
    ALLOCATIONS.with(Cell::get)
}

/// Maximum average queued entries read per `TxReady` decision over the run.
const MAX_READS_PER_DECISION: u64 = 2;

fn lower(name: &str) -> SimulationImage {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(name);
    compile_config(&path).unwrap_or_else(|error| panic!("{name} must lower: {error}"))
}

#[test]
fn sp_pfc_admission_allocates_only_for_distinct_priorities() {
    let measure = |image: &SimulationImage| {
        let before = allocations();
        validate(image, Backend::Scalar).unwrap();
        allocations() - before
    };
    let mut image = lower("tests/sp_pfc.toml");
    let mut fifo = image.clone();
    for queue in fifo.switch_states.iter_mut().flat_map(|s| &mut s.queues) {
        queue.scheduler = SchedulerKind::Fifo;
    }
    // Comparing the same image under FIFO isolates SP validation's scratch storage.
    assert_ne!(image.flows[0].priority, image.flows[0].feedback_priority);
    assert!(measure(&image) <= measure(&fifo) + 1);
    image.flows[0].feedback_priority = image.flows[0].priority;
    fifo.flows[0].feedback_priority = fifo.flows[0].priority;
    assert_eq!(measure(&image), measure(&fifo));
}

/// The run's PFC service counts and the thread's allocations during the run.
fn measure(image: &SimulationImage) -> (PfcServiceCounts, u64) {
    let before = allocations();
    let (result, counts) =
        run_scalar_counting_pfc_service_for_testing(image, ObservationMode::Summary)
            .expect("the Scalar run succeeds");
    let allocated = allocations() - before;
    // The probe only counts: the run is the ordinary Scalar run.
    assert_eq!(
        result,
        run_scalar_with_observations(image, None, ObservationMode::Summary)
            .expect("the Scalar run succeeds"),
    );
    (counts, allocated)
}

/// Asserts the read budget, and that the run's allocations stay within `max_allocations`.
fn assert_within_budget(name: &str, max_allocations: Allocations) {
    let image = lower(name);
    let (counts, allocated) = measure(&image);
    let PfcServiceCounts {
        decisions,
        reads,
        past_head,
    } = counts;
    println!(
        "record=pfc_service case={name} decisions={decisions} reads={reads} \
         past_head={past_head} allocations={allocated}"
    );
    assert!(decisions > 0, "{name}: the fixture must serve PFC queues");
    let cap = match max_allocations {
        Allocations::PerDecision(per_decision) => per_decision * decisions,
        Allocations::Total(total) => total,
    };
    let mut over = Vec::new();
    if reads > MAX_READS_PER_DECISION * decisions {
        over.push(format!(
            "the PFC service paths read {reads} queued entries over {decisions} decisions, \
             above {MAX_READS_PER_DECISION} per decision"
        ));
    }
    if allocated > cap {
        over.push(format!(
            "the Scalar run made {allocated} allocations over {decisions} PFC decisions, above \
             {cap} ({max_allocations:?})"
        ));
    }
    assert!(over.is_empty(), "{name}: {}", over.join("; "));
}

/// An allocation cap for one Scalar run.
#[derive(Clone, Copy, Debug)]
enum Allocations {
    /// At most this many per `TxReady` decision at a PFC queue.
    PerDecision(u64),
    /// At most this many in the whole run.
    Total(u64),
}

/// On the small FIFO fixtures, building a full eligible list measured 5.6 to 9.3 allocations
/// per decision in release. The per-class order measured 0.5 to 1.7 in release and 1.1 to 2.8
/// in debug, including consistency checks.
const MAX_ALLOCATIONS_PER_DECISION: u64 = 4;

/// The full HPCC incast measured 6,448,319 allocations with whole-queue scans and
/// 1,749,235 with per-class ordering in release.
const MAX_HPCC_ALLOCATIONS: u64 = 2_000_000;

#[test]
fn roce_lossless_pfc_serves_within_budget() {
    assert_within_budget(
        "configs/roce/roce_lossless_pfc.toml",
        Allocations::PerDecision(MAX_ALLOCATIONS_PER_DECISION),
    );
}

#[test]
fn hostpfc_incast_serves_within_budget() {
    assert_within_budget(
        "configs/host_pfc/host_pfc_incast_lossless.toml",
        Allocations::PerDecision(MAX_ALLOCATIONS_PER_DECISION),
    );
}

#[test]
fn hostpfc_multi_qp_tcp_serves_within_budget() {
    assert_within_budget(
        "configs/host_pfc/host_pfc_multi_qp_tcp.toml",
        Allocations::PerDecision(MAX_ALLOCATIONS_PER_DECISION),
    );
}

#[test]
fn dcqcn_queue_pairs_with_separate_feedback_priority_serve_within_budget() {
    assert_within_budget(
        "configs/roce/roce_feedback_priority.toml",
        Allocations::PerDecision(MAX_ALLOCATIONS_PER_DECISION),
    );
}

/// The release-only HPCC incast averages 676 queued packets at a service decision.
#[test]
#[ignore = "release-only: 64 queue pairs on a 390-host Dragonfly embedding"]
fn hpcc_incast_serves_within_budget() {
    assert_within_budget(
        "configs/roce/hpcc_incast64_dragonfly.toml",
        Allocations::Total(MAX_HPCC_ALLOCATIONS),
    );
}

/// Summary runs measured more than 460,000 allocations per fixture with
/// four vectors and full scheduler snapshots, below 142,000 with two vectors
/// and snapshots reserved for full observation.
#[test]
fn pfc_round_robin_summary_stays_within_its_allocation_budget() {
    for name in [
        "configs/host_pfc/host_pfc_bidir_drr.toml",
        "configs/host_pfc/host_pfc_bidir_wrr.toml",
    ] {
        let (counts, allocated) = measure(&lower(name));
        assert!(counts.decisions > 0 && counts.reads > counts.decisions);
        println!(
            "record=pfc_round_robin case={name} decisions={} allocations={allocated}",
            counts.decisions
        );
        assert!(allocated <= 200_000, "{name}: {allocated} allocations");
    }
}
