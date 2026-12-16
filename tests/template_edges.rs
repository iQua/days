//! A small exact payload still needs its declared collective. All-local
//! collectives, including the optimizer tail, survive as fused compute time.
#![allow(unsafe_code)]

#[path = "support/workload_template.rs"]
mod fixture;

use days::scenario::compile_config;
use days_executor::{SimulationImage, StageRole};

// Track the largest single allocation on the calling test thread. A compact range which
// fails in its first segment must not allocate a visit vector proportional to its count.
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

struct AllocationProbe;
thread_local! {
    static MAX_ALLOCATION: Cell<usize> = const { Cell::new(0) };
}

fn record_allocation(bytes: usize) {
    let _ = MAX_ALLOCATION.try_with(|max| max.set(bytes.max(max.get())));
}

// SAFETY: forward each allocation and deallocation to System with its original layout.
unsafe impl GlobalAlloc for AllocationProbe {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        record_allocation(layout.size());
        unsafe { System.alloc(layout) }
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        record_allocation(size);
        unsafe { System.realloc(ptr, layout, size) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: AllocationProbe = AllocationProbe;

fn local_dense_text(seq: u64, nvlink_delay: u64) -> String {
    let template = fixture::dense_template("reduced")
        .replace("global_batch = 4", "global_batch = 1")
        .replace("dp = 4", "dp = 1")
        .replace("sequence_length = 128", &format!("sequence_length = {seq}"));
    fixture::scenario("reduced-dense-megatron.toml", &template)
        .replace("gpus = 32", "gpus = 8")
        .replace(
            "nvlink_delay_ns = 25",
            &format!("nvlink_delay_ns = {nvlink_delay}"),
        )
}

fn compile(text: String) -> Result<SimulationImage, String> {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("local-dense.toml");
    std::fs::write(&path, text).unwrap();
    compile_config(path).map_err(|err| err.to_string())
}

#[test]
fn a_32_byte_exact_ce_vector_cannot_disappear_across_eight_tp_ranks() {
    let err =
        compile(local_dense_text(8, 25)).expect_err("exact CE must reject a zero-byte ring chunk");
    assert!(err.contains("ce_max") && err.contains("zero"), "{err}");
}

#[test]
fn a_fully_local_step_keeps_its_terminal_optimizer_controls_in_the_compute_delay() {
    let durations = |p| {
        let image = compile(local_dense_text(128, p)).unwrap();
        assert_eq!(image.host_states.len(), 8);
        image
            .host_states
            .iter()
            .map(|host| {
                let stages: Vec<_> = host.stages.iter().flatten().collect();
                let [stage] = stages.as_slice() else {
                    panic!("one fused stage per rank");
                };
                let StageRole::Compute(compute) = stage.role else {
                    panic!("all eight ranks share a server");
                };
                compute.duration_ns
            })
            .collect::<Vec<_>>()
    };
    let base = durations(25);
    let slower = durations(26);
    // Each ring step traverses two NVLink hops. Two dense layers plus final
    // column issue nine AG/RS; embedding, three CE, the rerun vote and the three optimizer
    // controls issue eight AR. DP=1 leaves no cross-rank parameter or loss exchange.
    for (before, after) in base.iter().zip(slower) {
        assert_eq!(after - before, 2 * (9 * 7 + 8 * 14));
    }
}

#[test]
fn a_fully_local_template_checks_its_transport_before_fusion() {
    let err = compile(
        local_dense_text(128, 25).replace("flow_type = \"RoCE\"", "flow_type = \"unreliable\""),
    )
    .expect_err("unsupported transport on local collectives");
    assert!(err.contains("unreliable"), "{err}");
}

#[test]
fn world_norm_refuses_an_unrepresentable_ring_before_expanding_the_body() {
    let text = local_dense_text(128, 25)
        .replace("gpus = 8\n", "gpus = 8192\n")
        .replace("dp = 1 }", "dp = 1024 }")
        .replace("global_batch = 1\n", "global_batch = 1024\n");
    let err = compile(text).expect_err("mandatory world norm cannot be represented");
    assert!(
        err.contains("grad_norm_sum") && err.contains("8192"),
        "{err}"
    );
}

#[test]
fn an_overflow_in_the_first_segment_does_not_allocate_the_remaining_visits() {
    let scenario = include_str!("../configs/workloads/inkling-mini.toml");
    let (prefix, rest) = scenario.split_once("layers = [").unwrap();
    let (_, suffix) = rest.split_once("]\n").unwrap();
    let peak = |visits| {
        let input = format!(
            "{prefix}compute_ns = 9223372036854775807\nlayers = [{{first=0,count={visits},kind=\"moe\"}}]\n{suffix}"
        );
        MAX_ALLOCATION.with(|max| max.set(0));
        let error = compile(input).expect_err("first compute segment must overflow");
        let high = MAX_ALLOCATION.with(Cell::get);
        assert!(
            error.contains("compute") && error.contains("overflow"),
            "{error}"
        );
        high
    };
    let one = peak(1);
    let million = peak(1_000_000);
    println!(
        "record=compute_overflow_allocation one_visit_max_bytes={one} million_visits_max_bytes={million}"
    );
    assert!(
        million <= one + 1024,
        "largest allocation grew from {one} to {million} bytes"
    );
}
