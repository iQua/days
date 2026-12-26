//! Both device backends retain winning service children and inline timer removal.

const CUDA: &str = include_str!("../src/cuda_kernels.cu");
const METAL: &str = include_str!("../src/metal_kernels.metal");

#[test]
fn metal_wraps_live_ring_indices_without_division() {
    let (events, kernels) = METAL.split_once("kernel void days_horizon_sweep(").unwrap();
    let merge = kernels
        .split_once("kernel void days_exchange_merge(")
        .unwrap()
        .1;
    // Only the audit keeps an independent remainder.
    for remainder in ["% capacity", "% max(capacity,", "% max(queue_meta["] {
        assert!(!events.contains(remainder), "{remainder} on the event path");
    }
    assert!(!merge.contains("stream_state[stream_base + 2] %"));
    assert!(events.contains("return index < capacity ? index : index - capacity;"));
}

#[test]
fn metal_control_minima_need_only_one_barrier_per_group() {
    for (kernel, helper, barriers) in [
        ("days_horizon_sweep", "reduce_control_group(", 0),
        // One barrier publishes the horizon and one exchanges counts per tile.
        ("days_horizon", "reduce_control_simd(", 2),
        ("days_round_control", "reduce_control_group(", 0),
    ] {
        let name = format!("kernel void {kernel}(");
        let body = METAL
            .split_once(&name)
            .unwrap()
            .1
            .split("\n}")
            .next()
            .unwrap();
        assert_eq!(
            body.matches("threadgroup_barrier(").count(),
            barriers,
            "{name}"
        );
        assert_eq!(body.matches(helper).count(), 1, "{name}");
    }
    let group = METAL
        .split_once("inline bool reduce_control_group(")
        .unwrap()
        .1;
    let group = group.split("\n}").next().unwrap();
    assert_eq!(group.matches("threadgroup_barrier(").count(), 1);
    assert!(group.contains("mem_flags::mem_device | mem_flags::mem_threadgroup"));
    assert_eq!(group.matches("reduce_control_simd(").count(), 2);
}

#[test]
fn metal_quadruples_drain_spacing_as_the_active_list_halves() {
    let (prepare, drain) = METAL.split_once("kernel void days_round(").unwrap();
    let prepare = prepare.rsplit_once("kernel void days_horizon(").unwrap().1;
    // Bound the expansion both per node and across the grid. The drain must
    // have exactly one owner for each rank, including a partial last group.
    assert!(prepare.contains("uint width [[threads_per_simdgroup]]"));
    assert!(prepare.contains("uint block_size = uint(params[P_ROUND_THREADS])"));
    assert!(prepare.contains("(2u << shift) <= width"));
    assert!(prepare.contains("(active << (shift / 2 + 1)) <= width * block_size"));
    assert!(prepare.contains("(active << shift) + block_size - 1"));
    assert!(drain.contains("uint active_index = slot >> shift;"));
    assert!(drain.contains("(slot & ((1u << shift) - 1)) != 0"));
    assert!(drain.contains("active_index >= control[C_ACTIVE]"));
}

#[test]
fn metal_retains_only_winning_children_that_fit_the_attempt() {
    let drain = METAL.split_once("kernel void days_round(").unwrap().1;
    let drain = drain
        .split_once("kernel void days_round_control(")
        .unwrap()
        .0;
    assert!(drain.contains("if (!has_continuation)"));
    assert_eq!(drain.matches("fel_peek(").count(), 1);
    assert_eq!(drain.matches("fel_pop_selected(").count(), 1);
    assert!(drain.contains("child_precedes_lp_next_key("));
    assert!(drain.contains("wins && dispatch_transitions + 1 < params[P_TRANSITION_CAPACITY]"));
    assert!(drain.contains("!has_continuation && !classified_push("));
}

#[test]
fn metal_merge_skips_an_empty_pair_without_reading_past_service() {
    let merge = METAL
        .split_once("kernel void days_exchange_merge(")
        .unwrap()
        .1;
    let (_, channels) = merge
        .split_once("if (stream >= params[P_SERVICE_STREAM_BASE])")
        .unwrap();
    let (_, second) = channels
        .split_once("stream_state[declared + index + 1]")
        .unwrap();
    let (_, pair) = second
        .split_once("if (second_stream < params[P_SERVICE_STREAM_BASE])")
        .unwrap();
    let (skip, _) = pair.split_once("if (written == 0)").unwrap();
    assert!(skip.contains("(written | second_written) == 0"));
    assert!(skip.contains("++index;"));
}

#[test]
fn cuda_retains_the_continuation_fast_path() {
    for token in [
        "L_SAME_TIME_CONTINUATIONS",
        "is_same_time_tx_ready_continuation",
        "counted_continuation",
        "has_continuation",
        "retain_continuation",
        "child_precedes_lp_next_key",
        "thread_stored_key_less",
        "build_child",
    ] {
        assert!(
            CUDA.contains(token),
            "CUDA must retain the same-time continuation token `{token}`",
        );
    }
}

#[test]
fn metal_forces_the_timer_heap_removal_inline_as_cuda_does() {
    // The queue-pair ACK/NACK handler shares `heap_remove_timer` with two other
    // callers. Inlining decisions can affect DCQCN runs even when they never
    // reach that handler. Interleaved runs of `dcqcn_1s_zero_xoff` measured
    // 811M host instructions with plain `inline`, 780M with forced inlining
    // and 777M without the queue-pair call site.
    assert!(
        CUDA.contains("__device__ __forceinline__ bool heap_remove_timer("),
        "CUDA's timer-heap removal must stay force-inlined",
    );
    assert!(
        METAL.contains("[[gnu::always_inline]] inline bool heap_remove_timer("),
        "Metal's timer-heap removal must be force-inlined like CUDA's",
    );
}

#[test]
fn metal_does_not_upload_spare_ring_capacity() {
    let upload = include_str!("../src/metal.rs")
        .split_once("impl MetalBuffers {")
        .unwrap()
        .1
        .split_once("fn bind(")
        .unwrap()
        .0;
    for plane in ["queue_records", "stream_records"] {
        assert!(upload.contains(&format!("PlaneSource::Ring(plan.{plane}.len())")));
    }
    assert!(!include_str!("../src/metal/viz.rs").contains("planes[10].as_slice()"));
}

#[test]
fn metal_builds_the_pause_mask_in_one_scan_of_the_word_positions() {
    let mask = METAL.split_once("inline ulong pfc_paused_mask(").unwrap().1;
    let mask = mask.split("\n}").next().unwrap();
    assert!(!mask.contains("pfc_priority_paused("));
    let (_, scan) = mask.split_once("word < words").unwrap();
    assert!(scan.contains("priority < 8"));
    assert!(scan.contains("priority * words"));
}
