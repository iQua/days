//! Only CUDA uses the same-time continuation fast path. Both backends inline timer removal.

const CUDA: &str = include_str!("../src/cuda_kernels.cu");
const METAL: &str = include_str!("../src/metal_kernels.metal");

#[test]
fn metal_omits_the_cuda_continuation_fast_path() {
    for token in [
        "DAYS_ENABLE_SAME_TIME_CONTINUATION_FAST_PATH",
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
            !METAL.contains(token),
            "Metal must omit O1.3 token `{token}` instead of retaining dead continuation plumbing",
        );
    }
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
            "CUDA must retain its independently tuned O1.3 token `{token}`",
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
