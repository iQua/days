//! Check that both device backends evaluate each LP's future event list (FEL) root
//! once per round. The horizon sweep caches it for both worklist passes.
//!
//! These source checks count queries and cache accesses. `control_phase_grid.rs`
//! checks launch geometry and scratch sizing. The frozen anchors and four-backend
//! comparisons check the resulting state.

use days_executor::device_sizing::{ROUND_SCRATCH_CACHE_WORDS, round_scratch_words};

#[path = "support/kernel_span.rs"]
mod kernel_span;

use kernel_span::{CUDA_MARKER, METAL_MARKER, kernel_body, kernel_names};

const CUDA_KERNELS: &str = include_str!("../src/cuda_kernels.cu");
const METAL_KERNELS: &str = include_str!("../src/metal_kernels.metal");

fn cuda_kernel(entry: &str) -> &'static str {
    kernel_body(CUDA_KERNELS, CUDA_MARKER, entry)
}

fn metal_kernel(entry: &str) -> &'static str {
    kernel_body(METAL_KERNELS, METAL_MARKER, entry)
}

/// Each source span must end at the next kernel declaration. A search for the literal
/// `extern "C" __global__ void ` would miss CUDA kernels with `__launch_bounds__`
/// and include their code in the preceding kernel's access counts.
#[test]
fn each_kernel_span_stops_at_the_next_entry_point_whatever_form_it_takes() {
    let cuda = kernel_names(CUDA_KERNELS, CUDA_MARKER);
    assert!(
        cuda.contains(&"days_round".to_string()),
        "the `__launch_bounds__` entry form must be recognized, or the kernel before it absorbs \
         `days_round`: saw {cuda:?}",
    );
    // The attributed `days_round` entry immediately follows `days_round_prepare`.
    let prepare = cuda_kernel("days_round_prepare");
    assert!(
        !prepare.contains("days_round(") && !prepare.contains("active_index"),
        "CUDA `days_round_prepare`'s span must stop before `days_round`",
    );
    assert!(
        !prepare.contains("__launch_bounds__"),
        "no attribute from the NEXT kernel's declaration may appear in this span",
    );
    for (backend, names) in [
        ("CUDA", cuda),
        ("Metal", kernel_names(METAL_KERNELS, METAL_MARKER)),
    ] {
        for named in [
            "days_horizon_sweep",
            "days_horizon",
            "days_round_reset",
            "days_round_prepare",
            "days_round",
            "days_round_control_sweep",
            "days_round_control",
            "days_exchange_prefix",
            "days_exchange_scatter",
            "days_exchange_merge",
            "days_round_finalize_sweep",
            "days_round_finalize",
            "days_compact_gather",
        ] {
            assert!(
                names.contains(&named.to_string()),
                "{backend} extraction must see `{named}`; saw {names:?}",
            );
        }
    }
}

/// `days_horizon_sweep` queries each root once. Reset reads the cached result to
/// count eligible LPs and prepare reads it again to write the worklist.
#[test]
fn the_fel_root_query_is_evaluated_once_per_node_per_round() {
    for (backend, horizon, reset, prepare) in [
        (
            "CUDA",
            cuda_kernel("days_horizon_sweep"),
            cuda_kernel("days_round_reset"),
            cuda_kernel("days_round_prepare"),
        ),
        (
            "Metal",
            metal_kernel("days_horizon_sweep"),
            metal_kernel("days_round_reset"),
            metal_kernel("days_round_prepare"),
        ),
    ] {
        assert_eq!(
            horizon.matches("fel_root_time(").count(),
            1,
            "{backend} `days_horizon_sweep` must evaluate the FEL root exactly once per node",
        );
        assert_eq!(
            horizon.matches("store_fel_root(").count(),
            1,
            "{backend} `days_horizon_sweep` must publish that evaluation to the round scratch",
        );
        assert_eq!(
            reset.matches("fel_root_time(").count() + prepare.matches("fel_root_time(").count(),
            0,
            "{backend} worklist compaction must not re-evaluate the FEL root",
        );
        assert_eq!(
            reset.matches("load_fel_root(").count(),
            1,
            "{backend} `days_round_reset` must read one cached root while counting",
        );
        assert_eq!(
            prepare.matches("load_fel_root(").count(),
            1,
            "{backend} `days_round_prepare` must read one cached root while writing",
        );
    }
}

/// Each LP needs one word for the root time and one for validity. Even `u64::MAX`
/// is a legal event time, so it cannot serve as an empty-list sentinel.
/// The scratch region also holds the sweep partials and compaction counts.
#[test]
fn the_cache_is_two_words_per_lp() {
    assert_eq!(ROUND_SCRATCH_CACHE_WORDS, 2);
    const PARTIAL_WORDS: usize = 128 * 8;
    assert_eq!(round_scratch_words(0), Some(PARTIAL_WORDS + 1));
    // Open-loop k=32 fabric with 49,152 LPs.
    assert_eq!(round_scratch_words(49_152), Some(148_480));
    assert_eq!(round_scratch_words(1), Some(2 + PARTIAL_WORDS + 1));
    assert_eq!(round_scratch_words(usize::MAX), None);
}

/// The heap exchange uses one block of 1,024 lanes to assign node-ordered offsets.
/// Its chunk boundaries must stay independent of the configurable worklist grid.
#[test]
fn the_legacy_exchange_prefix_keeps_its_single_block_partition() {
    // Every way either language has of asking how wide the grid is.
    const GRID_WIDE: [&str; 6] = [
        "gridDim",
        "blockIdx",
        "blockDim",
        "threadgroups_per_grid",
        "threadgroup_position_in_grid",
        "threads_per_threadgroup",
    ];
    for (backend, prefix) in [
        ("CUDA", cuda_kernel("days_exchange_prefix")),
        ("Metal", metal_kernel("days_exchange_prefix")),
    ] {
        assert!(
            prefix.contains("ulong chunk = ") && prefix.contains("ulong remainder = "),
            "{backend} exchange prefix keeps the contiguous node-ordered chunk partition",
        );
        assert!(
            prefix.contains("/ 1024") && prefix.contains("% 1024"),
            "{backend} exchange prefix partitions by the literal 1,024 lanes",
        );
        for attribute in GRID_WIDE {
            assert!(
                !prefix.contains(attribute),
                "{backend} exchange prefix must not consult `{attribute}`",
            );
        }
    }
}
