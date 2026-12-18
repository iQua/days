//! Per-token top-k is weighted sampling without replacement.
use days_executor::{RoutingSkew, SeededAllToAll};

fn fixture(skew: RoutingSkew) -> SeededAllToAll {
    SeededAllToAll {
        seed: 11,
        matrix: 3,
        group: 1,
        transpose: false,
        experts: 8,
        topk: 3,
        tokens: 2,
        bytes_per_copy: 2,
        skew,
    }
}

#[test]
fn selecting_every_expert_routes_each_token_once_to_every_expert() {
    for skew in [RoutingSkew::Uniform, RoutingSkew::Zipf1] {
        let matrix = SeededAllToAll {
            experts: 128,
            topk: 128,
            tokens: 8,
            bytes_per_copy: 4_608,
            ..fixture(skew)
        };
        assert_eq!(matrix.bytes(2).unwrap(), [0, 2_359_296, 2_359_296, 0]);
    }
}

#[test]
fn weighted_distinct_draws_reproduce_the_per_source_seed_and_transpose() {
    for (skew, expected, receipts) in [
        (
            RoutingSkew::Uniform,
            [0, 4, 4, 2, 4, 0, 0, 4, 2, 4, 0, 4, 4, 4, 0, 0],
            [6, 8, 3, 7],
        ),
        (
            RoutingSkew::Zipf1,
            [0, 6, 0, 2, 6, 0, 4, 0, 2, 6, 0, 0, 4, 4, 2, 0],
            [8, 9, 5, 2],
        ),
    ] {
        let matrix = fixture(skew);
        assert_eq!(matrix.bytes(4).unwrap(), expected);
        assert_eq!(matrix.received_copies(4).unwrap(), receipts);
        let adjoint = SeededAllToAll {
            transpose: true,
            ..matrix
        };
        assert_eq!(adjoint.received_copies(4).unwrap(), receipts);
        let reverse = adjoint.bytes(4).unwrap();
        for src in 0..4 {
            for dst in 0..4 {
                assert_eq!(reverse[dst * 4 + src], expected[src * 4 + dst]);
            }
        }
    }
}

#[test]
fn selecting_more_experts_than_exist_is_impossible() {
    let matrix = SeededAllToAll {
        topk: 9,
        ..fixture(RoutingSkew::Zipf1)
    };
    assert!(matrix.bytes(4).is_none());
}

#[test]
fn one_token_selects_each_expert_at_most_once() {
    // With one expert per rank, each remote byte names one choice. The
    // diagonal is omitted on the wire, so at most one choice can be missing.
    for skew in [RoutingSkew::Uniform, RoutingSkew::Zipf1] {
        for topk in 1..=8 {
            for seed in 0..16 {
                let params = SeededAllToAll {
                    seed,
                    matrix: 0,
                    group: 0,
                    transpose: false,
                    experts: 8,
                    topk,
                    tokens: 1,
                    bytes_per_copy: 1,
                    skew,
                };
                for row in params.bytes(8).unwrap().as_chunks::<8>().0 {
                    let remote = row.iter().sum::<u64>();
                    assert!(row.iter().all(|&copies| copies <= 1), "{params:?}: {row:?}");
                    assert!(remote == topk || remote + 1 == topk, "{params:?}: {row:?}");
                }
            }
        }
    }
}

#[test]
fn impossible_matrix_byte_size_returns_none() {
    // 2^62 entries fit in usize on this target, but their byte size does not.
    let ranks = 1_u64 << 31;
    let mut matrix = fixture(RoutingSkew::Uniform);
    matrix.experts = ranks;
    matrix.tokens = 0;
    assert_eq!(matrix.bytes(ranks), None);
}

#[test]
fn impossible_expert_table_returns_none_even_with_one_rank() {
    let mut matrix = fixture(RoutingSkew::Uniform);
    matrix.experts = 1_u64 << 61;
    assert_eq!(matrix.received_copies(1), None);
    matrix.tokens = 0;
    assert_eq!(matrix.bytes(1), Some(vec![0]));
}

#[cfg(target_pointer_width = "64")]
mod zipf_support {
    use std::alloc::{GlobalAlloc, Layout, System};
    use std::cell::Cell;

    use super::*;

    // Distinguish admission failure from allocation failure without reserving TiBs.
    #[global_allocator]
    static ALLOCATOR: Capped = Capped;
    struct Capped;
    thread_local! { static REFUSED: Cell<bool> = const { Cell::new(false) }; }

    // SAFETY: large allocations fail. All others use System with the original layout.
    unsafe impl GlobalAlloc for Capped {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            if layout.size() >= 1 << 40 {
                REFUSED.set(true);
                return std::ptr::null_mut();
            }
            unsafe { System.alloc(layout) }
        }

        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            unsafe { System.dealloc(ptr, layout) }
        }
    }

    #[test]
    fn only_draws_beyond_the_positive_weights_fail_before_reservation() {
        const LIMIT: u64 = 1 << 40;
        let mut matrix = SeededAllToAll {
            experts: LIMIT + 2,
            topk: LIMIT + 1,
            tokens: 1,
            ..fixture(RoutingSkew::Zipf1)
        };
        assert_eq!(matrix.bytes(2), None);
        assert!(!REFUSED.take());
        assert_eq!(matrix.received_copies(2), None);
        assert!(!REFUSED.take());

        matrix.tokens = 0;
        assert_eq!(matrix.bytes(2), Some(vec![0; 4]));
        matrix.tokens = 1;
        matrix.skew = RoutingSkew::Uniform;
        assert_eq!(matrix.bytes(2), None);
        assert!(REFUSED.take());
        matrix.skew = RoutingSkew::Zipf1;
        matrix.topk = LIMIT;
        assert_eq!(matrix.bytes(2), None);
        assert!(REFUSED.take());
    }
}
