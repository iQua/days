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
