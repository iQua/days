#![cfg(feature = "serving")]

use days::serving::{Arrivals, Request, generate_trace, read_trace};

const HEADER: &str = "id,arrival_ns,prompt_tokens,output_tokens\n";

#[test]
fn csv_preserves_integer_times_and_orders_ties_by_request_id() {
    let input = format!("{HEADER}9,9007199254740993,2,1\n4,3,1,7\n2,3,9,4\n");
    let trace = read_trace(input.as_bytes()).unwrap();
    assert_eq!(trace.iter().map(|r| r.id).collect::<Vec<_>>(), [2, 4, 9]);
    assert_eq!(
        trace[2],
        Request {
            id: 9,
            arrival_ns: 9_007_199_254_740_993,
            prompt_tokens: 2,
            output_tokens: 1,
        }
    );
    assert!(read_trace(HEADER.as_bytes()).unwrap().is_empty());
}

#[test]
fn rejects_malformed_or_ambiguous_requests() {
    for rows in [
        "1,0,2,3\n1,2,1,1",
        "0,0,0,1",
        "0,0,1,0",
        "0,1.5,2,1",
        "0,18446744073709551616,1,2",
        "0,0,1",
    ] {
        assert!(
            read_trace(format!("{HEADER}{rows}").as_bytes()).is_err(),
            "{rows}"
        );
    }
    assert!(read_trace("id,time,output_tokens,prompt_tokens\n".as_bytes()).is_err());
}

#[test]
fn seeded_arrivals_are_reproducible_with_a_fixed_mean() {
    for (arrivals, expected) in [
        (Arrivals::Poisson, [1582, 2686, 4012, 4770, 5193, 7248]),
        (
            Arrivals::Gamma { shape: 3 },
            [1337, 2416, 4799, 6162, 7915, 9297],
        ),
    ] {
        let lengths = (1..=6).map(|n| (n, 7 - n));
        let trace = generate_trace(7, arrivals, 1000, lengths.clone()).unwrap();
        assert_eq!(trace, generate_trace(7, arrivals, 1000, lengths).unwrap());
        for ((id, r), t) in trace.into_iter().enumerate().zip(expected) {
            assert_eq!((r.id, r.arrival_ns), (id as u64, t));
            assert_eq!((r.prompt_tokens, r.output_tokens), (r.id + 1, 6 - r.id));
        }
    }
}

#[test]
fn gamma_shape_controls_dispersion_and_sub_ns_gaps_accumulate() {
    let mut spreads = Vec::new();
    for arrivals in [Arrivals::Poisson, Arrivals::Gamma { shape: 4 }] {
        let trace = generate_trace(19, arrivals, 1, std::iter::repeat_n((1, 1), 10_000)).unwrap();
        assert!((9700..10300).contains(&trace.last().unwrap().arrival_ns));
        spreads.push(
            trace
                .windows(2)
                .map(|w| {
                    let gap = w[1].arrival_ns - w[0].arrival_ns;
                    gap.abs_diff(1).pow(2)
                })
                .sum::<u64>(),
        );
    }
    assert!(spreads[0] > 2 * spreads[1]);
}

#[test]
fn generation_rejects_invalid_parameters_and_overflow() {
    assert!(generate_trace(7, Arrivals::Gamma { shape: 0 }, 1, [(1, 1)]).is_err());
    assert!(generate_trace(7, Arrivals::Poisson, 0, [(1, 1)]).is_err());
    assert!(generate_trace(7, Arrivals::Poisson, 1, [(0, 1)]).is_err());
    assert!(generate_trace(7, Arrivals::Poisson, u64::MAX, [(1, 1)]).is_err());
}
