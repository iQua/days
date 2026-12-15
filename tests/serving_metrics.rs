#![cfg(feature = "serving")]

use days::serving::{Outcome, Percentiles, Request, Slo, goodput, metrics};

const SLO: Slo = Slo {
    ttft_ns: 10,
    tpot_ns: 5,
};

fn outcome(id: u64, output_tokens: u64, times: &[u64]) -> Outcome {
    Outcome {
        request: Request {
            id,
            arrival_ns: 100,
            prompt_tokens: 1,
            output_tokens,
        },
        prefill: 0,
        decode: 1,
        token_times_ns: times.to_vec(),
    }
}

#[test]
fn nearest_rank_percentiles_use_each_request_once() {
    let mut samples = (1..=100)
        .rev()
        .map(|i| outcome(i, 3, &[100 + i, 101 + i, 100 + 3 * i]))
        .collect::<Vec<_>>();
    let result = metrics(&samples, SLO).unwrap();
    let expected = Percentiles {
        p50: 50,
        p90: 90,
        p99: 99,
    };
    assert_eq!(result.ttft_ns, Some(expected));
    assert_eq!(result.tpot_ns, Some(expected));
    assert_eq!(
        result.end_to_end_ns,
        Some(Percentiles {
            p50: 150,
            p90: 270,
            p99: 297,
        })
    );
    assert_eq!(
        (result.total, result.completed, result.met_slo),
        (100, 100, 5)
    );
    samples.reverse();
    assert_eq!(metrics(&samples, SLO).unwrap(), result);
}

#[test]
fn exact_slo_boundaries_and_fractional_tpot() {
    let samples = [
        outcome(0, 3, &[110, 112, 120]), // Both at the inclusive limits.
        outcome(1, 3, &[110, 112, 121]), // 5.5 ns per output interval.
        outcome(2, 2, &[111, 112]),      // Late first token only.
    ];
    let result = metrics(&samples, SLO).unwrap();
    assert_eq!(result.met_slo, 1);
    assert_eq!(result.tpot_ns.unwrap().p99, 6);

    let large = outcome(3, 3, &[101, 102, u64::MAX]);
    let result = metrics(&[large], SLO).unwrap();
    assert_eq!(result.tpot_ns.unwrap().p99, (u64::MAX - 101) / 2);
}

#[test]
fn unfinished_requests_are_misses_and_single_tokens_need_no_interval() {
    let samples = [
        outcome(0, 1, &[110]),
        outcome(1, 3, &[111, 112]),
        outcome(2, 2, &[]),
    ];
    let result = metrics(&samples, SLO).unwrap();
    assert_eq!((result.total, result.completed, result.met_slo), (3, 1, 1));
    assert_eq!(result.ttft_ns.unwrap().p99, 11);
    assert_eq!(result.end_to_end_ns.unwrap().p99, 10);
    assert_eq!(result.tpot_ns, None);
}

#[test]
fn goodput_is_the_highest_offered_rate_meeting_ninety_percent() {
    let mut samples = (0..10).map(|i| outcome(i, 1, &[101])).collect::<Vec<_>>();
    let all = metrics(&samples, SLO).unwrap();
    samples[0].token_times_ns.clear();
    let ninety = metrics(&samples, SLO).unwrap();
    samples[1].token_times_ns.clear();
    let eighty = metrics(&samples, SLO).unwrap();
    let empty = metrics(&[], SLO).unwrap();
    assert_eq!(empty.ttft_ns, None);
    assert_eq!(
        goodput(&[(50, ninety), (60, eighty), (40, all), (70, empty)]),
        Some(50)
    );
    assert_eq!(goodput(&[(60, eighty), (70, empty)]), None);
    assert_eq!(goodput(&[]), None);
}

#[test]
fn invalid_marker_sequences_are_rejected() {
    for invalid in [
        outcome(0, 0, &[]),
        outcome(1, 1, &[99]),
        outcome(2, 3, &[101, 103, 102]),
        outcome(3, 1, &[101, 102]),
    ] {
        assert!(metrics(&[invalid], SLO).is_err());
    }
}
