//! Request-level latency and SLO attainment from observed token completion times.

use super::Outcome;

/// Inclusive latency limits in nanoseconds.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Slo {
    pub ttft_ns: u64,
    pub tpot_ns: u64,
}

/// Nearest-rank percentiles, in nanoseconds.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Percentiles {
    pub p50: u64,
    pub p90: u64,
    pub p99: u64,
}

fn percentiles(mut samples: Vec<u64>) -> Option<Percentiles> {
    if samples.is_empty() {
        return None;
    }
    samples.sort_unstable();
    let at = |p: u128| samples[(samples.len() as u128 * p).div_ceil(100) as usize - 1];
    Some(Percentiles {
        p50: at(50),
        p90: at(90),
        p99: at(99),
    })
}

/// One serving window. A latency distribution is absent if it has no observations.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Metrics {
    pub total: u64,
    pub completed: u64,
    /// Requests that completed and met both targets, out of `total`.
    pub met_slo: u64,
    pub ttft_ns: Option<Percentiles>,
    pub tpot_ns: Option<Percentiles>,
    pub end_to_end_ns: Option<Percentiles>,
}

/// TTFT ends when prefill returns the first token. The first interval in TPOT
/// includes KV transfer and any wait for decode admission.
/// Count unfinished requests as misses, retaining any observed time to first token.
/// Only complete responses supply end-to-end latency and mean time per output token
/// after the first. Rounding TPOT up preserves exact comparisons to integer limits.
/// A single-token response meets the TPOT target without supplying a TPOT sample.
pub fn metrics(outcomes: &[Outcome], slo: Slo) -> Result<Metrics, String> {
    let mut ttft = Vec::new();
    let mut tpot = Vec::new();
    let mut end_to_end = Vec::new();
    let mut met_slo = 0;
    for outcome in outcomes {
        let request = &outcome.request;
        let times = &outcome.token_times_ns;
        let count = times.len() as u64;
        if request.output_tokens == 0
            || count > request.output_tokens
            || times.first().is_some_and(|&t| t < request.arrival_ns)
            || !times.is_sorted()
        {
            return Err(format!("invalid token times for request {}", request.id));
        }
        let Some(&first) = times.first() else {
            continue;
        };
        let first_latency = first - request.arrival_ns;
        ttft.push(first_latency);
        if count < request.output_tokens {
            continue;
        }

        let last = times[times.len() - 1];
        end_to_end.push(last - request.arrival_ns);
        if count > 1 {
            let mean = (last - first).div_ceil(count - 1);
            tpot.push(mean);
            if mean > slo.tpot_ns {
                continue;
            }
        }
        if first_latency <= slo.ttft_ns {
            met_slo += 1;
        }
    }
    Ok(Metrics {
        total: outcomes.len() as u64,
        completed: end_to_end.len() as u64,
        met_slo,
        ttft_ns: percentiles(ttft),
        tpot_ns: percentiles(tpot),
        end_to_end_ns: percentiles(end_to_end),
    })
}

/// Highest offered rate with at least 90% SLO attainment, in the sweep's rate units.
/// Empty windows never qualify. Supply one summary per rate, in any order.
pub fn goodput(sweep: &[(u64, Metrics)]) -> Option<u64> {
    sweep
        .iter()
        .filter(|(_, m)| m.total != 0 && u128::from(m.met_slo) * 10 >= u128::from(m.total) * 9)
        .map(|(rate, _)| *rate)
        .max()
}
