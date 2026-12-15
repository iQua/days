//! Normalized request traces and reproducible arrival processes.

use std::collections::BTreeSet;
use std::io::Read;

#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Deserialize)]
pub struct Request {
    pub id: u64,
    pub arrival_ns: u64,
    pub prompt_tokens: u64,
    pub output_tokens: u64,
}

impl Request {
    fn check_lengths(&self) -> Result<(), String> {
        if self.prompt_tokens == 0 || self.output_tokens == 0 {
            return Err(format!(
                "request {} requires positive prompt and output lengths",
                self.id
            ));
        }
        Ok(())
    }
}

pub(super) fn validate_trace(requests: &[Request]) -> Result<(), String> {
    let mut ids = BTreeSet::new();
    for request in requests {
        request.check_lengths()?;
        if !ids.insert(request.id) {
            return Err(format!("duplicate request id {}", request.id));
        }
    }
    Ok(())
}

/// Read CSV with header `id,arrival_ns,prompt_tokens,output_tokens`.
/// Rows are returned in arrival order, breaking ties by request ID.
pub fn read_trace(reader: impl Read) -> Result<Vec<Request>, String> {
    let mut csv = csv::Reader::from_reader(reader);
    let fields = ["id", "arrival_ns", "prompt_tokens", "output_tokens"];
    if !csv.headers().map_err(|e| e.to_string())?.iter().eq(fields) {
        return Err(format!("expected CSV header {}", fields.join(",")));
    }
    let mut requests: Vec<Request> = csv
        .deserialize()
        .collect::<Result<_, _>>()
        .map_err(|e| e.to_string())?;
    validate_trace(&requests)?;
    requests.sort_unstable_by_key(|r| (r.arrival_ns, r.id));
    Ok(requests)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Arrivals {
    /// Independent exponential gaps.
    Poisson,
    /// Gamma gaps with positive integer shape (Erlang). Shape 1 is Poisson.
    Gamma { shape: u8 },
}

// SplitMix64, matching the seeded expert matrix's private stream.
fn uniform(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut x = *state;
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

// Von Neumann's exponential sampler, in Q64. Given initial fraction x,
// the chance of at least n successive decreases is x^n/n!. An even run
// therefore accepts x with probability exp(-x). Each retry adds one.
fn exponential(state: &mut u64) -> Option<u128> {
    let mut whole = 0_u128;
    loop {
        let fraction = uniform(state);
        let mut last = fraction;
        let mut even = true;
        loop {
            let next = uniform(state);
            if next >= last {
                break;
            }
            even = !even;
            last = next;
        }
        if even {
            return Some(whole + u128::from(fraction));
        }
        whole = whole.checked_add(1 << 64)?;
    }
}

/// Draw one gap per (prompt, output) pair, including before request 0.
/// The mean gap is fixed across shapes. Fractional nanoseconds carry
/// between requests, so sub-nanosecond gaps can produce equal timestamps.
pub fn generate_trace(
    mut seed: u64,
    arrivals: Arrivals,
    mean_interval_ns: u64,
    lengths: impl IntoIterator<Item = (u64, u64)>,
) -> Result<Vec<Request>, String> {
    let shape = match arrivals {
        Arrivals::Poisson => 1,
        Arrivals::Gamma { shape } => shape,
    };
    if shape == 0 || mean_interval_ns == 0 {
        return Err("arrival shape and mean interval must be positive".into());
    }

    let mut elapsed = 0_u128;
    let mut requests = Vec::new();
    for (prompt_tokens, output_tokens) in lengths {
        let mut sum = 0_u128;
        for _ in 0..shape {
            let sample = exponential(&mut seed).ok_or("exponential sample overflow")?;
            sum = sum.checked_add(sample).ok_or("gamma sample overflow")?;
        }
        elapsed = (sum / u128::from(shape))
            .checked_mul(u128::from(mean_interval_ns))
            .and_then(|gap| elapsed.checked_add(gap))
            .ok_or("arrival time exceeds u64 nanoseconds")?;
        let request = Request {
            id: requests.len() as u64,
            arrival_ns: (elapsed >> 64) as u64,
            prompt_tokens,
            output_tokens,
        };
        request.check_lengths()?;
        requests.push(request);
    }
    Ok(requests)
}
