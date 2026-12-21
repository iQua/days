//! Power-of-two halving and doubling. Only the compiler and validation
//! reconstruct these slots. A packet carries no recursive schedule data.
#![allow(clippy::manual_is_multiple_of)]

use crate::CollectiveAlgorithm as Algorithm;

pub const fn selected(algorithm: Algorithm) -> bool {
    matches!(
        algorithm,
        Algorithm::RecursiveAllReduce
            | Algorithm::RecursiveReduceScatter
            | Algorithm::RecursiveAllGather
    )
}

/// The number of exchanges per phase, including zero for a singleton.
/// Check the rank and stage limits before allocating any rank-sized storage.
pub fn depth(n: u64, total: u64, both: bool) -> Option<u32> {
    if n == 0 || n > u32::MAX as u64 || total == 0 || total % n != 0 {
        return None;
    }
    let mut size = n;
    let mut k = 0;
    while size > 1 {
        if size % 2 != 0 {
            return None;
        }
        size /= 2;
        k += 1;
    }
    let phases = if both { 2 } else { 1 };
    if n * k as u64 * phases > u32::MAX as u64 {
        return None;
    }
    Some(k)
}

/// Bit-reversed rank order. Append each new bit on the left when the rank
/// is extended at the low end. The shorter rank's value is already present.
pub fn slots(n: u32) -> Vec<u32> {
    let mut slots = Vec::with_capacity(n as usize);
    slots.push(0);
    let mut rank = 1;
    while rank < n {
        let prefix = slots[(rank / 2) as usize] / 2;
        slots.push(prefix + (rank % 2) * (n / 2));
        rank += 1;
    }
    slots
}
