//! Ring broadcast admission and stripe partition. No broadcast-specific
//! state survives outside the collective's ordinary stage records.

/// Check the ordinal bounds before the product. Every stripe sends at
/// least one byte along each of the n−1 hops.
pub fn fits(n: u64, total: u64, root: u32, channels: u64) -> bool {
    (root as u64) < n
        && n <= u32::MAX as u64
        && channels > 0
        && channels <= u32::MAX as u64
        && channels <= total
        && channels * (n - 1) <= u32::MAX as u64
}

/// Offset and length of stripe k, for k < channels. The last stripe
/// takes all bytes left over from the equal division.
pub fn stripe(total: u64, channels: u32, k: u32) -> (u64, u64) {
    let size = total / channels as u64;
    let offset = k as u64 * size;
    let bytes = if k + 1 == channels {
        total - offset
    } else {
        size
    };
    (offset, bytes)
}

/// Build rank-to-position lookups while checking a channel permutation.
/// The size check keeps `u32::MAX` distinct from every position.
pub fn inverse(ranks: &[u32]) -> Option<Vec<u32>> {
    let n = ranks.len();
    if n > u32::MAX as usize {
        return None;
    }
    let mut positions = vec![u32::MAX; n];
    let mut i = 0;
    while i < n {
        let rank = ranks[i] as usize;
        if rank >= n || positions[rank] != u32::MAX {
            break;
        }
        positions[rank] = i as u32;
        i += 1;
    }
    if i == n { Some(positions) } else { None }
}
