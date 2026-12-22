//! One-domain NVLS. The compiler and the importer share the channel
//! partition and the indexing of nonhead peers. No packet depends on
//! this module once the stages have been validated.

/// Number of full-round stripes, remaining bytes, partial-round stride.
/// The last stride is aligned to 16 KiB and clipped to the payload.
/// The product and alignment can exceed u64 even when the result fits.
fn parts(total: u64, heads: u32, chunk: u64) -> (u64, u64, u64) {
    let h = heads as u128;
    let full = (total as u128 / (h * chunk as u128) * h) as u64;
    let rest = total - full * chunk;
    let aligned = (rest as u128).div_ceil(h).div_ceil(16384) * 16384;
    (full, rest, aligned.min(rest as u128) as u64)
}

/// Count only head slots that have bytes. Requires positive heads and chunk.
pub fn count(total: u64, heads: u32, chunk: u64) -> u64 {
    let (full, rest, tail) = parts(total, heads, chunk);
    if rest == 0 {
        full
    } else {
        full + rest.div_ceil(tail)
    }
}

/// One reduction timer and two messages per nonhead per nonempty stripe.
pub fn fits(n: u64, total: u64, heads: u64, chunk: u64, reduce: u64) -> bool {
    n >= 2
        && n <= u32::MAX as u64
        && total != 0
        && heads != 0
        && heads <= n
        && chunk != 0
        && reduce != 0
        && count(total, heads as u32, chunk) as u128 * (2 * n - 1) as u128 <= u32::MAX as u128
}

/// Byte offset and size of nonempty stripe j in a shape accepted by fits.
pub fn stripe(total: u64, heads: u32, chunk: u64, j: u32) -> (u64, u64) {
    let (full, rest, tail) = parts(total, heads, chunk);
    let index = j as u64;
    if index < full {
        (index * chunk, chunk)
    } else {
        let offset = total - rest + (index - full) * tail;
        (offset, tail.min(total - offset))
    }
}

/// The ordered heads are unique rank indices.
pub fn distinct(heads: &[u32], n: u32) -> bool {
    let mut seen = vec![false; n as usize];
    let mut i = 0;
    while i < heads.len() {
        let h = heads[i];
        if h >= n || seen[h as usize] {
            return false;
        }
        seen[h as usize] = true;
        i += 1;
    }
    true
}

/// Participants have already been checked for existence and uniqueness.
pub fn placed(hosts: &[u64], width: u32) -> bool {
    if width == 0 || hosts.is_empty() {
        return false;
    }
    let server = hosts[0] / width as u64;
    let mut i = 1;
    while i < hosts.len() {
        if hosts[i] / width as u64 != server {
            return false;
        }
        i += 1;
    }
    true
}

/// Inverse of step, for 1 ≤ i < n.
pub fn peer(head: u32, i: u32) -> u32 {
    if i <= head { i - 1 } else { i }
}

/// Channels form a dense interval starting at the physical server width.
pub fn channel(width: u32, j: u32) -> u32 {
    width + j
}

/// A private singleton in the upper half of the planner's 63-bit compute
/// namespace. The compiler bounds the group ordinal before expansion.
pub fn timer_id(gid: u64, j: u32) -> u64 {
    (1_u64 << 62) + gid * (1_u64 << 32) + j as u64
}

/// One head timer performs the reduction and serializes the result once.
/// Concurrent stripes at this head share its port. The number of receivers
/// does not enter this calculation. Under fits, k < 2^31, so even the
/// widened product of the concurrency, bytes and bit times fits u128.
pub fn timer(rate: u64, reduce: u64, bytes: u64, k: u32, heads: u32, j: u32) -> Option<u64> {
    let concurrent = 1 + (k - 1 - j % heads) / heads;
    let work = concurrent as u128 * bytes as u128;
    let duration = reduce as u128 + (work * 8_000_000_000).div_ceil(rate as u128);
    if duration > u64::MAX as u128 {
        None
    } else {
        Some(duration as u64)
    }
}

/// Immutable placement for one nonempty stripe. Reused when resolving
/// successors, including ranks that never own a stripe.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Slot {
    pub channel: u32,
    pub head: u32,
    pub chunk: (u64, u64),
    pub duration: u64,
}

/// Called only after checking fits, placement and the channel interval.
#[allow(clippy::question_mark)] // Extract the explicit option branch.
pub fn slots(
    total: u64,
    heads: &[u32],
    chunk: u64,
    reduce: u64,
    width: u32,
    rate: u64,
    k: u32,
) -> Option<Vec<Slot>> {
    let h = heads.len() as u32;
    let mut out = Vec::with_capacity(k as usize);
    let mut j = 0;
    while j < k {
        let part = stripe(total, h, chunk, j);
        let Some(duration) = timer(rate, reduce, part.1, k, h, j) else {
            return None;
        };
        out.push(Slot {
            channel: channel(width, j),
            head: heads[(j % h) as usize],
            chunk: part,
            duration,
        });
        j += 1;
    }
    Some(out)
}
