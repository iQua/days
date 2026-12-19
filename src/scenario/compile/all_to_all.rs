//! The ordered rank pairs of an all-to-all that carry bytes.
//!
//! In an all-to-all of `n` ranks, the stage `(rank, step)` for `step` in `1..n` sends
//! `pair_bytes[rank * n + target]` bytes from `rank` to `target = (rank + step) % n`, if that
//! entry is positive. Lowering, its exact reservation and the completion sets all read the pairs
//! here, so they agree on which pairs exist.

/// The consumer of an all-to-all's nonempty pairs.
pub(super) trait Stages<E> {
    /// The stage `(rank, step)` sends `bytes` from `rank` to `target`.
    fn send(&mut self, rank: u32, step: u32, target: u32, bytes: u64) -> Result<(), E>;
}

impl<E, F: FnMut(u32, u32, u32, u64) -> Result<(), E>> Stages<E> for F {
    fn send(&mut self, rank: u32, step: u32, target: u32, bytes: u64) -> Result<(), E> {
        self(rank, step, target, bytes)
    }
}

/// The nonempty sends of `rank` by step, and whether there is any.
pub(super) fn sends<E>(
    pair_bytes: &[u64],
    n: u32,
    rank: u32,
    stages: &mut impl Stages<E>,
) -> Result<bool, E> {
    let mut any = false;
    let mut step = 1;
    while step < n {
        let target = (rank + step) % n;
        let bytes = pair_bytes[rank as usize * n as usize + target as usize];
        if bytes != 0 {
            any = true;
            stages.send(rank, step, target, bytes)?;
        }
        step += 1;
    }
    Ok(any)
}

/// The nonempty sends to `rank` by step, each named by its sender's stage.
pub(super) fn receipts<E>(
    pair_bytes: &[u64],
    n: u32,
    rank: u32,
    stages: &mut impl Stages<E>,
) -> Result<(), E> {
    let mut step = 1;
    while step < n {
        let source = (rank + n - step) % n;
        let bytes = pair_bytes[source as usize * n as usize + rank as usize];
        if bytes != 0 {
            stages.send(source, step, rank, bytes)?;
        }
        step += 1;
    }
    Ok(())
}

/// The number of nonempty pairs.
pub(super) fn count(pair_bytes: &[u64], n: u32) -> u64 {
    let mut total = 0;
    let mut rank = 0;
    while rank < n {
        total += row_count(pair_bytes, n, rank);
        rank += 1;
    }
    total
}

/// The number of nonempty sends of `rank`.
fn row_count(pair_bytes: &[u64], n: u32, rank: u32) -> u64 {
    let mut total = 0;
    let mut step = 1;
    while step < n {
        let target = (rank + step) % n;
        if pair_bytes[rank as usize * n as usize + target as usize] != 0 {
            total += 1;
        }
        step += 1;
    }
    total
}
