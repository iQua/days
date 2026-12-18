//! The seeded per-pair routing matrix of an imbalanced all-to-all.
//!
//! It is image semantics: the lowering sizes each pair's stage from it, the image keeps the
//! parameters of every seeded collective ([`crate::SimulationImage::seeded_all_to_alls`]), and
//! LeanGuard re-derives the same matrix from the progress certificate (pure `Nat` arithmetic in
//! `lean/LeanGuard/Days/Collective/SeededMatrix.lean`). Every draw is an integer.

use crate::splitmix::mix;

// Integer Zipf weights are positive exactly at popularity ranks below this scale.
const ZIPF_SCALE: u64 = 1 << 40;

/// The skew of the seeded routing matrix's expert popularity.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum RoutingSkew {
    /// Every expert equally likely.
    Uniform,
    /// Expert of popularity rank `p` has weight `floor(2^40 / (p + 1))`, an integer Zipf(1) over
    /// a seeded permutation of the experts.
    Zipf1,
}

/// The seeded, deterministic per-pair bytes of an imbalanced all-to-all.
///
/// Each source rank routes `tokens x topk` copies to distinct experts per token, drawn from the popularity weights
/// with an integer SplitMix64 stream; expert `e` lives on rank `e / (experts / n)`. A pair's bytes
/// are its copies times `bytes_per_copy`; copies to the source itself are not sent. `matrix` and
/// `group` distinguish the matrices of one scenario (a layer and microbatch, an EP group); the
/// expert permutation is one per `(seed, matrix, group)`. `transpose` returns the matrix's
/// transpose (an MoE combine sends back what its dispatch sent). Every draw is an integer: no
/// floating point anywhere.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct SeededAllToAll {
    pub seed: u64,
    pub matrix: u64,
    pub group: u64,
    pub transpose: bool,
    pub experts: u64,
    pub topk: u64,
    pub tokens: u64,
    pub bytes_per_copy: u64,
    pub skew: RoutingSkew,
}

/// A SplitMix64 stream.
struct SplitMix64(u64);

impl SplitMix64 {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut value = self.0;
        value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        value ^ (value >> 31)
    }

    /// A draw in `0..bound` (`bound > 0`), by remainder: deterministic, with a bias below
    /// `bound / 2^64`.
    fn below(&mut self, bound: u64) -> u64 {
        self.next() % bound
    }
}

/// Check the byte layout and reserve before filling any entries.
fn reserved<T>(len: usize) -> Option<Vec<T>> {
    let mut items = Vec::new();
    items.try_reserve_exact(len).ok()?;
    Some(items)
}

impl SeededAllToAll {
    /// Dispatch copy counts by source and target, including copies retained locally.
    fn dispatch_counts(&self, ranks: u64) -> Option<Vec<u64>> {
        if ranks == 0
            || self.experts == 0
            || self.topk > self.experts
            || (self.topk > ZIPF_SCALE && self.tokens != 0 && self.skew == RoutingSkew::Zipf1)
            || !self.experts.is_multiple_of(ranks)
        {
            return None;
        }
        self.tokens.checked_mul(self.topk)?;
        let n = usize::try_from(ranks).ok()?;
        let experts = usize::try_from(self.experts).ok()?;
        let pairs = n.checked_mul(n)?;
        let mut counts = reserved(pairs)?;
        counts.resize(pairs, 0_u64);
        if self.tokens == 0 || self.topk == 0 {
            return Some(counts);
        }
        let per_rank = self.experts / ranks;
        let key = mix(mix(mix(self.seed) ^ self.matrix) ^ self.group);
        // The popularity order: a Fisher-Yates permutation of the experts.
        let mut chosen = reserved::<(u64, u64)>(self.topk as usize)?;
        let mut cumulative = reserved(experts)?;
        let mut order = reserved(experts)?;
        order.extend(0..self.experts);
        let mut stream = SplitMix64(mix(key ^ 0x5045_524d));
        for index in (1..experts).rev() {
            let other = usize::try_from(stream.below(index as u64 + 1)).ok()?;
            order.swap(index, other);
        }
        // Cumulative integer weights by expert.
        let mut total = 0_u64;
        for &popularity in &order {
            let weight = match self.skew {
                RoutingSkew::Uniform => 1,
                RoutingSkew::Zipf1 => ZIPF_SCALE / (popularity + 1),
            };
            total = total.checked_add(weight)?;
            cumulative.push(total);
        }
        for source in 0..n {
            let mut stream = SplitMix64(mix(key ^ (source as u64 + 1)));
            for _ in 0..self.tokens {
                let mut remaining = total;
                chosen.clear();
                for _ in 0..self.topk {
                    // Draw from the remaining weight, then skip the already selected
                    // intervals to recover a point in the original cumulative weights.
                    let mut draw = stream.below(remaining);
                    let mut position = 0;
                    for &(start, weight) in &chosen {
                        if draw < start {
                            break;
                        }
                        draw += weight;
                        position += 1;
                    }
                    let expert = cumulative.partition_point(|&upper| upper <= draw);
                    let start = if expert == 0 {
                        0
                    } else {
                        cumulative[expert - 1]
                    };
                    let weight = cumulative[expert] - start;
                    chosen.insert(position, (start, weight));
                    remaining -= weight;
                    let target = expert / per_rank as usize;
                    counts[source * n + target] += 1;
                }
            }
        }
        Some(counts)
    }

    /// Copies accumulated on each expert rank after dispatch, including local copies.
    /// These counts always refer to the forward routing, including when sizing its adjoint.
    pub fn received_copies(&self, ranks: u64) -> Option<Vec<u64>> {
        let counts = self.dispatch_counts(ranks)?;
        let mut received = reserved(ranks as usize)?;
        received.resize(ranks as usize, 0_u64);
        for row in counts.chunks_exact(received.len()) {
            for (total, &copies) in received.iter_mut().zip(row) {
                *total = total.checked_add(copies)?;
            }
        }
        Some(received)
    }

    /// Row-major wire bytes. Locally retained copies use no wire bytes. Combine
    /// transposes the dispatch. Impossible dimensions and arithmetic overflow return None.
    pub fn bytes(&self, ranks: u64) -> Option<Vec<u64>> {
        let mut bytes = self.dispatch_counts(ranks)?;
        let n = ranks as usize;
        for source in 0..n {
            bytes[source * n + source] = 0;
            for target in 0..n {
                let pair = &mut bytes[source * n + target];
                *pair = pair.checked_mul(self.bytes_per_copy)?;
            }
        }
        if self.transpose {
            for source in 0..n {
                for target in 0..source {
                    bytes.swap(source * n + target, target * n + source);
                }
            }
        }
        Some(bytes)
    }

    /// The bytes each source routes, its own copies included: `tokens x topk x bytes_per_copy`.
    pub fn routed_bytes_per_source(&self) -> Option<u64> {
        self.tokens
            .checked_mul(self.topk)?
            .checked_mul(self.bytes_per_copy)
    }
}
