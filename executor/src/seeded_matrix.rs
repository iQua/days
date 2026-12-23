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

/// Why compilation refuses a seeded all-to-all for its group.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Inadmissible {
    /// `experts` is not a positive multiple of the ranks.
    Experts,
    /// `topk` exceeds the distinct experts.
    Choices,
    /// The declared bytes per source differ from `tokens x topk x bytes_per_copy`, or it overflows.
    Size,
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

/// A matrix that cannot be derived: impossible parameters, overflow or a refused reservation.
#[derive(Debug)]
pub(crate) struct Refused;

/// The reservation boundary: an empty vector with room for `len` entries, or a refusal from the
/// allocator. Nothing else about memory is assumed.
pub(crate) trait Reserve {
    fn words(&self, len: usize) -> Result<Vec<u64>, Refused>;
    fn intervals(&self, len: usize) -> Result<Vec<(u64, u64)>, Refused>;
}

/// The process allocator, refusing a reservation instead of aborting.
struct Allocator;

impl Reserve for Allocator {
    fn words(&self, len: usize) -> Result<Vec<u64>, Refused> {
        reserved(len)
    }

    fn intervals(&self, len: usize) -> Result<Vec<(u64, u64)>, Refused> {
        reserved(len)
    }
}

/// Check the byte layout and reserve before filling any entries.
fn reserved<T>(len: usize) -> Result<Vec<T>, Refused> {
    let mut items = Vec::new();
    items.try_reserve_exact(len).map_err(|_| Refused)?;
    Ok(items)
}

/// A Fisher-Yates shuffle, from the last position down.
fn shuffle(order: &mut [u64], stream: &mut SplitMix64) {
    let mut index = order.len();
    while index > 1 {
        index -= 1;
        let other = stream.below(index as u64 + 1) as usize;
        order.swap(index, other);
    }
}

/// Lift a draw on the remaining weight into the cumulative weights: skip every removed interval
/// that starts at or below the point. Returns the point and the number of intervals before it.
fn restore(chosen: &[(u64, u64)], used: usize, draw: u64) -> (u64, usize) {
    let chosen = &chosen[..used];
    let mut point = draw;
    let mut position = 0;
    while position < chosen.len() {
        let (start, weight) = chosen[position];
        if point < start {
            return (point, position);
        }
        point += weight;
        position += 1;
    }
    (point, position)
}

/// The first expert whose cumulative weight exceeds `point`, the one whose interval holds it.
///
/// Each step adds up three comparisons. With one comparison per step, LLVM makes a jump of it on
/// x86, and random draws mispredict half of these jumps.
fn expert_at(cumulative: &[u64], point: u64) -> usize {
    let mut base = 0;
    let mut size = cumulative.len();
    while size >= 4 {
        let quarter = size / 4;
        let passed = usize::from(cumulative[base + quarter] <= point)
            + usize::from(cumulative[base + 2 * quarter] <= point)
            + usize::from(cumulative[base + 3 * quarter] <= point);
        base += passed * quarter;
        size -= 3 * quarter;
    }
    let end = base + size;
    let mut index = base;
    while index < end {
        base += usize::from(cumulative[index] <= point);
        index += 1;
    }
    base
}

/// Insert a removed interval at `position`, keeping the first `used + 1` sorted by start.
fn insert_interval(chosen: &mut [(u64, u64)], used: usize, position: usize, interval: (u64, u64)) {
    let tail = &mut chosen[position..used + 1];
    let mut index = tail.len() - 1;
    while index > 0 {
        tail[index] = tail[index - 1];
        index -= 1;
    }
    tail[0] = interval;
}

/// The draws of one matrix: cumulative expert weights and one token's removed intervals.
struct Sampler {
    /// Cumulative integer weights by expert.
    cumulative: Vec<u64>,
    /// The total weight.
    total: u64,
    /// The current token's removed intervals `(start, weight)`, sorted by start; `topk` slots.
    chosen: Vec<(u64, u64)>,
    /// Experts per rank.
    per_rank: usize,
}

impl Sampler {
    /// One draw from the remaining weight: the selected expert and its weight.
    fn select(&mut self, stream: &mut SplitMix64, used: usize, remaining: u64) -> (usize, u64) {
        let (point, position) = restore(&self.chosen, used, stream.below(remaining));
        let expert = expert_at(&self.cumulative, point);
        let start = if expert == 0 {
            0
        } else {
            self.cumulative[expert - 1]
        };
        let weight = self.cumulative[expert] - start;
        insert_interval(&mut self.chosen, used, position, (start, weight));
        (expert, weight)
    }

    /// One token's distinct experts, counted into its source's row.
    fn route_token(&mut self, stream: &mut SplitMix64, counts: &mut [u64], row: usize) {
        let mut remaining = self.total;
        let mut used = 0;
        while used < self.chosen.len() {
            let (expert, weight) = self.select(stream, used, remaining);
            remaining -= weight;
            counts[row + expert / self.per_rank] += 1;
            used += 1;
        }
    }

    /// Every token of one source, on that source's stream.
    fn route_source(
        &mut self,
        stream: &mut SplitMix64,
        tokens: u64,
        counts: &mut [u64],
        row: usize,
    ) {
        let mut token = 0;
        while token < tokens {
            self.route_token(stream, counts, row);
            token += 1;
        }
    }
}

impl SeededAllToAll {
    /// The cumulative weights of the experts in index order, given their popularity ranks, and
    /// their total.
    fn weigh(&self, order: &[u64], cumulative: &mut Vec<u64>) -> Result<u64, Refused> {
        let mut total = 0_u64;
        let mut index = 0;
        while index < order.len() {
            let weight = match self.skew {
                RoutingSkew::Uniform => 1,
                RoutingSkew::Zipf1 => ZIPF_SCALE / (order[index] + 1),
            };
            total = total.checked_add(weight).ok_or(Refused)?;
            cumulative.push(total);
            index += 1;
        }
        Ok(total)
    }

    /// Whether `ranks` ranks can draw the matrix: the experts are a positive multiple of the
    /// ranks, and each token's distinct choices fit within the experts with positive weight.
    fn samples(&self, ranks: u64) -> bool {
        ranks != 0
            && self.experts != 0
            && self.topk <= self.experts
            && !(self.topk > ZIPF_SCALE
                && self.tokens != 0
                && matches!(self.skew, RoutingSkew::Zipf1))
            && self.experts.is_multiple_of(ranks)
    }

    /// Dispatch copy counts by source and target, including copies retained locally.
    fn dispatch_counts(&self, ranks: u64, reserve: &impl Reserve) -> Result<Vec<u64>, Refused> {
        if !self.samples(ranks) {
            return Err(Refused);
        }
        self.tokens.checked_mul(self.topk).ok_or(Refused)?;
        let n = index(ranks)?;
        let experts = index(self.experts)?;
        let pairs = n.checked_mul(n).ok_or(Refused)?;
        let mut counts = reserve.words(pairs)?;
        counts.resize(pairs, 0_u64);
        if self.tokens == 0 || self.topk == 0 {
            return Ok(counts);
        }
        let key = mix(mix(mix(self.seed) ^ self.matrix) ^ self.group);
        let topk = self.topk as usize;
        let mut chosen = reserve.intervals(topk)?;
        chosen.resize(topk, (0, 0));
        let mut cumulative = reserve.words(experts)?;
        // The popularity order: a Fisher-Yates permutation of the experts.
        let mut order = reserve.words(experts)?;
        let mut expert = 0;
        while expert < self.experts {
            order.push(expert);
            expert += 1;
        }
        shuffle(&mut order, &mut SplitMix64(mix(key ^ 0x5045_524d)));
        let total = self.weigh(&order, &mut cumulative)?;
        let mut sampler = Sampler {
            cumulative,
            total,
            chosen,
            per_rank: (self.experts / ranks) as usize,
        };
        let mut source = 0;
        while source < n {
            let mut stream = SplitMix64(mix(key ^ (source as u64 + 1)));
            sampler.route_source(&mut stream, self.tokens, &mut counts, source * n);
            source += 1;
        }
        Ok(counts)
    }

    /// Copies accumulated on each expert rank after dispatch, including local copies.
    /// These counts always refer to the forward routing, including when sizing its adjoint.
    pub fn received_copies(&self, ranks: u64) -> Option<Vec<u64>> {
        self.received_copies_in(ranks, &Allocator).ok()
    }

    pub(crate) fn received_copies_in(
        &self,
        ranks: u64,
        reserve: &impl Reserve,
    ) -> Result<Vec<u64>, Refused> {
        let counts = self.dispatch_counts(ranks, reserve)?;
        let n = ranks as usize;
        let mut received = reserve.words(n)?;
        received.resize(n, 0_u64);
        let mut source = 0;
        while source < n {
            add_row(&mut received, &counts, source * n)?;
            source += 1;
        }
        Ok(received)
    }

    /// Row-major wire bytes. Locally retained copies use no wire bytes. Combine
    /// transposes the dispatch. Impossible dimensions and arithmetic overflow return None.
    pub fn bytes(&self, ranks: u64) -> Option<Vec<u64>> {
        self.bytes_in(ranks, &Allocator).ok()
    }

    pub(crate) fn bytes_in(&self, ranks: u64, reserve: &impl Reserve) -> Result<Vec<u64>, Refused> {
        let mut bytes = self.dispatch_counts(ranks, reserve)?;
        let n = ranks as usize;
        let mut source = 0;
        while source < n {
            scale_row(&mut bytes, n, source, self.bytes_per_copy)?;
            source += 1;
        }
        if self.transpose {
            transpose(&mut bytes, n);
        }
        Ok(bytes)
    }

    /// Admission for a group of `ranks` declaring `total_bytes` per source, in this order.
    pub fn admission(&self, ranks: u64, total_bytes: u64) -> Result<(), Inadmissible> {
        if self.experts == 0 || !self.experts.is_multiple_of(ranks) {
            return Err(Inadmissible::Experts);
        }
        if self.topk > self.experts {
            return Err(Inadmissible::Choices);
        }
        match self.routed_bytes_per_source() {
            Some(bytes) if bytes == total_bytes => Ok(()),
            _ => Err(Inadmissible::Size),
        }
    }

    /// The bytes each source routes, its own copies included: `tokens x topk x bytes_per_copy`.
    pub fn routed_bytes_per_source(&self) -> Option<u64> {
        match self.tokens.checked_mul(self.topk) {
            Some(copies) => copies.checked_mul(self.bytes_per_copy),
            None => None,
        }
    }
}

/// `value` as an index, if it fits.
fn index(value: u64) -> Result<usize, Refused> {
    let index = value as usize;
    if index as u64 == value {
        Ok(index)
    } else {
        Err(Refused)
    }
}

/// Add one source's row of copies to the receipts by target.
fn add_row(received: &mut [u64], counts: &[u64], row: usize) -> Result<(), Refused> {
    let mut target = 0;
    while target < received.len() {
        received[target] = received[target]
            .checked_add(counts[row + target])
            .ok_or(Refused)?;
        target += 1;
    }
    Ok(())
}

/// Clear the local copies of one source and scale its row to bytes.
fn scale_row(
    bytes: &mut [u64],
    n: usize,
    source: usize,
    bytes_per_copy: u64,
) -> Result<(), Refused> {
    bytes[source * n + source] = 0;
    let mut target = 0;
    while target < n {
        let pair = source * n + target;
        bytes[pair] = bytes[pair].checked_mul(bytes_per_copy).ok_or(Refused)?;
        target += 1;
    }
    Ok(())
}

/// Transpose an `n x n` row-major matrix in place.
fn transpose(bytes: &mut [u64], n: usize) {
    let mut source = 0;
    while source < n {
        swap_row(bytes, n, source);
        source += 1;
    }
}

/// Swap one row's entries below the diagonal with their transposed entries.
fn swap_row(bytes: &mut [u64], n: usize, source: usize) {
    let mut target = 0;
    while target < source {
        bytes.swap(source * n + target, target * n + source);
        target += 1;
    }
}
