//! Per-packet spraying and entropy-based multipath selection (R26).
//!
//! Follows Ultra Ethernet Specification 1.0.2 (January 2026) §§3.5.12.2, 3.5.12.7,
//! 3.6.16.1, and 3.6.16.3–3.6.16.4.
//!
//! Every selection, permutation, feedback FIFO, path-decoding, and channel-union
//! step in this module uses bounded indexed loops and Aeneas-supported integer
//! operations so it extracts directly into Lean (`proofs/Proof/Spray/`) without
//! external templates or a second reference implementation.

#![allow(
    clippy::implicit_saturating_sub,
    clippy::manual_is_multiple_of,
    clippy::manual_unwrap_or,
    clippy::question_mark,
    clippy::result_unit_err,
    clippy::too_many_arguments
)]

use crate::adaptive::AdaptiveState;
use crate::splitmix::mix;
use crate::{LinkId, PayloadId};

/// Upper bound on `entropy_count` (16-bit EV domain matching UE UDP source-port width).
pub const MAX_ENTROPY_COUNT: u32 = 65_536;

/// Frozen distinct 64-bit tags for `H(seed, tag, words)` (matching `Proof/Spray/Spec.lean`).
pub const TAG_FLOW_KEY: u64 = 0x5350_5241_595f_4b45;
pub const TAG_RANDOM: u64 = 0x5350_5241_595f_524e;
pub const TAG_OFFSET: u64 = 0x5350_5241_595f_4f46;
pub const TAG_STRIDE: u64 = 0x5350_5241_595f_5354;
pub const TAG_HOP: u64 = 0x5350_5241_595f_4850;

/// Data and its replies use the same direction word to hash the original endpoints.
pub const DIR_FORWARD: u64 = 0;

/// Sentinel index for empty head/tail/prev/next slots in the feedback blocked-EV FIFO.
pub const NONE_EV: u32 = u32::MAX;

/// Per-packet spraying mode configured under `[routing] policy = "Spray"`.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SprayMode {
    Random = 0,
    Permute = 1,
    Ecmp = 2,
    Feedback = 3,
    /// Only flows with PLB use the fabric. Other flows keep their declared routes.
    Static = 4,
    /// Each switch chooses the next link by the load of its ports (R27, [`crate::adaptive`]). The
    /// value of a packet is the rank of its path. It is 0 at the sender, and each choice refines it.
    Adaptive = 5,
}

/// Immutable per-scenario spraying configuration.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SprayConfig {
    pub mode: SprayMode,
    /// Entropy domain size `E` (`1..=65536`) for `Ecmp` and `Feedback`; `0` otherwise.
    pub entropy_count: u32,
    /// Saturation threshold percentage (`1..=100`) for `Feedback`; `0` otherwise.
    pub saturated_pct: u8,
    /// Positive penalty hold duration in nanoseconds for `Feedback`; `0` otherwise.
    pub hold_ns: u64,
}

impl SprayConfig {
    pub const STATIC: Self = Self {
        mode: SprayMode::Static,
        entropy_count: 0,
        saturated_pct: 0,
        hold_ns: 0,
    };
    pub const ADAPTIVE: Self = Self {
        mode: SprayMode::Adaptive,
        ..Self::STATIC
    };
}

/// Structured fabric geometry supported by per-packet spraying.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SprayFabricKind {
    /// Canonical k-ary FatTree: `param_a = leaves = k²/2`, `param_b = width = k/2`.
    FatTree = 0,
    /// SpectrumX Rail fabric: `param_a = asws`, `param_b = psws`.
    Rail = 1,
}

/// Compact, flow-independent fabric routing table for per-packet spraying.
///
/// Link slices are indexed by structured fabric coordinates so route decoding is O(1)
/// and completely independent of flow count:
/// - **FatTree** (`leaves = param_a`, `width = param_b`, `k = 2 * width`):
///   - `link_a`: `edge_to_agg[e * width + g]` (`leaves * width`)
///   - `link_b`: `agg_to_edge[(p * width + g) * width + i]` (`leaves * width`)
///   - `link_c`: `agg_to_core[(p * width + g) * width + c]` (`leaves * width`)
///   - `link_d`: `core_to_agg[(g * width + c) * k + p]` (`leaves * width`)
/// - **Rail** (`asws = param_a`, `psws = param_b`):
///   - `link_a`: `asw_to_psw[a * psws + p]` (`asws * psws`)
///   - `link_b`: `psw_to_asw[p * asws + a]` (`psws * asws`)
///   - `link_c`, `link_d`: empty.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SprayFabric {
    pub kind: SprayFabricKind,
    pub param_a: u32,
    pub param_b: u32,
    /// Attachment leaf switch index for each host slot (`0..host_states.len()`).
    pub host_switch: Vec<u32>,
    /// `Host -> Switch` uplink for each host slot.
    pub host_uplink: Vec<LinkId>,
    /// `Switch -> Host` downlink for each host slot.
    pub host_downlink: Vec<LinkId>,
    pub link_a: Vec<LinkId>,
    pub link_b: Vec<LinkId>,
    pub link_c: Vec<LinkId>,
    pub link_d: Vec<LinkId>,
}

/// Stack-allocated decoded physical link sequence for one candidate path (2, 4, or 6 links).
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DecodedPath {
    pub links: [LinkId; 6],
    pub len: u8,
}

/// Runtime-only per-flow cache of the active permutation epoch `(b, desc)`.
/// Completely derived from `(image.seed, flow_key, domain, epoch)` and never serialized.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct SprayEpochCache {
    pub epoch: u64,
    pub offset: u32,
    pub desc: bool,
    pub valid: bool,
}

/// Checkpointed feedback-mode state for one routed flow: permutation cursor plus an
/// O(1)-update time-ordered doubly-linked FIFO over `0..E` using two index arrays.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SprayFeedbackState {
    pub cursor: u64,
    /// Expiry timestamp per EV (`0` when unblocked; `> 0` when present in the FIFO).
    pub blocked_until: Vec<u64>,
    /// Previous EV in time-ordered FIFO (`NONE_EV` for head or absent).
    pub fifo_prev: Vec<u32>,
    /// Next EV in time-ordered FIFO (`NONE_EV` for tail or absent).
    pub fifo_next: Vec<u32>,
    pub fifo_head: u32,
    pub fifo_tail: u32,
    pub fifo_count: u32,
}

impl SprayFeedbackState {
    pub fn new(entropy_count: u32) -> Self {
        let len = entropy_count as usize;
        Self {
            cursor: 0,
            blocked_until: vec![0; len],
            fifo_prev: vec![NONE_EV; len],
            fifo_next: vec![NONE_EV; len],
            fifo_head: NONE_EV,
            fifo_tail: NONE_EV,
            fifo_count: 0,
        }
    }
}

/// Per-flow spraying metadata and checkpointed ordinal / feedback state.
#[derive(Clone, Eq, PartialEq)]
pub struct SprayFlowState {
    pub flow_key: u64,
    /// Host state slot (`0..host_states.len()`) of the flow's source host.
    pub src_slot: u32,
    /// Host state slot (`0..host_states.len()`) of the flow's target host.
    pub dst_slot: u32,
    /// Zero-based committed physical send ordinal `j`.
    pub send_ordinal: u64,
    /// Only sprayed flows with feedback keep a FIFO.
    pub feedback: Option<SprayFeedbackState>,
    /// Only labelled flows keep round counters and a directional reply key.
    pub plb: Option<Box<crate::plb::PlbFlow>>,
}

// The representation of a flow without PLB is part of its fingerprint.
impl std::fmt::Debug for SprayFlowState {
    fn fmt(&self, fmt: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut row = fmt.debug_struct("SprayFlowState");
        row.field("flow_key", &self.flow_key)
            .field("routed", &self.routed())
            .field("src_slot", &self.src_slot)
            .field("dst_slot", &self.dst_slot)
            .field("send_ordinal", &self.send_ordinal)
            .field("feedback", &self.feedback);
        if let Some(plb) = &self.plb {
            row.field("plb", plb);
        }
        row.finish()
    }
}

impl SprayFlowState {
    /// A fabric path connects distinct hosts. Static rows carry two zero slots.
    pub const fn routed(&self) -> bool {
        self.src_slot != self.dst_slot
    }

    /// The actual links, in transmission order, for an immutable packet choice.
    #[allow(clippy::question_mark)]
    #[inline(always)]
    pub(crate) fn path(
        &self,
        fabric: &SprayFabric,
        mode: SprayMode,
        seed: u64,
        reply: bool,
        value: u32,
    ) -> Option<DecodedPath> {
        if let Some(labelled) = &self.plb {
            let pair = crate::plb::PlbPair {
                seed,
                data_key: self.flow_key,
                feedback_key: labelled.feedback_key,
                src_slot: self.src_slot,
                dst_slot: self.dst_slot,
            };
            return crate::plb::path_of_label(fabric, pair, reply, value);
        }
        let Some(rank) = choice_to_rank(
            fabric.kind,
            fabric.param_a,
            fabric.param_b,
            mode,
            seed,
            self.flow_key,
            fabric.host_switch[self.src_slot as usize],
            fabric.host_switch[self.dst_slot as usize],
            value,
        ) else {
            return None;
        };
        let (src, dst) = self.slots(reply);
        decode_path_links(fabric, src, dst, rank)
    }

    /// Reverse the endpoints for replies.
    pub fn slots(&self, reply: bool) -> (usize, usize) {
        let (src, dst) = (self.src_slot as usize, self.dst_slot as usize);
        if reply { (dst, src) } else { (src, dst) }
    }
}

/// Immutable per-packet spray choice (path rank or entropy value), keyed by `PayloadId`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SprayPacketChoice {
    pub payload: PayloadId,
    pub value: u32,
}

/// Complete immutable + initial mutable spraying state attached to `SimulationImage`
/// when a flow uses a label or spraying.
#[derive(Clone, Eq, PartialEq)]
pub struct SprayImage {
    pub config: SprayConfig,
    pub fabric: SprayFabric,
    /// Dense table indexed by `FlowId.0`, length `image.flows.len()`.
    pub flows: Vec<SprayFlowState>,
    /// Live in-flight packet choices sorted by ascending `payload` (empty at `t = 0`).
    pub packet_choices: Vec<SprayPacketChoice>,
    /// Under adaptive routing, the memory of each switch, by its number in the fabric.
    pub switches: Vec<AdaptiveState>,
}

impl SprayImage {
    pub fn adaptive(&self) -> bool {
        matches!(self.config.mode, SprayMode::Adaptive)
    }
}

// The representation of an image without adaptive routing is part of its fingerprint.
impl std::fmt::Debug for SprayImage {
    fn fmt(&self, fmt: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut image = fmt.debug_struct("SprayImage");
        image
            .field("config", &self.config)
            .field("fabric", &self.fabric)
            .field("flows", &self.flows)
            .field("packet_choices", &self.packet_choices);
        if !self.switches.is_empty() {
            image.field("switches", &self.switches);
        }
        image.finish()
    }
}

/// Final/checkpoint spraying state returned in `RunResult` only on spray images.
#[derive(Clone, Eq, PartialEq)]
pub struct SprayRunState {
    pub flows: Vec<SprayFlowState>,
    pub packet_choices: Vec<SprayPacketChoice>,
    /// Full observation only: the choice of every data packet or reply with a departure or an arrival
    /// row, by ascending payload. A packet's path follows from its choice, not from
    /// `FlowDescriptor::route`.
    pub observed_choices: Vec<SprayPacketChoice>,
    /// Under adaptive routing, the memory of each switch, by its number in the fabric.
    pub switches: Vec<AdaptiveState>,
}

// The representation of a result without adaptive routing is part of its fingerprint.
impl std::fmt::Debug for SprayRunState {
    fn fmt(&self, fmt: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut state = fmt.debug_struct("SprayRunState");
        state
            .field("flows", &self.flows)
            .field("packet_choices", &self.packet_choices)
            .field("observed_choices", &self.observed_choices);
        if !self.switches.is_empty() {
            state.field("switches", &self.switches);
        }
        state.finish()
    }
}

/* =========================================================================
 * Seeded hash H(seed, tag, words) and flow key
 * ========================================================================= */

/// Exact seeded hash `H(seed, tag, words)` using `splitmix::mix`.
#[inline(always)]
pub fn hash_words(seed: u64, tag: u64, words: &[u64]) -> u64 {
    let mut x = mix(seed ^ tag);
    let mut i = 0_usize;
    while i < words.len() {
        x = mix(x ^ words[i]);
        i += 1;
    }
    x
}

/// Specialized 2-word `H(seed, tag, [w0, w1])` avoiding slice overhead on hot paths.
#[inline(always)]
pub const fn hash2(seed: u64, tag: u64, w0: u64, w1: u64) -> u64 {
    let x = mix(seed ^ tag);
    let x = mix(x ^ w0);
    mix(x ^ w1)
}

/// Specialized 4-word `H(seed, tag, [w0, w1, w2, w3])`.
#[inline(always)]
pub const fn hash4(seed: u64, tag: u64, w0: u64, w1: u64, w2: u64, w3: u64) -> u64 {
    let x = mix(seed ^ tag);
    let x = mix(x ^ w0);
    let x = mix(x ^ w1);
    let x = mix(x ^ w2);
    mix(x ^ w3)
}

/// Precomputed per-flow spray key from `image.seed`, canonical semantic seed, direction,
/// and canonical host endpoints.
#[inline(always)]
pub const fn flow_key(
    seed: u64,
    semantic_seed: u64,
    direction: u64,
    src_host: u64,
    dst_host: u64,
) -> u64 {
    hash4(
        seed,
        TAG_FLOW_KEY,
        semantic_seed,
        direction,
        src_host,
        dst_host,
    )
}

/* =========================================================================
 * Configuration and fabric checks
 * ========================================================================= */

/// Validates a `SprayConfig` against `SpraySpec.Config.valid`.
#[inline(always)]
pub const fn config_valid(cfg: SprayConfig) -> bool {
    match cfg.mode {
        SprayMode::Static | SprayMode::Adaptive | SprayMode::Random | SprayMode::Permute => {
            cfg.entropy_count == 0 && cfg.hold_ns == 0 && cfg.saturated_pct == 0
        }
        SprayMode::Ecmp => {
            cfg.entropy_count >= 1
                && cfg.entropy_count <= MAX_ENTROPY_COUNT
                && cfg.hold_ns == 0
                && cfg.saturated_pct == 0
        }
        SprayMode::Feedback => {
            cfg.entropy_count >= 1
                && cfg.entropy_count <= MAX_ENTROPY_COUNT
                && cfg.hold_ns >= 1
                && cfg.saturated_pct >= 1
                && cfg.saturated_pct <= 100
        }
    }
}

/// Checks structural dimensions of `SprayFabric` (no overflow, matching slice lengths).
pub fn fabric_shape_valid(fabric: &SprayFabric) -> bool {
    let hosts = fabric.host_switch.len();
    if fabric.host_uplink.len() != hosts || fabric.host_downlink.len() != hosts {
        return false;
    }
    let a = fabric.param_a as u64;
    let b = fabric.param_b as u64;
    match fabric.kind {
        SprayFabricKind::FatTree => {
            // leaves = k^2 / 2 = 2 * width^2, width = k / 2 >= 1.
            if b == 0 {
                return false;
            }
            let Some(bb) = b.checked_mul(b) else {
                return false;
            };
            let Some(expected_leaves) = bb.checked_mul(2) else {
                return false;
            };
            if a != expected_leaves {
                return false;
            }
            let Some(tier_links) = a.checked_mul(b) else {
                return false;
            };
            if tier_links > (usize::MAX as u64) {
                return false;
            }
            let tier_len = tier_links as usize;
            fabric.link_a.len() == tier_len
                && fabric.link_b.len() == tier_len
                && fabric.link_c.len() == tier_len
                && fabric.link_d.len() == tier_len
        }
        SprayFabricKind::Rail => {
            if a == 0 || b == 0 {
                return false;
            }
            let Some(cables) = a.checked_mul(b) else {
                return false;
            };
            if cables > (usize::MAX as u64) {
                return false;
            }
            let cable_len = cables as usize;
            fabric.link_a.len() == cable_len
                && fabric.link_b.len() == cable_len
                && fabric.link_c.is_empty()
                && fabric.link_d.is_empty()
        }
    }
}

/// Number `m` of equal-cost shortest paths between `src_sw` and `dst_sw`, or `0` if invalid.
#[inline(always)]
pub const fn candidate_count(
    kind: SprayFabricKind,
    param_a: u32,
    param_b: u32,
    src_sw: u32,
    dst_sw: u32,
) -> u32 {
    if param_a == 0 || param_b == 0 || src_sw >= param_a || dst_sw >= param_a {
        return 0;
    }
    match kind {
        SprayFabricKind::FatTree => {
            let width = param_b;
            if src_sw == dst_sw {
                1
            } else if src_sw / width == dst_sw / width {
                width
            } else {
                match width.checked_mul(width) {
                    Some(sq) => sq,
                    None => 0,
                }
            }
        }
        SprayFabricKind::Rail => {
            if src_sw == dst_sw {
                1
            } else {
                param_b
            }
        }
    }
}

/// Valid domain size of a packet's stored choice (`m` for `Random`/`Permute`, `E` for `Ecmp`/`Feedback`).
#[inline(always)]
pub const fn choice_domain(cfg: SprayConfig, m: u32) -> u32 {
    match cfg.mode {
        SprayMode::Static => 0,
        SprayMode::Random | SprayMode::Permute | SprayMode::Adaptive => m,
        SprayMode::Ecmp | SprayMode::Feedback => cfg.entropy_count,
    }
}

/* =========================================================================
 * Seeded affine permutation (UE 1.0.2 §3.6.16.3)
 * ========================================================================= */

/// Computes epoch parameters `(offset, desc)` for domain `d >= 1` and `epoch`.
#[inline(always)]
pub const fn epoch_params(seed: u64, key: u64, domain: u32, epoch: u64) -> (u32, bool) {
    if domain <= 1 {
        return (0, false);
    }
    let d = domain as u64;
    let b = (hash2(seed, TAG_OFFSET, key, epoch) % d) as u32;
    let desc = (hash2(seed, TAG_STRIDE, key, epoch) & 1) != 0;
    (b, desc)
}

/// Evaluates `(a * i + b) mod d` using bounded modular addition (`a = 1`) or subtraction
/// (`a = d - 1`). Caller ensures `domain >= 1`, `offset < domain`, `i < domain`.
#[inline(always)]
pub const fn permute_in_epoch(domain: u32, offset: u32, desc: bool, i: u32) -> u32 {
    if domain <= 1 {
        return 0;
    }
    if !desc {
        let gap = domain - i;
        if offset < gap {
            offset + i
        } else {
            offset - gap
        }
    } else if i <= offset {
        offset - i
    } else {
        domain - (i - offset)
    }
}

/// Stateless seeded permutation value at ordinal `j` on domain `d >= 1`.
#[inline(always)]
pub const fn permute(seed: u64, key: u64, domain: u32, j: u64) -> u32 {
    if domain <= 1 {
        return 0;
    }
    let d = domain as u64;
    let epoch = j / d;
    let i = (j % d) as u32;
    let (b, desc) = epoch_params(seed, key, domain, epoch);
    permute_in_epoch(domain, b, desc, i)
}

/// Returns `(offset, desc)` for `epoch`, using and refreshing `cache`.
#[inline(always)]
pub fn cached_epoch_params(
    seed: u64,
    key: u64,
    domain: u32,
    epoch: u64,
    cache: &mut SprayEpochCache,
) -> (u32, bool) {
    if domain <= 1 {
        return (0, false);
    }
    if cache.valid && cache.epoch == epoch {
        return (cache.offset, cache.desc);
    }
    let (offset, desc) = epoch_params(seed, key, domain, epoch);
    cache.epoch = epoch;
    cache.offset = offset;
    cache.desc = desc;
    cache.valid = true;
    (offset, desc)
}

/// Cached seeded permutation value at ordinal `j` on domain `d >= 1`.
#[inline(always)]
pub fn cached_permute(
    seed: u64,
    key: u64,
    domain: u32,
    j: u64,
    cache: &mut SprayEpochCache,
) -> u32 {
    if domain <= 1 {
        return 0;
    }
    let d = domain as u64;
    let epoch = j / d;
    let i = (j % d) as u32;
    let (offset, desc) = cached_epoch_params(seed, key, domain, epoch, cache);
    permute_in_epoch(domain, offset, desc, i)
}

/* =========================================================================
 * Oblivious selection steps (UE 1.0.2 §3.6.16.3)
 * ========================================================================= */

/// Committed injection in `Random` mode. Returns `(path_rank, j + 1)`.
#[inline(always)]
pub const fn select_random(seed: u64, key: u64, m: u32, j: u64) -> Option<(u32, u64)> {
    if m == 0 {
        return None;
    }
    let Some(next_j) = j.checked_add(1) else {
        return None;
    };
    let rank = if m == 1 {
        0
    } else {
        (hash2(seed, TAG_RANDOM, key, j) % (m as u64)) as u32
    };
    Some((rank, next_j))
}

/// Committed injection in `Permute` mode. Returns `(path_rank, j + 1)`.
#[inline(always)]
pub fn select_permute(
    seed: u64,
    key: u64,
    m: u32,
    j: u64,
    cache: &mut SprayEpochCache,
) -> Option<(u32, u64)> {
    if m == 0 {
        return None;
    }
    let Some(next_j) = j.checked_add(1) else {
        return None;
    };
    let rank = cached_permute(seed, key, m, j, cache);
    Some((rank, next_j))
}

/// Committed injection in `Ecmp` mode. Returns `(ev, j + 1)`.
#[inline(always)]
pub fn select_ecmp(
    seed: u64,
    key: u64,
    entropy_count: u32,
    j: u64,
    cache: &mut SprayEpochCache,
) -> Option<(u32, u64)> {
    if entropy_count == 0 {
        return None;
    }
    let Some(next_j) = j.checked_add(1) else {
        return None;
    };
    let ev = cached_permute(seed, key, entropy_count, j, cache);
    Some((ev, next_j))
}

/* =========================================================================
 * Per-switch ECMP hashing & structured coordinate path decoding
 * ========================================================================= */

/// Maps entropy value `ev` to a canonical path rank `< candidate_count` by hashing
/// `[key, ev, physical_switch_id, hop_idx]` modulo each branching switch's fanout.
#[inline(always)]
pub const fn ecmp_rank(
    kind: SprayFabricKind,
    param_a: u32,
    param_b: u32,
    seed: u64,
    key: u64,
    src_sw: u32,
    dst_sw: u32,
    ev: u32,
) -> Option<u32> {
    if param_a == 0 || param_b == 0 || src_sw >= param_a || dst_sw >= param_a {
        return None;
    }
    match kind {
        SprayFabricKind::FatTree => {
            let width = param_b;
            if src_sw == dst_sw {
                Some(0)
            } else if src_sw / width == dst_sw / width {
                let g = (hash4(seed, TAG_HOP, key, ev as u64, src_sw as u64, 0) % (width as u64))
                    as u32;
                Some(g)
            } else {
                let g = (hash4(seed, TAG_HOP, key, ev as u64, src_sw as u64, 0) % (width as u64))
                    as u32;
                let pod_s = src_sw / width;
                let a_src = param_a + pod_s * width + g;
                let c =
                    (hash4(seed, TAG_HOP, key, ev as u64, a_src as u64, 1) % (width as u64)) as u32;
                Some(g * width + c)
            }
        }
        SprayFabricKind::Rail => {
            if src_sw == dst_sw {
                Some(0)
            } else {
                let p = (hash4(seed, TAG_HOP, key, ev as u64, src_sw as u64, 0) % (param_b as u64))
                    as u32;
                Some(p)
            }
        }
    }
}

/// Converts a packet's stored choice (`path_rank` or `ev`) into its canonical path rank.
#[inline(always)]
pub const fn choice_to_rank(
    kind: SprayFabricKind,
    param_a: u32,
    param_b: u32,
    mode: SprayMode,
    seed: u64,
    key: u64,
    src_sw: u32,
    dst_sw: u32,
    choice: u32,
) -> Option<u32> {
    match mode {
        SprayMode::Static => None,
        SprayMode::Random | SprayMode::Permute | SprayMode::Adaptive => {
            let m = candidate_count(kind, param_a, param_b, src_sw, dst_sw);
            if choice < m { Some(choice) } else { None }
        }
        SprayMode::Ecmp | SprayMode::Feedback => {
            ecmp_rank(kind, param_a, param_b, seed, key, src_sw, dst_sw, choice)
        }
    }
}

/// Decodes canonical path rank `rank` for `(src_slot, dst_slot)` into its exact physical link
/// sequence `[LinkId; 6]` with length 2, 4, or 6 (zero allocation, O(1) indexed slices).
pub fn decode_path_links(
    fabric: &SprayFabric,
    src_slot: usize,
    dst_slot: usize,
    rank: u32,
) -> Option<DecodedPath> {
    if src_slot >= fabric.host_switch.len()
        || dst_slot >= fabric.host_switch.len()
        || src_slot >= fabric.host_uplink.len()
        || dst_slot >= fabric.host_downlink.len()
    {
        return None;
    }
    let src_sw = fabric.host_switch[src_slot];
    let dst_sw = fabric.host_switch[dst_slot];
    let m = candidate_count(fabric.kind, fabric.param_a, fabric.param_b, src_sw, dst_sw);
    if rank >= m {
        return None;
    }
    let up = fabric.host_uplink[src_slot];
    let down = fabric.host_downlink[dst_slot];
    let zero = LinkId(0);
    if src_sw == dst_sw {
        return Some(DecodedPath {
            links: [up, down, zero, zero, zero, zero],
            len: 2,
        });
    }
    match fabric.kind {
        SprayFabricKind::FatTree => {
            let width = fabric.param_b as usize;
            let k = width * 2;
            let s = src_sw as usize;
            let d = dst_sw as usize;
            let pod_s = s / width;
            let pod_d = d / width;
            let d_idx = d % width;
            if pod_s == pod_d {
                let g = rank as usize;
                let idx1 = s * width + g;
                let idx2 = (pod_s * width + g) * width + d_idx;
                if idx1 >= fabric.link_a.len() || idx2 >= fabric.link_b.len() {
                    return None;
                }
                Some(DecodedPath {
                    links: [
                        up,
                        fabric.link_a[idx1],
                        fabric.link_b[idx2],
                        down,
                        zero,
                        zero,
                    ],
                    len: 4,
                })
            } else {
                let r = rank as usize;
                let g = r / width;
                let c = r % width;
                let idx1 = s * width + g;
                let idx2 = (pod_s * width + g) * width + c;
                let idx3 = (g * width + c) * k + pod_d;
                let idx4 = (pod_d * width + g) * width + d_idx;
                if idx1 >= fabric.link_a.len()
                    || idx2 >= fabric.link_c.len()
                    || idx3 >= fabric.link_d.len()
                    || idx4 >= fabric.link_b.len()
                {
                    return None;
                }
                Some(DecodedPath {
                    links: [
                        up,
                        fabric.link_a[idx1],
                        fabric.link_c[idx2],
                        fabric.link_d[idx3],
                        fabric.link_b[idx4],
                        down,
                    ],
                    len: 6,
                })
            }
        }
        SprayFabricKind::Rail => {
            let asws = fabric.param_a as usize;
            let psws = fabric.param_b as usize;
            let s = src_sw as usize;
            let d = dst_sw as usize;
            let p = rank as usize;
            let idx1 = s * psws + p;
            let idx2 = p * asws + d;
            if idx1 >= fabric.link_a.len() || idx2 >= fabric.link_b.len() {
                return None;
            }
            Some(DecodedPath {
                links: [
                    up,
                    fabric.link_a[idx1],
                    fabric.link_b[idx2],
                    down,
                    zero,
                    zero,
                ],
                len: 4,
            })
        }
    }
}

/// Appends the cross-pod `agg -> core -> agg` hops for one aggregation group `g`.
fn collect_fattree_cross_pod_group_hops(
    fabric: &SprayFabric,
    pod_s: usize,
    pod_d: usize,
    width: usize,
    k: usize,
    g: usize,
    l1: LinkId,
    l4: LinkId,
    out: &mut Vec<(LinkId, Option<LinkId>)>,
) -> bool {
    let mut ok = true;
    let mut c = 0_usize;
    while ok && c < width {
        let idx2 = (pod_s * width + g) * width + c;
        let idx3 = (g * width + c) * k + pod_d;
        if idx2 >= fabric.link_c.len() || idx3 >= fabric.link_d.len() {
            ok = false;
        } else {
            let l2 = fabric.link_c[idx2];
            let l3 = fabric.link_d[idx3];
            out.push((l1, Some(l2)));
            out.push((l2, Some(l3)));
            out.push((l3, Some(l4)));
            c += 1;
        }
    }
    ok
}

/// Appends the exact deduplicated union of forward `(link, next_link_opt)` hops across all
/// `m` canonical candidate paths for `(src_slot, dst_slot)`.
pub fn collect_pair_forward_hops(
    fabric: &SprayFabric,
    src_slot: usize,
    dst_slot: usize,
    out: &mut Vec<(LinkId, Option<LinkId>)>,
) -> bool {
    if src_slot >= fabric.host_switch.len()
        || dst_slot >= fabric.host_switch.len()
        || src_slot >= fabric.host_uplink.len()
        || dst_slot >= fabric.host_downlink.len()
    {
        return false;
    }
    let src_sw = fabric.host_switch[src_slot];
    let dst_sw = fabric.host_switch[dst_slot];
    if candidate_count(fabric.kind, fabric.param_a, fabric.param_b, src_sw, dst_sw) == 0 {
        return false;
    }
    let up = fabric.host_uplink[src_slot];
    let down = fabric.host_downlink[dst_slot];
    if src_sw == dst_sw {
        out.push((up, Some(down)));
        out.push((down, None));
        return true;
    }
    match fabric.kind {
        SprayFabricKind::FatTree => {
            let width = fabric.param_b as usize;
            let k = width * 2;
            let s = src_sw as usize;
            let d = dst_sw as usize;
            let pod_s = s / width;
            let pod_d = d / width;
            let d_idx = d % width;
            if pod_s == pod_d {
                let mut ok = true;
                let mut g = 0_usize;
                while ok && g < width {
                    let idx1 = s * width + g;
                    let idx2 = (pod_s * width + g) * width + d_idx;
                    if idx1 >= fabric.link_a.len() || idx2 >= fabric.link_b.len() {
                        ok = false;
                    } else {
                        let l1 = fabric.link_a[idx1];
                        let l2 = fabric.link_b[idx2];
                        out.push((up, Some(l1)));
                        out.push((l1, Some(l2)));
                        out.push((l2, Some(down)));
                        g += 1;
                    }
                }
                if ok {
                    out.push((down, None));
                }
                ok
            } else {
                let mut ok = true;
                let mut g = 0_usize;
                while ok && g < width {
                    let idx1 = s * width + g;
                    let idx4 = (pod_d * width + g) * width + d_idx;
                    if idx1 >= fabric.link_a.len() || idx4 >= fabric.link_b.len() {
                        ok = false;
                    } else {
                        let l1 = fabric.link_a[idx1];
                        let l4 = fabric.link_b[idx4];
                        out.push((up, Some(l1)));
                        if !collect_fattree_cross_pod_group_hops(
                            fabric, pod_s, pod_d, width, k, g, l1, l4, out,
                        ) {
                            ok = false;
                        } else {
                            out.push((l4, Some(down)));
                            g += 1;
                        }
                    }
                }
                if ok {
                    out.push((down, None));
                }
                ok
            }
        }
        SprayFabricKind::Rail => {
            let asws = fabric.param_a as usize;
            let psws = fabric.param_b as usize;
            let s = src_sw as usize;
            let d = dst_sw as usize;
            let mut ok = true;
            let mut p = 0_usize;
            while ok && p < psws {
                let idx1 = s * psws + p;
                let idx2 = p * asws + d;
                if idx1 >= fabric.link_a.len() || idx2 >= fabric.link_b.len() {
                    ok = false;
                } else {
                    let l1 = fabric.link_a[idx1];
                    let l2 = fabric.link_b[idx2];
                    out.push((up, Some(l1)));
                    out.push((l1, Some(l2)));
                    out.push((l2, Some(down)));
                    p += 1;
                }
            }
            if ok {
                out.push((down, None));
            }
            ok
        }
    }
}

/* =========================================================================
 * Feedback-aware FIFO penalty queue and selection (UE 1.0.2 §3.6.16.4)
 * ========================================================================= */

/// Exact integer saturation predicate: `blocked_count * 100 >= E * saturated_pct`.
#[inline(always)]
pub const fn is_saturated(entropy_count: u32, saturated_pct: u8, blocked_count: u32) -> bool {
    (blocked_count as u64) * 100 >= (entropy_count as u64) * (saturated_pct as u64)
}

/// Expires all entries at the head of the time-ordered FIFO with `blocked_until[ev] <= now`.
pub fn feedback_expire(fb: &mut SprayFeedbackState, now: u64) {
    let n = fb.blocked_until.len();
    let mut guard = 0_usize;
    while fb.fifo_head != NONE_EV && guard < n {
        let head = fb.fifo_head as usize;
        if head >= n || fb.blocked_until[head] > now {
            break;
        }
        let next = fb.fifo_next[head];
        fb.blocked_until[head] = 0;
        fb.fifo_prev[head] = NONE_EV;
        fb.fifo_next[head] = NONE_EV;
        fb.fifo_head = next;
        if next == NONE_EV {
            fb.fifo_tail = NONE_EV;
        } else if (next as usize) < n {
            fb.fifo_prev[next as usize] = NONE_EV;
        }
        if fb.fifo_count > 0 {
            fb.fifo_count -= 1;
        }
        guard += 1;
    }
}

/// Records a marked congestion echo for `ev` at time `now` with constant `hold_ns`.
///
/// 1. Expires entries `<= now`.
/// 2. Computes `until = now + hold_ns` (returns `false` on overflow, `hold_ns == 0`, or `ev >= E`).
/// 3. If `ev` is already present with `blocked_until[ev] >= until`, leaves it unchanged
///    (`max(old, until) == old`); otherwise removes `ev` from its current FIFO position (if any)
///    and appends it to the tail with `blocked_until[ev] = until`.
pub fn feedback_penalize(fb: &mut SprayFeedbackState, hold_ns: u64, now: u64, ev: u32) -> bool {
    let n = fb.blocked_until.len();
    let idx = ev as usize;
    if hold_ns == 0 || idx >= n || fb.fifo_prev.len() != n || fb.fifo_next.len() != n {
        return false;
    }
    let Some(until) = now.checked_add(hold_ns) else {
        return false;
    };
    feedback_expire(fb, now);
    let old = fb.blocked_until[idx];
    if old != 0 {
        if old >= until {
            return true;
        }
        // Unlink `ev` from its current position before appending to the tail.
        let prev = fb.fifo_prev[idx];
        let next = fb.fifo_next[idx];
        if prev == NONE_EV {
            fb.fifo_head = next;
        } else {
            fb.fifo_next[prev as usize] = next;
        }
        if next == NONE_EV {
            fb.fifo_tail = prev;
        } else {
            fb.fifo_prev[next as usize] = prev;
        }
        fb.fifo_prev[idx] = NONE_EV;
        fb.fifo_next[idx] = NONE_EV;
        fb.fifo_count -= 1;
    }
    // Append `ev` at the tail.
    let tail = fb.fifo_tail;
    fb.blocked_until[idx] = until;
    fb.fifo_prev[idx] = tail;
    fb.fifo_next[idx] = NONE_EV;
    if tail == NONE_EV {
        fb.fifo_head = ev;
    } else {
        fb.fifo_next[tail as usize] = ev;
    }
    fb.fifo_tail = ev;
    fb.fifo_count += 1;
    true
}

/// Committed injection in `Feedback` mode at time `now` (UE 1.0.2 §3.6.16.4).
///
/// 1. Expires entries `<= now`.
/// 2. Fixes `epoch = cursor / E` and `start_i = cursor % E` and its permutation `(offset, desc)`.
/// 3. If `is_saturated(E, saturated_pct, fifo_count)`, ignores penalties for this selection and
///    advances `cursor` by 1.
/// 4. Otherwise walks at most `E` probes in that fixed permutation to the first unblocked EV,
///    advancing `cursor` by `step + 1` (consuming skipped positions).
///
/// Returns `(ev, next_send_ordinal)` on success, or `None` on invalid inputs or `u64` overflow.
pub fn feedback_select(
    seed: u64,
    key: u64,
    entropy_count: u32,
    saturated_pct: u8,
    now: u64,
    send_ordinal: u64,
    fb: &mut SprayFeedbackState,
    cache: &mut SprayEpochCache,
) -> Option<(u32, u64)> {
    if entropy_count == 0
        || saturated_pct == 0
        || saturated_pct > 100
        || fb.blocked_until.len() != entropy_count as usize
    {
        return None;
    }
    let Some(next_j) = send_ordinal.checked_add(1) else {
        return None;
    };
    feedback_expire(fb, now);
    let e64 = entropy_count as u64;
    let epoch = fb.cursor / e64;
    let start_i = (fb.cursor % e64) as u32;
    let (offset, desc) = cached_epoch_params(seed, key, entropy_count, epoch, cache);
    if is_saturated(entropy_count, saturated_pct, fb.fifo_count) {
        let Some(next_cursor) = fb.cursor.checked_add(1) else {
            return None;
        };
        let ev = permute_in_epoch(entropy_count, offset, desc, start_i);
        fb.cursor = next_cursor;
        return Some((ev, next_j));
    }
    let mut step = 0_u32;
    let mut idx = start_i;
    let mut found: Option<(u32, u32)> = None;
    while found.is_none() && step < entropy_count {
        let ev = permute_in_epoch(entropy_count, offset, desc, idx);
        if fb.blocked_until[ev as usize] == 0 {
            found = Some((ev, step));
        } else {
            step += 1;
            idx += 1;
            if idx == entropy_count {
                idx = 0;
            }
        }
    }
    let Some((ev, found_step)) = found else {
        return None;
    };
    let advance = (found_step as u64) + 1;
    let Some(next_cursor) = fb.cursor.checked_add(advance) else {
        return None;
    };
    fb.cursor = next_cursor;
    Some((ev, next_j))
}

/// Validates a checkpointed `SprayFeedbackState` FIFO: exact array lengths, acyclic
/// doubly-linked list covering exactly `{ ev | blocked_until[ev] != 0 }`, non-decreasing
/// expiry timestamps from head to tail, and cut consistency `until <= min_pending + hold_ns`.
pub fn feedback_fifo_valid(
    fb: &SprayFeedbackState,
    entropy_count: u32,
    hold_ns: u64,
    min_pending_time_ns: Option<u64>,
) -> bool {
    let n = entropy_count as usize;
    if entropy_count == 0
        || hold_ns == 0
        || fb.blocked_until.len() != n
        || fb.fifo_prev.len() != n
        || fb.fifo_next.len() != n
        || fb.fifo_count > entropy_count
    {
        return false;
    }
    let max_allowed_until = match min_pending_time_ns {
        Some(t) => match t.checked_add(hold_ns) {
            Some(v) => v,
            None => u64::MAX,
        },
        None => u64::MAX,
    };
    let mut visited = vec![false; n];
    let mut walked = 0_u32;
    let mut prev = NONE_EV;
    let mut cur = fb.fifo_head;
    let mut last_until = 0_u64;
    let mut ok = true;
    while ok && cur != NONE_EV {
        if walked >= fb.fifo_count {
            ok = false;
        } else {
            let idx = cur as usize;
            if idx >= n || visited[idx] || fb.fifo_prev[idx] != prev {
                ok = false;
            } else {
                let until = fb.blocked_until[idx];
                if until == 0 || until < last_until || until > max_allowed_until {
                    ok = false;
                } else {
                    visited[idx] = true;
                    last_until = until;
                    prev = cur;
                    cur = fb.fifo_next[idx];
                    walked += 1;
                }
            }
        }
    }
    if !ok || walked != fb.fifo_count || prev != fb.fifo_tail {
        return false;
    }
    let mut i = 0_usize;
    while ok && i < n {
        if !visited[i]
            && (fb.blocked_until[i] != 0
                || fb.fifo_prev[i] != NONE_EV
                || fb.fifo_next[i] != NONE_EV)
        {
            ok = false;
        } else {
            i += 1;
        }
    }
    ok
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Without adaptive routing both structs keep the derived `Debug` bytes that they had before it.
    #[test]
    fn a_plan_without_adaptive_routing_preserves_its_debug_format() {
        mod before {
            use super::super::{SprayConfig, SprayFabric, SprayFlowState, SprayPacketChoice};
            #[allow(dead_code)]
            #[derive(Debug)]
            pub struct SprayImage {
                pub config: SprayConfig,
                pub fabric: SprayFabric,
                pub flows: Vec<SprayFlowState>,
                pub packet_choices: Vec<SprayPacketChoice>,
            }
            #[allow(dead_code)]
            #[derive(Debug)]
            pub struct SprayRunState {
                pub flows: Vec<SprayFlowState>,
                pub packet_choices: Vec<SprayPacketChoice>,
                pub observed_choices: Vec<SprayPacketChoice>,
            }
        }
        let fabric = SprayFabric {
            kind: SprayFabricKind::Rail,
            param_a: 1,
            param_b: 1,
            host_switch: vec![0],
            host_uplink: vec![LinkId(0)],
            host_downlink: vec![LinkId(1)],
            link_a: vec![LinkId(2)],
            link_b: vec![LinkId(3)],
            link_c: Vec::new(),
            link_d: Vec::new(),
        };
        let choice = |payload, value| SprayPacketChoice {
            payload: PayloadId(payload),
            value,
        };
        let mut image = SprayImage {
            config: SprayConfig::STATIC,
            fabric: fabric.clone(),
            flows: Vec::new(),
            packet_choices: vec![choice(3, 1)],
            switches: Vec::new(),
        };
        let old = before::SprayImage {
            config: SprayConfig::STATIC,
            fabric,
            flows: Vec::new(),
            packet_choices: vec![choice(3, 1)],
        };
        assert_eq!(format!("{image:?}"), format!("{old:?}"));
        assert_eq!(format!("{image:#?}"), format!("{old:#?}"));
        let mut run = SprayRunState {
            flows: Vec::new(),
            packet_choices: vec![choice(3, 1)],
            observed_choices: vec![choice(2, 0)],
            switches: Vec::new(),
        };
        let old = before::SprayRunState {
            flows: Vec::new(),
            packet_choices: vec![choice(3, 1)],
            observed_choices: vec![choice(2, 0)],
        };
        assert_eq!(format!("{run:?}"), format!("{old:?}"));
        assert_eq!(format!("{run:#?}"), format!("{old:#?}"));
        image.switches.push(AdaptiveState::default());
        run.switches.push(AdaptiveState::default());
        for text in [format!("{image:?}"), format!("{run:?}")] {
            assert!(text.ends_with(", switches: [AdaptiveState { memory: None, decisions: 0 }] }"));
        }
    }
}
