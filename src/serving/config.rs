use std::collections::BTreeSet;

use days_executor::RoutingSkew;

use crate::scenario::{workload::Transport, workload_transport_mtu};
use crate::topos::rail::RailTopology;

use super::Request;

pub const DEFAULT_DECISION_NS: u64 = 1_000_000;
pub(super) const BLOCK_TOKENS: u64 = 16;

/// A rectangular iteration profile. Rows are batch token counts, columns are
/// context lengths. Both axes increase strictly. All durations are positive.
#[derive(Clone, Debug)]
pub struct IterationTable {
    tokens: Vec<u64>,
    contexts: Vec<u64>,
    ns: Vec<Vec<u64>>,
}

impl IterationTable {
    pub fn new(tokens: Vec<u64>, contexts: Vec<u64>, ns: Vec<Vec<u64>>) -> Result<Self, String> {
        let valid = |axis: &[u64]| !axis.is_empty() && axis.windows(2).all(|p| p[0] < p[1]);
        if !valid(&tokens)
            || !valid(&contexts)
            || ns.len() != tokens.len()
            || ns
                .iter()
                .any(|row| row.len() != contexts.len() || row.contains(&0))
        {
            return Err(
                "expected increasing axes and a rectangular table of positive durations".into(),
            );
        }
        Ok(Self {
            tokens,
            contexts,
            ns,
        })
    }

    pub fn constant(ns: u64) -> Result<Self, String> {
        Self::new(vec![1], vec![0], vec![vec![ns]])
    }

    /// Interpolate along context first, then batch tokens. Clamp to the
    /// profiled range and round down to integer ns after each interpolation.
    pub fn lookup(&self, batch_tokens: u64, context: u64) -> u64 {
        fn interpolate(axis: &[u64], x: u64, at: impl Fn(usize) -> u64) -> u64 {
            let hi = axis.partition_point(|&v| v < x);
            if hi == 0 {
                return at(0);
            }
            if hi == axis.len() {
                return at(hi - 1);
            }
            let (lo_x, hi_x) = (axis[hi - 1], axis[hi]);
            let weighted = u128::from(at(hi - 1)) * u128::from(hi_x - x)
                + u128::from(at(hi)) * u128::from(x - lo_x);
            (weighted / u128::from(hi_x - lo_x)) as u64
        }
        interpolate(&self.tokens, batch_tokens, |i| {
            interpolate(&self.contexts, context, |j| self.ns[i][j])
        })
    }
}

/// Instance IDs follow rank-group order, all prefill replicas then all decode
/// replicas. A dense group is one server-local TP instance. An MoE group is EP.
#[derive(Clone, Debug)]
pub struct Pool {
    pub ranks: Vec<Vec<u64>>,
    pub max_num_seqs: usize,
    pub max_num_batched_tokens: u64,
    /// Per instance, in 16-token pages.
    pub kv_blocks: u64,
    pub times: IterationTable,
}

#[derive(Clone, Copy, Debug)]
pub enum PrefillRouting {
    RoundRobin,
    LeastTokens,
}

/// Choose the decode replica at arrival. Equal hop counts or inbound bytes
/// favor fewer outstanding KV blocks, including requests still in prefill.
/// Remaining ties go to the lowest instance ID.
#[derive(Clone, Debug)]
pub enum Placement {
    RoundRobin,
    /// Outstanding decode tokens, including requests still in prefill.
    LeastTokens,
    /// Sum of the final KV footprints of all assigned, unfinished requests.
    LeastBlocks,
    /// Hops from prefill replica (row) to decode replica (column).
    FewestHops(Vec<Vec<u64>>),
    /// Bytes between observed prefill completion and KV marker completion.
    LeastInboundBytes,
}

impl Placement {
    /// Count fabric links between the first GPUs of the two groups, even
    /// when KV spans several ranks. Same-server transfers cross no fabric links.
    pub fn fewest_hops(rail: &RailTopology, prefill: &Pool, decode: &Pool) -> Result<Self, String> {
        let rail = rail.profile();
        let leader = |group: &[u64]| {
            group
                .first()
                .copied()
                .filter(|&r| r < u64::from(rail.gpus))
                .map(|r| r as u32)
                .ok_or("missing or out-of-range KV endpoint")
        };
        let targets = decode
            .ranks
            .iter()
            .map(|group| leader(group))
            .collect::<Result<Vec<_>, _>>()?;
        let mut hops = Vec::with_capacity(prefill.ranks.len());
        for group in &prefill.ranks {
            let src = leader(group)?;
            let row = targets
                .iter()
                .map(|&dst| {
                    if rail.server_of(src) == rail.server_of(dst) {
                        0
                    } else if rail.asw_of(src) == rail.asw_of(dst) {
                        2
                    } else {
                        4
                    }
                })
                .collect();
            hops.push(row);
        }
        Ok(Self::FewestHops(hops))
    }
}

/// Each layer dispatches and combines at the configured skew. The seeded
/// matrix takes equal source counts, so the final stripe is padded to EP width.
/// The iteration profile supplies total compute time, divided evenly across
/// the two compute stages per layer and one final marker.
#[derive(Clone, Debug)]
pub struct Moe {
    pub layers: u32,
    pub seed: u64,
    pub experts: u64,
    pub top_k: u64,
    pub bytes_per_copy: u64,
    pub skew: RoutingSkew,
    pub transport: Transport,
}

#[derive(Clone, Debug)]
pub struct Config {
    /// Both decision latency and stop spacing D, in ns.
    pub decision_ns: u64,
    /// Exclusive, may truncate the final cell.
    pub stop_ns: u64,
    pub prefill: Pool,
    pub decode: Pool,
    pub routing: PrefillRouting,
    pub placement: Placement,
    pub kv_bytes_per_token: u64,
    pub kv_transport: Transport,
    /// When present, every decode instance runs seeded expert-parallel steps.
    pub moe: Option<Moe>,
}

impl Config {
    pub(super) fn instance(&self, id: usize) -> (&Pool, &[u64]) {
        let p = self.prefill.ranks.len();
        if id < p {
            (&self.prefill, &self.prefill.ranks[id])
        } else {
            (&self.decode, &self.decode.ranks[id - p])
        }
    }

    pub(super) fn validate(&self, requests: &[Request]) -> Result<(), String> {
        if self.decision_ns == 0 || self.stop_ns == 0 || self.kv_bytes_per_token == 0 {
            return Err("decision latency, window and KV bytes per token must be positive".into());
        }
        let mut hosts = BTreeSet::new();
        for pool in [&self.prefill, &self.decode] {
            if pool.ranks.is_empty()
                || pool.max_num_seqs == 0
                || pool.max_num_batched_tokens == 0
                || pool.kv_blocks == 0
            {
                return Err(
                    "each pool needs replicas and positive sequence, token and page limits".into(),
                );
            }
            for group in &pool.ranks {
                if group.is_empty() || group.iter().any(|&host| !hosts.insert(host)) {
                    return Err("rank groups must be nonempty and hosts must be unique".into());
                }
            }
        }
        if let Placement::FewestHops(hops) = &self.placement {
            if hops.len() != self.prefill.ranks.len()
                || hops.iter().any(|row| row.len() != self.decode.ranks.len())
            {
                return Err("expected a hop count for every prefill/decode pair".into());
            }
        }
        for t in std::iter::once(&self.kv_transport).chain(self.moe.iter().map(|m| &m.transport)) {
            if t.flow_type != "RoCE" {
                return Err("serving requires RoCE transports".into());
            }
            workload_transport_mtu(&t.flow_type, t.priority, &t.traffic)
                .map_err(|e| e.to_string())?;
        }
        if let Some(m) = &self.moe {
            if m.layers == 0
                || m.layers > u32::MAX / 2
                || m.top_k == 0
                || m.top_k > m.experts
                || m.bytes_per_copy == 0
                || self
                    .decode
                    .ranks
                    .iter()
                    .any(|r| r.len() < 2 || !m.experts.is_multiple_of(r.len() as u64))
            {
                return Err("invalid MoE layers, routing parameters or EP group size".into());
            }
            let stages = u64::from(m.layers) * 2 + 1;
            if self.decode.times.ns.iter().flatten().any(|&ns| ns < stages) {
                return Err("MoE duration must cover every compute stage and final marker".into());
            }
        }
        for r in requests {
            let total = r
                .prompt_tokens
                .checked_add(r.output_tokens)
                .ok_or("context length overflow")?;
            if r.prompt_tokens.div_ceil(BLOCK_TOKENS) > self.prefill.kv_blocks
                || total.div_ceil(BLOCK_TOKENS) > self.decode.kv_blocks
            {
                return Err(format!(
                    "request {} cannot fit even on an empty instance",
                    r.id
                ));
            }
            let bytes = r
                .prompt_tokens
                .checked_mul(self.kv_bytes_per_token)
                .ok_or("KV byte count overflow")?;
            // The workload compiler requires at least one byte per rank.
            if bytes < 2 {
                return Err("KV SendRecv requires at least two bytes".into());
            }
        }
        Ok(())
    }
}
