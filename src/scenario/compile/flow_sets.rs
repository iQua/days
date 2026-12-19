//! Canonical explicit flows and set members, before any collective or compute stages.

use thiserror::Error;

use super::{ExplicitFlowKey, FlowInput, FlowKey, FlowSetKey};
use crate::topos::build::endpoints::{self, Draws, SampleError};
use crate::topos::build::grid::{self, GridError, GridSort};
use crate::topos::build::{HostAttachments, PairingPolicy};

/// Standard collection operations. Keys are ordered by their derived Ord implementations.
trait Tables {
    fn sort_explicit(&self, keys: &mut [ExplicitFlowKey]);
    fn sort_sets(&self, keys: &mut [FlowSetKey]);
    fn sort_hosts(&self, ids: &mut [usize]);
    fn contains(&self, ids: &[usize], host: u64) -> bool;
    fn reserve(&self, flows: &mut Vec<FlowInput>, count: usize) -> Result<(), String>;
}

struct Native;

impl Tables for Native {
    fn sort_explicit(&self, keys: &mut [ExplicitFlowKey]) {
        keys.sort_unstable();
    }

    fn sort_sets(&self, keys: &mut [FlowSetKey]) {
        keys.sort_unstable();
    }

    fn sort_hosts(&self, ids: &mut [usize]) {
        ids.sort_unstable();
    }

    fn contains(&self, ids: &[usize], host: u64) -> bool {
        ids.binary_search_by_key(&host, |&id| id as u64).is_ok()
    }

    fn reserve(&self, flows: &mut Vec<FlowInput>, count: usize) -> Result<(), String> {
        flows.try_reserve_exact(count).map_err(|e| e.to_string())
    }
}

#[derive(Debug, Error)]
pub(super) enum FlowError {
    #[error("flow table is too large: {0}")]
    Table(String),
    #[error("flow {0} -> {1} must use configured host attachments")]
    MissingHost(u64, u64),
    #[error("flow-set count exceeds the platform index domain")]
    Count,
    #[error("flow-set expansion is too large: {0}")]
    Expansion(String),
    #[error(transparent)]
    Sample(#[from] SampleError),
    #[error(transparent)]
    Grid(#[from] GridError),
}

// Reserve the full prefix once. On overflow, reserving each set in turn retains the first
// failing declaration and its diagnostic.
fn initial_capacity(explicit: usize, sets: &[FlowSetKey]) -> usize {
    let mut total = explicit;
    let mut i = 0;
    while i < sets.len() {
        let count = sets[i].flow_count;
        if count > (usize::MAX - total) as u64 {
            return explicit;
        }
        total += count as usize;
        i += 1;
    }
    total
}

// Equal keys form one run. The ordinal never exceeds the declaration index.
fn duplicate_ordinal<T: PartialEq>(keys: &[T], i: usize, previous: u64) -> u64 {
    if i > 0 && keys[i] == keys[i - 1] {
        previous + 1
    } else {
        0
    }
}

fn explicit_flows(
    tables: &impl Tables,
    hosts: &[usize],
    explicit: &[ExplicitFlowKey],
    capacity: usize,
) -> Result<Vec<FlowInput>, FlowError> {
    let mut flows = Vec::new();
    if let Err(error) = tables.reserve(&mut flows, capacity) {
        return Err(FlowError::Table(error));
    }
    let mut duplicate = 0;
    loop {
        if flows.len() == explicit.len() {
            return Ok(flows);
        }
        let i = flows.len();
        let semantic = explicit[i];
        if !tables.contains(hosts, semantic.source) || !tables.contains(hosts, semantic.target) {
            return Err(FlowError::MissingHost(semantic.source, semantic.target));
        }
        duplicate = duplicate_ordinal(explicit, i, duplicate);
        flows.push(FlowInput {
            key: FlowKey::Explicit {
                semantic,
                duplicate_ordinal: duplicate,
            },
            source: semantic.source,
            target: semantic.target,
            priority: semantic.priority,
            traffic: semantic.traffic,
            collective: None,
            compute: None,
        });
    }
}

fn append_members(
    flows: &mut Vec<FlowInput>,
    semantic: FlowSetKey,
    duplicate_ordinal: u64,
    pairs: &[(usize, usize)],
) {
    let mut i = 0;
    while i < pairs.len() {
        let (source, target) = pairs[i];
        let source = source as u64;
        let target = target as u64;
        flows.push(FlowInput {
            key: FlowKey::SetMember {
                semantic,
                duplicate_ordinal,
                member_ordinal: i as u64,
                source,
                target,
            },
            source,
            target,
            priority: semantic.priority,
            traffic: semantic.traffic,
            collective: None,
            compute: None,
        });
        i += 1;
    }
}

// Structural declarations leave rng untouched. Even an empty random declaration
// samples and, in distinct-source mode, shuffles the whole population.
fn endpoints_for(
    order: &impl GridSort,
    attachments: &HostAttachments,
    hosts: &[usize],
    policy: PairingPolicy,
    count: usize,
    rng: &mut impl Draws,
) -> Result<Vec<(usize, usize)>, FlowError> {
    Ok(match policy {
        PairingPolicy::Random => {
            endpoints::sample(hosts, attachments.distinct_sources(), rng, count)?
        }
        policy => grid::pairs(order, attachments.entries(), policy, count)?,
    })
}

fn assemble(
    tables: &impl Tables,
    order: &impl GridSort,
    attachments: &HostAttachments,
    explicit: &mut [ExplicitFlowKey],
    sets: &mut [FlowSetKey],
    rng: &mut impl Draws,
) -> Result<Vec<FlowInput>, FlowError> {
    tables.sort_explicit(explicit);
    tables.sort_sets(sets);
    // One canonical population for explicit membership and all random declarations.
    let mut hosts = attachments.host_ids().to_vec();
    tables.sort_hosts(&mut hosts);
    let capacity = initial_capacity(explicit.len(), sets);
    let mut flows = explicit_flows(tables, &hosts, explicit, capacity)?;
    if sets.is_empty() {
        return Ok(flows);
    }
    if hosts.len() < 2 {
        return Err(FlowError::Sample(SampleError::TooFewHosts));
    }

    let mut duplicate = 0;
    let mut i = 0;
    loop {
        if i == sets.len() {
            return Ok(flows);
        }
        let semantic = sets[i];
        duplicate = duplicate_ordinal(sets, i, duplicate);
        if semantic.flow_count > usize::MAX as u64 {
            return Err(FlowError::Count);
        }
        let count = semantic.flow_count as usize;
        if let Err(error) = tables.reserve(&mut flows, count) {
            return Err(FlowError::Expansion(error));
        }

        let pairs = endpoints_for(order, attachments, &hosts, semantic.pairing, count, rng)?;
        append_members(&mut flows, semantic, duplicate, &pairs);
        i += 1;
    }
}

pub(super) fn build(
    mut explicit: Vec<ExplicitFlowKey>,
    mut sets: Vec<FlowSetKey>,
    attachments: &HostAttachments,
    rng: &mut impl Draws,
) -> Result<Vec<FlowInput>, FlowError> {
    assemble(
        &Native,
        &grid::StdGridSort,
        attachments,
        &mut explicit,
        &mut sets,
        rng,
    )
}
