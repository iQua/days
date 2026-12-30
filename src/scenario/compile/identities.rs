//! Identities and the image's stage tables: each collective's identity, duplicate ordinal and
//! stages, each compute group's stages, the seeded matrix and issue stream tables, the canonical
//! order of the flow table, and each stage's predecessors as flow identities.

use days_executor::{
    CollectiveStageIdentity, FlowId, SeededCollective, StageDependencies, StageOperation,
    StagePredecessors, StageStream,
};

use super::entries::{self, Groups};
use super::stages::{self, Stamp};
use super::{
    CollectiveKey, CollectiveStageInput, ComputeKey, FlowInput, PredecessorKeys, StageKey,
};

/// The scenario's collectives in key order, equal keys included.
#[allow(clippy::ptr_arg)]
pub(super) trait Collectives {
    /// The number of collectives.
    fn count(&self) -> usize;
    /// Collective `index`.
    fn key(&self, index: usize) -> &CollectiveKey;
    /// The position of collective `index`'s key in the table of distinct keys.
    fn ordinal(&self, index: usize) -> u64;
    /// The issue stream of the stage group `name`, if it is not 0.
    fn stream(&self, name: &String) -> Option<u32>;
}

/// Why the stages could not be built.
pub(super) enum Unexpanded {
    /// A collective has more than `u32::MAX` ranks.
    GroupSize,
    /// A join's inbound bytes exceed `u64`.
    Join,
}

/// The stage flows and the image's tables of the groups with stages.
pub(super) struct Expanded {
    pub(super) flows: Vec<FlowInput>,
    /// Each seeded all-to-all's matrix, ascending by collective identity.
    pub(super) seeded: Vec<SeededCollective>,
    /// Each stage group's stream other than 0: the collectives', then the compute groups', each
    /// ascending by identity.
    pub(super) streams: Vec<StageStream>,
}

/// One collective's stages ([`stages::expand`]): rings per channel and phase, an all-to-all's
/// ordered pairs, or a send/recv's one message, each root after the groups the collective
/// follows. A collective without stages builds no rank table for them.
pub(super) fn collective<G: Groups>(
    groups: &G,
    flows: Vec<FlowInput>,
    key: &CollectiveKey,
    (collective, duplicate_ordinal, collective_id): (u64, u64, u64),
) -> Result<Vec<FlowInput>, Unexpanded> {
    if key.flow_count <= 1 || stages::total_bytes(key) == 0 {
        return Ok(flows);
    }
    let entries = entries::Entries {
        groups,
        after: &key.after,
        ranks: entries::ranks(groups, &key.after, &key.sources),
        hosts: &key.sources,
    };
    if key.flow_count > u32::MAX as u64 {
        return Err(Unexpanded::GroupSize);
    }
    let stamp = Stamp {
        collective,
        duplicate_ordinal,
        collective_id,
        group_size: key.flow_count as u32,
    };
    let (_, layout) = groups.collective(collective);
    match stages::expand(flows, (key, layout, stamp), &entries) {
        Ok(flows) => Ok(flows),
        Err(_) => Err(Unexpanded::Join),
    }
}

/// The stages of every collective, in order, and the seeded and stream tables of those with
/// stages: collective `index` gets identity `index`, also without stages, and the next duplicate
/// ordinal of its key (`duplicates` counts each distinct key's earlier collectives).
fn collectives<G: Groups, C: Collectives>(
    groups: &G,
    collectives: &C,
    mut flows: Vec<FlowInput>,
    mut duplicates: Vec<u64>,
) -> Result<Expanded, Unexpanded> {
    let mut seeded = Vec::new();
    let mut streams = Vec::new();
    let mut index = 0;
    while index < collectives.count() {
        let key = collectives.key(index);
        let ordinal = collectives.ordinal(index);
        let duplicate = duplicates[ordinal as usize];
        duplicates[ordinal as usize] = duplicate + 1;
        let id = index as u64;
        let first = flows.len();
        flows = collective(groups, flows, key, (ordinal, duplicate, id))?;
        if flows.len() != first {
            seeded = seeded_row(key, id, seeded);
            streams = stream(
                collectives,
                &key.name,
                StageOperation::Collective(id),
                streams,
            );
        }
        index += 1;
    }
    Ok(Expanded {
        flows,
        seeded,
        streams,
    })
}

/// `seeded` with the matrix of collective `id`, if it is a seeded all-to-all.
fn seeded_row(
    key: &CollectiveKey,
    id: u64,
    mut seeded: Vec<SeededCollective>,
) -> Vec<SeededCollective> {
    if let Some(matrix) = key.seeded() {
        seeded.push(SeededCollective {
            collective_id: id,
            matrix: *matrix,
        });
    }
    seeded
}

/// `streams` with the stage group `name`'s issue stream for `operation`, if it is not 0.
fn stream<C: Collectives>(
    collectives: &C,
    name: &Option<String>,
    operation: StageOperation,
    mut streams: Vec<StageStream>,
) -> Vec<StageStream> {
    if let Some(name) = name {
        if let Some(stream) = collectives.stream(name) {
            streams.push(StageStream { operation, stream });
        }
    }
    streams
}

/// The stages of every compute group, in order, after `expanded`'s: compute group `index` gets
/// identity `index`, and its issue stream, if it is not 0, follows the collectives'.
fn computes<G: Groups, C: Collectives>(
    groups: &G,
    collectives: &C,
    computes: &[ComputeKey],
    mut expanded: Expanded,
) -> Result<Expanded, Unexpanded> {
    let mut index = 0;
    while index < computes.len() {
        let compute = &computes[index];
        expanded.flows = match entries::compute(expanded.flows, groups, compute, index as u64) {
            Ok(flows) => flows,
            Err(_) => return Err(Unexpanded::Join),
        };
        if let Some(stream) = collectives.stream(&compute.name) {
            expanded.streams.push(StageStream {
                operation: StageOperation::Compute(index as u64),
                stream,
            });
        }
        index += 1;
    }
    Ok(expanded)
}

/// Every stage, in order: each collective's ([`collectives`]), then each compute group's
/// ([`computes`]). Only groups with stages enter the seeded and stream tables.
pub(super) fn expand<G: Groups, C: Collectives>(
    groups: &G,
    collectives: &C,
    computes: &[ComputeKey],
    (flows, distinct): (Vec<FlowInput>, usize),
) -> Result<Expanded, Unexpanded> {
    let expanded = self::collectives(groups, collectives, flows, vec![0_u64; distinct])?;
    self::computes(groups, collectives, computes, expanded)
}

/// The flow table's keys, by position.
pub(super) trait Order {
    /// The number of flows.
    fn count(&self) -> usize;
    /// Whether flow `a`'s key is below flow `b`'s.
    fn below(&self, a: usize, b: usize) -> bool;
}

/// The first flow whose key is not above the previous flow's, if any: `None` exactly when the
/// keys strictly increase, so that flow `i` has identity `i`.
pub(super) fn unordered<O: Order + ?Sized>(order: &O) -> Option<usize> {
    let mut index = 1;
    while index < order.count() {
        if !order.below(index - 1, index) {
            return Some(index);
        }
        index += 1;
    }
    None
}

/// The flow identities of stage keys, and the join table's operations.
pub(super) trait Ids {
    /// The identity of the flow whose key is `key`.
    fn id(&self, key: StageKey) -> FlowId;
    /// `ids`, ascending, each once.
    fn ascending(&self, ids: Vec<FlowId>) -> Vec<FlowId>;
    /// Appends `run` to `joins`.
    fn append(&self, joins: &mut Vec<FlowId>, run: Vec<FlowId>);
}

/// Why a join could not be stored.
pub(super) enum Unstored {
    /// The join table has more than `u32::MAX` entries.
    Table,
    /// A join has more than `u32::MAX` predecessors.
    Join,
}

/// The image form of a stage's predecessors of one kind: none, one flow, or the ascending
/// distinct flows of a join, appended to `joins` as one run (one distinct flow is not a join).
pub(super) fn resolve(
    ids: &impl Ids,
    keys: &PredecessorKeys,
    joins: &mut Vec<FlowId>,
) -> Result<StagePredecessors, Unstored> {
    match keys {
        PredecessorKeys::None => Ok(StagePredecessors::None),
        PredecessorKeys::One(key) => Ok(StagePredecessors::One(ids.id(*key))),
        PredecessorKeys::Many(keys) => {
            let mut flows = Vec::with_capacity(keys.len());
            let mut index = 0;
            while index < keys.len() {
                flows.push(ids.id(keys[index]));
                index += 1;
            }
            let flows = ids.ascending(flows);
            if joins.len() > u32::MAX as usize {
                return Err(Unstored::Table);
            }
            if flows.len() > u32::MAX as usize {
                return Err(Unstored::Join);
            }
            let first = joins.len() as u32;
            let count = flows.len() as u32;
            if count == 1 {
                Ok(StagePredecessors::One(flows[0]))
            } else {
                ids.append(joins, flows);
                Ok(StagePredecessors::Join { first, count })
            }
        }
    }
}

/// A collective stage's image record: its identity fields, and its predecessors as flows.
pub(super) fn record(
    ids: &impl Ids,
    stage: &CollectiveStageInput,
    rendezvous: Option<days_executor::RendezvousStage>,
    joins: &mut Vec<FlowId>,
) -> Result<(CollectiveStageIdentity, StageDependencies), Unstored> {
    let local = resolve(ids, &stage.local, joins)?;
    let inbound = resolve(ids, &stage.inbound, joins)?;
    Ok((
        CollectiveStageIdentity {
            rendezvous,
            collective_id: stage.collective_id,
            algorithm: stage.algorithm,
            channel: stage.position.channel,
            group_size: stage.group_size,
            declared_total_bytes: stage.declared_total_bytes,
            rank: stage.position.rank,
            phase: stage.position.phase,
            step: stage.position.step,
            chunk_policy: stage.chunk_policy,
            channel_policy: stage.channel_policy,
            chunk_offset_bytes: stage.chunk_offset_bytes,
            chunk_bytes: stage.chunk_bytes,
        },
        StageDependencies {
            local,
            inbound,
            inbound_predecessor_bytes: stage.inbound_predecessor_bytes,
            inbound_bytes_received: 0,
            local_completed: 0,
        },
    ))
}
