//! What a stage waits for from the stage groups its group follows (`after`).
//!
//! A stage of rank `rank` at `host` in a group that lists `after = [g1, g2, …]` waits, for each
//! listed group that runs at `host`, for that group's work at its rank there: a compute group's
//! stage (local), or a collective's completion at the rank ([`completion`]). A collective
//! completes at a rank once its final sends there are acknowledged (local) and its last messages
//! to the rank are delivered (inbound, with their bytes). An all-to-all rank that sends nothing
//! has no local send to wait for, so its completion also takes that rank's own entry waits.

use days_executor::{CollectiveAlgorithm, CollectivePhase};

use super::groups::same_hosts;
use super::stages::{self, CollectiveLayout, Waits};
use super::{
    AfterGroups, CollectiveKey, CollectiveStagePosition, ComputeKey, ComputeStageInput, FlowInput,
    FlowKey, PredecessorKeys, StageKey, Termination, TrafficKey, TrafficKind, all_to_all,
};

/// A listed stage group: the ordinal of a compute group or of a collective in its sorted table.
#[derive(Clone, Copy)]
pub(super) enum Group {
    Compute(u64),
    Collective(u64),
}

/// The inbound bytes of a join exceed `u64`.
#[derive(Clone, Copy)]
pub(super) struct Overflow;

/// The stage groups as the dependency rules read them, by name ([`super::StagePlan`]). Names are
/// `&String` because the extraction models `String`, not `str`.
#[allow(clippy::ptr_arg)]
pub(super) trait Groups {
    /// The names `after` lists, in order.
    fn names<'a>(&self, after: &'a Option<AfterGroups>) -> &'a [String];
    /// The group `name` names; group resolution checked that every listed name resolves.
    fn group(&self, name: &String) -> Group;
    /// Whether `names` lists `name`.
    fn lists(&self, names: &[String], name: &String) -> bool;
    /// The hosts of the group `name` names, in rank order.
    fn hosts(&self, name: &String) -> &[u64];
    /// `table`, sorted ascending.
    fn sorted(&self, table: HostRanks) -> HostRanks;
    /// The position of `host` in the ascending `table`, if it is there.
    fn search(&self, table: &[(u64, u32)], host: u64) -> Option<usize>;
    /// The collective of ordinal `ordinal` and its layout.
    fn collective(&self, ordinal: u64) -> (&CollectiveKey, &CollectiveLayout);
}

/// A group's `(host, rank)` pairs, sorted by host.
pub(super) type HostRanks = Vec<(u64, u32)>;

/// A dependent rank waits for the rank on the same host in each listed group that runs there.
/// Identical host lists map rank to rank without allocation. Otherwise look up ranks in a table of
/// `(host, rank)` pairs sorted by host.
pub(super) struct AfterRanks {
    /// Per listed group, in `after` order: `None` when it runs on the dependent's hosts in order.
    /// `None` overall when every listed group does.
    tables: Option<Vec<Option<HostRanks>>>,
}

/// Whether every group `names` lists runs on exactly `hosts`, in order.
fn all_same<G: Groups>(groups: &G, names: &[String], hosts: &[u64]) -> bool {
    let mut index = 0;
    while index < names.len() {
        if !same_hosts(groups.hosts(&names[index]), hosts) {
            return false;
        }
        index += 1;
    }
    true
}

/// The `(host, rank)` pairs of a group that runs on `theirs`, sorted by host.
fn table<G: Groups>(groups: &G, theirs: &[u64]) -> HostRanks {
    let mut table = Vec::with_capacity(theirs.len());
    let mut rank = 0_u32;
    while (rank as usize) < theirs.len() {
        table.push((theirs[rank as usize], rank));
        rank += 1;
    }
    groups.sorted(table)
}

/// The rank tables of a dependent that runs on `hosts` and follows `after`.
pub(super) fn ranks<G: Groups>(
    groups: &G,
    after: &Option<AfterGroups>,
    hosts: &[u64],
) -> AfterRanks {
    let names = groups.names(after);
    if all_same(groups, names, hosts) {
        return AfterRanks { tables: None };
    }
    let mut tables = Vec::with_capacity(names.len());
    let mut index = 0;
    while index < names.len() {
        let theirs = groups.hosts(&names[index]);
        if same_hosts(theirs, hosts) {
            tables.push(None);
        } else {
            tables.push(Some(table(groups, theirs)));
        }
        index += 1;
    }
    AfterRanks {
        tables: Some(tables),
    }
}

/// The rank at `host` of the `index`-th listed group, given the dependent's `rank` there.
/// (A `match`, not `Option::map`, which the extraction does not model.)
#[allow(clippy::manual_map)]
fn rank_at<G: Groups>(
    groups: &G,
    ranks: &AfterRanks,
    index: usize,
    rank: u32,
    host: u64,
) -> Option<u32> {
    match &ranks.tables {
        None => Some(rank),
        Some(tables) => match &tables[index] {
            None => Some(rank),
            Some(table) => match groups.search(table, host) {
                Some(position) => Some(table[position].1),
                None => None,
            },
        },
    }
}

/// Whether two stage keys are equal. (Phases compare by their `u8` tags, as the executor's derived
/// equality is outside the extraction.)
fn same(a: StageKey, b: StageKey) -> bool {
    match (a, b) {
        (
            StageKey::Collective {
                collective,
                duplicate_ordinal,
                stage,
            },
            StageKey::Collective {
                collective: other,
                duplicate_ordinal: other_duplicate,
                stage: other_stage,
            },
        ) => {
            let a = stage.seed_fields();
            let b = other_stage.seed_fields();
            collective == other
                && duplicate_ordinal == other_duplicate
                && a.0 == b.0
                && a.1 == b.1
                && a.2 == b.2
                && a.3 == b.3
        }
        (
            StageKey::Compute { compute, rank },
            StageKey::Compute {
                compute: other,
                rank: other_rank,
            },
        ) => compute == other && rank == other_rank,
        _ => false,
    }
}

/// Whether `keys` lists `key`.
fn listed(keys: &PredecessorKeys, key: StageKey) -> bool {
    match keys {
        PredecessorKeys::None => false,
        PredecessorKeys::One(first) => same(*first, key),
        PredecessorKeys::Many(keys) => {
            let mut index = 0;
            while index < keys.len() {
                if same(keys[index], key) {
                    return true;
                }
                index += 1;
            }
            false
        }
    }
}

/// Appends `key`. (Two pushes rather than `vec!`, which the extraction does not model.)
#[allow(clippy::vec_init_then_push)]
pub(super) fn push(keys: &mut PredecessorKeys, key: StageKey) {
    match keys {
        PredecessorKeys::None => *keys = PredecessorKeys::One(key),
        PredecessorKeys::One(first) => {
            let first = *first;
            let mut many = Vec::with_capacity(2);
            many.push(first);
            many.push(key);
            *keys = PredecessorKeys::Many(many);
        }
        PredecessorKeys::Many(many) => many.push(key),
    }
}

/// Appends `key`; under `dedup` only when it is not already listed. Returns whether it was
/// appended. Only a zero-send all-to-all rank's completion dedups: the ordinary paths name each
/// group once, so their keys are distinct and they pay nothing.
pub(super) fn insert(keys: &mut PredecessorKeys, key: StageKey, dedup: bool) -> bool {
    if dedup && listed(keys, key) {
        return false;
    }
    push(keys, key);
    true
}

/// `bytes + more`, refused above `u64`.
pub(super) fn add(bytes: u64, more: u64) -> Result<u64, Overflow> {
    match bytes.checked_add(more) {
        Some(sum) => Ok(sum),
        None => Err(Overflow),
    }
}

/// The key of stage `(phase, channel, rank, step)` of collective `ordinal`. Named collectives
/// are unique, so their duplicate ordinal is zero.
fn final_key(ordinal: u64, phase: CollectivePhase, channel: u32, rank: u32, step: u32) -> StageKey {
    StageKey::Collective {
        collective: ordinal,
        duplicate_ordinal: 0,
        stage: super::rendezvous::StagePlace::Message(CollectiveStagePosition {
            phase,
            channel,
            rank,
            step,
        }),
    }
}

/// A rank's all-to-all sends, as local waits.
struct Sends {
    ordinal: u64,
    dedup: bool,
    keys: PredecessorKeys,
}

impl all_to_all::Stages<Overflow> for Sends {
    fn send(&mut self, rank: u32, step: u32, _: u32, _: u64) -> Result<(), Overflow> {
        let key = final_key(self.ordinal, CollectivePhase::AllToAll, 0, rank, step);
        insert(&mut self.keys, key, self.dedup);
        Ok(())
    }
}

/// The all-to-all messages to a rank, as inbound waits with their bytes.
struct Receipts {
    ordinal: u64,
    dedup: bool,
    keys: PredecessorKeys,
    bytes: u64,
}

impl all_to_all::Stages<Overflow> for Receipts {
    fn send(&mut self, source: u32, step: u32, _: u32, bytes: u64) -> Result<(), Overflow> {
        let key = final_key(self.ordinal, CollectivePhase::AllToAll, 0, source, step);
        if insert(&mut self.keys, key, self.dedup) {
            self.bytes = add(self.bytes, bytes)?;
        }
        Ok(())
    }
}

/// A ring's completion at `rank`: on every channel, the rank's final step (local) and the final
/// step of the rank before it (inbound, with its bytes).
fn ring_completion(
    (semantic, layout): (&CollectiveKey, &CollectiveLayout),
    ordinal: u64,
    rank: u32,
    dedup: bool,
    (local, inbound, bytes): Waits,
) -> Result<Waits, Overflow> {
    let n = semantic.flow_count as u32;
    let phase = stages::ring_phase(
        semantic.algorithm,
        stages::phase_count(semantic.algorithm) - 1,
    );
    let step = n - 1;
    let (mut local, mut inbound, mut bytes) = (local, inbound, bytes);
    let mut channel = 0;
    while channel < layout.channels() {
        let previous = layout.previous(channel, rank, n);
        insert(
            &mut local,
            final_key(ordinal, phase, channel as u32, rank, step),
            dedup,
        );
        let before = final_key(ordinal, phase, channel as u32, previous, step);
        if insert(&mut inbound, before, dedup) {
            let chunk = stages::ring_chunk(semantic, layout, phase, channel, previous, step as u64);
            bytes = add(bytes, chunk.1)?;
        }
        channel += 1;
    }
    Ok((local, inbound, bytes))
}

/// Adds collective `ordinal`'s completion at `rank` to `waits`. For a ring take the final step of
/// each channel, for an all-to-all every nonempty pair involving the rank, and for a send/recv
/// the single message at each endpoint. A rank of an all-to-all that sends nothing also waits
/// for its own entry, the groups its collective follows at its host, except those the dependent
/// names itself (`direct`); these keys may repeat through a diamond, so they are deduplicated and
/// their bytes counted once.
pub(super) fn completion<G: Groups>(
    groups: &G,
    ordinal: u64,
    rank: u32,
    (direct, dedup): (&[String], bool),
    waits: Waits,
) -> Result<Waits, Overflow> {
    let (semantic, layout) = groups.collective(ordinal);
    let n = semantic.flow_count as u32;
    match semantic.algorithm {
        CollectiveAlgorithm::AllToAll => {
            let (local, inbound, bytes) = waits;
            let mut sends = Sends {
                ordinal,
                dedup,
                keys: local,
            };
            let any = all_to_all::sends(&layout.pair_bytes, n, rank, &mut sends)?;
            let mut receipts = Receipts {
                ordinal,
                dedup,
                keys: inbound,
                bytes,
            };
            all_to_all::receipts(&layout.pair_bytes, n, rank, &mut receipts)?;
            let waits = (sends.keys, receipts.keys, receipts.bytes);
            if any {
                return Ok(waits);
            }
            let after = &semantic.after;
            let ranks = ranks(groups, after, &semantic.sources);
            let host = semantic.sources[rank as usize];
            follow(
                groups,
                (after, &ranks, direct),
                (rank, host),
                (direct, true),
                waits,
            )
        }
        CollectiveAlgorithm::SendRecv => {
            let (mut local, mut inbound, mut bytes) = waits;
            let message = final_key(ordinal, CollectivePhase::SendRecv, 0, 0, 1);
            if rank == 0 {
                insert(&mut local, message, dedup);
            } else if insert(&mut inbound, message, dedup) {
                bytes = add(bytes, stages::total_bytes(semantic))?;
            }
            Ok((local, inbound, bytes))
        }
        CollectiveAlgorithm::RecursiveAllReduce
        | CollectiveAlgorithm::RecursiveReduceScatter
        | CollectiveAlgorithm::RecursiveAllGather => {
            super::recursive::completion(semantic, ordinal, rank, dedup, waits)
        }
        CollectiveAlgorithm::NvlsAllReduce => {
            super::nvls::completion(semantic, ordinal, rank, dedup, waits)
        }
        CollectiveAlgorithm::Broadcast => {
            super::broadcast::completion(semantic, ordinal, rank, dedup, waits)
        }
        CollectiveAlgorithm::HierarchicalAllReduce => {
            super::hierarchy::completion(semantic, ordinal, rank, dedup, waits)
        }
        CollectiveAlgorithm::TreeAllReduce => {
            super::trees::completion(semantic, ordinal, rank, dedup, waits)
        }
        _ => ring_completion((semantic, layout), ordinal, rank, dedup, waits),
    }
}

/// Adds what the `index`-th group `names` lists contributes at `host`, unless `skip` lists it or
/// it does not run there.
fn follow_one<G: Groups>(
    groups: &G,
    (names, ranks, skip): (&[String], &AfterRanks, &[String]),
    index: usize,
    (rank, host): (u32, u64),
    (direct, dedup): (&[String], bool),
    waits: Waits,
) -> Result<Waits, Overflow> {
    let name = &names[index];
    if groups.lists(skip, name) {
        return Ok(waits);
    }
    let Some(rank) = rank_at(groups, ranks, index, rank, host) else {
        return Ok(waits);
    };
    match groups.group(name) {
        Group::Compute(compute) => {
            let (mut local, inbound, bytes) = waits;
            insert(&mut local, StageKey::Compute { compute, rank }, dedup);
            Ok((local, inbound, bytes))
        }
        Group::Collective(ordinal) => completion(groups, ordinal, rank, (direct, dedup), waits),
    }
}

/// Adds what a stage at `host` (rank `rank` of its group) waits for from the groups `after`
/// names there, skipping the groups in `skip`. `direct` is the dependent's own `after` list,
/// which a zero-send all-to-all rank's completion does not take twice, and `dedup` is set inside
/// such a completion, whose keys may repeat ([`completion`]).
pub(super) fn follow<G: Groups>(
    groups: &G,
    (after, ranks, skip): (&Option<AfterGroups>, &AfterRanks, &[String]),
    (rank, host): (u32, u64),
    (direct, dedup): (&[String], bool),
    waits: Waits,
) -> Result<Waits, Overflow> {
    let names = groups.names(after);
    let mut waits = waits;
    let mut index = 0;
    while index < names.len() {
        waits = follow_one(
            groups,
            (names, ranks, skip),
            index,
            (rank, host),
            (direct, dedup),
            waits,
        )?;
        index += 1;
    }
    Ok(waits)
}

/// The waits of a group's rank-`rank` stage at `host` on the groups it names in `after`: a
/// compute group's stage there, and each collective's completion at its rank there.
pub(super) fn entry<G: Groups>(
    groups: &G,
    after: &Option<AfterGroups>,
    ranks: &AfterRanks,
    (rank, host): (u32, u64),
) -> Result<Waits, Overflow> {
    let names = groups.names(after);
    let none: &[String] = &[];
    follow(
        groups,
        (after, ranks, none),
        (rank, host),
        (names, false),
        (PredecessorKeys::None, PredecessorKeys::None, 0),
    )
}

/// The entries of a collective's root stages: rank `rank`'s at its host.
pub(super) struct Entries<'a, G: Groups> {
    pub(super) groups: &'a G,
    pub(super) after: &'a Option<AfterGroups>,
    pub(super) ranks: AfterRanks,
    pub(super) hosts: &'a [u64],
}

impl<G: Groups> stages::Entries<Overflow> for Entries<'_, G> {
    fn overflow(&self) -> Overflow {
        Overflow
    }

    fn entry(&self, rank: u32) -> Result<Waits, Overflow> {
        entry(
            self.groups,
            self.after,
            &self.ranks,
            (rank, self.hosts[rank as usize]),
        )
    }
}

/// Appends one compute group's stages: one timer-only stage per host, after the rank's entry.
///
/// After one ring a rank waits for its own final stage (local, acknowledged) and the previous
/// rank's (inbound, delivered in order). After several groups, or after an all-to-all or a
/// multi-channel ring, the stage is a join.
pub(super) fn compute<G: Groups>(
    mut flows: Vec<FlowInput>,
    groups: &G,
    compute: &ComputeKey,
    compute_id: u64,
) -> Result<Vec<FlowInput>, Overflow> {
    let group_size = compute.hosts.len() as u32;
    let after = &compute.after;
    let ranks = ranks(groups, after, &compute.hosts);
    let mut rank = 0;
    while (rank as usize) < compute.hosts.len() {
        let host = compute.hosts[rank as usize];
        let waits = entry(groups, after, &ranks, (rank, host))?;
        let key = FlowKey::ComputeStage {
            compute: compute_id,
            rank,
        };
        flows.push(timer(
            key,
            host,
            (compute_id, group_size, rank),
            compute.duration_ns,
            waits,
        ));
        rank += 1;
    }
    Ok(flows)
}

/// An ordinary compute delay, a local reduction or a receiver emptying one slot.
pub(super) fn timer(
    key: FlowKey,
    host: u64,
    (compute_id, group_size, rank): (u64, u32, u32),
    duration_ns: u64,
    (local, inbound, inbound_predecessor_bytes): Waits,
) -> FlowInput {
    FlowInput {
        key,
        source: host,
        target: host,
        priority: 0,
        traffic: TrafficKey {
            initial_delay_ns: 0,
            interval_ns: duration_ns,
            packet_size_bytes: 0,
            termination: Termination::Bytes(0),
            kind: TrafficKind::Constant,
        },
        collective: None,
        compute: Some(Box::new(ComputeStageInput {
            compute_id,
            group_size,
            rank,
            duration_ns,
            local,
            inbound,
            inbound_predecessor_bytes,
        })),
    }
}
