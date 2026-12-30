//! Apply the handshake to the messages produced by the ordinary algorithms.
use super::rendezvous::{
    self, Config, Identity, Position, Refusal, Stage, StagePlace::*, Task, Wait, completion,
    cts_priority, delivery, inbound_bytes, lower,
};
use super::*;
use days_executor::{
    RendezvousStage,
    RendezvousTask::{Cts, Data, Local},
};
use std::collections::HashMap;

// The extractor needs the explicit None branch for this lookup.
#[allow(clippy::question_mark)]
pub(super) fn identity(key: &FlowKey, table: &[CollectiveKey]) -> Option<RendezvousStage> {
    let FlowKey::CollectiveStage {
        collective, stage, ..
    } = *key
    else {
        return None;
    };
    let Some(config) = table[collective as usize].rendezvous.as_ref() else {
        return None;
    };
    let (task, connection, chunk) = match stage {
        Message(_) => (Local, 0, 0),
        Chunk(p) if p.task == Task::Cts => (Cts, p.connection, p.chunk),
        Chunk(p) => (Data, p.connection, p.chunk),
    };
    Some(RendezvousStage {
        task,
        connection,
        chunk,
        slots: config.slots as u8,
        consumes: config.consume_ns != 0,
    })
}

fn count(keys: &PredecessorKeys) -> usize {
    match keys {
        PredecessorKeys::None => 0,
        PredecessorKeys::One(_) => 1,
        PredecessorKeys::Many(keys) => keys.len(),
    }
}

/// Entry belongs to an original root or to a stage with an external
/// predecessor. The retained indices refer only to this collective.
fn message(
    s: &CollectiveStageInput,
    target: u32,
    routed: bool,
    local: Vec<u32>,
    inbound: Vec<u32>,
) -> rendezvous::Message {
    let entry = (local.is_empty() && inbound.is_empty())
        || local.len() != count(&s.local)
        || inbound.len() != count(&s.inbound);
    rendezvous::Message {
        channel: s.position.channel,
        source: s.position.rank,
        target,
        bytes: s.chunk_bytes,
        routed,
        entry,
        local,
        inbound,
    }
}

fn messages(
    rows: &[FlowInput],
    key: &CollectiveKey,
    profile: TopologyProfile,
) -> Vec<rendezvous::Message> {
    let ranks: BTreeMap<_, _> = key
        .sources
        .iter()
        .enumerate()
        .map(|(i, &h)| (h, i as u32))
        .collect();
    let find = |key: &StageKey| {
        let key = key.flow_key();
        rows.binary_search_by(|r| r.key.cmp(&key))
            .ok()
            .map(|i| i as u32)
    };
    let routed = |flow: &FlowInput| match profile {
        TopologyProfile::Rail(p) => !ServerLocality::new(p).same_server(flow.source, flow.target),
        _ => true,
    };
    rows.iter()
        .map(|flow| {
            let s = flow.collective.as_ref().unwrap();
            let indices = |keys: &PredecessorKeys| keys.slice().iter().filter_map(find).collect();
            message(
                s,
                ranks[&flow.target],
                routed(flow),
                indices(&s.local),
                indices(&s.inbound),
            )
        })
        .collect()
}

fn is_copy(stage: &Stage) -> bool {
    matches!(stage.identity, Identity::Chunk(p) if p.task == Task::Copy)
}

impl stages::Stamp {
    fn append(self, keys: &mut PredecessorKeys, rows: &[FlowInput], wait: Wait) {
        match wait {
            Wait::Message(i) => {
                let position = rows[i as usize].collective.as_ref().unwrap().position;
                entries::push(keys, self.message(position));
            }
            Wait::Chunks {
                task,
                connection,
                first,
                end,
            } => {
                let mut chunk = first;
                while chunk < end {
                    let p = Position {
                        task,
                        connection,
                        chunk,
                    };
                    entries::push(keys, self.key(Chunk(p)));
                    chunk += 1;
                }
            }
        }
    }

    fn append_all(self, keys: &mut PredecessorKeys, rows: &[FlowInput], waits: &[Wait]) {
        let mut i = 0;
        while i < waits.len() {
            self.append(keys, rows, waits[i]);
            i += 1;
        }
    }

    fn waits(
        self,
        rows: &[FlowInput],
        stage: &Stage,
        plan: &impl entries::Groups,
        key: &CollectiveKey,
        ranks: &entries::AfterRanks,
    ) -> Result<stages::Waits, Refusal> {
        let (mut local, mut inbound, bytes) = if stage.entry {
            let source = key.sources[stage.source as usize];
            match entries::entry(plan, &key.after, ranks, (stage.source, source)) {
                Ok(waits) => waits,
                Err(_) => return Err(Refusal::Join),
            }
        } else {
            (PredecessorKeys::None, PredecessorKeys::None, 0)
        };
        self.append_all(&mut local, rows, &stage.local);
        self.append_all(&mut inbound, rows, &stage.inbound);
        let bytes = bytes
            .checked_add(stage.inbound_bytes)
            .ok_or(Refusal::Bytes)?;
        Ok((local, inbound, bytes))
    }

    fn flow(
        self,
        key: &CollectiveKey,
        config: &Config,
        stage: &Stage,
        row: &mut CollectiveStageInput,
        waits: stages::Waits,
        (copies, rank): (u32, &mut u32),
    ) -> FlowInput {
        let source = key.sources[stage.source as usize];
        let place = match stage.identity {
            Identity::Message => Message(row.position),
            Identity::Chunk(p) => Chunk(p),
        };
        let flow_key = self.key(place).flow_key();
        if is_copy(stage) {
            let id = ComputeStage::CONSUMPTION + self.collective_id;
            let timer = (id, copies, *rank);
            *rank += 1;
            return entries::timer(flow_key, source, timer, config.consume_ns, waits);
        }
        let target = key.sources[stage.target as usize];
        let grant = matches!(place, Chunk(p) if p.task == Task::Cts);
        // The original row is discarded after expansion. Reuse its offset as a cursor.
        let offset = if grant { 0 } else { row.chunk_offset_bytes };
        let chunk = (offset, stage.bytes);
        let mut flow = stages::stage(key, self, row.position, target, chunk, waits);
        flow.key = flow_key;
        flow.source = source;
        if grant {
            flow.priority = cts_priority(config, key.priority);
        } else {
            row.chunk_offset_bytes += stage.bytes;
        }
        flow
    }

    fn exit(
        self,
        config: &Config,
        plan: &rendezvous::Plan,
        messages: &[rendezvous::Message],
        i: u32,
        old_bytes: u64,
    ) -> Result<Exit, Refusal> {
        let delivery = delivery(config, plan, i);
        Ok(Exit {
            stamp: self,
            consumes: config.consume_ns != 0,
            completion: completion(config, plan, i),
            delivery,
            old_bytes,
            new_bytes: inbound_bytes(config, plan, messages, &[delivery])?,
        })
    }
}

struct Exit {
    stamp: stages::Stamp,
    completion: Wait,
    delivery: Wait,
    consumes: bool,
    old_bytes: u64,
    new_bytes: u64,
}

impl Exit {
    fn receive(
        &self,
        local: &mut PredecessorKeys,
        inbound: &mut PredecessorKeys,
        bytes: u128,
    ) -> u128 {
        let keys = if self.consumes { local } else { inbound };
        self.stamp.append(keys, &[], self.delivery);
        bytes - self.old_bytes as u128 + self.new_bytes as u128
    }
}

fn send(local: &mut PredecessorKeys, key: StageKey, exit: Option<&Exit>) {
    if let Some(exit) = exit {
        exit.stamp.append(local, &[], exit.completion);
    } else {
        entries::push(local, key);
    }
}

fn receive(
    local: &mut PredecessorKeys,
    inbound: &mut PredecessorKeys,
    total: u128,
    key: StageKey,
    exit: Option<&Exit>,
) -> u128 {
    if let Some(exit) = exit {
        exit.receive(local, inbound, total)
    } else {
        entries::push(inbound, key);
        total
    }
}

fn narrow(total: u128) -> Result<u64, Refusal> {
    match u64::try_from(total) {
        Ok(bytes) => Ok(bytes),
        Err(_) => Err(Refusal::Bytes),
    }
}

fn rewrite(
    exits: &BTreeMap<StageKey, Exit>,
    local: &mut PredecessorKeys,
    inbound: &mut PredecessorKeys,
    bytes: &mut u64,
) -> Result<(), Refusal> {
    if !local
        .slice()
        .iter()
        .chain(inbound.slice())
        .any(|k| exits.contains_key(k))
    {
        return Ok(());
    }
    // A window can grow past the message boundary. Keep untouched bytes
    // and apply every replacement before checking the final u64 sum.
    let mut total = *bytes as u128;
    for &key in std::mem::take(local).slice() {
        send(local, key, exits.get(&key));
    }
    for &key in std::mem::take(inbound).slice() {
        total = receive(local, inbound, total, key, exits.get(&key));
    }
    *bytes = narrow(total)?;
    Ok(())
}

pub(super) fn expand(
    flows: &mut Vec<FlowInput>,
    start: usize,
    plan: &StagePlan<'_>,
    groups: &[CollectiveKey],
    profile: TopologyProfile,
) -> Result<(), CompileError> {
    let mut added = Vec::new();
    let mut exits = BTreeMap::new();
    let mut first = start;
    for (id, key) in groups.iter().enumerate() {
        let collective = collective_ordinal(plan.collectives, key);
        let count = collective_stage_count(key, plan.layout(collective)) as usize;
        let rows = &mut flows[first..first + count];
        first += count;
        let Some(config) = key.rendezvous.as_deref() else {
            continue;
        };
        rows.sort_unstable_by(|a, b| a.key.cmp(&b.key));
        let messages = messages(rows, key, profile);
        let (connections, stages) = lower(config, &messages, &mut HashMap::new())?;
        let FlowKey::CollectiveStage {
            duplicate_ordinal, ..
        } = rows[0].key
        else {
            unreachable!()
        };
        let stamp = stages::Stamp {
            collective,
            duplicate_ordinal,
            collective_id: id as u64,
            group_size: key.flow_count as u32,
        };
        let ranks = entries::ranks(plan, &key.after, &key.sources);
        if key.name.is_some() {
            for (i, row) in rows.iter().enumerate().filter(|(i, _)| messages[*i].routed) {
                let s = row.collective.as_ref().unwrap();
                exits.insert(
                    stamp.message(s.position),
                    stamp.exit(config, &connections, &messages, i as u32, s.chunk_bytes)?,
                );
            }
        }
        let copies = stages.iter().filter(|s| is_copy(s)).count() as u32;
        let mut rank = 0;
        added
            .try_reserve_exact(stages.len())
            .map_err(|_| Refusal::Count)?;
        for stage in stages {
            let waits = stamp.waits(rows, &stage, plan, key, &ranks)?;
            let row = rows[stage.message as usize].collective.as_mut().unwrap();
            added.push(stamp.flow(key, config, &stage, row, waits, (copies, &mut rank)));
        }
    }
    flows.retain(|f| match f.key {
        FlowKey::CollectiveStage { collective, .. } => {
            plan.collectives[collective as usize].rendezvous.is_none()
        }
        _ => true,
    });
    flows
        .try_reserve_exact(added.len())
        .map_err(|_| Refusal::Count)?;
    flows.extend(added);
    // Key order need not be dependency order. Rewrite only when all exits are known.
    if !exits.is_empty() {
        for row in &mut flows[start..] {
            let (local, inbound, bytes) = match (&mut row.collective, &mut row.compute) {
                (Some(s), _) => (
                    &mut s.local,
                    &mut s.inbound,
                    &mut s.inbound_predecessor_bytes,
                ),
                (_, Some(s)) => (
                    &mut s.local,
                    &mut s.inbound,
                    &mut s.inbound_predecessor_bytes,
                ),
                _ => continue,
            };
            rewrite(&exits, local, inbound, bytes)?;
        }
    }
    Ok(())
}
