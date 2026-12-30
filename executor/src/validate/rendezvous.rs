//! Check the physical buffer chains before folding them into the messages
//! that the algorithm and group validators know.
use super::*;
use crate::{
    CollectiveStage, CollectiveStageIdentity as Identity, FlowId, RendezvousTask::*,
    StageDependencies, StagePredecessors as Pred, StageRole::*,
};
use std::borrow::Cow;

pub(super) fn grant(c: &Identity) -> bool {
    c.rendezvous.is_some_and(|p| p.task == Cts)
}

/// The last `width` tasks of this prefix must occur in the sorted join.
/// Other connections and the message's own entry can contribute more keys.
fn covers(keys: Pred, joins: &[FlowId], tasks: &[FlowId], width: usize) -> bool {
    let mut next = tasks.len().saturating_sub(width);
    if let Pred::One(key) = keys {
        return next + 1 == tasks.len() && tasks[next].0 == key.0;
    }
    let run = keys.join_run(joins);
    let mut i = 0;
    while i < run.len() && next < tasks.len() {
        if run[i].0 == tasks[next].0 {
            next += 1;
        }
        i += 1;
    }
    next == tasks.len()
}

/// `grants` ends at this data chunk's own grant. Before reusing a slot,
/// both endpoints must have released its previous occupant.
fn window(
    d: StageDependencies,
    c: StageDependencies,
    joins: &[FlowId],
    grants: &[FlowId],
    data: &[FlowId],
    copies: &[FlowId],
    slots: usize,
) -> bool {
    if !covers(d.inbound, joins, grants, slots) {
        return false;
    }
    if grants.len() <= slots {
        return true;
    }
    let release = grants.len() - slots;
    let prefix = &data[..release];
    let free = if copies.is_empty() {
        matches!(c.local, Pred::None)
            && c.inbound.count() as usize == slots.min(release)
            && covers(c.inbound, joins, prefix, slots)
    } else {
        matches!(c.inbound, Pred::None)
            && matches!(c.local, Pred::One(k) if k.0 == copies[release - 1].0)
    };
    free && covers(d.local, joins, prefix, 1)
}

pub(super) struct Messages<'a> {
    pub index: &'a FlowIndex,
    pub joins: Cow<'a, [FlowId]>,
    pub rows: BTreeMap<FlowId, CollectiveStage>,
}

impl<'a> Messages<'a> {
    pub fn project<'b>(
        &'b self,
        id: FlowId,
        original: Option<&'b CollectiveStage>,
    ) -> Option<&'b CollectiveStage> {
        if self.rows.is_empty() {
            original
        } else {
            self.rows.get(&id)
        }
    }
    pub fn generator_for_flow<'b>(
        &'b self,
        image: &'b SimulationImage,
        id: FlowId,
    ) -> Option<StagedGenerator<'b>> {
        let mut g = self.index.generator_for_flow(image, id)?;
        g.stage = self.project(id, g.stage);
        Some(g)
    }

    pub fn new(image: &'a SimulationImage, index: &'a FlowIndex) -> Self {
        Self {
            index,
            joins: Cow::Borrowed(&image.stage_joins),
            rows: BTreeMap::new(),
        }
    }

    pub fn fold(
        &mut self,
        image: &SimulationImage,
        positions: &mut BTreeMap<CollectivePosition, FlowId>,
    ) -> Option<()> {
        let physical = |id| self.index.generator_for_flow(image, id);
        let stage = |id| physical(id)?.stage;
        let identity = |id| collective_identity(physical(id)?);
        let joins = &image.stage_joins;
        let mut lines = BTreeMap::<_, [Vec<FlowId>; 3]>::new();
        let mut settings = BTreeMap::new();
        let mut sizes = BTreeMap::new();
        let mut timers = BTreeMap::new();
        for f in &image.flows {
            let Some(row) = stage(f.id) else { continue };
            let (s, task) = match row.role {
                Collective(s) if s.rendezvous.is_some() => {
                    let p = s.rendezvous?;
                    let opts = (p.slots, p.consumes);
                    if !(1..=32).contains(&p.slots)
                        || *settings.entry(s.collective_id).or_insert(opts) != opts
                        || s.algorithm == crate::CollectiveAlgorithm::NvlsAllReduce
                        || (p.task == Local) != is_notify_generator(physical(f.id)?)
                        || (p.task == Local && (p.connection != 0 || p.chunk != 0))
                    {
                        return None;
                    }
                    if p.task == Local {
                        self.rows.insert(f.id, *row);
                        continue;
                    }
                    if p.task == Cts
                        && *sizes.entry(s.collective_id).or_insert(s.chunk_bytes) != s.chunk_bytes
                    {
                        return None;
                    }
                    (s, usize::from(p.task == Data))
                }
                Compute(c) if c.consumption_of().is_some() => {
                    let s = identity(row.dependencies.inbound.one()?)?;
                    let spec = (c.duration_ns, c.group_size);
                    if c.consumption_of()? != s.collective_id
                        || s.rendezvous?.task != Data
                        || *timers.entry(s.collective_id).or_insert(spec) != spec
                    {
                        return None;
                    }
                    (s, 2)
                }
                _ => {
                    self.rows.insert(f.id, *row);
                    continue;
                }
            };
            let p = s.rendezvous?;
            if p.chunk == 0
                && p.connection > 0
                && !lines.contains_key(&(s.collective_id, p.connection - 1))
            {
                return None;
            }
            let ids = &mut lines.entry((s.collective_id, p.connection)).or_default()[task];
            if p.chunk as usize != ids.len() {
                return None;
            }
            ids.push(f.id);
        }
        let mut ends = BTreeMap::new();
        let mut counts = BTreeMap::<_, u32>::new();
        for ((id, _), [grants, data, copies]) in lines {
            let first = *data.first()?;
            let start = flow(image, first)?;
            let head = identity(first)?;
            let config = head.rendezvous?;
            let slots = config.slots as usize;
            if grants.len() != data.len()
                || copies.len() != if config.consumes { data.len() } else { 0 }
            {
                return None;
            }
            let count = counts.entry(id).or_default();
            *count = count.checked_add(u32::try_from(copies.len()).ok()?)?;
            let mut message = first;
            for (i, &fid) in data.iter().enumerate() {
                let g = grants[i];
                let f = flow(image, fid)?;
                let rev = flow(image, g)?;
                let mut header = identity(g)?;
                let s = identity(fid)?;
                if (start.source, start.target, head.channel) != (f.source, f.target, s.channel)
                    || (rev.source, rev.target) != (f.target, f.source)
                    || header.chunk_offset_bytes != 0
                {
                    return None;
                }
                header.rendezvous.as_mut()?.task = Data;
                header.chunk_bytes = s.chunk_bytes;
                header.chunk_offset_bytes = s.chunk_offset_bytes;
                if header != s {
                    return None;
                }
                let d = stage(fid)?.dependencies;
                let c = stage(g)?.dependencies;
                if !window(d, c, joins, &grants[..=i], &data, &copies, slots) {
                    return None;
                }
                if i < slots {
                    if i == 0 {
                        self.rows.insert(g, *stage(g)?);
                    }
                    let gate = stage(grants[0])?.dependencies;
                    if !gate.local.iter(joins).eq(c.local.iter(joins))
                        || !gate.inbound.iter(joins).eq(c.inbound.iter(joins))
                    {
                        return None;
                    }
                }
                if config.consumes {
                    let copy = stage(copies[i])?.dependencies;
                    let previous = i
                        .checked_sub(1)
                        .map_or(Pred::None, |j| Pred::One(copies[j]));
                    if copy.inbound.one() != Some(fid) || copy.local != previous {
                        return None;
                    }
                }
                if i == 0 || position(s) != position(identity(message)?) {
                    self.rows.insert(fid, *stage(fid)?);
                    message = fid;
                } else {
                    let Collective(m) = &mut self.rows.get_mut(&message)?.role else {
                        return None;
                    };
                    if m.chunk_offset_bytes.checked_add(m.chunk_bytes)? != s.chunk_offset_bytes {
                        return None;
                    }
                    m.chunk_bytes = m.chunk_bytes.checked_add(s.chunk_bytes)?;
                }
                if i + 1 == data.len() || position(s) != position(identity(data[i + 1])?) {
                    ends.insert(fid, (message, false));
                    if config.consumes {
                        ends.insert(copies[i], (message, true));
                    }
                }
            }
        }
        if settings.keys().ne(counts.keys())
            || timers.iter().any(|(id, t)| counts.get(id) != Some(&t.1))
        {
            return None;
        }
        let mut runs = Vec::new();
        for (&fid, row) in &mut self.rows {
            let owner = match row.role {
                Collective(s) if s.rendezvous.is_some() && !grant(&s) => {
                    if positions.insert(position(s), fid).is_some() {
                        return None;
                    }
                    Some(s)
                }
                Collective(s) if !grant(&s) && settings.contains_key(&s.collective_id) => {
                    return None;
                }
                _ => None,
            };
            let d = &mut row.dependencies;
            let mut deps = [Vec::new(), Vec::new()];
            let mut prior = [None, None];
            for (side, list) in [d.local, d.inbound].into_iter().enumerate() {
                for key in list.iter(joins) {
                    let (key, copy) = match stage(key)?.role {
                        Collective(s) if s.rendezvous.is_some_and(|p| p.task != Local) => {
                            let Some(&pair) = ends.get(&key) else {
                                continue;
                            };
                            pair
                        }
                        Compute(c) if c.consumption_of().is_some() => *ends.get(&key)?,
                        _ => (key, false),
                    };
                    let side = side.max(copy as usize);
                    if let Some(s) = identity(key) {
                        if owner.is_some_and(|m| {
                            m.collective_id == s.collective_id
                                && m.algorithm != crate::CollectiveAlgorithm::TreeAllReduce
                        }) {
                            prior[side] = prior[side].max(Some((s.phase, s.step, key)));
                            continue;
                        }
                        if owner.is_none_or(|m| m.collective_id != s.collective_id)
                            && s.rendezvous.is_some()
                            && !is_completion_stage(s)
                        {
                            continue;
                        }
                    }
                    deps[side].push(key);
                }
            }
            for (list, p) in deps.iter_mut().zip(prior) {
                if let Some((_, _, key)) = p {
                    list.clear();
                    list.push(key);
                }
                list.sort_unstable();
            }
            d.local = store(&mut runs, &deps[0])?;
            d.inbound = store(&mut runs, &deps[1])?;
        }
        self.joins = Cow::Owned(runs);
        Some(())
    }
}

pub(super) fn position(s: Identity) -> CollectivePosition {
    (s.collective_id, s.phase, s.channel, s.rank, s.step)
}

fn store(runs: &mut Vec<FlowId>, keys: &[FlowId]) -> Option<Pred> {
    Some(match keys {
        [] => Pred::None,
        [key] => Pred::One(*key),
        _ => {
            let first = u32::try_from(runs.len()).ok()?;
            runs.extend_from_slice(keys);
            Pred::Join {
                first,
                count: u32::try_from(keys.len()).ok()?,
            }
        }
    })
}
