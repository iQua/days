//! Tentative CPU observation. Give the receiver to a separate writer before
//! starting. After a successful return the caller confirms the actual Summary
//! once, outside the executor call. A failed call invalidates the attempt.
//!
//! The display never controls the simulation. In particular a disconnected
//! receiver or an invalid projection only disables the feed.

mod feed;
pub use feed::*;

use std::sync::Arc;
use std::time::Instant;

use crossbeam::atomic::AtomicCell;
use crossbeam::utils::CachePadded;

use crate::partition::{PartitionError, PartitionedConfig, PartitionedRun};
use crate::scalar::TransitionState;
use crate::{
    CpuConfig, CpuRun, DropMarkPolicy, Event, EventKind, ExecutionError, LinkId, NodeDescriptor,
    NodeKind, ObservationMode, PacketKind, SimulationImage,
};

/// Run the usual Summary policy, selecting an observed pool once at entry.
pub fn run_cpu(
    image: &SimulationImage,
    cut: Option<u64>,
    config: CpuConfig,
    observer: Option<&mut VizObserver>,
) -> Result<CpuRun, ExecutionError> {
    match observer {
        Some(tap) => observed(image, cut, config, tap, 0),
        None => crate::run_cpu(image, cut, config),
    }
}

/// Observe CPU partitions. Only rank zero publishes, after production exchange.
pub fn run_partitioned(
    image: &SimulationImage,
    cut: Option<u64>,
    config: &PartitionedConfig,
    observer: Option<&mut VizObserver>,
) -> Result<PartitionedRun, PartitionError> {
    match observer {
        Some(tap) => crate::partition::run::run_partitioned_observed(image, cut, config, tap),
        None => crate::partition::run_partitioned(image, cut, config, ObservationMode::Summary),
    }
}

pub(crate) fn single(
    image: &SimulationImage,
    cut: Option<u64>,
    config: CpuConfig,
    observer: &mut VizObserver,
) -> Result<CpuRun, ExecutionError> {
    observed(image, cut, config, observer, 1)
}

fn observed(
    image: &SimulationImage,
    cut: Option<u64>,
    config: CpuConfig,
    observer: &mut VizObserver,
    k: usize,
) -> Result<CpuRun, ExecutionError> {
    let Some(mut session) = Session::new(image, cut, observer, &[config.workers], k) else {
        observer.invalidate(3);
        return crate::run_cpu(image, cut, config);
    };
    let rank = session.ranks().pop().unwrap();
    let result = crate::cpu::observed(image, cut, config, rank);
    if result.is_err() {
        observer.invalidate(2)
    }
    result
}

// The unit implementations specialize every hook away. No worker sees an
// Option or checks whether it is being observed.
pub(crate) trait Collect: Send {
    const ENABLED: bool;
    fn worker(&mut self, worker: usize) -> impl Drain + Send + 'static;
    fn completed(&mut self) {}
    fn merged(&mut self, _round: u64, _f: u64, _h: u128, _events: u64, _messages: u64) {}
    fn production(
        &mut self,
        _round: u64,
        _f: u64,
        _h: u128,
        _events: u64,
        _messages: Option<u64>,
        _sent: Option<u64>,
    ) {
    }
    fn complete(&mut self, _round: u64) {}
}

impl Collect for () {
    const ENABLED: bool = false;
    fn worker(&mut self, _: usize) -> impl Drain + Send + 'static {}
}

pub(crate) trait Drain {
    #[inline(always)]
    fn dispatch(
        &mut self,
        state: &mut TransitionState<'_>,
        _node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        state.dispatch(event, children)
    }
    fn root(&mut self, _local: Option<u64>) {}
    fn open(&mut self, _node: NodeDescriptor, _h: u128, _state: &TransitionState<'_>) {}
    fn mark(&mut self) {}
    fn child(&mut self, _s: u64, _child: Event, _state: &TransitionState<'_>) {}
    fn close(&mut self, _node: NodeDescriptor, _state: &TransitionState<'_>) {}
    fn reply(&mut self, _round: u64) {}
}
impl Drain for () {}

// One LP is dispatched at most once per round. Only touched LPs move
// counters. Idle senders keep their gauges and open service at the merge.
#[derive(Default)]
struct Delta {
    index: usize,
    first: Option<u64>,
    completion: u64,
    busy: u64,
    marks: u32,
    // Host counters are deltas, a switch supplies its final queue gauge.
    queued: u128,
    started: u128,
    paused: u8,
    host: bool,
}

#[derive(Default)]
struct Batch {
    round: u64,
    root: Option<u64>,
    last: Option<Instant>,
    deltas: Vec<Delta>,
    // Commands are produced by a downstream LP. Multiple controllers can
    // name one link, even across partitions.
    controlled: Vec<usize>,
    commands: Vec<(u32, u32)>,
    valid: bool,
}

impl Batch {
    fn new(n: usize) -> Option<Box<Self>> {
        let mut batch = Self {
            valid: true,
            ..Self::default()
        };
        batch.deltas.try_reserve_exact(n).ok()?;
        batch.controlled.try_reserve_exact(n).ok()?;
        batch.commands.try_reserve_exact(n).ok()?;
        batch.commands.resize(n, (0, 0));
        Some(Box::new(batch))
    }
}

// Out-of-line payload of the existing worker reply. Only the sender may
// deposit before send and only the coordinator may collect after receive.
// There is no flag to poll, extra message, or additional wait. The next
// command releases the previous slot. An exchange peer may be one round
// ahead of rank 0, so partitioned pools alternate two slots.
struct Reply<T>(CachePadded<AtomicCell<Option<Box<T>>>>);

impl<T> Reply<T> {
    fn new(value: Box<T>) -> Self {
        const {
            assert!(AtomicCell::<Option<Box<T>>>::is_lock_free());
        }
        Self(CachePadded::new(AtomicCell::new(Some(value))))
    }
    fn with<R>(&self, update: impl FnOnce(&mut T) -> R) -> R {
        let mut value = self.0.take().expect("unique reply owner");
        let result = update(&mut value);
        self.0.store(Some(value));
        result
    }
}

struct Layout {
    by_node: Vec<Option<usize>>,
    by_link: Vec<Option<usize>>,
    limits: Vec<u64>,
}

struct Worker {
    layout: Arc<Layout>,
    slots: Arc<Vec<Reply<Batch>>>,
    batch: Batch,
    current: Delta,
    horizon: u128,
}

fn mask(sets: &[std::collections::BTreeSet<crate::NodeId>]) -> u8 {
    sets.iter()
        .enumerate()
        .fold(0, |bits, (p, set)| bits | (u8::from(!set.is_empty()) << p))
}

impl Drain for Worker {
    #[inline(always)]
    fn dispatch(
        &mut self,
        state: &mut TransitionState<'_>,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        state.dispatch_observed(node, event, children, self)
    }
    fn root(&mut self, local: Option<u64>) {
        self.batch.root = local;
    }
    #[inline]
    fn open(&mut self, node: NodeDescriptor, h: u128, state: &TransitionState<'_>) {
        self.horizon = h;
        let host = node.kind == NodeKind::Host;
        self.current = Delta {
            index: self.layout.by_node[node.id.0 as usize].unwrap_or(usize::MAX),
            host,
            queued: if host { state.viz_sourced() } else { 0 },
            ..Default::default()
        };
    }
    #[inline]
    fn mark(&mut self) {
        let (count, overflow) = self.current.marks.overflowing_add(1);
        self.batch.valid &= !overflow;
        self.current.marks = count;
    }
    #[inline]
    fn child(&mut self, s: u64, child: Event, state: &TransitionState<'_>) {
        // Only a successful service decision emits a TxComplete. Children are
        // still in emission order, before local bypass or remote delivery.
        match child.kind {
            EventKind::TxComplete => {
                let d = &mut self.current;
                let c = child.key.time_ns;
                if s < d.completion || c <= s {
                    self.batch.valid = false;
                    return;
                }
                d.first.get_or_insert(s);
                d.completion = c;
                d.busy += (u128::from(c).min(self.horizon) - u128::from(s)) as u64;
                if d.host {
                    if let Ok(packet) = state.packet_descriptor(child.payload) {
                        // The drain has at most u64::MAX transitions, each
                        // starting at most one packet of at most u64::MAX B.
                        d.started += u128::from(packet.size_bytes);
                    } else {
                        self.batch.valid = false;
                    }
                }
            }
            // A successful controller emission names the controlled data link
            // in the PFC header. The control channel itself has no display row.
            EventKind::RemoteArrival if !self.current.host => {
                if let Ok(packet) = state.packet_descriptor(child.payload) {
                    if let PacketKind::Pfc(header) = packet.kind {
                        let Some(index) = self.layout.by_link[header.controlled_link.0 as usize]
                        else {
                            self.batch.valid = false;
                            return;
                        };
                        let pair = &mut self.batch.commands[index];
                        if *pair == (0, 0) {
                            self.batch.controlled.push(index);
                        }
                        let counter = if header.pause {
                            &mut pair.0
                        } else {
                            &mut pair.1
                        };
                        if let Some(next) = counter.checked_add(1) {
                            *counter = next
                        } else {
                            self.batch.valid = false
                        }
                    }
                } else {
                    self.batch.valid = false;
                }
            }
            _ => {}
        }
    }
    #[inline]
    fn close(&mut self, node: NodeDescriptor, state: &TransitionState<'_>) {
        // Called at the end of a productive LP drain, before sending the reply.
        self.batch.last = Some(Instant::now());
        let mut d = std::mem::take(&mut self.current);
        if d.index == usize::MAX {
            return;
        }
        if d.host {
            d.queued = state.viz_sourced() - d.queued;
            if let Ok(host) = state.host_state_ref(node) {
                d.paused = host
                    .pfc
                    .as_ref()
                    .map_or(0, |p| mask(&p.paused_by_controller));
            } else {
                self.batch.valid = false;
            }
        } else {
            d.queued = u128::from(state.viz_wait());
            if let Ok(switch) = state.switch_state_ref(node) {
                d.paused = switch.queues[0]
                    .pfc
                    .as_ref()
                    .map_or(0, |p| mask(&p.paused_by_controller));
            } else {
                self.batch.valid = false;
            }
        }
        self.batch.deltas.push(d);
    }
    fn reply(&mut self, round: u64) {
        self.batch.round = round;
        self.slots[round as usize % self.slots.len()]
            .with(|slot| std::mem::swap(slot, &mut self.batch));
        // A rejected merge can leave an unread page. Reuse only its storage.
        self.batch.deltas.clear();
        for i in self.batch.controlled.drain(..) {
            self.batch.commands[i] = (0, 0);
        }
    }
}

#[derive(Clone, Copy, Default)]
struct Production {
    round: u64,
    f: u64,
    h: u128,
    events: u64,
    messages: Option<u64>,
    sent: Option<u64>,
}
struct Pool {
    workers: Vec<Arc<Vec<Reply<Batch>>>>,
    production: [Reply<Production>; 2],
}
struct Fold<'a> {
    observer: &'a mut VizObserver,
    rows: Vec<Sample>,
    carry: Vec<u64>,
    partitions: Vec<Partition>,
    last: Option<Instant>,
}
pub(crate) struct Session<'a> {
    layout: Arc<Layout>,
    pools: Vec<Pool>,
    buffers: Vec<Vec<Batch>>,
    fold: Fold<'a>,
}
pub(crate) struct Rank<'a, 'b> {
    completed: Option<Instant>,
    layout: &'a Arc<Layout>,
    pools: &'a [Pool],
    buffers: Vec<Batch>,
    rank: usize,
    fold: Option<&'a mut Fold<'b>>,
}

fn filled<T: Clone>(n: usize, value: T) -> Option<Vec<T>> {
    let mut v = Vec::new();
    v.try_reserve_exact(n).ok()?;
    v.resize(n, value);
    Some(v)
}

impl<'a> Session<'a> {
    pub(crate) fn new(
        image: &SimulationImage,
        cut: Option<u64>,
        observer: &'a mut VizObserver,
        workers: &[usize],
        k: usize,
    ) -> Option<Self> {
        let mut by_node = filled(image.nodes.len(), None)?;
        let mut by_link = filled(image.links.len(), None)?;
        let mut senders = Vec::new();
        senders.try_reserve_exact(image.nodes.len()).ok()?;
        for node in &image.nodes {
            let slot = node.state_slot as usize;
            let (link, queue, service, paused, limit) = match node.kind {
                NodeKind::Host => {
                    let host = image.host_states.get(slot)?;
                    (
                        host.egress_link,
                        &host.queue,
                        host.in_service,
                        host.pfc
                            .as_ref()
                            .map_or(0, |p| mask(&p.paused_by_controller)),
                        u64::MAX,
                    )
                }
                NodeKind::Switch => {
                    let Some(queue) = image.switch_states.get(slot)?.queues.first() else {
                        continue;
                    };
                    let Some(link) = queue.egress_link else {
                        continue;
                    };
                    let limit = match queue.drop_mark {
                        DropMarkPolicy::EcnRamp(policy) => policy.capacity_bytes,
                        _ => u64::MAX,
                    };
                    (
                        link,
                        &queue.queue,
                        queue.in_service,
                        queue
                            .pfc
                            .as_ref()
                            .map_or(0, |p| mask(&p.paused_by_controller)),
                        limit,
                    )
                }
            };
            let wait = queue.iter().try_fold(0u64, |sum, id| {
                let pos = image
                    .initial_packets
                    .binary_search_by_key(id, |p| p.id)
                    .ok()?;
                sum.checked_add(image.initial_packets[pos].size_bytes)
            })?;
            senders.push((
                link,
                node.id,
                service,
                Sample {
                    wait,
                    paused,
                    ..Default::default()
                },
                limit,
            ));
        }
        senders.sort_unstable_by_key(|s| s.0);
        let n = senders.len();
        let mut rows = filled(n, Sample::default())?;
        let mut carry = filled(n, 0)?;
        let mut limits = filled(n, 0)?;
        let mut links = filled(n, LinkId(0))?;
        for (i, &(link, node, _, row, limit)) in senders.iter().enumerate() {
            if by_node.get_mut(node.0 as usize)?.replace(i).is_some()
                || by_link.get_mut(link.0 as usize)?.replace(i).is_some()
                || row.wait > limit
            {
                return None;
            }
            links[i] = link;
            rows[i] = row;
            limits[i] = limit;
        }
        for event in &image.initial_events {
            if event.kind == EventKind::TxComplete {
                let i = by_node.get(event.target.0 as usize).copied().flatten()?;
                if senders[i].2.take() != Some(event.payload) {
                    return None;
                }
                carry[i] = event.key.time_ns;
            }
        }
        if senders.iter().any(|s| s.2.is_some()) {
            return None;
        }
        let layout = Arc::new(Layout {
            by_node,
            by_link,
            limits,
        });
        let mut pools = Vec::new();
        let mut buffers = Vec::new();
        for &count in workers {
            let mut slots = Vec::new();
            slots.try_reserve_exact(count).ok()?;
            let mut scratch = Vec::new();
            scratch.try_reserve_exact(count).ok()?;
            for _ in 0..count {
                scratch.push(*Batch::new(n)?);
                let mut pages = vec![Reply::new(Batch::new(n)?)];
                if k > 1 {
                    pages.push(Reply::new(Batch::new(n)?));
                }
                slots.push(Arc::new(pages));
            }
            buffers.push(scratch);
            pools.push(Pool {
                workers: slots,
                production: std::array::from_fn(|_| Reply::new(Box::default())),
            });
        }
        let partitions = filled(k, Partition::default())?;
        let l = image
            .channels
            .iter()
            .map(|c| c.min_delay_ns)
            .min()
            .unwrap_or(0);
        let end = (u128::from(image.stop_time_ns) + 1).min(cut.map_or(1 << 64, u128::from));
        if !observer.begin(0, &links, l, end, k) {
            return None;
        }
        Some(Self {
            layout,
            pools,
            buffers,
            fold: Fold {
                observer,
                rows,
                carry,
                partitions,
                last: None,
            },
        })
    }

    pub(crate) fn ranks(&mut self) -> Vec<Rank<'_, 'a>> {
        let mut fold = Some(&mut self.fold);
        self.buffers
            .drain(..)
            .enumerate()
            .map(|(rank, buffers)| Rank {
                completed: None,
                layout: &self.layout,
                pools: &self.pools,
                buffers,
                rank,
                fold: fold.take(),
            })
            .collect()
    }
}

impl Collect for Rank<'_, '_> {
    const ENABLED: bool = true;
    fn worker(&mut self, worker: usize) -> impl Drain + Send + 'static {
        Worker {
            layout: self.layout.clone(),
            slots: self.pools[self.rank].workers[worker].clone(),
            batch: std::mem::take(&mut self.buffers[worker]),
            current: Delta::default(),
            horizon: 0,
        }
    }
    fn completed(&mut self) {
        self.completed = Some(Instant::now());
    }
    fn merged(&mut self, round: u64, f: u64, h: u128, events: u64, messages: u64) {
        self.publish(
            round,
            Some(Production {
                round,
                f,
                h,
                events,
                messages: Some(messages),
                sent: None,
            }),
        );
    }
    fn production(
        &mut self,
        round: u64,
        f: u64,
        h: u128,
        events: u64,
        messages: Option<u64>,
        sent: Option<u64>,
    ) {
        self.pools[self.rank].production[round as usize % 2].with(|p| {
            *p = Production {
                round,
                f,
                h,
                events,
                messages,
                sent,
            }
        });
    }
    fn complete(&mut self, round: u64) {
        self.publish(round, None);
    }
}
impl Rank<'_, '_> {
    fn publish(&mut self, round: u64, direct: Option<Production>) {
        let completed = self.completed.take().unwrap_or_else(Instant::now);
        if let Some(fold) = &mut self.fold {
            if fold
                .merge(self.layout, self.pools, round, direct, completed)
                .is_none()
            {
                fold.observer.invalidate(3);
                self.fold = None;
            }
        }
    }
}

impl Fold<'_> {
    fn merge(
        &mut self,
        layout: &Layout,
        pools: &[Pool],
        round: u64,
        direct: Option<Production>,
        completed: Instant,
    ) -> Option<()> {
        let read = |pool: &Pool| {
            direct.unwrap_or_else(|| pool.production[round as usize % 2].with(|p| *p))
        };
        let Production { f, h, .. } = read(&pools[0]);
        self.last = None;
        for (row, &c) in self.rows.iter_mut().zip(&self.carry) {
            row.busy = (u128::from(c).min(h) as u64).saturating_sub(f);
            row.marks = 0;
            row.xoff = 0;
            row.xon = 0;
        }
        let mut events = 0_u64;
        let mut messages = 0_u64;
        for (rank, pool) in pools.iter().enumerate() {
            let p = read(pool);
            if (p.round, p.f, p.h) != (round, f, h) {
                return None;
            }
            events = events.checked_add(p.events)?;
            messages = messages.checked_add(p.messages?)?;
            let mut local = None;
            for worker in &pool.workers {
                worker[round as usize % worker.len()].with(|batch| {
                    if !batch.valid || batch.round != round {
                        return None;
                    }
                    if let Some(root) = batch.root.take() {
                        local = Some(local.map_or(root, |t: u64| t.min(root)));
                    }
                    self.last = self.last.max(batch.last.take());
                    for d in batch.deltas.drain(..) {
                        let row = &mut self.rows[d.index];
                        if let Some(s) = d.first {
                            if s < self.carry[d.index] || s < f {
                                return None;
                            }
                            self.carry[d.index] = d.completion;
                            row.busy = row.busy.checked_add(d.busy)?;
                        }
                        row.wait = u64::try_from(if d.host {
                            u128::from(row.wait)
                                .checked_add(d.queued)?
                                .checked_sub(d.started)?
                        } else {
                            d.queued
                        })
                        .ok()?;
                        if row.wait > layout.limits[d.index] {
                            return None;
                        }
                        row.marks = d.marks;
                        row.paused = d.paused;
                    }
                    for index in batch.controlled.drain(..) {
                        let (off, on) = std::mem::take(&mut batch.commands[index]);
                        let row = &mut self.rows[index];
                        row.xoff = row.xoff.checked_add(off)?;
                        row.xon = row.xon.checked_add(on)?;
                    }
                    Some(())
                })?;
            }
            if let Some(part) = self.partitions.get_mut(rank) {
                *part = Partition {
                    local: if direct.is_some() { Some(f) } else { local },
                    sent: p.sent,
                    events: p.events,
                };
            }
        }
        self.observer.publish(
            round,
            f,
            h,
            events,
            messages,
            &self.rows,
            &self.partitions,
            completed,
            self.last?,
        );
        Some(())
    }
}
