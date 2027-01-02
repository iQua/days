//! Tentative CPU observation. Set [VizObserver::with_host_headroom] to the
//! residual budget and give the receiver to a separate writer before starting.
//! After a successful return the caller confirms the actual Summary once,
//! outside the executor call. A failed call invalidates the attempt.
//!
//! The display never controls the simulation. In particular a disconnected
//! receiver or an invalid projection only disables the feed.

mod feed;
mod window;
pub use window::{WindowRecord, WindowSample, window_digest};
#[allow(unused_imports)]
pub(crate) use window::{window_deltas, window_due};
mod storage;
pub use feed::*;
use storage::{Storage, boxed};

use std::sync::Arc;
use std::time::Instant;

use crossbeam::atomic::AtomicCell;
use crossbeam::utils::CachePadded;

use crate::partition::{PartitionError, PartitionedConfig, PartitionedRun};
use crate::scalar::TransitionState;
use crate::{
    CpuConfig, CpuRun, DropMarkPolicy, Event, EventKind, ExecutionError, LinkId, NodeDescriptor,
    NodeKind, ObservationMode, PacketDescriptor, PacketKind, SimulationImage,
};

/// Run the usual Summary policy, selecting an observed pool once at entry.
pub fn run_cpu(
    image: &SimulationImage,
    cut: Option<u64>,
    config: CpuConfig,
    observer: Option<&mut VizObserver>,
) -> Result<CpuRun, ExecutionError> {
    match observer {
        Some(_) if image.has_bbr() => Err(ExecutionError::InvalidCpuConfig(
            "the viewer does not support BBR",
        )),
        Some(_) if image.has_sack() => Err(ExecutionError::InvalidCpuConfig(
            "the viewer does not support TCP SACK",
        )),
        Some(_) if image.has_falcon() => Err(ExecutionError::InvalidCpuConfig(
            "the viewer does not support Falcon",
        )),
        Some(_) if image.has_plb() => Err(ExecutionError::InvalidCpuConfig(
            "the viewer does not support PLB",
        )),
        Some(_) if image.has_adaptive() => Err(ExecutionError::InvalidCpuConfig(
            "the viewer does not support Adaptive routing",
        )),
        Some(_) if image.trim_config().is_some() => Err(ExecutionError::InvalidCpuConfig(
            "the viewer does not support switch.trim",
        )),
        Some(tap) if tap.windows => window::run(image, cut, config, tap),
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
    // Close an unfunded feed before allocating even the per-rank worker list.
    if let Some(tap) = observer {
        if !tap.windows && tap.headroom > 0 {
            return crate::partition::run::run_partitioned_observed(image, cut, config, tap);
        }
        tap.invalidate(3);
    }
    crate::partition::run_partitioned(image, cut, config, ObservationMode::Summary)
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
    let rank = session.ranks().next().unwrap();
    let result = crate::cpu::observed(image, cut, config, rank);
    if result.is_err() {
        observer.invalidate(2)
    }
    result
}

// The unit implementations specialize every hook away. No worker sees an
// Option or checks whether it is being observed.
pub(crate) trait Collect: Send {
    fn worker(&mut self, worker: usize) -> impl Drain + Send + 'static;
    fn request(&mut self, _now: Instant) -> bool {
        false
    }
    fn completed(&mut self) {}
    fn flush(&mut self) {}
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
    fn worker(&mut self, _: usize) -> impl Drain + Send + 'static {}
}

pub(crate) trait Drain {
    #[inline(always)]
    fn dispatch<const HPCC: bool, const SPRAY: bool, const SWIFT: bool>(
        &mut self,
        state: &mut TransitionState<'_>,
        _node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
        hpcc_outbound: Option<&mut Vec<crate::scalar::hpcc::OutboundHpccInt>>,
    ) -> Result<(), ExecutionError> {
        state.dispatch_inner::<HPCC, SPRAY, SWIFT>(event, children, hpcc_outbound)
    }
    fn root(&mut self, _local: Option<u64>) {}
    fn open(&mut self, _node: NodeDescriptor, _horizon_ns: u64, _state: &TransitionState<'_>) {}
    fn mark(&mut self) {}
    fn pfc_received(&mut self) {}
    fn child(&mut self, _parent: &Event, _child: &Event, _state: &TransitionState<'_>) {}
    fn remote(&mut self, _parent: EventKind, _child: EventKind, _packet: &PacketDescriptor) {}
    fn close(&mut self, _node: NodeDescriptor, _state: &TransitionState<'_>) {}
    fn sample<'a, 'b: 'a>(
        &mut self,
        _owners: impl Iterator<Item = (NodeDescriptor, &'a TransitionState<'b>)>,
    ) {
    }
    fn reply(&mut self, _round: u64) {}
}
impl Drain for () {}

// One LP is dispatched at most once per round. Only touched LPs move
// counters. Idle senders keep their gauges and open service at the merge.
#[derive(Clone, Copy, Default)]
struct Delta {
    index: usize,
    first: u64,
    completion: u64,
    busy: u64,
    marks: u32,
    // Host counters are deltas, a switch supplies its final queue gauge.
    queued: u128,
    started: u128,
    paused: Option<u8>,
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
    fn new(n: usize) -> Option<Self> {
        let mut batch = Self {
            valid: true,
            ..Self::default()
        };
        batch.deltas.try_reserve_exact(n).ok()?;
        batch.controlled.try_reserve_exact(n).ok()?;
        batch.commands.try_reserve_exact(n).ok()?;
        batch.commands.resize(n, (0, 0));
        Some(batch)
    }
}

// Out-of-line payload of the existing worker reply. Only the sender may
// deposit before send and only the coordinator may collect after receive.
// There is no flag to poll, extra message, or additional wait. A worker
// may be draining the next batch while the coordinator finishes this
// merge. Two alternating slots also allow a peer one round ahead of rank 0.
struct Reply<T>(CachePadded<AtomicCell<Option<Box<[T; 1]>>>>);

impl<T> Reply<T> {
    fn new(value: T) -> Option<Self> {
        const {
            assert!(AtomicCell::<Option<Box<[T; 1]>>>::is_lock_free());
        }
        Some(Self(CachePadded::new(AtomicCell::new(Some(boxed(value)?)))))
    }
    fn with<R>(&self, update: impl FnOnce(&mut T) -> R) -> R {
        let mut value = self.0.take().expect("unique reply owner");
        let result = update(&mut value[0]);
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
    pools: Arc<Vec<Pool>>,
    rank: usize,
    worker: usize,
    batch: Batch,
    current: Delta,
    horizon: u64,
    /// A process ran in this round.
    productive: bool,
    refresh_pause: bool,
}

fn mask(sets: &[std::collections::BTreeSet<crate::NodeId>]) -> u8 {
    sets.iter()
        .enumerate()
        .fold(0, |bits, (p, set)| bits | (u8::from(!set.is_empty()) << p))
}

impl Drain for Worker {
    #[inline(always)]
    fn dispatch<const HPCC: bool, const SPRAY: bool, const SWIFT: bool>(
        &mut self,
        state: &mut TransitionState<'_>,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
        hpcc_outbound: Option<&mut Vec<crate::scalar::hpcc::OutboundHpccInt>>,
    ) -> Result<(), ExecutionError> {
        state.dispatch_observed::<HPCC, SPRAY, SWIFT>(node, event, children, hpcc_outbound, self)
    }
    fn root(&mut self, local: Option<u64>) {
        self.batch.root = local;
    }
    #[inline]
    fn open(&mut self, node: NodeDescriptor, horizon_ns: u64, state: &TransitionState<'_>) {
        self.refresh_pause = false;
        self.productive = true;
        self.horizon = horizon_ns;
        let host = node.kind == NodeKind::Host;
        self.current = Delta {
            index: self.layout.by_node[node.id.0 as usize].unwrap_or(usize::MAX),
            host,
            queued: if host { state.viz_sourced() } else { 0 },
            ..Default::default()
        };
    }
    #[inline]
    fn pfc_received(&mut self) {
        self.refresh_pause = true;
    }
    #[inline]
    fn mark(&mut self) {
        let (count, overflow) = self.current.marks.overflowing_add(1);
        self.batch.valid &= !overflow;
        self.current.marks = count;
    }
    #[inline]
    fn child(&mut self, parent: &Event, child: &Event, state: &TransitionState<'_>) {
        // Only a successful service decision emits a TxComplete. Children are
        // still in emission order, before local bypass or remote delivery.
        match child.kind {
            EventKind::TxComplete => {
                let d = &mut self.current;
                let s = parent.key.time_ns;
                let c = child.key.time_ns;
                if s < d.completion || c <= s {
                    self.batch.valid = false;
                    return;
                }
                if d.completion == 0 {
                    d.first = s;
                }
                d.completion = c;
                d.busy += c.min(self.horizon) - s;
            }
            // A local loopback does not pass through the remote outbox.
            EventKind::RemoteArrival => {
                if let Ok(packet) = state.packet_descriptor(child.payload) {
                    self.remote(parent.kind, child.kind, &packet);
                } else {
                    self.batch.valid = false;
                }
            }
            _ => {}
        }
    }
    #[inline]
    fn remote(&mut self, parent: EventKind, child: EventKind, packet: &PacketDescriptor) {
        if child != EventKind::RemoteArrival {
            return;
        }
        if self.current.host {
            // Only TxReady emits the remote half of a service start.
            // Direct collective notifications also use RemoteArrival.
            if parent == EventKind::TxReady {
                self.current.started += u128::from(packet.size_bytes);
            }
        } else if let PacketKind::Pfc(header) = packet.kind {
            let Some(index) = self.layout.by_link[header.controlled_link.0 as usize] else {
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
            let (count, overflow) = counter.overflowing_add(1);
            self.batch.valid &= !overflow;
            *counter = count;
        }
    }
    #[inline]
    fn close(&mut self, node: NodeDescriptor, state: &TransitionState<'_>) {
        let mut d = self.current;
        if d.index == usize::MAX {
            return;
        }
        d.queued = if d.host {
            state.viz_sourced() - d.queued
        } else {
            u128::from(state.viz_wait())
        };
        // Only received PFC frames can change the controller sets. Sample
        // once after the last change, including a final zero on resume.
        if self.refresh_pause {
            d.paused = if d.host {
                state
                    .host_state_ref(node)
                    .ok()
                    .and_then(|h| h.pfc_state())
                    .map(|p| mask(&p.paused_by_controller))
            } else {
                state
                    .switch_state_ref(node)
                    .ok()
                    .and_then(|s| s.queues[0].pfc_state())
                    .map(|p| mask(&p.paused_by_controller))
            };
            self.batch.valid &= d.paused.is_some();
        }
        self.batch.deltas.push(d);
    }
    fn reply(&mut self, round: u64) {
        self.batch.round = round;
        if std::mem::take(&mut self.productive) {
            self.batch.last = Some(Instant::now());
        }
        self.pools[self.rank].workers[self.worker][round as usize % 2]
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
    workers: Vec<[Reply<Batch>; 2]>,
    production: [Reply<Production>; 2],
}
// A direction remains active across rounds only while service is open or
// a nonzero gauge must still contribute to its group. A mark or PFC command
// is cleared once, even if that sender never runs again.
struct Directions {
    rows: Vec<Sample>,
    carry: Vec<u64>,
    active: Vec<usize>,
    listed: Vec<bool>,
}

impl Directions {
    fn new(rows: Vec<Sample>, carry: Vec<u64>) -> Option<Self> {
        let mut active = Vec::new();
        active.try_reserve_exact(rows.len()).ok()?;
        let mut listed = filled(rows.len(), false)?;
        for (i, row) in rows.iter().enumerate() {
            if carry[i] != 0 || *row != Sample::default() {
                listed[i] = true;
                active.push(i);
            }
        }
        Some(Self {
            rows,
            carry,
            active,
            listed,
        })
    }

    fn advance(&mut self, f: u64, h: u128) {
        let end = h.min(u128::from(u64::MAX)) as u64;
        self.active.retain(|&i| {
            let row = &mut self.rows[i];
            row.busy = self.carry[i].min(end).saturating_sub(f);
            row.marks = 0;
            row.xoff = 0;
            row.xon = 0;
            let keep = row.busy | row.wait | u64::from(row.paused) != 0;
            self.listed[i] = keep;
            keep
        });
    }

    #[inline]
    fn touch(&mut self, i: usize) -> &mut Sample {
        if !self.listed[i] {
            self.listed[i] = true;
            self.active.push(i);
        }
        &mut self.rows[i]
    }
}

struct Fold<'a> {
    observer: &'a mut VizObserver,
    directions: Directions,
    partitions: Vec<Partition>,
    last: Option<Instant>,
}
pub(crate) struct Session<'a> {
    layout: Arc<Layout>,
    pools: Arc<Vec<Pool>>,
    buffers: Vec<Vec<Batch>>,
    fold: Fold<'a>,
}
pub(crate) struct Rank<'a, 'b> {
    completed: Option<Instant>,
    pending: Option<Production>,
    layout: &'a Arc<Layout>,
    pools: &'a Arc<Vec<Pool>>,
    buffers: Vec<Batch>,
    rank: usize,
    fold: Option<&'a mut Fold<'b>>,
}

pub(crate) fn egress_links(image: &SimulationImage) -> impl Iterator<Item = LinkId> + '_ {
    image.host_states.iter().map(|h| h.egress_link).chain(
        image
            .switch_states
            .iter()
            .filter_map(|s| s.queues.first()?.egress_link),
    )
}

pub(crate) fn queued_bytes(
    image: &SimulationImage,
    queue: &std::collections::VecDeque<crate::PayloadId>,
) -> Option<u64> {
    queue.iter().try_fold(0u64, |sum, id| {
        let pos = image
            .initial_packets
            .binary_search_by_key(id, |p| p.id)
            .ok()?;
        sum.checked_add(image.initial_packets[pos].size_bytes)
    })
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
        storage::admit(image, observer, workers, k)?;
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
                        host.pfc_state()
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
                        DropMarkPolicy::EcnRamp(policy)
                        | DropMarkPolicy::EcnRampAtDeparture(policy) => policy.capacity_bytes,
                        _ => u64::MAX,
                    };
                    (
                        link,
                        &queue.queue,
                        queue.in_service,
                        queue
                            .pfc_state()
                            .map_or(0, |p| mask(&p.paused_by_controller)),
                        limit,
                    )
                }
            };
            let wait = queued_bytes(image, queue)?;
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
        pools.try_reserve_exact(workers.len()).ok()?;
        buffers.try_reserve_exact(workers.len()).ok()?;
        for &count in workers {
            let mut slots = Vec::new();
            slots.try_reserve_exact(count).ok()?;
            let mut scratch = Vec::new();
            scratch.try_reserve_exact(count).ok()?;
            for _ in 0..count {
                scratch.push(Batch::new(n)?);
                slots.push([Reply::new(Batch::new(n)?)?, Reply::new(Batch::new(n)?)?]);
            }
            buffers.push(scratch);
            pools.push(Pool {
                workers: slots,
                production: [
                    Reply::new(Production::default())?,
                    Reply::new(Production::default())?,
                ],
            });
        }
        let pools = Arc::new(pools);
        let directions = Directions::new(rows, carry)?;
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
                directions,
                partitions,
                last: None,
            },
        })
    }

    pub(crate) fn ranks(&mut self) -> impl Iterator<Item = Rank<'_, 'a>> {
        let mut fold = Some(&mut self.fold);
        let layout = &self.layout;
        let pools = &self.pools;
        self.buffers
            .drain(..)
            .enumerate()
            .map(move |(rank, buffers)| Rank {
                completed: None,
                pending: None,
                layout,
                pools,
                buffers,
                rank,
                fold: fold.take(),
            })
    }
}

impl Collect for Rank<'_, '_> {
    fn worker(&mut self, worker: usize) -> impl Drain + Send + 'static {
        Worker {
            layout: self.layout.clone(),
            pools: self.pools.clone(),
            rank: self.rank,
            worker,
            batch: std::mem::take(&mut self.buffers[worker]),
            current: Delta::default(),
            horizon: 0,
            productive: false,
            refresh_pause: false,
        }
    }
    fn completed(&mut self) {
        self.completed = Some(Instant::now());
    }
    fn merged(&mut self, round: u64, f: u64, h: u128, events: u64, messages: u64) {
        let data = Production {
            round,
            f,
            h,
            events,
            messages: Some(messages),
            sent: None,
        };
        if self.completed.is_some() {
            // Static pool: release the next command (or Finish) before
            // folding this page, always before waiting for another reply.
            self.pending = Some(data);
        } else {
            self.publish(round, Some(data));
        }
    }
    fn flush(&mut self) {
        if let Some(data) = self.pending.take() {
            self.publish(data.round, Some(data));
        }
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
        let directions = &mut self.directions;
        directions.advance(f, h);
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
                        if d.completion != 0 {
                            if d.first < directions.carry[d.index] || d.first < f {
                                return None;
                            }
                            directions.carry[d.index] = d.completion;
                        }
                        let row = directions.touch(d.index);
                        row.busy = row.busy.checked_add(d.busy)?;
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
                        if let Some(mask) = d.paused {
                            row.paused = mask;
                        }
                    }
                    for index in batch.controlled.drain(..) {
                        let (off, on) = std::mem::take(&mut batch.commands[index]);
                        let row = directions.touch(index);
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
            directions,
            &self.partitions,
            completed,
            self.last?,
        );
        Some(())
    }
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
pub(crate) use storage::available;

/// Observe direct Metal Summary at the existing wave boundaries. Give the
/// receiver to a separate writer. Confirm the returned result once on success.
#[cfg(all(feature = "metal", target_vendor = "apple"))]
pub fn run_metal(
    image: &SimulationImage,
    cut: Option<u64>,
    config: crate::MetalConfig,
    observer: Option<&mut VizObserver>,
) -> Result<crate::MetalRun, crate::MetalError> {
    match observer {
        Some(_) if image.has_bbr() => Err(crate::MetalError::Validation(
            "the viewer does not support BBR".into(),
        )),
        Some(_) if image.has_sack() => Err(crate::MetalError::Validation(
            "the viewer does not support TCP SACK".into(),
        )),
        Some(_) if image.has_falcon() => Err(crate::MetalError::Validation(
            "the viewer does not support Falcon".into(),
        )),
        Some(_) if image.has_plb() => Err(crate::MetalError::Validation(
            "the viewer does not support PLB".into(),
        )),
        Some(_) if image.trim_config().is_some() => Err(crate::MetalError::Validation(
            "the viewer does not support switch.trim".into(),
        )),
        Some(tap) => crate::metal::viz::run(image, cut, config, tap),
        None => crate::run_metal(image, cut, config),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sparse_fold_keeps_gauges_and_carry_but_forgets_transients() {
        let mut rows = vec![Sample::default(); 10000];
        rows[7].paused = 1;
        rows[9000].wait = 13;
        let mut carry = vec![0; rows.len()];
        carry[21] = 120;
        let mut d = Directions::new(rows, carry).unwrap();
        let capacity = d.active.capacity();
        d.advance(100, 110);
        assert_eq!(d.active, [7, 21, 9000]);
        assert_eq!(d.rows[21].busy, 10);
        d.touch(21).xoff = 1;
        d.touch(21).marks = 3;
        d.touch(7).paused = 0;
        d.touch(22).xon = 1;
        assert_eq!(d.active.len(), 4);
        d.advance(115, 120);
        assert_eq!(d.active, [21, 9000]);
        assert_eq!(
            d.rows[21],
            Sample {
                busy: 5,
                ..Sample::default()
            }
        );
        assert_eq!(d.rows[22], Sample::default());
        assert_eq!(d.rows[9000].wait, 13);
        d.touch(9000).wait = 0;
        d.advance(120, 130);
        assert!(d.active.is_empty());
        d.touch(21).marks = 1;
        assert_eq!(d.active, [21]);
        assert_eq!(d.active.capacity(), capacity);
    }
}
