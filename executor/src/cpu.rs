//! Persistent whole-LP CPU worker pool for exact safe-horizon rounds.

use std::collections::{BTreeMap, BTreeSet, BinaryHeap};
use std::hint::spin_loop;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::time::{Duration, Instant};

use crossbeam::channel::{Receiver, RecvError, Select, Sender, TryRecvError, bounded, unbounded};

use crate::event::is_same_time_tx_ready_continuation;
use crate::fel::{FutureEvents, Pending, PendingHeap, TimerMap};
use crate::safe_horizon::{LpRoundWork, RoundMetrics};
use crate::scalar::hpcc::OutboundHpccInt;
use crate::scalar::{
    DiagnosticPlanes, ExecutionError, LocalNodeState, LocalTransitionResult, ObservationMode,
    PacketArrivalObservation, PacketDeparture, RunResult, RunSummary, TransitionState,
};
use crate::{
    Event, EventKey, FlowGeneratorKind, NodeDescriptor, NodeId, NodeKind, PacketDescriptor,
    PayloadId, SimulationImage,
};

pub(crate) mod partitioned;
mod pool;
mod rounds;

const TIME_AFTER_U64_MAX: u128 = 1_u128 << 64;

/// Process-wide count of the packets that a logical process still holds at the end of a run
/// although neither its state nor a pending event refers to them.
#[cfg(feature = "planner-test-hooks")]
static UNREFERENCED_PACKETS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// Test hook: the packets left without a reference since the last call; resets the count.
#[cfg(feature = "planner-test-hooks")]
#[doc(hidden)]
pub fn take_unreferenced_cpu_packets_for_testing() -> u64 {
    UNREFERENCED_PACKETS.swap(0, std::sync::atomic::Ordering::Relaxed)
}

/// Deterministic ownership of the LPs, fixed for the lifetime of the worker pool.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum StaticPartitionPolicy {
    /// Stable baseline assignment by semantic LP slot.
    Modulo,
    /// Image-only LPT assignment weighted by offered load along flow routes.
    #[default]
    RouteLoad,
}

/// Test-only worker-failure kind exposed so integration tests can verify all-or-nothing failure.
#[doc(hidden)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CpuFaultKind {
    Failure,
    Panic,
}

/// Test-only deterministic fault injected after an LP has processed a number of events.
#[doc(hidden)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CpuFaultInjection {
    pub worker: usize,
    pub round: u64,
    pub after_events: u64,
    pub kind: CpuFaultKind,
}

/// CPU safe-horizon execution policy.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CpuConfig {
    pub workers: usize,
    pub static_partition: StaticPartitionPolicy,
    /// Empty channel polls before a per-round wait parks the thread. Zero parks immediately.
    ///
    /// This bounded spin is pool-lifecycle synchronization: it runs once at round boundaries
    /// and never from the per-event transition path.
    pub spin_before_park: u32,
    /// Optional deterministic capacity bound used by failure and sizing tests.
    pub max_outbox_events_per_lp: Option<usize>,
    /// What the run keeps about its rounds: run totals only (the default), or also one record per
    /// round.
    pub round_records: CpuRoundRecords,
    /// Measure where the threads spend their time. A run without it never reads the clock.
    pub timings: bool,
    #[doc(hidden)]
    pub fault_injection: Option<CpuFaultInjection>,
}

/// What a CPU run keeps about its rounds.
///
/// Both modes run the same rounds and produce the same `RunResult` and the same `CpuRunTotals`;
/// they differ only in what the coordinator retains.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum CpuRoundRecords {
    /// Run totals only: the coordinator adds each round to `CpuRun::totals` and keeps O(workers)
    /// bytes, whatever the number of rounds.
    #[default]
    Totals,
    /// Run totals, plus one `CpuRoundMetrics` per round in `CpuRun::rounds`: tests and profiling
    /// probes. Retained memory grows with the round count and the active LPs per round.
    PerRound,
}

impl Default for CpuConfig {
    fn default() -> Self {
        Self {
            workers: 1,
            static_partition: StaticPartitionPolicy::RouteLoad,
            spin_before_park: 4_096,
            max_outbox_events_per_lp: None,
            round_records: CpuRoundRecords::Totals,
            timings: false,
            fault_injection: None,
        }
    }
}

/// One round of a run that keeps `CpuRoundRecords::PerRound`.
#[derive(Clone, Debug, PartialEq)]
pub struct CpuRoundMetrics {
    /// What the round did. The Scalar safe-horizon rounds report the same values.
    pub semantic: RoundMetrics,
    pub round_wall_time_ns: u64,
}

/// Complete CPU result. Errors are returned instead of a partially assembled value.
#[derive(Clone, Debug, PartialEq)]
pub struct CpuRun {
    pub result: RunResult,
    /// Run totals over every round, in either `CpuRoundRecords` mode.
    pub totals: CpuRunTotals,
    /// One record per round, kept only under `CpuRoundRecords::PerRound`.
    rounds: Option<Vec<CpuRoundMetrics>>,
}

/// Totals over every round of a CPU run, from which the `days` CLI prints its `days_cpu` record.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct CpuRunTotals {
    pub rounds: u64,
    pub events: u128,
    pub active_lps: u128,
    pub horizon_advance_ns: u128,
    pub max_events_per_round: u64,
    pub max_active_lps: usize,
    pub max_lp_events: u64,
    pub remote_events: u128,
    pub same_time_continuations: u128,
    /// Visits of the workers' indexes of pending processes. Processes with nothing to do add none.
    pub physical_lp_probes: u128,
    /// Batches that a worker sent to another worker or to itself.
    pub owner_batch_messages: u128,
    pub worker_wake_messages: u128,
    pub worker_completion_messages: u128,
    pub owner_delivery_messages: u128,
    pub owner_batches_merged: u128,
    /// Batches merged before the command of the next round arrived.
    pub early_owner_batches_merged: u128,
    /// Every message over the channels of the pool during the rounds.
    pub pool_messages: u128,
    /// The times are zero unless the run was configured with `CpuConfig::timings`.
    pub owner_merge_ns: u128,
    pub worker_busy_ns: u128,
    pub worker_idle_ns: u128,
    /// The coordinator's time to send the commands of the rounds.
    pub coordinator_partition_ns: u128,
    /// The coordinator's time from the last command of a round to its last reply.
    pub worker_wait_ns: u128,
    pub round_wall_time_ns: u128,
}

impl CpuRun {
    /// The per-round records.
    ///
    /// # Panics
    ///
    /// When the run was configured with `CpuRoundRecords::Totals`, which keeps none: a caller that
    /// reads rounds must ask for them, rather than read an empty list as "no rounds".
    pub fn rounds(&self) -> &[CpuRoundMetrics] {
        self.rounds
            .as_deref()
            .expect("per-round records need `CpuRoundRecords::PerRound`")
    }
}

/// Runs exact safe-horizon rounds with persistent CPU workers.
pub fn run_cpu(
    image: &SimulationImage,
    exclusive_horizon_ns: Option<u64>,
    config: CpuConfig,
) -> Result<CpuRun, ExecutionError> {
    run_cpu_with_observations(
        image,
        exclusive_horizon_ns,
        config,
        ObservationMode::Summary,
    )
}

/// Runs exact safe-horizon rounds with explicit full observation retention.
pub fn run_cpu_with_observations(
    image: &SimulationImage,
    exclusive_horizon_ns: Option<u64>,
    config: CpuConfig,
    observation_mode: ObservationMode,
) -> Result<CpuRun, ExecutionError> {
    run_cpu_with_progress(image, exclusive_horizon_ns, config, observation_mode, None)
}

/// Reports completed rounds on the calling thread.
pub fn run_cpu_with_progress(
    image: &SimulationImage,
    exclusive_horizon_ns: Option<u64>,
    config: CpuConfig,
    observation_mode: ObservationMode,
    progress: Option<&mut dyn crate::Progress>,
) -> Result<CpuRun, ExecutionError> {
    run_tapped(
        image,
        exclusive_horizon_ns,
        config,
        observation_mode,
        progress,
        (),
    )
}

/// Reports the events and the simulated time after every round, when the sink wants them.
struct RoundProgress<'a> {
    sink: &'a mut dyn crate::Progress,
    events: u128,
    stop_ns: u64,
}

impl RoundProgress<'_> {
    fn completed(&mut self, horizon: u128, events: u64) {
        self.events += u128::from(events);
        if self.sink.ready() {
            self.sink
                .update(horizon.min(u128::from(self.stop_ns)) as u64, self.events);
        }
    }
}

fn run_tapped(
    image: &SimulationImage,
    exclusive_horizon_ns: Option<u64>,
    config: CpuConfig,
    observation_mode: ObservationMode,
    progress: Option<&mut dyn crate::Progress>,
    tap: impl pool::Collect,
) -> Result<CpuRun, ExecutionError> {
    validate_config(config)?;
    let progress = progress.map(|sink| RoundProgress {
        sink,
        events: 0,
        stop_ns: image.stop_time_ns,
    });
    let lps = build_lps(image, observation_mode)?;
    let (shards, placement) = partition_static_ownership(lps, image, config)?;
    let minimum_lookahead_ns = image.channels.iter().map(|c| c.min_delay_ns).min();
    if minimum_lookahead_ns == Some(0) {
        return Err(ExecutionError::NonPositiveLookahead);
    }
    let run_end = run_end(image, exclusive_horizon_ns)?;
    pool::run(
        image,
        config,
        run_end,
        minimum_lookahead_ns,
        shards,
        &placement,
        observation_mode,
        progress,
        tap,
    )
}

/// The end of a run, exclusive. It is at most `u64::MAX`, because validation refuses a stop time of
/// `u64::MAX`.
pub(crate) fn run_end(
    image: &SimulationImage,
    exclusive_horizon_ns: Option<u64>,
) -> Result<u128, ExecutionError> {
    let end = u128::from(image.stop_time_ns) + 1;
    let end = exclusive_horizon_ns.map_or(end, |horizon_ns| end.min(u128::from(horizon_ns)));
    if end > u128::from(u64::MAX) {
        return Err(ExecutionError::InvalidCpuConfig(
            "the run must end before the largest 64-bit time",
        ));
    }
    Ok(end)
}

pub(crate) fn validate_config(config: CpuConfig) -> Result<(), ExecutionError> {
    if config.workers == 0 {
        return Err(ExecutionError::InvalidCpuConfig(
            "workers must be greater than zero",
        ));
    }
    if let Some(fault) = config.fault_injection {
        if fault.worker >= config.workers {
            return Err(ExecutionError::InvalidCpuConfig(
                "fault injection names a nonexistent worker",
            ));
        }
    }
    Ok(())
}

struct CpuLp<'image, H = BinaryHeap<Pending>, M = BTreeMap<EventKey, Event>> {
    lp_slot: usize,
    node: NodeDescriptor,
    transitions: TransitionState<'image>,
    futures: FutureEvents<H, M>,
    pinned_packets: BTreeSet<PayloadId>,
}

impl<H: PendingHeap, M: TimerMap> CpuLp<'_, H, M> {
    fn next_key(&self) -> Option<EventKey> {
        self.futures.peek_key()
    }
}

#[derive(Clone, Copy)]
struct RemoteEnvelope {
    event: Event,
    packet: PacketDescriptor,
}

/// One bit per recipient. Up to 64 owners fit inline (16 B), otherwise use a thin pointer.
#[derive(Clone, Debug)]
enum OwnerSet {
    Inline(u64),
    #[allow(clippy::box_collection)]
    Wide(Box<Vec<u64>>),
}

impl OwnerSet {
    fn new(workers: usize) -> Self {
        if workers <= 64 {
            Self::Inline(0)
        } else {
            Self::Wide(Box::new(vec![0; workers.div_ceil(64)]))
        }
    }

    fn insert(&mut self, owner: usize) {
        match self {
            Self::Inline(bits) => *bits |= 1_u64 << owner,
            Self::Wide(words) => words[owner / 64] |= 1_u64 << (owner % 64),
        }
    }

    fn words(&self) -> &[u64] {
        match self {
            Self::Inline(bits) => std::slice::from_ref(bits),
            Self::Wide(words) => words,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct FrontierEntry {
    time_ns: u64,
    node: NodeId,
    owner_slot: usize,
}

const NO_INDEX_SLOT: usize = usize::MAX;

struct OwnerFrontierIndex {
    heap: Vec<FrontierEntry>,
    next_time_ns: Vec<u64>,
    active: Vec<bool>,
    index_slot: Vec<usize>,
}

impl OwnerFrontierIndex {
    fn new(lp_count: usize) -> Self {
        Self {
            heap: Vec::with_capacity(lp_count),
            next_time_ns: vec![0; lp_count],
            active: vec![false; lp_count],
            index_slot: vec![NO_INDEX_SLOT; lp_count],
        }
    }

    fn update(
        &mut self,
        owner_slot: usize,
        node: NodeId,
        next: Option<EventKey>,
        physical_lp_probes: &mut u64,
    ) -> Result<(), ExecutionError> {
        *physical_lp_probes = physical_lp_probes.saturating_add(1);
        if owner_slot >= self.next_time_ns.len() {
            return Err(ExecutionError::UnknownNode(node));
        }
        match (self.active[owner_slot], next) {
            (true, Some(key)) => {
                self.next_time_ns[owner_slot] = key.time_ns;
                let index = self.index_slot[owner_slot];
                self.heap[index] = FrontierEntry {
                    time_ns: key.time_ns,
                    node,
                    owner_slot,
                };
                self.restore_heap_at(index);
            }
            (true, None) => {
                self.remove_at(self.index_slot[owner_slot]);
            }
            (false, Some(key)) => {
                self.next_time_ns[owner_slot] = key.time_ns;
                self.active[owner_slot] = true;
                let index = self.heap.len();
                self.heap.push(FrontierEntry {
                    time_ns: key.time_ns,
                    node,
                    owner_slot,
                });
                self.index_slot[owner_slot] = index;
                self.sift_up(index);
            }
            (false, None) => {}
        }
        Ok(())
    }

    /// The least entry, without counting a probe.
    // A match, because the proofs read this function without a closure.
    #[allow(clippy::manual_map)]
    fn first_ns(&self) -> Option<u64> {
        match self.heap.first() {
            Some(first) => Some(first.time_ns),
            None => None,
        }
    }

    /// A new event of a process: its entry falls to the time of `key` if that is earlier. Each call
    /// counts one probe, whether the entry changes or not.
    #[inline(always)]
    fn lower(
        &mut self,
        owner_slot: usize,
        node: NodeId,
        key: EventKey,
        physical_lp_probes: &mut u64,
    ) -> Result<(), ExecutionError> {
        if owner_slot < self.index_slot.len() {
            let index = self.index_slot[owner_slot];
            if index < self.heap.len() && self.heap[index].time_ns <= key.time_ns {
                *physical_lp_probes = physical_lp_probes.saturating_add(1);
                return Ok(());
            }
        }
        self.update(owner_slot, node, Some(key), physical_lp_probes)
    }

    fn peek_min(
        &mut self,
        _heap_pops: &mut u64,
        physical_lp_probes: &mut u64,
    ) -> Option<FrontierEntry> {
        let entry = *self.heap.first()?;
        *physical_lp_probes = physical_lp_probes.saturating_add(1);
        Some(entry)
    }

    fn restore_heap_at(&mut self, index: usize) {
        if index != 0 && self.heap[index] < self.heap[(index - 1) / 2] {
            self.sift_up(index);
        } else {
            self.sift_down(index);
        }
    }

    fn remove_at(&mut self, index: usize) -> FrontierEntry {
        let removed = self.heap[index];
        let last = self.heap.pop().expect("remove_at names a live heap slot");
        self.active[removed.owner_slot] = false;
        self.index_slot[removed.owner_slot] = NO_INDEX_SLOT;
        if index < self.heap.len() {
            self.heap[index] = last;
            self.index_slot[last.owner_slot] = index;
            self.restore_heap_at(index);
        }
        removed
    }

    fn sift_up(&mut self, mut index: usize) {
        while index != 0 {
            let parent = (index - 1) / 2;
            if self.heap[index] >= self.heap[parent] {
                break;
            }
            self.swap_heap(index, parent);
            index = parent;
        }
    }

    fn sift_down(&mut self, mut index: usize) {
        loop {
            let left = index.saturating_mul(2).saturating_add(1);
            if left >= self.heap.len() {
                return;
            }
            let right = left + 1;
            let child = if right < self.heap.len() && self.heap[right] < self.heap[left] {
                right
            } else {
                left
            };
            if self.heap[child] >= self.heap[index] {
                return;
            }
            self.swap_heap(index, child);
            index = child;
        }
    }

    fn swap_heap(&mut self, left: usize, right: usize) {
        self.heap.swap(left, right);
        self.index_slot[self.heap[left].owner_slot] = left;
        self.index_slot[self.heap[right].owner_slot] = right;
    }
}

/// The processes of one worker.
struct WorkerShard<'image> {
    worker: usize,
    hpcc_enabled: bool,
    has_spray: bool,
    lps: Vec<CpuLp<'image>>,
}

impl<'image> WorkerShard<'image> {
    fn new(worker: usize, lps: Vec<CpuLp<'image>>) -> Self {
        Self {
            worker,
            hpcc_enabled: lps.first().is_some_and(|lp| lp.transitions.has_hpcc()),
            has_spray: lps.first().is_some_and(|lp| lp.transitions.has_spray()),
            lps,
        }
    }
}

struct StaticPlacement {
    owner_workers: Vec<usize>,
    owner_slots: Vec<usize>,
}

impl StaticPlacement {
    fn locate(&self, lp_slot: usize) -> Option<(usize, usize)> {
        Some((
            *self.owner_workers.get(lp_slot)?,
            *self.owner_slots.get(lp_slot)?,
        ))
    }
}

/// The least pending time in `minima`, and the exclusive horizon of the round that starts there:
/// that time plus the least channel delay, but at most `run_end` and 2^64. `None` when nothing is
/// pending before `run_end`: the run is over.
#[inline]
fn next_horizon(
    minima: &[Option<u64>],
    minimum_lookahead_ns: Option<u64>,
    run_end: u128,
) -> Option<(u64, u128)> {
    let mut least = None;
    for minimum_ns in minima {
        least = match (least, *minimum_ns) {
            (Some(left), Some(right)) => Some(u64::min(left, right)),
            (None, right) => right,
            (left, None) => left,
        };
    }
    let frontier_ns = least?;
    if u128::from(frontier_ns) >= run_end {
        return None;
    }
    let lookahead_end = match minimum_lookahead_ns {
        Some(delay) => (u128::from(frontier_ns) + u128::from(delay)).min(TIME_AFTER_U64_MAX),
        None => TIME_AFTER_U64_MAX,
    };
    Some((frontier_ns, run_end.min(lookahead_end)))
}

fn build_lps<'image>(
    image: &'image SimulationImage,
    observation_mode: ObservationMode,
) -> Result<Vec<CpuLp<'image>>, ExecutionError> {
    build_owned_lps(image, observation_mode, |_| true).map(|(lps, _)| lps)
}

/// Builds only the LPs selected by `owned` and counts the image events seeded into them.
/// Orphan packet ownership is decided across the whole image before filtering so exactly
/// one partition retains each packet.
fn build_owned_lps<'image>(
    image: &'image SimulationImage,
    observation_mode: ObservationMode,
    owned: impl Fn(usize) -> bool,
) -> Result<(Vec<CpuLp<'image>>, u64), ExecutionError> {
    // Each packet and the lowest LP slot whose map holds it, so no packet searches every map.
    let mut descriptors = image
        .initial_packets
        .iter()
        .map(|packet| (packet.id, (packet, None)))
        .collect::<BTreeMap<_, (&PacketDescriptor, Option<usize>)>>();
    if descriptors.len() != image.initial_packets.len() {
        let mut seen = BTreeSet::new();
        let duplicate = image
            .initial_packets
            .iter()
            .find(|packet| !seen.insert(packet.id))
            .expect("descriptor count established a duplicate");
        return Err(ExecutionError::DuplicatePayload(duplicate.id));
    }
    let mut futures = (0..image.nodes.len())
        .map(|_| FutureEvents::new())
        .collect::<Vec<_>>();
    let mut packets = (0..image.nodes.len())
        .map(|_| BTreeMap::new())
        .collect::<Vec<BTreeMap<PayloadId, PacketDescriptor>>>();
    let mut pinned_packets = (0..image.nodes.len())
        .map(|_| BTreeSet::new())
        .collect::<Vec<_>>();
    let mut tcp_segment_seeds = (0..image.nodes.len())
        .map(|_| Vec::new())
        .collect::<Vec<Vec<PacketDescriptor>>>();
    let meaningful_event_payloads = image
        .initial_events
        .iter()
        .filter(|event| {
            matches!(
                event.kind,
                crate::EventKind::PacketArrival
                    | crate::EventKind::RemoteArrival
                    | crate::EventKind::PacingTimer
            )
        })
        .map(|event| event.payload)
        .collect::<BTreeSet<_>>();
    let completion_payloads = image
        .initial_events
        .iter()
        .filter(|event| event.kind == crate::EventKind::TxComplete)
        .map(|event| event.payload)
        .collect::<BTreeSet<_>>();
    let mut queued_payloads = BTreeSet::new();
    let mut in_service_payloads = BTreeSet::new();
    let mut pending_keys = BTreeSet::new();
    let mut seeded_events = 0_u64;
    for event in image.initial_events.iter().copied() {
        if !pending_keys.insert(event.key) {
            return Err(ExecutionError::DuplicateEventKey(event.key));
        }
        let lp_slot =
            node_slot(image, event.target).ok_or(ExecutionError::UnknownNode(event.target))?;
        if owned(lp_slot) {
            futures[lp_slot].insert(event)?;
            seeded_events += 1;
        }
        if event.kind == crate::EventKind::RetransmissionTimeout {
            continue;
        }
        let (descriptor, holder) = descriptors
            .get_mut(&event.payload)
            .ok_or(ExecutionError::UnknownPacket(event.payload))?;
        packets[lp_slot].insert(descriptor.id, **descriptor);
        *holder = Some(holder.map_or(lp_slot, |slot| slot.min(lp_slot)));
    }
    for (lp_slot, node) in image.nodes.iter().copied().enumerate() {
        let (queue, in_service) = match node.kind {
            NodeKind::Host => {
                let state = image.host_states.get(node.state_slot as usize).ok_or(
                    ExecutionError::InvalidStateSlot {
                        node: node.id,
                        kind: node.kind,
                        state_slot: node.state_slot,
                    },
                )?;
                (
                    state.queue.iter().copied().collect::<Vec<_>>(),
                    state.in_service.into_iter().collect::<Vec<_>>(),
                )
            }
            NodeKind::Switch => {
                let state = image.switch_states.get(node.state_slot as usize).ok_or(
                    ExecutionError::InvalidStateSlot {
                        node: node.id,
                        kind: node.kind,
                        state_slot: node.state_slot,
                    },
                )?;
                (
                    state
                        .queues
                        .iter()
                        .flat_map(|queue| queue.queue.iter().copied())
                        .collect(),
                    state
                        .queues
                        .iter()
                        .filter_map(|queue| queue.in_service)
                        .collect(),
                )
            }
        };
        queued_payloads.extend(queue.iter().copied());
        in_service_payloads.extend(in_service.iter().copied());
        for payload in queue.into_iter().chain(in_service) {
            let (descriptor, holder) = descriptors
                .get_mut(&payload)
                .ok_or(ExecutionError::UnknownPacket(payload))?;
            packets[lp_slot].insert(payload, **descriptor);
            *holder = Some(holder.map_or(lp_slot, |slot| slot.min(lp_slot)));
        }
    }
    // Built once, and only for an image that holds a timer token.
    let mut queue_pair_token_owners = None;
    for descriptor in image.initial_packets.iter().copied() {
        // A parked RoCE pacer can restart on a later NACK. As in Scalar, pin both timer
        // tokens on the queue pair's source LP even when no pending event names them.
        if descriptor.kind.is_timer_token() {
            let owners = queue_pair_token_owners.get_or_insert_with(|| queue_pair_tokens(image));
            if let Some(&lp_slot) = owners.get(&descriptor.id) {
                packets[lp_slot].insert(descriptor.id, descriptor);
                pinned_packets[lp_slot].insert(descriptor.id);
                continue;
            }
        }
        if matches!(descriptor.kind, crate::PacketKind::TcpData(_)) {
            let flow = image
                .flows
                .get(descriptor.flow.0 as usize)
                .filter(|flow| flow.id == descriptor.flow)
                .ok_or(ExecutionError::UnknownFlow(descriptor.flow))?;
            let source_slot =
                node_slot(image, flow.source).ok_or(ExecutionError::UnknownNode(flow.source))?;
            tcp_segment_seeds[source_slot].push(descriptor);
        }
        let ledger_only = matches!(descriptor.kind, crate::PacketKind::TcpData(_))
            && !meaningful_event_payloads.contains(&descriptor.id)
            && !queued_payloads.contains(&descriptor.id)
            && !in_service_payloads.contains(&descriptor.id);
        if ledger_only {
            continue;
        }
        let needs_orphan_retention = !meaningful_event_payloads.contains(&descriptor.id)
            && !queued_payloads.contains(&descriptor.id)
            && (!in_service_payloads.contains(&descriptor.id)
                || completion_payloads.contains(&descriptor.id));
        // This loop inserts only the packet it visits, so the holders above are still current.
        let (_, holder) = descriptors[&descriptor.id];
        if needs_orphan_retention {
            if let Some(lp_slot) = holder {
                pinned_packets[lp_slot].insert(descriptor.id);
                continue;
            }
            let flow = image
                .flows
                .get(descriptor.flow.0 as usize)
                .filter(|flow| flow.id == descriptor.flow)
                .ok_or(ExecutionError::UnknownFlow(descriptor.flow))?;
            let lp_slot =
                node_slot(image, flow.source).ok_or(ExecutionError::UnknownNode(flow.source))?;
            packets[lp_slot].insert(descriptor.id, descriptor);
            pinned_packets[lp_slot].insert(descriptor.id);
        } else if holder.is_none() {
            let flow = image
                .flows
                .get(descriptor.flow.0 as usize)
                .filter(|flow| flow.id == descriptor.flow)
                .ok_or(ExecutionError::UnknownFlow(descriptor.flow))?;
            let lp_slot =
                node_slot(image, flow.source).ok_or(ExecutionError::UnknownNode(flow.source))?;
            packets[lp_slot].insert(descriptor.id, descriptor);
        }
    }

    let lps = image
        .nodes
        .iter()
        .copied()
        .enumerate()
        .filter(|(lp_slot, _)| owned(*lp_slot))
        .map(|(lp_slot, node)| {
            let mut resident = std::mem::take(&mut packets[lp_slot]).into_values();
            Ok(CpuLp {
                lp_slot,
                node,
                transitions: TransitionState::new_local(
                    image,
                    node,
                    || resident.next(),
                    &std::mem::take(&mut tcp_segment_seeds[lp_slot]),
                    observation_mode,
                )?,
                futures: std::mem::take(&mut futures[lp_slot]),
                pinned_packets: std::mem::take(&mut pinned_packets[lp_slot]),
            })
        })
        .collect::<Result<Vec<_>, ExecutionError>>()?;
    Ok((lps, seeded_events))
}

fn partition_static_ownership<'image>(
    lps: Vec<CpuLp<'image>>,
    image: &SimulationImage,
    config: CpuConfig,
) -> Result<(Vec<WorkerShard<'image>>, StaticPlacement), ExecutionError> {
    place_static_ownership(lps, image, config, false)
}

/// Assigns `lps` to the workers. With `foreign_owner`, the list contains one partition's LPs.
/// All other LPs map to owner `config.workers`, the runner that exports their envelopes.
fn place_static_ownership<'image>(
    lps: Vec<CpuLp<'image>>,
    image: &SimulationImage,
    config: CpuConfig,
    foreign_owner: bool,
) -> Result<(Vec<WorkerShard<'image>>, StaticPlacement), ExecutionError> {
    let workers = config.workers;
    let lp_count = if foreign_owner {
        image.nodes.len()
    } else {
        lps.len()
    };
    let mut owned = (0..workers)
        .map(|_| Vec::new())
        .collect::<Vec<Vec<CpuLp<'image>>>>();

    match config.static_partition {
        // Reuse the sole worker's vector. Result assembly consumes LPs in this
        // order, which affects peak memory even when there is only one owner.
        _ if workers == 1 && !foreign_owner => {
            let mut lps = lps;
            if config.static_partition == StaticPartitionPolicy::RouteLoad {
                let load = route_offered_load(image);
                lps.sort_unstable_by_key(|lp| (std::cmp::Reverse(load[lp.lp_slot]), lp.node.id));
            }
            owned[0] = lps;
        }
        StaticPartitionPolicy::Modulo => {
            for lp in lps {
                owned[lp.lp_slot % workers].push(lp);
            }
        }
        StaticPartitionPolicy::RouteLoad => {
            let offered_load = route_offered_load(image);
            let mut ranked = lps
                .into_iter()
                .map(|lp| (offered_load.get(lp.lp_slot).copied().unwrap_or(0), lp))
                .collect::<Vec<_>>();
            ranked.sort_by(|(left_load, left_lp), (right_load, right_lp)| {
                right_load
                    .cmp(left_load)
                    .then_with(|| left_lp.node.id.cmp(&right_lp.node.id))
            });
            let mut worker_load = vec![0_u128; workers];
            for (load, lp) in ranked {
                let worker = (0..workers)
                    .min_by_key(|worker| (worker_load[*worker], owned[*worker].len(), *worker))
                    .expect("CPU configuration requires at least one worker");
                worker_load[worker] = worker_load[worker].saturating_add(load);
                owned[worker].push(lp);
            }
        }
    }

    let mut owner_workers = vec![usize::MAX; lp_count];
    let mut owner_slots = vec![usize::MAX; lp_count];
    for (worker, worker_lps) in owned.iter().enumerate() {
        for (owner_slot, lp) in worker_lps.iter().enumerate() {
            let Some(owner_worker) = owner_workers.get_mut(lp.lp_slot) else {
                return Err(ExecutionError::UnknownNode(lp.node.id));
            };
            let Some(local_slot) = owner_slots.get_mut(lp.lp_slot) else {
                return Err(ExecutionError::UnknownNode(lp.node.id));
            };
            *owner_worker = worker;
            *local_slot = owner_slot;
        }
    }
    if foreign_owner {
        for (owner_worker, owner_slot) in owner_workers.iter_mut().zip(&mut owner_slots) {
            if *owner_worker == usize::MAX {
                (*owner_worker, *owner_slot) = (workers, 0);
            }
        }
    }
    if owner_workers.contains(&usize::MAX) || owner_slots.contains(&usize::MAX) {
        return Err(ExecutionError::UnknownNode(NodeId(0)));
    }
    let shards = owned
        .into_iter()
        .enumerate()
        .map(|(worker, lps)| WorkerShard::new(worker, lps))
        .collect();
    Ok((
        shards,
        StaticPlacement {
            owner_workers,
            owner_slots,
        },
    ))
}

/// The share each link between two leaf switches carries, summed over the sprayed flows of the
/// pair. Those links do not depend on the hosts, so one flow's host slots stand for the pair.
struct SprayedPair {
    hosts: (usize, usize),
    share: u128,
}

/// Charge one sprayed flow: the full rate to its uplink and an equal share to its downlink. Add
/// the same share to its switch pair, for the links between.
fn charge_sprayed_flow(
    image: &SimulationImage,
    spray: &crate::SprayImage,
    flow_slot: usize,
    rate: u128,
    pairs: &mut BTreeMap<(u32, u32), SprayedPair>,
    offered_load: &mut [u128],
) {
    let Some(sf) = spray.flows.get(flow_slot).filter(|sf| sf.routed) else {
        return;
    };
    let hosts = (sf.src_slot as usize, sf.dst_slot as usize);
    let fabric = &spray.fabric;
    let (Some(&src_sw), Some(&dst_sw), Some(&uplink), Some(&downlink)) = (
        fabric.host_switch.get(hosts.0),
        fabric.host_switch.get(hosts.1),
        fabric.host_uplink.get(hosts.0),
        fabric.host_downlink.get(hosts.1),
    ) else {
        return;
    };
    let paths =
        crate::spray::candidate_count(fabric.kind, fabric.param_a, fabric.param_b, src_sw, dst_sw);
    if paths == 0 {
        return;
    }
    let share = rate.div_ceil(u128::from(paths));
    charge_link(image, uplink, rate, offered_load);
    charge_link(image, downlink, share, offered_load);
    let pair = pairs
        .entry((src_sw, dst_sw))
        .or_insert(SprayedPair { hosts, share: 0 });
    pair.share = pair.share.saturating_add(share);
}

/// Charge each switch pair's summed share once to every link between its switches.
fn charge_sprayed_pairs(
    image: &SimulationImage,
    fabric: &crate::SprayFabric,
    pairs: &BTreeMap<(u32, u32), SprayedPair>,
    offered_load: &mut [u128],
) {
    let (mut hops, mut links) = (Vec::new(), Vec::new());
    for pair in pairs.values() {
        hops.clear();
        crate::spray::collect_pair_forward_hops(fabric, pair.hosts.0, pair.hosts.1, &mut hops);
        links.clear();
        links.extend(hops.iter().map(|&(link, _)| link));
        links.sort_unstable();
        links.dedup();
        let ends = [
            fabric.host_uplink[pair.hosts.0],
            fabric.host_downlink[pair.hosts.1],
        ];
        for &link in links.iter().filter(|link| !ends.contains(link)) {
            charge_link(image, link, pair.share, offered_load);
        }
    }
}

/// Add `weight` to the LP that owns `link`.
fn charge_link(
    image: &SimulationImage,
    link: crate::LinkId,
    weight: u128,
    offered_load: &mut [u128],
) {
    let Some(link) = usize::try_from(link.0)
        .ok()
        .and_then(|slot| image.links.get(slot))
        .filter(|candidate| candidate.id == link)
    else {
        return;
    };
    if let Some(lp_slot) = node_slot(image, link.source) {
        offered_load[lp_slot] = offered_load[lp_slot].saturating_add(weight);
    }
}

/// Image-only packet-rate estimate. Topology structure never enters this calculation: a flow
/// contributes its generator rate to every LP that owns an egress link on its declared route.
pub(crate) fn route_offered_load(image: &SimulationImage) -> Vec<u128> {
    // Validation gives each flow at most one generator. Charge its route
    // directly and skip timer-only flows with no egress link.
    let mut offered_load = vec![0_u128; image.nodes.len()];
    let mut sprayed = image.spray.as_deref().map(|spray| (spray, BTreeMap::new()));
    for generator in image.host_states.iter().flat_map(|state| &state.generators) {
        let Ok(flow_slot) = usize::try_from(generator.flow.0) else {
            continue;
        };
        let Some(flow) = image.flows.get(flow_slot) else {
            continue;
        };
        if flow.id != generator.flow || flow.route.is_empty() {
            continue;
        }
        let interval_ns = match generator.kind {
            FlowGeneratorKind::Constant(constant) => constant.interval_ns,
            FlowGeneratorKind::Tcp(tcp) => {
                let packets = tcp.total_bytes.div_ceil(tcp.mss_bytes).max(1);
                image.stop_time_ns.max(1).div_ceil(packets)
            }
            FlowGeneratorKind::Rate(rate) => rate.pacing_interval_ns,
            FlowGeneratorKind::Dcqcn(dcqcn) => dcqcn.rate.pacing_interval_ns,
            FlowGeneratorKind::Roce(roce) => roce.pacer.pacing_interval_ns,
            FlowGeneratorKind::Swift(swift) => {
                let packets = swift.total_bytes.div_ceil(swift.mtu_bytes.max(1)).max(1);
                image.stop_time_ns.max(1).div_ceil(packets)
            }
            FlowGeneratorKind::Hpcc(hpcc) => hpcc.pacer.pacing_interval_ns,
        };
        if interval_ns == 0 {
            continue;
        }
        // ceil(2^64 / d) = floor((2^64 - 1) / d) + 1. Widen before
        // adding one so that the 1 ns rate is representable.
        let rate = u128::from(u64::MAX / interval_ns) + 1;
        if let Some((spray, pairs)) = &mut sprayed {
            charge_sprayed_flow(image, spray, flow_slot, rate, pairs, &mut offered_load);
            continue;
        }
        for &link in &flow.route {
            charge_link(image, link, rate, &mut offered_load);
        }
    }
    if let Some((spray, pairs)) = &sprayed {
        charge_sprayed_pairs(image, &spray.fabric, pairs, &mut offered_load);
    }
    offered_load
}

fn assemble_result(
    image: &SimulationImage,
    lps: Vec<CpuLp<'_>>,
    observation_mode: ObservationMode,
) -> Result<RunResult, ExecutionError> {
    let GatheredLps {
        host_states,
        switch_states,
        summary,
        mut resident_packets,
        tcp_segment_ledger,
        observed_packets,
        departures,
        arrivals,
        tcp_transitions,
        aqm_transitions,
        mechanism_transitions,
        pending_events,
        spray,
    } = gather_lps(image, lps)?;
    for packet in tcp_segment_ledger.into_values() {
        resident_packets.entry(packet.id).or_insert(packet);
    }
    Ok(RunResult {
        host_states: host_states
            .into_iter()
            .map(|state| state.expect("every host state has one LP owner"))
            .collect(),
        switch_states: switch_states
            .into_iter()
            .map(|state| state.expect("every switch state has one LP owner"))
            .collect(),
        summary,
        resident_packets: resident_packets.into_values().collect(),
        observed_packets: observed_packets.into_values().collect(),
        departures: departures
            .into_iter()
            .map(|(_, departure)| departure)
            .collect(),
        arrivals: arrivals.into_iter().map(|(_, arrival)| arrival).collect(),
        diagnostics: (observation_mode == ObservationMode::Full).then_some(DiagnosticPlanes {
            tcp_transitions,
            aqm_transitions,
            mechanism_transitions,
        }),
        pending_events,
        spray,
    })
}

/// Final LP state in canonical order, used to assemble a full `RunResult` or a partition's
/// slice. Departures and arrivals retain their event keys. TCP segment-ledger seeds stay
/// separate from resident packets.
struct GatheredLps {
    host_states: Vec<Option<crate::HostState>>,
    switch_states: Vec<Option<crate::SwitchState>>,
    summary: RunSummary,
    resident_packets: BTreeMap<PayloadId, PacketDescriptor>,
    tcp_segment_ledger: BTreeMap<PayloadId, PacketDescriptor>,
    observed_packets: BTreeMap<PayloadId, PacketDescriptor>,
    departures: Vec<(EventKey, PacketDeparture)>,
    arrivals: Vec<(EventKey, PacketArrivalObservation)>,
    tcp_transitions: Vec<crate::TcpTransitionRecord>,
    aqm_transitions: Vec<crate::AqmTransitionRecord>,
    mechanism_transitions: Vec<crate::MechanismTransitionRecord>,
    pending_events: Vec<Event>,
    spray: Option<Box<crate::SprayRunState>>,
}

fn gather_lps(image: &SimulationImage, lps: Vec<CpuLp<'_>>) -> Result<GatheredLps, ExecutionError> {
    let mut host_states = (0..image.host_states.len())
        .map(|_| None)
        .collect::<Vec<_>>();
    let mut switch_states = (0..image.switch_states.len())
        .map(|_| None)
        .collect::<Vec<_>>();
    let mut summary = RunSummary::default();
    let mut resident_packets = BTreeMap::new();
    let mut tcp_segment_ledger = BTreeMap::new();
    let mut observed_packets = BTreeMap::new();
    let mut departures = Vec::new();
    let mut arrivals = Vec::new();
    let mut tcp_transitions = Vec::new();
    let mut aqm_transitions = Vec::new();
    let mut mechanism_transitions = Vec::new();
    let mut pending_events = Vec::new();
    let has_spray = image.spray.is_some();
    let mut spray_flows: Vec<Option<crate::SprayFlowState>> = if has_spray {
        vec![None; image.flows.len()]
    } else {
        Vec::new()
    };
    let mut spray_packets_raw: Vec<crate::SprayPacketChoice> = Vec::new();
    let mut spray_departed: Vec<crate::SprayPacketChoice> = Vec::new();

    for lp in lps {
        let mut referenced = lp.pinned_packets;
        let lp_pending = lp.futures.into_sorted_vec()?;
        referenced.extend(lp_pending.iter().map(|event| event.payload));
        pending_events.extend(lp_pending);
        let mut local = lp.transitions.finish_local();
        if has_spray {
            for (flow_id, sf) in std::mem::take(&mut local.spray_flows) {
                let slot =
                    usize::try_from(flow_id.0).map_err(|_| ExecutionError::UnknownFlow(flow_id))?;
                let entry = spray_flows
                    .get_mut(slot)
                    .ok_or(ExecutionError::UnknownFlow(flow_id))?;
                if entry.replace(sf).is_some() {
                    return Err(ExecutionError::UnknownFlow(flow_id));
                }
            }
            spray_packets_raw.extend(std::mem::take(&mut local.spray_packets));
            spray_departed.append(&mut local.spray_departed);
        }
        add_state_payloads(&local, &mut referenced);
        install_local_result(
            local,
            &referenced,
            &mut host_states,
            &mut switch_states,
            &mut summary,
            &mut resident_packets,
            &mut tcp_segment_ledger,
            &mut observed_packets,
            &mut departures,
            &mut arrivals,
            &mut tcp_transitions,
            &mut aqm_transitions,
            &mut mechanism_transitions,
        )?;
    }
    pending_events.sort_unstable_by_key(|event| event.key);
    let spray = if has_spray {
        let mut live_injected = BTreeSet::new();
        for host in host_states.iter().flatten() {
            live_injected.extend(host.queue.iter().copied());
            if let Some(id) = host.in_service {
                live_injected.insert(id);
            }
        }
        for switch in switch_states.iter().flatten() {
            for queue in &switch.queues {
                live_injected.extend(queue.queue.iter().copied());
                if let Some(id) = queue.in_service {
                    live_injected.insert(id);
                }
            }
        }
        for event in &pending_events {
            if event.kind == crate::EventKind::RemoteArrival {
                live_injected.insert(event.payload);
            }
        }
        let moved: BTreeSet<_> = (departures.iter().map(|(_, row)| row.payload))
            .chain(arrivals.iter().map(|(_, row)| row.payload))
            .filter(|id| observed_packets.get(id).is_some_and(|p| p.kind.is_data()))
            .collect();
        let observed_choices = crate::spray::observed_choices(
            (spray_departed.into_iter()).chain(spray_packets_raw.iter().copied()),
            |id| moved.contains(&id),
        );
        let mut live_choices = BTreeMap::new();
        for choice in spray_packets_raw {
            if live_injected.contains(&choice.payload) {
                if let Some(existing) = live_choices.insert(choice.payload, choice.value) {
                    if existing != choice.value {
                        return Err(ExecutionError::DuplicatePayload(choice.payload));
                    }
                }
            }
        }
        let flows = spray_flows
            .into_iter()
            .enumerate()
            .map(|(slot, sf)| sf.ok_or(ExecutionError::UnknownFlow(crate::FlowId(slot as u64))))
            .collect::<Result<Vec<_>, _>>()?;
        let packet_choices = live_choices
            .into_iter()
            .map(|(payload, value)| crate::SprayPacketChoice { payload, value })
            .collect();
        Some(Box::new(crate::SprayRunState {
            flows,
            packet_choices,
            observed_choices,
        }))
    } else {
        None
    };
    departures.sort_unstable_by_key(|(key, _)| *key);
    arrivals.sort_unstable_by_key(|(key, _)| *key);
    tcp_transitions.sort_unstable_by_key(|record| record.key);
    aqm_transitions.sort_unstable_by_key(|record| record.key);
    mechanism_transitions
        .sort_unstable_by_key(crate::MechanismTransitionRecord::canonical_order_key);
    Ok(GatheredLps {
        host_states,
        switch_states,
        summary,
        resident_packets,
        tcp_segment_ledger,
        observed_packets,
        departures,
        arrivals,
        tcp_transitions,
        aqm_transitions,
        mechanism_transitions,
        pending_events,
        spray,
    })
}

/// Every RoCE/Swift queue pair's pacing token (on its source LP) and Swift drain token
/// (on its target LP).
fn queue_pair_tokens(image: &SimulationImage) -> BTreeMap<PayloadId, usize> {
    let mut tokens = BTreeMap::new();
    for owner in &image.nodes {
        if owner.kind != NodeKind::Host {
            continue;
        }
        let (Some(state), Some(lp_slot)) = (
            image.host_states.get(owner.state_slot as usize),
            node_slot(image, owner.id),
        ) else {
            continue;
        };
        for generator in state.generators.iter() {
            match generator.kind {
                crate::FlowGeneratorKind::Roce(roce) => {
                    tokens.insert(roce.pacing_timer_payload, lp_slot);
                }
                crate::FlowGeneratorKind::Hpcc(hpcc) => {
                    tokens.insert(hpcc.pacing_timer_payload, lp_slot);
                }
                crate::FlowGeneratorKind::Swift(swift) => {
                    tokens.insert(swift.pacing_timer_payload, lp_slot);
                }
                _ => {}
            }
        }
        if let Some(swift) = state.swift_receivers.as_deref() {
            for receiver in swift.receivers.iter() {
                tokens.insert(receiver.drain_timer_payload, lp_slot);
            }
        }
    }
    tokens
}

fn add_state_payloads(local: &LocalTransitionResult, referenced: &mut BTreeSet<PayloadId>) {
    match &local.state {
        LocalNodeState::Host(state) => {
            referenced.extend(state.queue.iter().copied());
            referenced.extend(state.in_service);
        }
        LocalNodeState::Switch(state) => {
            for queue in &state.queues {
                referenced.extend(queue.queue.iter().copied());
                referenced.extend(queue.in_service);
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn install_local_result(
    local: LocalTransitionResult,
    referenced: &BTreeSet<PayloadId>,
    host_states: &mut [Option<crate::HostState>],
    switch_states: &mut [Option<crate::SwitchState>],
    summary: &mut RunSummary,
    resident_packets: &mut BTreeMap<PayloadId, PacketDescriptor>,
    tcp_segment_ledger: &mut BTreeMap<PayloadId, PacketDescriptor>,
    observed_packets: &mut BTreeMap<PayloadId, PacketDescriptor>,
    departures: &mut Vec<(EventKey, PacketDeparture)>,
    arrivals: &mut Vec<(EventKey, PacketArrivalObservation)>,
    tcp_transitions: &mut Vec<crate::TcpTransitionRecord>,
    aqm_transitions: &mut Vec<crate::AqmTransitionRecord>,
    mechanism_transitions: &mut Vec<crate::MechanismTransitionRecord>,
) -> Result<(), ExecutionError> {
    match local.state {
        LocalNodeState::Host(state) => {
            let slot = local.node.state_slot as usize;
            if host_states
                .get_mut(slot)
                .and_then(|entry| entry.replace(state))
                .is_some()
            {
                return Err(ExecutionError::InvalidStateSlot {
                    node: local.node.id,
                    kind: local.node.kind,
                    state_slot: local.node.state_slot,
                });
            }
        }
        LocalNodeState::Switch(state) => {
            let slot = local.node.state_slot as usize;
            if switch_states
                .get_mut(slot)
                .and_then(|entry| entry.replace(state))
                .is_some()
            {
                return Err(ExecutionError::InvalidStateSlot {
                    node: local.node.id,
                    kind: local.node.kind,
                    state_slot: local.node.state_slot,
                });
            }
        }
    }
    add_summary_checked(summary, local.summary, local.node.id)?;
    #[cfg(feature = "planner-test-hooks")]
    UNREFERENCED_PACKETS.fetch_add(
        (local.resident_packets.iter())
            .filter(|packet| !referenced.contains(&packet.id))
            .count() as u64,
        std::sync::atomic::Ordering::Relaxed,
    );
    for packet in local
        .resident_packets
        .into_iter()
        .filter(|packet| referenced.contains(&packet.id))
    {
        if let Some(existing) = resident_packets.insert(packet.id, packet) {
            if existing != packet {
                return Err(ExecutionError::DuplicatePayload(packet.id));
            }
        }
    }
    for packet in local.tcp_segment_ledger {
        if let Some(existing) = tcp_segment_ledger.insert(packet.id, packet) {
            if existing != packet {
                return Err(ExecutionError::DuplicatePayload(packet.id));
            }
        }
    }
    for packet in local.observed_packets {
        if let Some(existing) = observed_packets.get_mut(&packet.id) {
            let mut existing_unmarked = *existing;
            existing_unmarked.ecn_marked = false;
            let mut packet_unmarked = packet;
            packet_unmarked.ecn_marked = false;
            if existing_unmarked != packet_unmarked {
                return Err(ExecutionError::DuplicatePayload(packet.id));
            }
            // ECN is monotone across the route; retain the strongest observed codepoint exactly
            // as the scalar oracle does.
            existing.ecn_marked |= packet.ecn_marked;
        } else {
            observed_packets.insert(packet.id, packet);
        }
    }
    departures.extend(local.departures);
    arrivals.extend(local.arrivals);
    tcp_transitions.extend(local.tcp_transitions);
    aqm_transitions.extend(local.aqm_transitions);
    mechanism_transitions.extend(local.mechanism_transitions);
    Ok(())
}

fn add_summary_checked(
    total: &mut RunSummary,
    local: RunSummary,
    node: NodeId,
) -> Result<(), ExecutionError> {
    macro_rules! add {
        ($field:ident) => {
            total.$field = total
                .$field
                .checked_add(local.$field)
                .ok_or(ExecutionError::CounterOverflow(node))?;
        };
    }
    add!(sourced_packets);
    add!(sourced_bytes);
    add!(departed_packets);
    add!(departed_bytes);
    add!(admitted_packets);
    add!(admitted_bytes);
    add!(received_packets);
    add!(received_bytes);
    add!(dropped_packets);
    add!(dropped_bytes);
    add!(feedback_packets);
    add!(feedback_bytes);
    Ok(())
}

/// The share of `maximum` that `count` values with this sum use on average.
fn efficiency_of(total: u128, maximum: u64, count: usize) -> f64 {
    if count == 0 || maximum == 0 {
        1.0
    } else {
        total as f64 / (count as f64 * maximum as f64)
    }
}

fn elapsed_ns(started: Instant) -> u64 {
    duration_ns(started.elapsed())
}

fn duration_ns(duration: Duration) -> u64 {
    u64::try_from(duration.as_nanos()).unwrap_or(u64::MAX)
}

fn receive_spin_then_park<T>(
    receiver: &Receiver<T>,
    spin_before_park: u32,
) -> Result<T, RecvError> {
    for _ in 0..spin_before_park {
        match receiver.try_recv() {
            Ok(value) => return Ok(value),
            Err(TryRecvError::Empty) => spin_loop(),
            Err(TryRecvError::Disconnected) => return receiver.recv(),
        }
    }
    receiver.recv()
}

fn prefer_worker_error(current: ExecutionError, candidate: ExecutionError) -> ExecutionError {
    match (&current, &candidate) {
        (
            ExecutionError::WorkerPanicked {
                worker: current_worker,
            },
            ExecutionError::WorkerPanicked {
                worker: candidate_worker,
            },
        ) => {
            if candidate_worker < current_worker {
                candidate
            } else {
                current
            }
        }
        (_, ExecutionError::WorkerPanicked { .. }) => candidate,
        (ExecutionError::WorkerPanicked { .. }, _) => current,
        (ExecutionError::WorkerChannelDisconnected, _) => candidate,
        (_, ExecutionError::WorkerChannelDisconnected) => current,
        _ => current,
    }
}

fn node_slot(image: &SimulationImage, node: NodeId) -> Option<usize> {
    usize::try_from(node.0)
        .ok()
        .filter(|slot| image.nodes.get(*slot).is_some_and(|entry| entry.id == node))
}

#[cfg(test)]
use std::collections::VecDeque;

#[cfg(test)]
use crate::{
    ConstantGenerator, EventKind, FlowDescriptor, FlowGeneratorState, FlowId,
    GeneratorFeedbackState, GeneratorStatus, GeneratorTermination, HostState, LinkDescriptor,
    LinkId, PacketKind, RemoteChannel, ScheduledEmission, SchedulerKind, SwitchQueueState,
    SwitchState, event_phase,
};

#[cfg(test)]
pub(crate) fn target_interleaved_outbox_image() -> SimulationImage {
    let source_link = LinkDescriptor {
        id: LinkId(0),
        source: NodeId(0),
        target: NodeId(1),
        rate_bps: 8_000_000_000,
        propagation_ns: 0,
    };
    let lower_port_link = LinkDescriptor {
        id: LinkId(1),
        source: NodeId(1),
        target: NodeId(3),
        rate_bps: 8_000_000_000,
        propagation_ns: 0,
    };
    let higher_port_link = LinkDescriptor {
        id: LinkId(2),
        source: NodeId(2),
        target: NodeId(4),
        rate_bps: 8_000_000_000,
        propagation_ns: 0,
    };
    let lower_sink_egress = LinkDescriptor {
        id: LinkId(3),
        source: NodeId(3),
        target: NodeId(0),
        rate_bps: 8_000_000_000,
        propagation_ns: 0,
    };
    let higher_sink_egress = LinkDescriptor {
        id: LinkId(4),
        source: NodeId(4),
        target: NodeId(0),
        rate_bps: 8_000_000_000,
        propagation_ns: 0,
    };
    let packets = (0..3)
        .map(|sequence| {
            let flow = FlowId(sequence);
            PacketDescriptor {
                id: PayloadId::from_node_sequence(NodeId(0), 5, sequence).unwrap(),
                flow,
                size_bytes: 1,
                ecn_marked: false,
                kind: PacketKind::Data,
            }
        })
        .collect::<Vec<_>>();

    SimulationImage {
        stop_time_ns: 3,
        nodes: vec![
            NodeDescriptor {
                id: NodeId(0),
                kind: NodeKind::Host,
                state_slot: 0,
            },
            NodeDescriptor {
                id: NodeId(1),
                kind: NodeKind::Switch,
                state_slot: 0,
            },
            NodeDescriptor {
                id: NodeId(2),
                kind: NodeKind::Switch,
                state_slot: 1,
            },
            NodeDescriptor {
                id: NodeId(3),
                kind: NodeKind::Host,
                state_slot: 1,
            },
            NodeDescriptor {
                id: NodeId(4),
                kind: NodeKind::Host,
                state_slot: 2,
            },
        ],
        host_states: vec![
            HostState {
                egress_link: source_link.id,
                queue: VecDeque::new(),
                in_service: None,
                tx_ready_pending: false,
                generators: vec![],
                stages: Vec::new(),
                tcp_receivers: crate::TcpReceivers::new(),
                dcqcn_receivers: None,
                roce_receivers: None,
                roce_selective: None,
                swift_receivers: None,
                pfc: None,
                next_origin_seq: 3,
                next_payload_seq: 3,
                sourced_packets: 0,
                departed_packets: 0,
                received_packets: 0,
            },
            HostState {
                egress_link: lower_sink_egress.id,
                queue: VecDeque::new(),
                in_service: None,
                tx_ready_pending: false,
                generators: vec![],
                stages: Vec::new(),
                tcp_receivers: crate::TcpReceivers::new(),
                dcqcn_receivers: None,
                roce_receivers: None,
                roce_selective: None,
                swift_receivers: None,
                pfc: None,
                next_origin_seq: 0,
                next_payload_seq: 0,
                sourced_packets: 0,
                departed_packets: 0,
                received_packets: 0,
            },
            HostState {
                egress_link: higher_sink_egress.id,
                queue: VecDeque::new(),
                in_service: None,
                tx_ready_pending: false,
                generators: vec![],
                stages: Vec::new(),
                tcp_receivers: crate::TcpReceivers::new(),
                dcqcn_receivers: None,
                roce_receivers: None,
                roce_selective: None,
                swift_receivers: None,
                pfc: None,
                next_origin_seq: 0,
                next_payload_seq: 0,
                sourced_packets: 0,
                departed_packets: 0,
                received_packets: 0,
            },
        ],
        switch_states: vec![
            SwitchState {
                physical_switch: 0,
                queues: vec![SwitchQueueState {
                    egress_link: Some(lower_port_link.id),
                    scheduler: SchedulerKind::Fifo,
                    queue_capacity_packets: 1,
                    drop_mark: Default::default(),
                    pfc: None,
                    queue: VecDeque::new(),
                    in_service: None,
                    tx_ready_pending: false,
                }],
                next_origin_seq: 0,
                arrived_packets: 0,
                dropped_packets: 0,
                departed_packets: 0,
            },
            SwitchState {
                physical_switch: 0,
                queues: vec![SwitchQueueState {
                    egress_link: Some(higher_port_link.id),
                    scheduler: SchedulerKind::Fifo,
                    queue_capacity_packets: 1,
                    drop_mark: Default::default(),
                    pfc: None,
                    queue: VecDeque::new(),
                    in_service: None,
                    tx_ready_pending: false,
                }],
                next_origin_seq: 0,
                arrived_packets: 0,
                dropped_packets: 0,
                departed_packets: 0,
            },
        ],
        flows: vec![
            FlowDescriptor {
                id: FlowId(0),
                source: NodeId(0),
                target: NodeId(4),
                priority: 0,
                feedback_priority: 0,
                dctcp: false,
                route: vec![source_link.id, higher_port_link.id],
                reverse_route: vec![],
            },
            FlowDescriptor {
                id: FlowId(1),
                source: NodeId(0),
                target: NodeId(3),
                priority: 0,
                feedback_priority: 0,
                dctcp: false,
                route: vec![source_link.id, lower_port_link.id],
                reverse_route: vec![],
            },
            FlowDescriptor {
                id: FlowId(2),
                source: NodeId(0),
                target: NodeId(4),
                priority: 0,
                feedback_priority: 0,
                dctcp: false,
                route: vec![source_link.id, higher_port_link.id],
                reverse_route: vec![],
            },
        ],
        initial_packets: packets.clone(),
        links: vec![
            source_link,
            lower_port_link,
            higher_port_link,
            lower_sink_egress,
            higher_sink_egress,
        ],
        channels: vec![
            RemoteChannel::for_packet_link_to(source_link, NodeId(2), 1).unwrap(),
            RemoteChannel::for_packet_link_to(source_link, NodeId(1), 1).unwrap(),
            RemoteChannel::for_packet_link(lower_port_link, 1).unwrap(),
            RemoteChannel::for_packet_link(higher_port_link, 1).unwrap(),
        ],
        initial_events: packets
            .iter()
            .enumerate()
            .map(|(origin_seq, packet)| Event {
                key: EventKey {
                    time_ns: 0,
                    phase: event_phase(EventKind::PacketArrival),
                    origin_node: NodeId(0),
                    origin_seq: origin_seq as u64,
                },
                target: NodeId(0),
                kind: EventKind::PacketArrival,
                payload: packet.id,
            })
            .collect(),
        seed: 1,
        stage_joins: Vec::new(),
        seeded_all_to_alls: Vec::new(),
        stage_streams: Box::default(),
        spray: None,
    }
}

#[test]
fn route_load_estimator_uses_only_declared_routes_and_generator_rates() {
    let mut image = target_interleaved_outbox_image();
    let intervals = [1_u64, 3, 1];
    image.host_states[0].generators = intervals
        .into_iter()
        .enumerate()
        .map(|(flow, interval_ns)| FlowGeneratorState {
            flow: FlowId(flow as u64),
            packets_emitted: 0,
            bytes_emitted: 0,
            next_emission: ScheduledEmission {
                status: GeneratorStatus::Finished,
                departure_time_ns: 0,
                payload: PayloadId(0),
            },
            rng_state: 0,
            feedback: GeneratorFeedbackState {
                arrivals: 0,
                outstanding_bytes: 0,
                unacknowledged_bytes: 0,
            },
            kind: FlowGeneratorKind::Constant(ConstantGenerator {
                first_departure_ns: 0,
                interval_ns,
                packet_size_bytes: 1,
                termination: GeneratorTermination::DurationNs(1),
            }),
        })
        .collect();

    let loads = route_offered_load(&image);
    let scale = 1_u128 << 64;
    let third = scale.div_ceil(3);
    assert_eq!(loads[NodeId(0).0 as usize], 2 * scale + third);
    assert_eq!(loads[NodeId(1).0 as usize], third);
    assert_eq!(loads[NodeId(2).0 as usize], 2 * scale);
    assert_eq!(loads[NodeId(3).0 as usize], 0);
    assert_eq!(loads[NodeId(4).0 as usize], 0);

    // Result assembly consumes LPs in owner order. Even a single owner must
    // retain descending load and break ties by node ID.
    let lps = build_lps(&image, ObservationMode::Summary).unwrap();
    let config = CpuConfig {
        workers: 1,
        static_partition: StaticPartitionPolicy::RouteLoad,
        ..CpuConfig::default()
    };
    let (_, placement) = partition_static_ownership(lps, &image, config).unwrap();
    assert_eq!(placement.owner_slots, [0, 2, 1, 3, 4]);
}

/// Two flows between the same two leaf switches share the links between them, but not their
/// uplinks or downlinks. Node `i` owns link `i`, so each load belongs to one link.
#[test]
fn sprayed_flows_of_one_switch_pair_keep_their_own_host_links() {
    let mut image = target_interleaved_outbox_image();
    let (node, link) = (image.nodes[0], image.links[0]);
    image.nodes = (0..16)
        .map(|id| NodeDescriptor {
            id: NodeId(id),
            ..node
        })
        .collect();
    image.links = (0..16)
        .map(|id| LinkDescriptor {
            id: LinkId(id),
            source: NodeId(id),
            ..link
        })
        .collect();
    let links = |range: std::ops::Range<u64>| range.map(LinkId).collect::<Vec<_>>();
    let fabric = crate::SprayFabric {
        kind: crate::SprayFabricKind::Rail,
        param_a: 2,
        param_b: 2,
        host_switch: vec![0, 0, 1, 1],
        host_uplink: links(0..4),
        host_downlink: links(4..8),
        link_a: links(8..12),
        link_b: links(12..16),
        link_c: Vec::new(),
        link_d: Vec::new(),
    };
    let flow = |src_slot, dst_slot| crate::SprayFlowState {
        flow_key: 0,
        routed: true,
        src_slot,
        dst_slot,
        send_ordinal: 0,
        feedback: None,
    };
    let spray = crate::SprayImage {
        config: crate::SprayConfig {
            mode: crate::SprayMode::Random,
            entropy_count: 0,
            saturated_pct: 0,
            hold_ns: 0,
        },
        fabric,
        flows: vec![flow(0, 2), flow(1, 3)],
        packet_choices: Vec::new(),
    };
    let (mut pairs, mut loads) = (BTreeMap::new(), vec![0; 16]);
    charge_sprayed_flow(&image, &spray, 0, 5, &mut pairs, &mut loads);
    charge_sprayed_flow(&image, &spray, 1, 9, &mut pairs, &mut loads);
    charge_sprayed_pairs(&image, &spray.fabric, &pairs, &mut loads);
    // Two paths: the shares are 3 and 5.
    assert_eq!(loads, [5, 9, 0, 0, 0, 0, 3, 5, 8, 8, 0, 0, 0, 8, 0, 8]);
}

/// Every LP carries one `CpuLp`; keep per-feature flags out of it so non-Swift runs stay at
/// `main`'s 608 B per-LP footprint.
#[cfg(target_pointer_width = "64")]
#[test]
fn cpu_lp_keeps_main_size() {
    const MAIN_CPU_LP_BYTES: usize = 608;
    let extra = std::mem::size_of::<TransitionState<'static>>().saturating_sub(512);
    let bound = MAIN_CPU_LP_BYTES + extra.next_multiple_of(std::mem::align_of::<CpuLp<'static>>());
    let size = std::mem::size_of::<CpuLp<'static>>();
    assert!(
        size <= bound,
        "CpuLp grew to {size} B, above {bound} B: derive per-feature dispatch from HostStore"
    );
}

#[test]
fn owner_sets_hold_every_owner_inline_and_wide() {
    for workers in [1, 2, 63, 64, 65, 128, 129, 200] {
        let owners = (0..workers)
            .filter(|owner| owner % 3 != 1)
            .collect::<Vec<_>>();
        let mut set = OwnerSet::new(workers);
        assert_eq!(matches!(set, OwnerSet::Inline(_)), workers <= 64);
        for owner in owners.iter().rev() {
            set.insert(*owner);
            set.insert(*owner);
        }
        let bit = |owner: usize| set.words()[owner / 64] >> (owner % 64) & 1 == 1;
        let seen = (0..workers).filter(|owner| bit(*owner)).collect::<Vec<_>>();
        assert_eq!(seen, owners, "workers={workers}");
    }
}

#[test]
fn indexed_frontier_updates_remove_and_reinsert_without_stale_entries() {
    let key = |time_ns| EventKey {
        time_ns,
        phase: 0,
        origin_node: NodeId(0),
        origin_seq: time_ns,
    };
    let mut frontier = OwnerFrontierIndex::new(2);
    let mut probes = 0;
    frontier
        .update(0, NodeId(4), Some(key(10)), &mut probes)
        .unwrap();
    frontier
        .update(1, NodeId(2), Some(key(10)), &mut probes)
        .unwrap();
    assert_eq!(frontier.next_time_ns, vec![10, 10]);
    assert_eq!(frontier.active, vec![true, true]);
    assert_eq!(frontier.index_slot[1], 0, "NodeId breaks equal-time ties");

    frontier
        .update(1, NodeId(2), Some(key(20)), &mut probes)
        .unwrap();
    assert_eq!(frontier.index_slot[0], 0);
    frontier.update(0, NodeId(4), None, &mut probes).unwrap();
    assert_eq!(frontier.active, vec![false, true]);
    assert_eq!(frontier.heap.len(), 1);

    frontier
        .update(0, NodeId(4), Some(key(20)), &mut probes)
        .unwrap();
    assert_eq!(frontier.heap.len(), 2);
    assert_eq!(frontier.index_slot[1], 0, "NodeId breaks equal-time ties");
}

#[cfg(feature = "viz")]
pub(crate) fn observed(
    image: &SimulationImage,
    cut: Option<u64>,
    config: CpuConfig,
    tap: impl crate::viz::Collect,
) -> Result<CpuRun, ExecutionError> {
    run_tapped(image, cut, config, ObservationMode::Summary, None, tap)
}
