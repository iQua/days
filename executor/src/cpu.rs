//! Persistent whole-LP CPU worker pool for exact safe-horizon rounds.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::hint::spin_loop;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::time::{Duration, Instant};

use crossbeam::channel::{Receiver, RecvError, Select, Sender, TryRecvError, bounded, unbounded};

use crate::event::{EventFelClass, event_fel_class, is_same_time_tx_ready_continuation};
use crate::fel::FutureEvents;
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

const TIME_AFTER_U64_MAX: u128 = 1_u128 << 64;

const WALL_CLOCK_SAMPLE_ROUNDS: u64 = 64;

/// Process-wide counts of batch buffers the static pool allocates when none have been
/// returned for reuse, and of returned buffers it drops.
#[cfg(feature = "planner-test-hooks")]
static BATCH_BUFFER_COUNTS: [std::sync::atomic::AtomicU64; 2] =
    [const { std::sync::atomic::AtomicU64::new(0) }; 2];

#[cfg(feature = "planner-test-hooks")]
fn count_batch_buffer(index: usize) {
    BATCH_BUFFER_COUNTS[index].fetch_add(1, std::sync::atomic::Ordering::Relaxed);
}

/// Test hook: (fresh batch buffers, dropped returned buffers) since the last call; resets both.
#[cfg(feature = "planner-test-hooks")]
#[doc(hidden)]
pub fn take_cpu_batch_buffer_counts_for_testing() -> (u64, u64) {
    use std::sync::atomic::Ordering::Relaxed;
    (
        BATCH_BUFFER_COUNTS[0].swap(0, Relaxed),
        BATCH_BUFFER_COUNTS[1].swap(0, Relaxed),
    )
}

/// LP count per dispatch request.
///
/// `Static` computes `ceil(active_bulk_LPs / bulk_workers)` each round. `Fixed` uses the supplied
/// chunk size and lets a worker request another chunk after completing its current one.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum ChunkGranularity {
    #[default]
    Static,
    Fixed(usize),
}

/// Deterministic pool-lifetime ownership used by the static CPU path.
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
    pub granularity: ChunkGranularity,
    pub static_partition: StaticPartitionPolicy,
    /// Empty channel polls before a per-round wait parks the thread. Zero parks immediately.
    ///
    /// This bounded spin is pool-lifecycle synchronization: it runs once at round/chunk
    /// boundaries and never from the per-event transition path.
    pub spin_before_park: u32,
    /// LPs with estimated work strictly greater than this value are stragglers.
    pub straggler_threshold_events: Option<u64>,
    /// Maximum workers reserved exclusively for stragglers in a round.
    pub dedicated_straggler_workers: usize,
    /// Optional deterministic capacity bound used by failure and sizing tests.
    pub max_outbox_events_per_lp: Option<usize>,
    /// What the run keeps about its rounds: run totals only (the default), or also one record per
    /// round.
    pub round_records: CpuRoundRecords,
    #[doc(hidden)]
    pub fault_injection: Option<CpuFaultInjection>,
}

/// What a CPU run keeps about its rounds.
///
/// Both modes run the same rounds and produce the same `RunResult` and the same `CpuRunTotals`;
/// they differ only in what the coordinator retains.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum CpuRoundRecords {
    /// Run totals only: the coordinator folds each round into `CpuRun::totals` once its late merge
    /// timings have arrived, and keeps O(workers) bytes, whatever the round count.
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
            granularity: ChunkGranularity::Static,
            static_partition: StaticPartitionPolicy::RouteLoad,
            spin_before_park: 4_096,
            straggler_threshold_events: None,
            dedicated_straggler_workers: 1,
            max_outbox_events_per_lp: None,
            round_records: CpuRoundRecords::Totals,
            fault_injection: None,
        }
    }
}

/// Scheduling class selected for an LP in one round.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WorkClass {
    Straggler,
    Bulk,
}

/// Deterministic work estimate used by the bucketing pass.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LpWorkEstimate {
    pub node: NodeId,
    pub estimated_events: u64,
}

/// Backend-neutral round partition shape reusable by later heterogeneous backends.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct WorkPartition {
    pub stragglers: Vec<LpWorkEstimate>,
    pub bulk_chunks: Vec<Vec<LpWorkEstimate>>,
    /// Workers reserved exclusively for straggler chunks while bulk work remains.
    pub reserved_straggler_workers: Vec<usize>,
}

/// One LP's measured placement and drain time.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LpExecutionTiming {
    pub node: NodeId,
    pub worker: usize,
    pub class: WorkClass,
    pub dispatch_order: u64,
    pub started_after_ns: u64,
    pub busy_ns: u64,
}

/// Busy and barrier-idle time for one persistent worker in one round.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct WorkerRoundTiming {
    pub worker: usize,
    pub busy_ns: u64,
    pub idle_ns: u64,
}

/// Round metrics with CPU placement and wall-clock timings.
#[derive(Clone, Debug, PartialEq)]
pub struct CpuRoundMetrics {
    pub semantic: RoundMetrics,
    pub partition: WorkPartition,
    /// Nonempty source-worker × target-owner outbox batches produced.
    pub owner_batch_messages: u64,
    /// Per-round worker assignment/wake channel crossings.
    pub worker_wake_messages: u64,
    /// Per-round worker reply channel crossings.
    pub worker_completion_messages: u64,
    /// Additional dynamic-granularity chunk requests.
    pub chunk_request_messages: u64,
    /// Classified-round peer broadcasts that establish whether dedicated workers are needed.
    pub classification_presence_messages: u64,
    /// Classified-round peer batches that route active LP state to execution workers.
    pub classification_work_messages: u64,
    /// Classified-round peer batches that restore LP state and deliver remote events to owners.
    pub classification_return_messages: u64,
    /// Owner-delivery channel crossings not fused into aggregate worker messages.
    pub owner_delivery_messages: u64,
    /// Direct owner batches merged after the owner finished draining this round.
    pub owner_batches_merged: u64,
    /// Subset merged before the next horizon publication reached the owner.
    pub early_owner_batches_merged: u64,
    /// Worker time spent merging direct owner batches produced by this round.
    pub owner_merge_ns: u64,
    /// Subset of owner merge time overlapped with the straggler tail before publication.
    pub early_owner_merge_ns: u64,
    /// Per-LP wall clocks: every round in full observation mode, every 64th static summary round.
    pub lp_timings: Vec<LpExecutionTiming>,
    pub worker_timings: Vec<WorkerRoundTiming>,
    pub lp_time_parallel_efficiency: f64,
    pub worker_parallel_efficiency: f64,
    pub worker_utilization: f64,
    /// Coordinator assignment construction and worker wake dispatch.
    pub coordinator_partition_ns: u64,
    /// Time from the first worker assignment until every worker completion arrives.
    pub worker_wait_ns: u64,
    /// Always zero. The static coordinator routes outboxes and reduces the next minimum as
    /// replies arrive, charging that work to `worker_wait_ns`. The dynamic path also has
    /// no separate exchange timer.
    pub coordinator_exchange_ns: u64,
    pub round_wall_time_ns: u64,
}

impl CpuRoundMetrics {
    /// Actual steady-state per-round channel crossings.
    pub const fn pool_messages(&self) -> u64 {
        self.worker_wake_messages
            .saturating_add(self.worker_completion_messages)
            .saturating_add(self.chunk_request_messages)
            .saturating_add(self.classification_presence_messages)
            .saturating_add(self.classification_work_messages)
            .saturating_add(self.classification_return_messages)
            .saturating_add(self.owner_delivery_messages)
    }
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

/// Totals over every round of a CPU run: the sums, maxima and round-ordered f64 sums from which
/// the `days` CLI prints its `days_cpu` record.
///
/// Each round is folded once its late attribution (the owner-merge timings its batches cause on
/// the next wake) has been applied, in round order, so every field equals the fold of the
/// `PerRound` records over `CpuRun::rounds` bit for bit; the wall-clock fields are, as always,
/// whatever this run measured.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct CpuRunTotals {
    pub rounds: u64,
    pub events: u128,
    pub active_lps: u128,
    pub horizon_advance_ns: u128,
    pub max_events_per_round: u64,
    pub max_active_lps: usize,
    pub max_lp_events: u64,
    /// Sum, in round order, of `RoundMetrics::parallel_efficiency`.
    pub parallel_efficiency_sum: f64,
    /// The smallest `RoundMetrics::parallel_efficiency`, or `None` for a run of no rounds.
    pub min_parallel_efficiency: Option<f64>,
    pub remote_events: u128,
    pub same_time_continuations: u128,
    pub physical_lp_probes: u128,
    /// Sums, in round order, of the per-round f64 efficiencies.
    pub lp_time_parallel_efficiency_sum: f64,
    pub worker_parallel_efficiency_sum: f64,
    pub worker_utilization_sum: f64,
    pub straggler_lps: u128,
    pub bulk_chunks: u128,
    pub owner_batch_messages: u128,
    pub worker_wake_messages: u128,
    pub worker_completion_messages: u128,
    pub chunk_request_messages: u128,
    pub classification_presence_messages: u128,
    pub classification_work_messages: u128,
    pub classification_return_messages: u128,
    pub owner_delivery_messages: u128,
    pub owner_batches_merged: u128,
    pub early_owner_batches_merged: u128,
    pub owner_merge_ns: u128,
    pub early_owner_merge_ns: u128,
    pub pool_messages: u128,
    pub worker_busy_ns: u128,
    pub worker_idle_ns: u128,
    /// Rounds whose LP wall clocks were sampled (every 64th round in summary observation).
    pub timed_rounds: u64,
    pub timed_active_lps: u128,
    pub timed_physical_lp_probes: u128,
    pub timed_worker_busy_ns: u128,
    pub lp_busy_ns: u128,
    pub coordinator_partition_ns: u128,
    pub worker_wait_ns: u128,
    pub coordinator_exchange_ns: u128,
    pub round_wall_time_ns: u128,
}

impl CpuRunTotals {
    fn add_round(&mut self, round: &CpuRoundMetrics, lists: RoundLists) {
        let semantic = &round.semantic;
        self.rounds += 1;
        self.events += u128::from(semantic.events_processed);
        self.active_lps += semantic.active_lp_count as u128;
        self.horizon_advance_ns += semantic.horizon_advance_ns;
        self.max_events_per_round = self.max_events_per_round.max(semantic.events_processed);
        self.max_active_lps = self.max_active_lps.max(semantic.active_lp_count);
        self.max_lp_events = self.max_lp_events.max(lists.max_lp_events);
        self.parallel_efficiency_sum += semantic.parallel_efficiency;
        self.min_parallel_efficiency = Some(match self.min_parallel_efficiency {
            Some(minimum) => minimum.min(semantic.parallel_efficiency),
            None => semantic.parallel_efficiency,
        });
        self.remote_events += u128::from(semantic.messages_exchanged);
        self.same_time_continuations += lists.same_time_continuations;
        self.physical_lp_probes += u128::from(semantic.physical_lp_probes);
        self.lp_time_parallel_efficiency_sum += round.lp_time_parallel_efficiency;
        self.worker_parallel_efficiency_sum += round.worker_parallel_efficiency;
        self.worker_utilization_sum += round.worker_utilization;
        self.straggler_lps += u128::from(lists.straggler_lps);
        self.bulk_chunks += u128::from(lists.bulk_chunks);
        self.owner_batch_messages += u128::from(round.owner_batch_messages);
        self.worker_wake_messages += u128::from(round.worker_wake_messages);
        self.worker_completion_messages += u128::from(round.worker_completion_messages);
        self.chunk_request_messages += u128::from(round.chunk_request_messages);
        self.classification_presence_messages += u128::from(round.classification_presence_messages);
        self.classification_work_messages += u128::from(round.classification_work_messages);
        self.classification_return_messages += u128::from(round.classification_return_messages);
        self.owner_delivery_messages += u128::from(round.owner_delivery_messages);
        self.owner_batches_merged += u128::from(round.owner_batches_merged);
        self.early_owner_batches_merged += u128::from(round.early_owner_batches_merged);
        self.owner_merge_ns += u128::from(round.owner_merge_ns);
        self.early_owner_merge_ns += u128::from(round.early_owner_merge_ns);
        self.pool_messages += u128::from(round.pool_messages());
        let busy = round
            .worker_timings
            .iter()
            .map(|worker| u128::from(worker.busy_ns))
            .sum::<u128>();
        self.worker_busy_ns += busy;
        self.worker_idle_ns += round
            .worker_timings
            .iter()
            .map(|worker| u128::from(worker.idle_ns))
            .sum::<u128>();
        if lists.timed_lps > 0 {
            self.timed_rounds += 1;
            self.timed_active_lps += u128::from(lists.timed_lps);
            self.timed_physical_lp_probes += u128::from(semantic.physical_lp_probes);
            self.timed_worker_busy_ns += busy;
            self.lp_busy_ns += lists.lp_busy_ns;
        }
        self.coordinator_partition_ns += u128::from(round.coordinator_partition_ns);
        self.worker_wait_ns += u128::from(round.worker_wait_ns);
        self.coordinator_exchange_ns += u128::from(round.coordinator_exchange_ns);
        self.round_wall_time_ns += u128::from(round.round_wall_time_ns);
    }
}

/// The per-LP facts of one round that `CpuRunTotals` folds: read from a `PerRound` record's lists,
/// or carried by the workers' tallies under `Totals`.
#[derive(Clone, Copy, Debug, Default)]
struct RoundLists {
    max_lp_events: u64,
    same_time_continuations: u128,
    /// LPs whose wall clock was sampled this round.
    timed_lps: u64,
    lp_busy_ns: u128,
    straggler_lps: u64,
    bulk_chunks: u64,
}

impl RoundLists {
    fn of(round: &CpuRoundMetrics) -> Self {
        Self {
            max_lp_events: round
                .semantic
                .lp_work
                .iter()
                .map(|work| work.events_processed)
                .max()
                .unwrap_or(0),
            same_time_continuations: round
                .semantic
                .lp_work
                .iter()
                .map(|work| u128::from(work.same_time_continuations))
                .sum(),
            timed_lps: round.lp_timings.len() as u64,
            lp_busy_ns: round
                .lp_timings
                .iter()
                .map(|timing| u128::from(timing.busy_ns))
                .sum(),
            straggler_lps: round.partition.stragglers.len() as u64,
            bulk_chunks: round.partition.bulk_chunks.len() as u64,
        }
    }
}

/// One worker's per-LP facts of one round, folded as it drains (`CpuRoundRecords::Totals`).
///
/// Counts of LPs are `u32` and every sum is `u64` (checked; busy time saturates), so the tally
/// stays 64 B: the round reply that carries it is copied out of the reply channel.
#[derive(Clone, Copy, Debug, Default)]
struct RoundTally {
    active_lps: u32,
    timed_lps: u32,
    straggler_lps: u32,
    /// Whether this worker executed a bulk LP (the classified path's bulk chunks). Also the niche
    /// that keeps `ExecutedLps` as small as the tally.
    has_bulk: bool,
    events: u64,
    messages: u64,
    max_lp_events: u64,
    same_time_continuations: u64,
    lp_busy_ns: u64,
    lp_busy_max_ns: u64,
}

impl RoundTally {
    fn add(&mut self, executed: &ExecutedLp) -> Result<(), ExecutionError> {
        let overflow = ExecutionError::CounterOverflow(executed.work.node);
        self.active_lps = self.active_lps.checked_add(1).ok_or(overflow)?;
        self.events = self
            .events
            .checked_add(executed.work.events_processed)
            .ok_or(overflow)?;
        self.messages = self
            .messages
            .checked_add(executed.messages_exchanged)
            .ok_or(overflow)?;
        self.max_lp_events = self.max_lp_events.max(executed.work.events_processed);
        self.same_time_continuations = self
            .same_time_continuations
            .checked_add(executed.work.same_time_continuations)
            .ok_or(overflow)?;
        if executed.timing_sampled {
            self.timed_lps = self.timed_lps.checked_add(1).ok_or(overflow)?;
            self.lp_busy_ns = self.lp_busy_ns.saturating_add(executed.timing.busy_ns);
            self.lp_busy_max_ns = self.lp_busy_max_ns.max(executed.timing.busy_ns);
        }
        match executed.timing.class {
            WorkClass::Straggler => {
                self.straggler_lps = self.straggler_lps.checked_add(1).ok_or(overflow)?;
            }
            WorkClass::Bulk => self.has_bulk = true,
        }
        Ok(())
    }

    /// Folds another worker's tally into this round's.
    fn merge(&mut self, other: &Self) -> Result<(), ExecutionError> {
        let overflow = ExecutionError::CounterOverflow(NodeId(0));
        self.active_lps = self
            .active_lps
            .checked_add(other.active_lps)
            .ok_or(overflow)?;
        self.timed_lps = self
            .timed_lps
            .checked_add(other.timed_lps)
            .ok_or(overflow)?;
        self.straggler_lps = self
            .straggler_lps
            .checked_add(other.straggler_lps)
            .ok_or(overflow)?;
        self.has_bulk |= other.has_bulk;
        self.events = self.events.checked_add(other.events).ok_or(overflow)?;
        self.messages = self.messages.checked_add(other.messages).ok_or(overflow)?;
        self.max_lp_events = self.max_lp_events.max(other.max_lp_events);
        self.same_time_continuations = self
            .same_time_continuations
            .checked_add(other.same_time_continuations)
            .ok_or(overflow)?;
        self.lp_busy_ns = self.lp_busy_ns.saturating_add(other.lp_busy_ns);
        self.lp_busy_max_ns = self.lp_busy_max_ns.max(other.lp_busy_max_ns);
        Ok(())
    }
}

/// The LPs one worker executed in a round, as it reports them: every record (`PerRound`), or a
/// fixed-size tally (`Totals`).
enum ExecutedLps {
    /// Boxed, so the `PerRound` variant costs the round reply no more than the tally.
    #[allow(clippy::box_collection)]
    PerLp(Box<Vec<ExecutedLp>>),
    Tally(RoundTally),
}

impl ExecutedLps {
    fn new(records: CpuRoundRecords) -> Self {
        match records {
            CpuRoundRecords::PerRound => Self::PerLp(Box::default()),
            CpuRoundRecords::Totals => Self::Tally(RoundTally::default()),
        }
    }

    fn record(&mut self, executed: ExecutedLp) -> Result<(), ExecutionError> {
        match self {
            Self::PerLp(records) => {
                records.push(executed);
                Ok(())
            }
            Self::Tally(tally) => tally.add(&executed),
        }
    }
}

/// The coordinator's view of one round's executed LPs, gathered from every worker's reply.
struct RoundLpsGathered {
    per_lp: Vec<ExecutedLp>,
    tally: RoundTally,
    /// Workers that executed at least one bulk LP (the classified path's bulk chunk count).
    bulk_workers: u64,
}

impl RoundLpsGathered {
    fn new() -> Self {
        Self {
            per_lp: Vec::new(),
            tally: RoundTally::default(),
            bulk_workers: 0,
        }
    }
    #[cfg_attr(feature = "viz", inline(always))]
    fn gather(&mut self, executed: ExecutedLps) -> Result<(), ExecutionError> {
        match executed {
            ExecutedLps::PerLp(records) => self.per_lp.extend(*records),
            ExecutedLps::Tally(tally) => {
                if tally.has_bulk {
                    self.bulk_workers += 1;
                }
                self.tally.merge(&tally)?;
            }
        }
        Ok(())
    }
}

/// Collects round records: keeps every one (`PerRound`), or folds each into the totals once the
/// next round's late attribution has been applied to it (`Totals`), keeping only that one round.
struct CpuMetricsCollector {
    records: CpuRoundRecords,
    rounds: Vec<CpuRoundMetrics>,
    /// `Totals`: the latest round, still open to attribution, with its index and per-LP facts.
    pending: Option<(usize, CpuRoundMetrics, RoundLists)>,
    totals: CpuRunTotals,
    total_rounds: usize,
    /// `Totals`: the folded round's worker-timing buffer, reused by the next round.
    spare_worker_timings: Vec<WorkerRoundTiming>,
}

impl CpuMetricsCollector {
    fn new(records: CpuRoundRecords) -> Self {
        Self {
            records,
            rounds: Vec::new(),
            pending: None,
            totals: CpuRunTotals::default(),
            total_rounds: 0,
            spare_worker_timings: Vec::new(),
        }
    }

    fn records(&self) -> CpuRoundRecords {
        self.records
    }

    /// An empty worker-timing buffer for the next round (`Totals` reuses the folded round's).
    fn worker_timings_buffer(&mut self, workers: usize) -> Vec<WorkerRoundTiming> {
        let mut buffer = std::mem::take(&mut self.spare_worker_timings);
        buffer.clear();
        buffer.reserve(workers);
        buffer
    }

    /// Adds round `round`. `lists` carries its per-LP facts under `Totals`; a `PerRound` record
    /// carries its own lists.
    fn push(
        &mut self,
        round: u64,
        metrics: CpuRoundMetrics,
        lists: RoundLists,
    ) -> Result<(), ExecutionError> {
        let round =
            usize::try_from(round).map_err(|_| ExecutionError::CounterOverflow(NodeId(0)))?;
        if round != self.total_rounds {
            return Err(ExecutionError::WorkerChannelDisconnected);
        }
        match self.records {
            CpuRoundRecords::PerRound => self.rounds.push(metrics),
            CpuRoundRecords::Totals => {
                self.fold_pending();
                self.pending = Some((round, metrics, lists));
            }
        }
        self.total_rounds = self
            .total_rounds
            .checked_add(1)
            .ok_or(ExecutionError::CounterOverflow(NodeId(0)))?;
        Ok(())
    }

    fn fold_pending(&mut self) {
        if let Some((_, metrics, lists)) = self.pending.take() {
            self.totals.add_round(&metrics, lists);
            self.spare_worker_timings = metrics.worker_timings;
        }
    }

    /// The record of `round`, while it can still take late attribution.
    fn retained_mut(&mut self, round: u64) -> Option<&mut CpuRoundMetrics> {
        let round = usize::try_from(round).ok()?;
        match self.records {
            CpuRoundRecords::PerRound => self.rounds.get_mut(round),
            CpuRoundRecords::Totals => match &mut self.pending {
                Some((pending, metrics, _)) if *pending == round => Some(metrics),
                _ => None,
            },
        }
    }
    /// The run totals, and the per-round records under `PerRound`.
    #[cfg_attr(feature = "viz", inline(always))]
    fn finish(mut self) -> (CpuRunTotals, Option<Vec<CpuRoundMetrics>>) {
        match self.records {
            CpuRoundRecords::PerRound => {
                for round in &self.rounds {
                    self.totals.add_round(round, RoundLists::of(round));
                }
                (self.totals, Some(self.rounds))
            }
            CpuRoundRecords::Totals => {
                self.fold_pending();
                (self.totals, None)
            }
        }
    }
}

struct CollectedCpuRun {
    result: RunResult,
    metrics: CpuMetricsCollector,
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
    #[rustfmt::skip]
    let run = run_cpu_collecting_metrics(
        image,
        exclusive_horizon_ns, config,
        observation_mode, progress,
        #[cfg(feature = "viz")] (),
    )?;
    let (totals, rounds) = run.metrics.finish();
    Ok(CpuRun {
        result: run.result,
        totals,
        rounds,
    })
}

// The coordinator can report the current round before its late timing attribution
// arrives. The retained totals alone would omit that round (or all PerRound records).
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

fn run_cpu_collecting_metrics(
    image: &SimulationImage,
    exclusive_horizon_ns: Option<u64>,
    config: CpuConfig,
    observation_mode: ObservationMode,
    progress: Option<&mut dyn crate::Progress>,
    #[cfg(feature = "viz")] mut tap: impl crate::viz::Collect,
) -> Result<CollectedCpuRun, ExecutionError> {
    validate_config(config)?;
    let progress = progress.map(|sink| RoundProgress {
        sink,
        events: 0,
        stop_ns: image.stop_time_ns,
    });
    if config.granularity == ChunkGranularity::Static && config.straggler_threshold_events.is_some()
    {
        return run_classified_static_cpu_with_observations(
            image,
            exclusive_horizon_ns,
            config,
            observation_mode,
            progress,
            #[cfg(feature = "viz")]
            tap,
        );
    }
    if config.granularity == ChunkGranularity::Static {
        return run_owned_static_cpu_with_observations(
            image,
            exclusive_horizon_ns,
            config,
            observation_mode,
            progress,
            #[cfg(feature = "viz")]
            tap,
        );
    }
    let lps = build_lps(image, observation_mode)?;
    let shards = partition_initial_ownership(lps, config.workers)?;
    let minimum_lookahead_ns = image.channels.iter().map(|c| c.min_delay_ns).min();
    if minimum_lookahead_ns == Some(0) {
        return Err(ExecutionError::NonPositiveLookahead);
    }
    let configured_stop = u128::from(image.stop_time_ns) + 1;
    let run_end = exclusive_horizon_ns
        .map(u128::from)
        .unwrap_or(TIME_AFTER_U64_MAX)
        .min(configured_stop);
    crossbeam::scope(|scope| {
        let reply_capacity = config.workers.saturating_mul(4).max(1);
        let (reply_tx, reply_rx) = bounded(reply_capacity);
        let has_hpcc = crate::scalar::image_has_hpcc(image);
        let mut routes = Vec::with_capacity(config.workers);
        let mut ingresses = Vec::with_capacity(config.workers);
        for _ in 0..config.workers {
            let (remote_tx, remote_rx) = unbounded();
            let (hpcc_tx, hpcc_rx) = if has_hpcc {
                let (tx, rx) = unbounded();
                (Some(tx), Some(rx))
            } else {
                (None, None)
            };
            routes.push(OwnerRoutes {
                remote: remote_tx,
                hpcc: hpcc_tx,
            });
            ingresses.push(Some(OwnerIngress {
                remote: remote_rx,
                hpcc: hpcc_rx,
            }));
        }
        let mut commands = Vec::with_capacity(config.workers);
        for shard in shards {
            let (command_tx, command_rx) = bounded(1);
            commands.push(command_tx);
            let worker_reply = reply_tx.clone();
            let worker_ingress = ingresses[shard.worker]
                .take()
                .expect("each worker owns one ingress receiver");
            #[cfg(feature = "viz")]
            let drain = tap.worker(shard.worker);
            scope.spawn(move |_| {
                let worker = shard.worker;
                let loop_fn = if shard.hpcc_enabled {
                    worker_loop::<true>
                } else {
                    worker_loop::<false>
                };
                let outcome = catch_unwind(AssertUnwindSafe(|| {
                    loop_fn(
                        shard,
                        command_rx,
                        worker_ingress,
                        &worker_reply,
                        config.spin_before_park,
                        #[cfg(feature = "viz")]
                        drain,
                    )
                }));
                if outcome.is_err() {
                    if config.fault_injection.is_some_and(|fault| {
                        fault.worker == worker && fault.kind == CpuFaultKind::Panic
                    }) {
                        let _ = worker_reply.send(WorkerReply::Failed {
                            error: ExecutionError::WorkerChannelDisconnected,
                        });
                    }
                    let _ = worker_reply.send(WorkerReply::Failed {
                        error: ExecutionError::WorkerPanicked { worker },
                    });
                }
            });
        }
        drop(reply_tx);

        let result = run_coordinator(
            image,
            config,
            run_end,
            minimum_lookahead_ns,
            &commands,
            &reply_rx,
            &routes,
            observation_mode,
            progress,
            #[cfg(feature = "viz")]
            tap,
        );
        drop(commands);
        match result {
            Ok(run) => Ok(run),
            Err(error) => Err(drain_worker_errors(&reply_rx, error)),
        }
    })
    .map_err(|_| ExecutionError::WorkerChannelDisconnected)?
}

fn validate_config(config: CpuConfig) -> Result<(), ExecutionError> {
    if config.workers == 0 {
        return Err(ExecutionError::InvalidCpuConfig(
            "workers must be greater than zero",
        ));
    }
    if matches!(config.granularity, ChunkGranularity::Fixed(0)) {
        return Err(ExecutionError::InvalidCpuConfig(
            "fixed chunk granularity must be greater than zero",
        ));
    }
    if config.straggler_threshold_events.is_some() && config.dedicated_straggler_workers == 0 {
        return Err(ExecutionError::InvalidCpuConfig(
            "straggler routing requires at least one dedicated worker",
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

/// Static workers retain their LPs and exchange tagged batches directly. Each reply
/// returns a minimum, metrics and owner metadata. With the next horizon or Finish,
/// the coordinator sends exact counts to seal inboxes. An error drops the senders.
/// Any worker failure drops the command senders, so no partial result escapes.
/// See `viz` for ownership of the optional out-of-line payloads.
fn run_owned_static_cpu_with_observations(
    image: &SimulationImage,
    exclusive_horizon_ns: Option<u64>,
    config: CpuConfig,
    observation_mode: ObservationMode,
    progress: Option<RoundProgress<'_>>,
    #[cfg(feature = "viz")] mut tap: impl crate::viz::Collect,
) -> Result<CollectedCpuRun, ExecutionError> {
    let lps = build_lps(image, observation_mode)?;
    let (shards, placement) = partition_static_ownership(lps, image, config)?;
    let minimum_lookahead_ns = image.channels.iter().map(|c| c.min_delay_ns).min();
    if minimum_lookahead_ns == Some(0) {
        return Err(ExecutionError::NonPositiveLookahead);
    }
    let configured_stop = u128::from(image.stop_time_ns) + 1;
    let run_end = exclusive_horizon_ns
        .map(u128::from)
        .unwrap_or(TIME_AFTER_U64_MAX)
        .min(configured_stop);

    crossbeam::scope(|scope| {
        let (reply_tx, reply_rx) = bounded(config.workers.saturating_mul(2).max(1));
        let mut routes = Vec::with_capacity(config.workers);
        let mut ingresses = Vec::with_capacity(config.workers);
        for _ in 0..config.workers {
            let (remote_tx, remote_rx) = unbounded();
            routes.push(StaticOwnerRoute { remote: remote_tx });
            ingresses.push(Some(StaticOwnerIngress { remote: remote_rx }));
        }
        let mut commands = Vec::with_capacity(config.workers);
        for shard in shards {
            let worker = shard.worker;
            let (command_tx, command_rx) = bounded(1);
            commands.push(command_tx);
            let worker_reply = reply_tx.clone();
            let worker_ingress = ingresses[worker]
                .take()
                .expect("each static worker owns one ingress receiver");
            let worker_routes = routes.clone();
            let worker_placement = &placement;
            #[cfg(feature = "viz")]
            let drain = tap.worker(shard.worker);
            scope.spawn(move |_| {
                // The one choice between the static, HPCC and sprayed workers of this run.
                // Validation refuses an image with both HPCC and spraying.
                let loop_fn = if shard.hpcc_enabled {
                    owned_worker_loop::<true, false>
                } else if shard.has_spray {
                    owned_worker_loop::<false, true>
                } else {
                    owned_worker_loop::<false, false>
                };
                let outcome = catch_unwind(AssertUnwindSafe(|| {
                    loop_fn(
                        shard,
                        command_rx,
                        worker_ingress,
                        &worker_routes,
                        worker_placement,
                        &worker_reply,
                        config,
                        observation_mode,
                        #[cfg(feature = "viz")]
                        drain,
                    )
                }));
                if outcome.is_err() {
                    if config.fault_injection.is_some_and(|fault| {
                        fault.worker == worker && fault.kind == CpuFaultKind::Panic
                    }) {
                        let _ = worker_reply.send(OwnedWorkerReply::Failed {
                            error: ExecutionError::WorkerChannelDisconnected,
                        });
                    }
                    let _ = worker_reply.send(OwnedWorkerReply::Failed {
                        error: ExecutionError::WorkerPanicked { worker },
                    });
                }
            });
        }
        drop(reply_tx);

        let result = run_owned_static_coordinator(
            image,
            config,
            run_end,
            minimum_lookahead_ns,
            &commands,
            &reply_rx,
            observation_mode,
            progress,
            #[cfg(feature = "viz")]
            tap,
        );
        drop(commands);
        match result {
            Ok(run) => Ok(run),
            Err(error) => Err(drain_owned_worker_errors(&reply_rx, error)),
        }
    })
    .map_err(|_| ExecutionError::WorkerChannelDisconnected)?
}

/// Classified workers exchange presence, then route stragglers and return active
/// LPs peer-to-peer at round barriers. The coordinator never relays the LPs.
fn run_classified_static_cpu_with_observations(
    image: &SimulationImage,
    exclusive_horizon_ns: Option<u64>,
    config: CpuConfig,
    observation_mode: ObservationMode,
    progress: Option<RoundProgress<'_>>,
    #[cfg(feature = "viz")] mut tap: impl crate::viz::Collect,
) -> Result<CollectedCpuRun, ExecutionError> {
    let lps = build_lps(image, observation_mode)?;
    let ownership_config = CpuConfig {
        straggler_threshold_events: None,
        ..config
    };
    let (shards, placement) = partition_static_ownership(lps, image, ownership_config)?;
    let minimum_lookahead_ns = image.channels.iter().map(|c| c.min_delay_ns).min();
    if minimum_lookahead_ns == Some(0) {
        return Err(ExecutionError::NonPositiveLookahead);
    }
    let configured_stop = u128::from(image.stop_time_ns) + 1;
    let run_end = exclusive_horizon_ns
        .map(u128::from)
        .unwrap_or(TIME_AFTER_U64_MAX)
        .min(configured_stop);
    crossbeam::scope(|scope| {
        let (reply_tx, reply_rx) = bounded(config.workers.saturating_mul(2).max(1));
        let mut presence_routes = Vec::with_capacity(config.workers);
        let mut presence_ingresses = Vec::with_capacity(config.workers);
        let mut work_routes = Vec::with_capacity(config.workers);
        let mut work_ingresses = Vec::with_capacity(config.workers);
        let mut return_routes = Vec::with_capacity(config.workers);
        let mut return_ingresses = Vec::with_capacity(config.workers);
        for _ in 0..config.workers {
            let (presence_tx, presence_rx) = unbounded();
            presence_routes.push(presence_tx);
            presence_ingresses.push(Some(presence_rx));
            let (work_tx, work_rx) = unbounded();
            work_routes.push(work_tx);
            work_ingresses.push(Some(work_rx));
            let (return_tx, return_rx) = unbounded();
            return_routes.push(return_tx);
            return_ingresses.push(Some(return_rx));
        }
        let mut commands = Vec::with_capacity(config.workers);
        for shard in shards {
            let worker = shard.worker;
            let (command_tx, command_rx) = bounded(1);
            commands.push(command_tx);
            let worker_reply = reply_tx.clone();
            let worker_presence_routes = presence_routes.clone();
            let worker_work_routes = work_routes.clone();
            let worker_return_routes = return_routes.clone();
            let presence_ingress = presence_ingresses[worker]
                .take()
                .expect("each classified worker owns one presence receiver");
            let work_ingress = work_ingresses[worker]
                .take()
                .expect("each classified worker owns one work receiver");
            let return_ingress = return_ingresses[worker]
                .take()
                .expect("each classified worker owns one return receiver");
            let worker_placement = &placement;
            #[cfg(feature = "viz")]
            let drain = tap.worker(shard.worker);
            scope.spawn(move |_| {
                let loop_fn = if shard.hpcc_enabled {
                    classified_worker_loop::<true>
                } else {
                    classified_worker_loop::<false>
                };
                let outcome = catch_unwind(AssertUnwindSafe(|| {
                    loop_fn(
                        shard,
                        command_rx,
                        presence_ingress,
                        work_ingress,
                        return_ingress,
                        &worker_presence_routes,
                        &worker_work_routes,
                        &worker_return_routes,
                        worker_placement,
                        &worker_reply,
                        config,
                        #[cfg(feature = "viz")]
                        drain,
                    )
                }));
                if outcome.is_err() {
                    if config.fault_injection.is_some_and(|fault| {
                        fault.worker == worker && fault.kind == CpuFaultKind::Panic
                    }) {
                        let _ = worker_reply.send(OwnedWorkerReply::Failed {
                            error: ExecutionError::WorkerChannelDisconnected,
                        });
                    }
                    let _ = worker_reply.send(OwnedWorkerReply::Failed {
                        error: ExecutionError::WorkerPanicked { worker },
                    });
                }
            });
        }
        drop(reply_tx);
        #[rustfmt::skip]
        let result = run_owned_static_coordinator(
            image, config, run_end, minimum_lookahead_ns,
            &commands, &reply_rx,
            observation_mode, progress,
            #[cfg(feature = "viz")] tap,
        );
        drop(commands);
        match result {
            Ok(run) => Ok(run),
            Err(error) => Err(drain_owned_worker_errors(&reply_rx, error)),
        }
    })
    .map_err(|_| ExecutionError::WorkerChannelDisconnected)?
}

struct CpuLp<'image> {
    lp_slot: usize,
    node: NodeDescriptor,
    transitions: TransitionState<'image>,
    futures: FutureEvents,
    pinned_packets: BTreeSet<PayloadId>,
}

impl CpuLp<'_> {
    fn next_key(&self) -> Option<EventKey> {
        self.futures.peek_key()
    }

    fn estimated_work(&self, exclusive_horizon_ns: u128) -> Result<u64, ExecutionError> {
        u64::try_from(self.futures.count_below(exclusive_horizon_ns))
            .map_err(|_| ExecutionError::CounterOverflow(self.node.id))
    }
    /// Drains with fresh buffers: the classified and dynamic paths, and tests.
    fn drain<const HPCC: bool>(
        &mut self,
        exclusive_horizon_ns: u128,
        outbox_capacity: Option<usize>,
        fault: Option<CpuFaultInjection>,
        worker: usize,
        round: u64,
        #[cfg(feature = "viz")] tap: &mut impl crate::viz::Drain,
    ) -> Result<DrainOutput, ExecutionError> {
        let mut scratch = DrainScratch::default();
        #[rustfmt::skip]
        let work = self.drain_with::<HPCC>(
            &mut scratch, exclusive_horizon_ns, outbox_capacity,
            fault, worker, round,
            #[cfg(feature = "viz")] tap,
        )?;
        Ok((
            work,
            scratch.outbox,
            scratch.spray_choices,
            scratch.hpcc_outbound,
        ))
    }
    /// Drain below the horizon, leaving remote children in emission order in scratch.outbox.
    #[cfg_attr(feature = "viz", allow(clippy::too_many_arguments))]
    fn drain_with<const HPCC: bool>(
        &mut self,
        scratch: &mut DrainScratch,
        exclusive_horizon_ns: u128,
        outbox_capacity: Option<usize>,
        fault: Option<CpuFaultInjection>,
        worker: usize,
        round: u64,
        #[cfg(feature = "viz")] tap: &mut impl crate::viz::Drain,
    ) -> Result<LpRoundWork, ExecutionError> {
        if self.transitions.has_swift() {
            // Admission refuses Swift with spraying or HPCC.
            self.drain_with_mode::<false, false, true>(
                scratch,
                exclusive_horizon_ns,
                outbox_capacity,
                fault,
                worker,
                round,
                #[cfg(feature = "viz")]
                tap,
            )
        } else if self.transitions.has_spray() {
            self.drain_with_mode::<HPCC, true, false>(
                scratch,
                exclusive_horizon_ns,
                outbox_capacity,
                fault,
                worker,
                round,
                #[cfg(feature = "viz")]
                tap,
            )
        } else {
            self.drain_with_mode::<HPCC, false, false>(
                scratch,
                exclusive_horizon_ns,
                outbox_capacity,
                fault,
                worker,
                round,
                #[cfg(feature = "viz")]
                tap,
            )
        }
    }

    #[cfg_attr(feature = "viz", allow(clippy::too_many_arguments))]
    fn drain_with_mode<const HPCC: bool, const SPRAY: bool, const SWIFT: bool>(
        &mut self,
        scratch: &mut DrainScratch,
        exclusive_horizon_ns: u128,
        outbox_capacity: Option<usize>,
        fault: Option<CpuFaultInjection>,
        worker: usize,
        round: u64,
        #[cfg(feature = "viz")] tap: &mut impl crate::viz::Drain,
    ) -> Result<LpRoundWork, ExecutionError> {
        let DrainScratch {
            children,
            outbox,
            superseded,
            hpcc_outbound,
            spray_choices,
        } = scratch;
        children.clear();
        outbox.clear();
        superseded.clear();
        if HPCC {
            hpcc_outbound.clear();
        }
        if SPRAY {
            spray_choices.clear();
        }
        let mut events_processed = 0_u64;
        let mut same_time_continuations = 0_u64;
        let mut fallback_classified_pushes = 0_u64;
        let mut continuation = None;
        #[cfg(feature = "viz")]
        tap.open(self.node, exclusive_horizon_ns, &self.transitions);
        while continuation.is_some()
            || self
                .futures
                .peek_key()
                .is_some_and(|key| u128::from(key.time_ns) < exclusive_horizon_ns)
        {
            if let Some(fault) = fault {
                if fault.worker == worker
                    && fault.round == round
                    && events_processed == fault.after_events
                {
                    match fault.kind {
                        CpuFaultKind::Failure => {
                            return Err(ExecutionError::WorkerFailed { worker, round });
                        }
                        CpuFaultKind::Panic => panic!("injected CPU worker panic"),
                    }
                }
            }

            let event = if let Some(event) = continuation.take() {
                event
            } else {
                self.futures
                    .pop()?
                    .expect("peek_key established a pending event")
            };
            let preserved_packet = if self.pinned_packets.contains(&event.payload) {
                Some(self.transitions.packet_descriptor(event.payload)?)
            } else {
                None
            };
            #[cfg(not(feature = "viz"))]
            self.transitions.dispatch_inner::<HPCC, SPRAY, SWIFT>(
                event,
                children,
                if HPCC { Some(hpcc_outbound) } else { None },
            )?;
            #[cfg(feature = "viz")]
            tap.dispatch::<HPCC, SPRAY, SWIFT>(
                &mut self.transitions,
                self.node,
                event,
                children,
                if HPCC { Some(hpcc_outbound) } else { None },
            )?;
            if let Some(packet) = preserved_packet {
                self.transitions.install_packet(packet)?;
            }
            // Superseded timers target this host. Remove them before checking the next event key.
            self.transitions.take_superseded_timers(superseded);
            for timer in superseded.drain(..) {
                debug_assert_eq!(timer.target, self.node.id);
                self.futures.remove_superseded_timer(timer)?;
            }
            let direct_child = match children.as_slice() {
                [child]
                    if is_same_time_tx_ready_continuation(
                        event,
                        *child,
                        self.node.id,
                        self.futures.peek_key(),
                    ) =>
                {
                    Some(*child)
                }
                _ => None,
            };
            for child in children.drain(..) {
                if child.target == self.node.id {
                    #[cfg(feature = "viz")]
                    tap.child(&event, &child, &self.transitions);
                    if direct_child == Some(child) {
                        continuation = Some(child);
                        same_time_continuations = same_time_continuations.saturating_add(1);
                    } else {
                        self.futures.insert(child)?;
                        if event_fel_class(child.kind) == EventFelClass::FallbackHeap {
                            fallback_classified_pushes = fallback_classified_pushes
                                .checked_add(1)
                                .ok_or(ExecutionError::CounterOverflow(self.node.id))?;
                        }
                    }
                } else {
                    if outbox_capacity.is_some_and(|capacity| outbox.len() >= capacity) {
                        return Err(ExecutionError::OutboxCapacityExceeded {
                            node: self.node.id,
                            capacity: outbox_capacity.expect("capacity was checked"),
                        });
                    }
                    let packet = self.transitions.packet_descriptor(child.payload)?;
                    #[cfg(feature = "viz")]
                    tap.remote(event.kind, child.kind, &packet);
                    if SPRAY {
                        if let Some(value) = self.transitions.spray_packet_choice(child.payload) {
                            spray_choices.push((
                                child.target,
                                crate::SprayPacketChoice {
                                    payload: child.payload,
                                    value,
                                },
                            ));
                        }
                    }
                    #[rustfmt::skip]
                    outbox.push(RemoteEnvelope { event: child, packet });
                }
            }
            events_processed = events_processed
                .checked_add(1)
                .ok_or(ExecutionError::CounterOverflow(self.node.id))?;
        }
        #[cfg(feature = "viz")]
        tap.close(self.node, &self.transitions);
        if let Some(key) = self.futures.peek_key() {
            if u128::from(key.time_ns) < exclusive_horizon_ns {
                return Err(ExecutionError::EventBelowHorizonAfterDrain {
                    key,
                    exclusive_horizon_ns,
                });
            }
        }
        Ok(LpRoundWork {
            node: self.node.id,
            events_processed,
            same_time_continuations,
            fallback_classified_pushes,
        })
    }
}
/// One worker's drain buffers, reused for every LP it drains.
#[derive(Default)]
struct DrainScratch {
    children: Vec<Event>,
    outbox: Vec<RemoteEnvelope>,
    superseded: Vec<crate::scalar::SupersededTimer>,
    hpcc_outbound: Vec<OutboundHpccInt>,
    /// Sprayed packet choices for remote children in this LP drain (0-cap on static images).
    spray_choices: Vec<(NodeId, crate::SprayPacketChoice)>,
}

type DrainOutput = (
    LpRoundWork,
    Vec<RemoteEnvelope>,
    Vec<(NodeId, crate::SprayPacketChoice)>,
    Vec<OutboundHpccInt>,
);

#[derive(Clone, Copy)]
struct RemoteEnvelope {
    event: Event,
    packet: PacketDescriptor,
}

#[derive(Default)]
struct DynamicOwnerBatch {
    envelopes: Vec<RemoteEnvelope>,
    spray_choices: Vec<(NodeId, crate::SprayPacketChoice)>,
}

impl DynamicOwnerBatch {
    fn is_empty(&self) -> bool {
        self.envelopes.is_empty() && self.spray_choices.is_empty()
    }
}

struct ActiveLp<'image> {
    owner_worker: usize,
    owner_slot: usize,
    estimated_events: u64,
    lp: CpuLp<'image>,
}

struct ExecutedLp {
    work: LpRoundWork,
    estimated_events: u64,
    messages_exchanged: u64,
    timing: LpExecutionTiming,
    timing_sampled: bool,
}

struct ReturnedLp<'image> {
    owner_worker: usize,
    owner_slot: usize,
    lp: CpuLp<'image>,
}

#[derive(Clone)]
struct OwnerRoutes {
    remote: Sender<DynamicOwnerBatch>,
    hpcc: Option<Sender<Vec<OutboundHpccInt>>>,
}

struct OwnerIngress {
    remote: Receiver<DynamicOwnerBatch>,
    hpcc: Option<Receiver<Vec<OutboundHpccInt>>>,
}

#[derive(Clone)]
struct StaticOwnerRoute {
    remote: Sender<OwnerMessage>,
}

struct StaticOwnerIngress {
    remote: Receiver<OwnerMessage>,
}

/// What a static worker's owner inbox carries.
enum OwnerMessage {
    Batch(StaticOwnerBatch),
    /// An emptied batch handed back to the sender for reuse without a cross-thread free.
    Returned {
        owner: usize,
        buffer: Vec<RemoteEnvelope>,
    },
    /// HPCC INT prefixes for `round`, sent immediately ahead of that round's `Batch` only when
    /// non-empty, keeping `StaticOwnerBatch` and `OwnerMessage` at `main`'s exact byte sizes.
    Hpcc {
        round: u64,
        items: Vec<OutboundHpccInt>,
    },
    /// Sprayed images only: the choices of the packets in the sender's next batch. A channel
    /// keeps one sender's order, so the owner has them before it merges that batch. A separate
    /// message keeps the batch as small as on static images.
    #[allow(clippy::box_collection)]
    SprayChoices(Box<Vec<(NodeId, crate::SprayPacketChoice)>>),
}

struct StaticOwnerBatch {
    round: u64,
    /// The sending worker, to which the owner hands the emptied buffer back.
    source: usize,
    envelopes: Vec<RemoteEnvelope>,
}

#[derive(Clone, Copy)]
struct ClassifiedPresence {
    round: u64,
    source: usize,
    has_straggler: bool,
}

struct ClassifiedWorkBatch<'image> {
    round: u64,
    source: usize,
    items: Vec<ActiveLp<'image>>,
}

struct ClassifiedReturnBatch<'image> {
    round: u64,
    source: usize,
    states: Vec<ReturnedLp<'image>>,
    envelopes: Vec<RemoteEnvelope>,
    #[allow(clippy::box_collection)]
    hpcc_int: Option<Box<Vec<OutboundHpccInt>>>,
    spray_choices: Vec<(NodeId, crate::SprayPacketChoice)>,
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

    fn len(&self) -> u64 {
        self.words()
            .iter()
            .map(|word| u64::from(word.count_ones()))
            .sum()
    }

    /// Calls `visit` with every owner in the set, in ascending order.
    fn for_each(&self, mut visit: impl FnMut(usize)) {
        for (index, word) in self.words().iter().enumerate() {
            let mut rest = *word;
            while rest != 0 {
                visit(index * 64 + rest.trailing_zeros() as usize);
                rest &= rest - 1;
            }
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

    fn peek_min(
        &mut self,
        _heap_pops: &mut u64,
        physical_lp_probes: &mut u64,
    ) -> Option<FrontierEntry> {
        let entry = *self.heap.first()?;
        *physical_lp_probes = physical_lp_probes.saturating_add(1);
        Some(entry)
    }

    fn pop_before(
        &mut self,
        exclusive_horizon_ns: u128,
        heap_pops: &mut u64,
        physical_lp_probes: &mut u64,
    ) -> Option<FrontierEntry> {
        let entry = self.peek_min(heap_pops, physical_lp_probes)?;
        if u128::from(entry.time_ns) >= exclusive_horizon_ns {
            return None;
        }
        let popped = self.remove_at(0);
        *heap_pops = heap_pops.saturating_add(1);
        Some(popped)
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

struct WorkerShard<'image> {
    worker: usize,
    hpcc_enabled: bool,
    has_spray: bool,
    lps: Vec<Option<CpuLp<'image>>>,
    frontier: OwnerFrontierIndex,
    /// Merge scratch, one mark per owned LP: whether the batch being merged has touched it.
    merge_marks: Vec<bool>,
    /// Merge scratch: the owned LPs the batch being merged has touched, in first-touch order.
    merge_touched: Vec<usize>,
    /// Drain buffers, reused for every LP.
    drain_scratch: DrainScratch,
    /// This round's outbound envelopes, one buffer per owner (static path).
    outboxes: Vec<Vec<RemoteEnvelope>>,
    /// This round's outbound HPCC INT payloads, one buffer per owner (allocated only on HPCC).
    hpcc_outboxes: Vec<Vec<OutboundHpccInt>>,
    /// This round's outbound spray choices, allocated only on spray images (0-cap on static).
    spray_outboxes: Vec<Vec<(NodeId, crate::SprayPacketChoice)>>,
    /// Emptied buffers of batches this worker sent, handed back by each owner, at most two per
    /// owner (static path). Buffers move between workers only inside messages.
    returned_buffers: Vec<Vec<Vec<RemoteEnvelope>>>,
}

struct StaticPlacement {
    // Only for a wakeup owned outside its TCP sender's partition.
    remote_tcp_ready: Vec<(usize, usize, u64, PayloadId)>,
    workers: usize,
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

enum WorkerCommand<'image> {
    Extract {
        round: u64,
        exclusive_horizon_ns: u128,
    },
    Execute {
        round: u64,
        round_start: Instant,
        exclusive_horizon_ns: u128,
        class: WorkClass,
        first_dispatch_order: u64,
        items: Vec<ActiveLp<'image>>,
        outbox_capacity: Option<usize>,
        fault: Option<CpuFaultInjection>,
        workers: usize,
    },
    RestoreAndMerge {
        #[cfg(feature = "viz")]
        sample: bool,
        round: u64,
        exclusive_horizon_ns: u128,
        workers: usize,
        returned: Vec<ReturnedLp<'image>>,
    },
    Finish,
}

enum WorkerReply<'image> {
    Ready {
        worker: usize,
        minimum_ns: Option<u64>,
    },
    Active {
        worker: usize,
        round: u64,
        active: Vec<ActiveLp<'image>>,
        heap_pops: u64,
        physical_lp_probes: u64,
        busy_ns: u64,
    },
    ChunkStarted {
        worker: usize,
        round: u64,
        class: WorkClass,
    },
    ChunkComplete {
        worker: usize,
        round: u64,
        class: WorkClass,
        executed: Vec<ExecutedLp>,
        returned: Vec<ReturnedLp<'image>>,
        remote_by_owner: Vec<DynamicOwnerBatch>,
        #[allow(clippy::box_collection)]
        hpcc_by_owner: Option<Box<Vec<Vec<OutboundHpccInt>>>>,
        busy_ns: u64,
    },
    MergeComplete {
        worker: usize,
        round: u64,
        frontier_updates: u64,
        heap_pops: u64,
        physical_lp_probes: u64,
        minimum_ns: Option<u64>,
        busy_ns: u64,
    },
    Finished {
        worker: usize,
        lps: Vec<CpuLp<'image>>,
    },
    Failed {
        error: ExecutionError,
    },
}

#[derive(Clone, Copy)]
enum OwnedWorkerCommand {
    RunRound {
        #[cfg(feature = "viz")]
        sample: bool,
        exclusive_horizon_ns: u128,
        expected_inbound_batches: u64,
    },
    Finish {
        expected_inbound_batches: u64,
    },
}

enum OwnedWorkerReply<'image> {
    Ready {
        worker: usize,
        minimum_ns: Option<u64>,
    },
    /// Copied by the coordinator on every reply. See a_round_reply_fits_its_budget.
    RoundComplete {
        worker: usize,
        round: u64,
        executed: ExecutedLps,
        /// Owners this worker sent a remote batch to this round.
        outbound_owners: OwnerSet,
        /// The preceding round's batches this worker merged before this round's drain.
        inbound: InboundMergeMetrics,
        frontier_updates: u64,
        heap_pops: u64,
        physical_lp_probes: u64,
        /// Minimum pending or (unclassified) sent time. Across workers this yields the
        /// next frontier regardless of which owner currently holds each remote event.
        minimum_ns: Option<u64>,
        busy_ns: u64,
    },
    Finished {
        worker: usize,
        lps: Vec<CpuLp<'image>>,
        inbound: InboundMergeMetrics,
        /// Test hooks, in a partition: per round, the least pending time after the preceding
        /// round's batches merged (empty outside a partition and on the classified path).
        #[cfg(feature = "planner-test-hooks")]
        post_merge_minima: Vec<Option<u64>>,
    },
    Failed {
        error: ExecutionError,
    },
}

fn worker_loop<'image, const HPCC: bool>(
    mut shard: WorkerShard<'image>,
    commands: Receiver<WorkerCommand<'image>>,
    ingress: OwnerIngress,
    replies: &Sender<WorkerReply<'image>>,
    spin_before_park: u32,
    #[cfg(feature = "viz")] mut tap: impl crate::viz::Drain,
) {
    let mut initial_heap_pops = 0;
    let mut initial_physical_lp_probes = 0;
    let initial_minimum_ns = shard
        .frontier
        .peek_min(&mut initial_heap_pops, &mut initial_physical_lp_probes)
        .map(|entry| entry.time_ns);
    if replies
        .send(WorkerReply::Ready {
            worker: shard.worker,
            minimum_ns: initial_minimum_ns,
        })
        .is_err()
    {
        return;
    }
    while let Ok(command) = receive_spin_then_park(&commands, spin_before_park) {
        let result = match command {
            WorkerCommand::Extract {
                round,
                exclusive_horizon_ns,
            } => {
                let started = Instant::now();
                match shard.extract(exclusive_horizon_ns) {
                    Ok((active, heap_pops, physical_lp_probes)) => {
                        replies.send(WorkerReply::Active {
                            worker: shard.worker,
                            round,
                            active,
                            heap_pops,
                            physical_lp_probes,
                            busy_ns: elapsed_ns(started),
                        })
                    }
                    Err(error) => {
                        let _ = replies.send(WorkerReply::Failed { error });
                        return;
                    }
                }
            }
            #[rustfmt::skip]
            WorkerCommand::Execute {
                round, round_start, exclusive_horizon_ns,
                class, first_dispatch_order, items,
                outbox_capacity, fault,
                workers,
            } => {
                if replies
                    .send(WorkerReply::ChunkStarted {
                        worker: shard.worker,
                        round,
                        class,
                    })
                    .is_err()
                {
                    return;
                }
                let chunk_started = Instant::now();
                let mut executed = Vec::with_capacity(items.len());
                let mut returned = Vec::with_capacity(items.len());
                let mut remote_by_owner = (0..workers)
                    .map(|_| DynamicOwnerBatch::default())
                    .collect::<Vec<_>>();
                let mut hpcc_by_owner: Option<Box<Vec<Vec<OutboundHpccInt>>>> = None;
                for (offset, mut active) in items.into_iter().enumerate() {
                    let lp_started = Instant::now();
                    let started_after_ns =
                        duration_ns(lp_started.saturating_duration_since(round_start));
                    let drain = active.lp.drain::<HPCC>(
                        exclusive_horizon_ns,
                        outbox_capacity,
                        fault,
                        shard.worker,
                        round,
                        #[cfg(feature = "viz")]
                        &mut tap,
                    );
                    let (work, outbox, spray_choices, hpcc_outbox) = match drain {
                        Ok(result) => result,
                        Err(error) => {
                            let _ = replies.send(WorkerReply::Failed { error });
                            return;
                        }
                    };
                    let messages_exchanged = match u64::try_from(outbox.len()) {
                        Ok(count) => count,
                        Err(_) => {
                            let _ = replies.send(WorkerReply::Failed {
                                error: ExecutionError::CounterOverflow(active.lp.node.id),
                            });
                            return;
                        }
                    };
                    let timing = LpExecutionTiming {
                        node: active.lp.node.id,
                        worker: shard.worker,
                        class,
                        dispatch_order: first_dispatch_order.saturating_add(offset as u64),
                        started_after_ns,
                        busy_ns: elapsed_ns(lp_started),
                    };
                    let owner_worker = active.owner_worker;
                    returned.push(ReturnedLp {
                        owner_worker,
                        owner_slot: active.owner_slot,
                        lp: active.lp,
                    });
                    for envelope in outbox {
                        let Ok(target_slot) = usize::try_from(envelope.event.target.0) else {
                            let _ = replies.send(WorkerReply::Failed {
                                error: ExecutionError::UnknownNode(envelope.event.target),
                            });
                            return;
                        };
                        remote_by_owner[target_slot % workers]
                            .envelopes
                            .push(envelope);
                    }
                    for (target, choice) in spray_choices {
                        let Ok(target_slot) = usize::try_from(target.0) else {
                            let _ = replies.send(WorkerReply::Failed {
                                error: ExecutionError::UnknownNode(target),
                            });
                            return;
                        };
                        remote_by_owner[target_slot % workers]
                            .spray_choices
                            .push((target, choice));
                    }
                    if HPCC && !hpcc_outbox.is_empty() {
                        let owners = hpcc_by_owner
                            .get_or_insert_with(|| Box::new((0..workers).map(|_| Vec::new()).collect()));
                        for item in hpcc_outbox {
                            let Ok(target_slot) = usize::try_from(item.target.0) else {
                                let _ = replies.send(WorkerReply::Failed {
                                    error: ExecutionError::UnknownNode(item.target),
                                });
                                return;
                            };
                            owners[target_slot % workers].push(item);
                        }
                    }
                    executed.push(ExecutedLp {
                        work,
                        estimated_events: active.estimated_events,
                        messages_exchanged,
                        timing,
                        timing_sampled: true,
                    });
                }
                replies.send(WorkerReply::ChunkComplete {
                    worker: shard.worker,
                    round,
                    class,
                    executed,
                    returned,
                    remote_by_owner,
                    hpcc_by_owner,
                    busy_ns: elapsed_ns(chunk_started),
                })
            }
            #[rustfmt::skip]
            WorkerCommand::RestoreAndMerge {
                round, exclusive_horizon_ns, workers, returned,
                #[cfg(feature = "viz")] sample,
            } => {
                let started = Instant::now();
                match shard.restore_and_merge(&ingress, returned, exclusive_horizon_ns, workers) {
                    Ok((frontier_updates, heap_pops, physical_lp_probes, minimum_ns)) => {
                        #[cfg(feature = "viz")]
                        shard.respond(&mut tap, round, sample);
                        replies.send(WorkerReply::MergeComplete {
                            worker: shard.worker, round,
                            frontier_updates, heap_pops,
                            physical_lp_probes, minimum_ns, busy_ns: elapsed_ns(started),
                        })
                    }
                    Err(error) => {
                        let _ = replies.send(WorkerReply::Failed { error });
                        return;
                    }
                }
            }
            WorkerCommand::Finish => {
                #[cfg(feature = "viz")]
                shard.capture(&mut tap);
                let mut lps = Vec::with_capacity(shard.lps.len());
                for lp in shard.lps {
                    let Some(lp) = lp else {
                        let _ = replies.send(WorkerReply::Failed {
                            error: ExecutionError::WorkerFailed {
                                worker: shard.worker,
                                round: u64::MAX,
                            },
                        });
                        return;
                    };
                    lps.push(lp);
                }
                let _ = replies.send(WorkerReply::Finished {
                    worker: shard.worker,
                    lps,
                });
                return;
            }
        };
        if result.is_err() {
            return;
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn classified_worker_loop<'image, const HPCC: bool>(
    mut shard: WorkerShard<'image>,
    commands: Receiver<OwnedWorkerCommand>,
    presence_ingress: Receiver<ClassifiedPresence>,
    work_ingress: Receiver<ClassifiedWorkBatch<'image>>,
    return_ingress: Receiver<ClassifiedReturnBatch<'image>>,
    presence_routes: &[Sender<ClassifiedPresence>],
    work_routes: &[Sender<ClassifiedWorkBatch<'image>>],
    return_routes: &[Sender<ClassifiedReturnBatch<'image>>],
    placement: &StaticPlacement,
    replies: &Sender<OwnedWorkerReply<'image>>,
    config: CpuConfig,
    #[cfg(feature = "viz")] mut tap: impl crate::viz::Drain,
) {
    let mut setup_heap_pops = 0;
    let mut setup_physical_lp_probes = 0;
    let minimum_ns = shard
        .frontier
        .peek_min(&mut setup_heap_pops, &mut setup_physical_lp_probes)
        .map(|entry| entry.time_ns);
    if replies
        .send(OwnedWorkerReply::Ready {
            worker: shard.worker,
            minimum_ns,
        })
        .is_err()
    {
        return;
    }
    let threshold = config
        .straggler_threshold_events
        .expect("classified worker requires a threshold");
    let mut round = 0_u64;
    while let Ok(command) = receive_spin_then_park(&commands, config.spin_before_park) {
        match command {
            OwnedWorkerCommand::RunRound {
                exclusive_horizon_ns,
                #[cfg(feature = "viz")]
                sample,
                ..
            } => {
                let started = Instant::now();
                let (active, extract_heap_pops, extract_physical_lp_probes) =
                    match shard.extract(exclusive_horizon_ns) {
                        Ok(result) => result,
                        Err(error) => {
                            let _ = replies.send(OwnedWorkerReply::Failed { error });
                            return;
                        }
                    };
                let has_straggler = active.iter().any(|item| item.estimated_events > threshold);
                for route in presence_routes {
                    #[rustfmt::skip]
                    if route.send(ClassifiedPresence {
                        round,
                        source: shard.worker,
                        has_straggler,
                    }).is_err() {
                        let _ = replies.send(OwnedWorkerReply::Failed {
                            error: ExecutionError::WorkerChannelDisconnected,
                        });
                        return;
                    };
                }
                let mut presence_seen = vec![false; config.workers];
                let mut round_has_straggler = false;
                for _ in 0..config.workers {
                    let presence = match receive_classified_or_abort(&presence_ingress, &commands) {
                        Ok(presence) => presence,
                        Err(error) => {
                            let _ = replies.send(OwnedWorkerReply::Failed { error });
                            return;
                        }
                    };
                    if presence.round != round
                        || presence.source >= config.workers
                        || presence_seen[presence.source]
                    {
                        let _ = replies.send(OwnedWorkerReply::Failed {
                            error: ExecutionError::WorkerChannelDisconnected,
                        });
                        return;
                    }
                    presence_seen[presence.source] = true;
                    round_has_straggler |= presence.has_straggler;
                }

                let dedicated_count = if round_has_straggler {
                    config
                        .dedicated_straggler_workers
                        .min(config.workers.saturating_sub(1).max(1))
                } else {
                    0
                };
                let bulk_worker_count = config.workers.saturating_sub(dedicated_count);
                let mut work_by_worker = (0..config.workers)
                    .map(|_| Vec::new())
                    .collect::<Vec<Vec<ActiveLp<'image>>>>();
                for item in active {
                    let is_straggler = item.estimated_events > threshold;
                    let worker = if config.workers == 1 {
                        0
                    } else if is_straggler {
                        usize::try_from(item.lp.node.id.0)
                            .unwrap_or(0)
                            .wrapping_rem(dedicated_count)
                    } else if dedicated_count == 0 || item.owner_worker >= dedicated_count {
                        item.owner_worker
                    } else {
                        dedicated_count
                            + usize::try_from(item.lp.node.id.0)
                                .unwrap_or(0)
                                .wrapping_rem(bulk_worker_count)
                    };
                    work_by_worker[worker].push(item);
                }
                for (target, items) in work_by_worker.into_iter().enumerate() {
                    if work_routes[target]
                        .send(ClassifiedWorkBatch {
                            round,
                            source: shard.worker,
                            items,
                        })
                        .is_err()
                    {
                        let _ = replies.send(OwnedWorkerReply::Failed {
                            error: ExecutionError::WorkerChannelDisconnected,
                        });
                        return;
                    }
                }
                let mut assigned = Vec::new();
                let mut work_seen = vec![false; config.workers];
                for _ in 0..config.workers {
                    let mut batch = match receive_classified_or_abort(&work_ingress, &commands) {
                        Ok(batch) => batch,
                        Err(error) => {
                            let _ = replies.send(OwnedWorkerReply::Failed { error });
                            return;
                        }
                    };
                    if batch.round != round
                        || batch.source >= config.workers
                        || work_seen[batch.source]
                    {
                        let _ = replies.send(OwnedWorkerReply::Failed {
                            error: ExecutionError::WorkerChannelDisconnected,
                        });
                        return;
                    }
                    work_seen[batch.source] = true;
                    assigned.append(&mut batch.items);
                }
                radix_order_lpt(&mut assigned);
                let mut executed = ExecutedLps::new(config.round_records);
                let mut returned_by_owner = (0..config.workers)
                    .map(|_| Vec::new())
                    .collect::<Vec<Vec<ReturnedLp<'image>>>>();
                let mut remote_by_owner = (0..config.workers)
                    .map(|_| Vec::new())
                    .collect::<Vec<Vec<RemoteEnvelope>>>();
                let mut hpcc_by_owner: Vec<Vec<OutboundHpccInt>> = Vec::new();
                let mut spray_by_owner = (0..config.workers)
                    .map(|_| Vec::new())
                    .collect::<Vec<Vec<(NodeId, crate::SprayPacketChoice)>>>();
                let mut outbound_owners = OwnerSet::new(config.workers);
                for (dispatch_order, mut active) in assigned.into_iter().enumerate() {
                    let lp_started = Instant::now();
                    let started_after_ns =
                        duration_ns(lp_started.saturating_duration_since(started));
                    let (work, outbox, spray_choices, hpcc_outbox) = match active.lp.drain::<HPCC>(
                        exclusive_horizon_ns,
                        config.max_outbox_events_per_lp,
                        config.fault_injection,
                        shard.worker,
                        round,
                        #[cfg(feature = "viz")]
                        &mut tap,
                    ) {
                        Ok(result) => result,
                        Err(error) => {
                            let _ = replies.send(OwnedWorkerReply::Failed { error });
                            return;
                        }
                    };
                    let messages_exchanged = match u64::try_from(outbox.len()) {
                        Ok(count) => count,
                        Err(_) => {
                            let _ = replies.send(OwnedWorkerReply::Failed {
                                error: ExecutionError::CounterOverflow(active.lp.node.id),
                            });
                            return;
                        }
                    };
                    for envelope in outbox {
                        let target_slot = match usize::try_from(envelope.event.target.0) {
                            Ok(slot) => slot,
                            Err(_) => {
                                let _ = replies.send(OwnedWorkerReply::Failed {
                                    error: ExecutionError::UnknownNode(envelope.event.target),
                                });
                                return;
                            }
                        };
                        let Some((owner, _)) = placement.locate(target_slot) else {
                            let _ = replies.send(OwnedWorkerReply::Failed {
                                error: ExecutionError::UnknownNode(envelope.event.target),
                            });
                            return;
                        };
                        remote_by_owner[owner].push(envelope);
                    }
                    if HPCC && !hpcc_outbox.is_empty() {
                        if hpcc_by_owner.is_empty() {
                            hpcc_by_owner.resize_with(config.workers, Vec::new);
                        }
                        for item in hpcc_outbox {
                            let target_slot = match usize::try_from(item.target.0) {
                                Ok(slot) => slot,
                                Err(_) => {
                                    let _ = replies.send(OwnedWorkerReply::Failed {
                                        error: ExecutionError::UnknownNode(item.target),
                                    });
                                    return;
                                }
                            };
                            let Some((owner, _)) = placement.locate(target_slot) else {
                                let _ = replies.send(OwnedWorkerReply::Failed {
                                    error: ExecutionError::UnknownNode(item.target),
                                });
                                return;
                            };
                            hpcc_by_owner[owner].push(item);
                        }
                    }
                    for (target, choice) in spray_choices {
                        let target_slot = match usize::try_from(target.0) {
                            Ok(slot) => slot,
                            Err(_) => {
                                let _ = replies.send(OwnedWorkerReply::Failed {
                                    error: ExecutionError::UnknownNode(target),
                                });
                                return;
                            }
                        };
                        let Some((owner, _)) = placement.locate(target_slot) else {
                            let _ = replies.send(OwnedWorkerReply::Failed {
                                error: ExecutionError::UnknownNode(target),
                            });
                            return;
                        };
                        spray_by_owner[owner].push((target, choice));
                    }
                    let node = active.lp.node.id;
                    let class = if active.estimated_events > threshold {
                        WorkClass::Straggler
                    } else {
                        WorkClass::Bulk
                    };
                    returned_by_owner[active.owner_worker].push(ReturnedLp {
                        owner_worker: active.owner_worker,
                        owner_slot: active.owner_slot,
                        lp: active.lp,
                    });
                    if let Err(error) = executed.record(ExecutedLp {
                        work,
                        estimated_events: active.estimated_events,
                        messages_exchanged,
                        timing: LpExecutionTiming {
                            node,
                            worker: shard.worker,
                            class,
                            dispatch_order: dispatch_order as u64,
                            started_after_ns,
                            busy_ns: elapsed_ns(lp_started),
                        },
                        timing_sampled: true,
                    }) {
                        let _ = replies.send(OwnedWorkerReply::Failed { error });
                        return;
                    }
                }
                for owner in 0..config.workers {
                    if !remote_by_owner[owner].is_empty() {
                        outbound_owners.insert(owner);
                    }
                    let hpcc_int = if HPCC {
                        hpcc_by_owner
                            .get_mut(owner)
                            .filter(|v| !v.is_empty())
                            .map(|v| Box::new(std::mem::take(v)))
                    } else {
                        None
                    };
                    if return_routes[owner]
                        .send(ClassifiedReturnBatch {
                            round,
                            source: shard.worker,
                            states: std::mem::take(&mut returned_by_owner[owner]),
                            envelopes: std::mem::take(&mut remote_by_owner[owner]),
                            hpcc_int,
                            spray_choices: std::mem::take(&mut spray_by_owner[owner]),
                        })
                        .is_err()
                    {
                        let _ = replies.send(OwnedWorkerReply::Failed {
                            error: ExecutionError::WorkerChannelDisconnected,
                        });
                        return;
                    }
                }

                let mut returned = Vec::new();
                let mut inbox = Vec::new();
                let mut hpcc_inbox = Vec::new();
                let mut spray_inbox = Vec::new();
                let mut return_seen = vec![false; config.workers];
                for _ in 0..config.workers {
                    let mut batch = match receive_classified_or_abort(&return_ingress, &commands) {
                        Ok(batch) => batch,
                        Err(error) => {
                            let _ = replies.send(OwnedWorkerReply::Failed { error });
                            return;
                        }
                    };
                    if batch.round != round
                        || batch.source >= config.workers
                        || return_seen[batch.source]
                    {
                        let _ = replies.send(OwnedWorkerReply::Failed {
                            error: ExecutionError::WorkerChannelDisconnected,
                        });
                        return;
                    }
                    return_seen[batch.source] = true;
                    returned.append(&mut batch.states);
                    inbox.append(&mut batch.envelopes);
                    if HPCC {
                        if let Some(mut items) = batch.hpcc_int {
                            hpcc_inbox.append(&mut items);
                        }
                    }
                    spray_inbox.append(&mut batch.spray_choices);
                }
                let (frontier_updates, heap_pops, physical_lp_probes, minimum_ns) = match shard
                    .restore_classified_round(
                        returned,
                        inbox,
                        hpcc_inbox,
                        spray_inbox,
                        exclusive_horizon_ns,
                        placement,
                    ) {
                    Ok(result) => result,
                    Err(error) => {
                        let _ = replies.send(OwnedWorkerReply::Failed { error });
                        return;
                    }
                };
                #[cfg(feature = "viz")]
                shard.respond(&mut tap, round, sample);
                if replies
                    .send(OwnedWorkerReply::RoundComplete {
                        worker: shard.worker,
                        round,
                        executed,
                        outbound_owners,
                        inbound: InboundMergeMetrics::default(),
                        frontier_updates,
                        heap_pops: heap_pops.saturating_add(extract_heap_pops),
                        physical_lp_probes: physical_lp_probes
                            .saturating_add(extract_physical_lp_probes),
                        minimum_ns,
                        busy_ns: elapsed_ns(started),
                    })
                    .is_err()
                {
                    return;
                }
                round = match round.checked_add(1) {
                    Some(round) => round,
                    None => {
                        let _ = replies.send(OwnedWorkerReply::Failed {
                            error: ExecutionError::CounterOverflow(NodeId(0)),
                        });
                        return;
                    }
                };
            }
            OwnedWorkerCommand::Finish { .. } => {
                #[cfg(feature = "viz")]
                shard.capture(&mut tap);
                let worker = shard.worker;
                let lps = match shard.into_lps() {
                    Ok(lps) => lps,
                    Err(error) => {
                        let _ = replies.send(OwnedWorkerReply::Failed { error });
                        return;
                    }
                };
                let _ = replies.send(OwnedWorkerReply::Finished {
                    worker,
                    lps,
                    inbound: InboundMergeMetrics::default(),
                    #[cfg(feature = "planner-test-hooks")]
                    post_merge_minima: Vec::new(),
                });
                return;
            }
        }
    }
}

fn receive_classified_or_abort<T>(
    receiver: &Receiver<T>,
    commands: &Receiver<OwnedWorkerCommand>,
) -> Result<T, ExecutionError> {
    let mut select = Select::new();
    let batch_index = select.recv(receiver);
    let command_index = select.recv(commands);
    let selected = select.select();
    if selected.index() == batch_index {
        return selected
            .recv(receiver)
            .map_err(|_| ExecutionError::WorkerChannelDisconnected);
    }
    debug_assert_eq!(selected.index(), command_index);
    let _ = selected.recv(commands);
    Err(ExecutionError::WorkerChannelDisconnected)
}

#[allow(clippy::too_many_arguments)]
fn owned_worker_loop<'image, const HPCC: bool, const SPRAY: bool>(
    mut shard: WorkerShard<'image>,
    commands: Receiver<OwnedWorkerCommand>,
    ingress: StaticOwnerIngress,
    routes: &[StaticOwnerRoute],
    placement: &StaticPlacement,
    replies: &Sender<OwnedWorkerReply<'image>>,
    config: CpuConfig,
    observation_mode: ObservationMode,
    #[cfg(feature = "viz")] mut tap: impl crate::viz::Drain,
) {
    let mut setup_heap_pops = 0;
    let mut setup_physical_lp_probes = 0;
    let minimum_ns = shard
        .frontier
        .peek_min(&mut setup_heap_pops, &mut setup_physical_lp_probes)
        .map(|entry| entry.time_ns);
    #[rustfmt::skip]
    if replies.send(OwnedWorkerReply::Ready { worker: shard.worker, minimum_ns })
        .is_err() {
        return;
    };

    let mut round = 0_u64;
    let mut completed_round = None;
    let mut pending_batches = VecDeque::new();
    let mut pending_hpcc = Vec::new();
    #[cfg(feature = "planner-test-hooks")]
    let partitioned = placement.workers > config.workers;
    #[cfg(feature = "planner-test-hooks")]
    let mut post_merge_minima = Vec::new();
    loop {
        let (command, inbound) = match receive_owned_command_and_merge::<HPCC>(
            &mut shard,
            &commands,
            &ingress,
            routes,
            &mut pending_batches,
            &mut pending_hpcc,
            completed_round,
            placement,
            config.spin_before_park,
        ) {
            Ok(next) => next,
            Err(error) => {
                let _ = replies.send(OwnedWorkerReply::Failed { error });
                return;
            }
        };
        match command {
            OwnedWorkerCommand::RunRound {
                exclusive_horizon_ns,
                #[cfg(feature = "viz")]
                sample,
                ..
            } => {
                // Read the post-import minimum without changing frontier counters.
                #[cfg(feature = "planner-test-hooks")]
                if partitioned {
                    post_merge_minima.push(shard.frontier.heap.first().map(|entry| entry.time_ns));
                }
                #[cfg(feature = "viz")]
                tap.root(shard.frontier.heap.first().map(|entry| entry.time_ns));
                let started = Instant::now();
                let measure_lp_wall = observation_mode == ObservationMode::Full
                    || round.is_multiple_of(WALL_CLOCK_SAMPLE_ROUNDS);
                #[rustfmt::skip]
                let drain = shard.drain_owned_round::<HPCC, SPRAY>(
                    exclusive_horizon_ns, config.max_outbox_events_per_lp,
                    config.fault_injection, round,
                    placement,
                    config.straggler_threshold_events,
                    measure_lp_wall,
                    config.round_records,
                    #[cfg(feature = "viz")] &mut tap,
                );
                let OwnedRoundDrain {
                    executed,
                    frontier_updates,
                    heap_pops,
                    physical_lp_probes,
                    minimum_ns,
                } = match drain {
                    Ok(result) => result,
                    Err(error) => {
                        let _ = replies.send(OwnedWorkerReply::Failed { error });
                        return;
                    }
                };
                // Workers and (in a partition) the runner that exports to the other ranks.
                let mut outbound_owners = OwnerSet::new(placement.workers);
                let mut next_minimum_ns = minimum_ns;
                for (owner, route) in routes.iter().enumerate() {
                    if shard.outboxes[owner].is_empty() {
                        continue;
                    }
                    // Send this round's buffer, and keep the one the owner returned last; while
                    // the owner has returned none, one allocation sized like this batch.
                    let next = match shard.returned_buffers[owner].pop() {
                        Some(buffer) => buffer,
                        None => {
                            #[cfg(feature = "planner-test-hooks")]
                            count_batch_buffer(0);
                            Vec::with_capacity(shard.outboxes[owner].len())
                        }
                    };
                    let envelopes = std::mem::replace(&mut shard.outboxes[owner], next);
                    if SPRAY && !shard.spray_outboxes[owner].is_empty() {
                        let choices = std::mem::take(&mut shard.spray_outboxes[owner]);
                        // A closed channel also fails the send of the batch below.
                        let _ = route
                            .remote
                            .send(OwnerMessage::SprayChoices(Box::new(choices)));
                    }
                    outbound_owners.insert(owner);
                    next_minimum_ns = envelopes
                        .iter()
                        .map(|envelope| envelope.event.key.time_ns)
                        .chain(next_minimum_ns)
                        .min();
                    if HPCC {
                        if let Some(items) = shard
                            .hpcc_outboxes
                            .get_mut(owner)
                            .filter(|items| !items.is_empty())
                            .map(std::mem::take)
                        {
                            if route
                                .remote
                                .send(OwnerMessage::Hpcc { round, items })
                                .is_err()
                            {
                                let _ = replies.send(OwnedWorkerReply::Failed {
                                    error: ExecutionError::WorkerChannelDisconnected,
                                });
                                return;
                            }
                        }
                    }
                    if route
                        .remote
                        .send(OwnerMessage::Batch(StaticOwnerBatch {
                            round,
                            source: shard.worker,
                            envelopes,
                        }))
                        .is_err()
                    {
                        let _ = replies.send(OwnedWorkerReply::Failed {
                            error: ExecutionError::WorkerChannelDisconnected,
                        });
                        return;
                    }
                }
                #[cfg(feature = "viz")]
                shard.respond(&mut tap, round, sample);
                #[rustfmt::skip]
                if replies.send(OwnedWorkerReply::RoundComplete {
                    worker: shard.worker,
                    round,
                    executed,
                    outbound_owners,
                    inbound,
                    frontier_updates,
                    heap_pops,
                    physical_lp_probes,
                    minimum_ns: next_minimum_ns,
                    busy_ns: elapsed_ns(started),
                }).is_err() {
                    return;
                };
                completed_round = Some((round, exclusive_horizon_ns));
                round = match round.checked_add(1) {
                    Some(round) => round,
                    None => {
                        let _ = replies.send(OwnedWorkerReply::Failed {
                            error: ExecutionError::CounterOverflow(NodeId(0)),
                        });
                        return;
                    }
                };
            }
            OwnedWorkerCommand::Finish { .. } => {
                #[cfg(feature = "viz")]
                shard.capture(&mut tap);
                let worker = shard.worker;
                let mut lps = match shard.into_lps() {
                    Ok(lps) => lps,
                    Err(error) => {
                        let _ = replies.send(OwnedWorkerReply::Failed { error });
                        return;
                    }
                };
                // Imported wakeups cannot be cancelled. Every worker passed
                // the same final horizon, including those with no local event.
                let horizon = completed_round.map_or(0, |(_, end)| end);
                for &(owner, slot, time, token) in &placement.remote_tcp_ready {
                    if owner == worker && u128::from(time) >= horizon {
                        lps[slot].pinned_packets.insert(token);
                    }
                }
                let _ = replies.send(OwnedWorkerReply::Finished {
                    worker,
                    lps,
                    inbound,
                    #[cfg(feature = "planner-test-hooks")]
                    post_merge_minima,
                });
                return;
            }
        }
    }
}

/// What a worker's merges of inbound owner batches did. A merge pops no frontier entry, so it has
/// no heap-pop count.
#[derive(Clone, Copy, Default)]
struct InboundMergeMetrics {
    frontier_updates: u64,
    physical_lp_probes: u64,
    busy_ns: u64,
    batches: u64,
    early_batches: u64,
    early_busy_ns: u64,
}

struct OwnedRoundDrain {
    executed: ExecutedLps,
    frontier_updates: u64,
    heap_pops: u64,
    physical_lp_probes: u64,
    minimum_ns: Option<u64>,
}
// The static and the sprayed worker loop both call this once per round.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn receive_owned_command_and_merge<const HPCC: bool>(
    shard: &mut WorkerShard<'_>,
    commands: &Receiver<OwnedWorkerCommand>,
    ingress: &StaticOwnerIngress,
    routes: &[StaticOwnerRoute],
    pending_batches: &mut VecDeque<StaticOwnerBatch>,
    pending_hpcc: &mut Vec<(u64, Vec<OutboundHpccInt>)>,
    completed_round: Option<(u64, u128)>,
    placement: &StaticPlacement,
    spin_before_park: u32,
) -> Result<(OwnedWorkerCommand, InboundMergeMetrics), ExecutionError> {
    let Some((completed_round, remote_floor_ns)) = completed_round else {
        let command = receive_spin_then_park(commands, spin_before_park)
            .map_err(|_| ExecutionError::WorkerChannelDisconnected)?;
        if expected_inbound_batches(command) != 0 {
            return Err(ExecutionError::WorkerChannelDisconnected);
        }
        return Ok((command, InboundMergeMetrics::default()));
    };

    let mut command = None;
    let mut metrics = InboundMergeMetrics::default();
    if HPCC && !pending_hpcc.is_empty() {
        let mut idx = 0;
        while idx < pending_hpcc.len() {
            if pending_hpcc[idx].0 == completed_round {
                let (_, mut items) = pending_hpcc.swap_remove(idx);
                shard.merge_hpcc_int(&mut items, &|global_slot| placement.locate(global_slot))?;
            } else {
                idx += 1;
            }
        }
    }
    let pending_count = pending_batches.len();
    for _ in 0..pending_count {
        let batch = pending_batches
            .pop_front()
            .expect("pending batch count was captured");
        if batch.round == completed_round {
            merge_static_owner_batch(
                shard,
                batch,
                remote_floor_ns,
                placement,
                true,
                &mut metrics,
                routes,
            )?;
        } else {
            pending_batches.push_back(batch);
        }
    }
    let inbox = OwnerInbox {
        completed_round,
        remote_floor_ns,
        placement,
        routes,
    };
    // Everything already queued first, so a buffer handed back before this wait is kept now.
    while let Ok(message) = ingress.remote.try_recv() {
        inbox.take::<HPCC>(
            shard,
            message,
            true,
            &mut metrics,
            pending_batches,
            pending_hpcc,
        )?;
    }

    for _ in 0..spin_before_park {
        while let Ok(message) = ingress.remote.try_recv() {
            inbox.take::<HPCC>(
                shard,
                message,
                command.is_none(),
                &mut metrics,
                pending_batches,
                pending_hpcc,
            )?;
        }
        if command.is_none() {
            match commands.try_recv() {
                Ok(next) => command = Some(next),
                Err(TryRecvError::Empty) => {}
                Err(TryRecvError::Disconnected) => {
                    return Err(ExecutionError::WorkerChannelDisconnected);
                }
            }
        }
        if command.is_some_and(|next| metrics.batches == expected_inbound_batches(next)) {
            return Ok((command.expect("command presence was established"), metrics));
        }
        if command.is_some_and(|next| metrics.batches > expected_inbound_batches(next)) {
            return Err(ExecutionError::WorkerChannelDisconnected);
        }
        spin_loop();
    }

    loop {
        if let Some(next) = command {
            let expected = expected_inbound_batches(next);
            if metrics.batches == expected {
                return Ok((next, metrics));
            }
            if metrics.batches > expected {
                return Err(ExecutionError::WorkerChannelDisconnected);
            }
        }

        let mut select = Select::new();
        let command_index = select.recv(commands);
        let ingress_index = select.recv(&ingress.remote);
        let selected = select.select();
        if selected.index() == command_index {
            let next = selected
                .recv(commands)
                .map_err(|_| ExecutionError::WorkerChannelDisconnected)?;
            if command.replace(next).is_some() {
                return Err(ExecutionError::WorkerChannelDisconnected);
            }
        } else if selected.index() == ingress_index {
            let message = selected
                .recv(&ingress.remote)
                .map_err(|_| ExecutionError::WorkerChannelDisconnected)?;
            inbox.take::<HPCC>(
                shard,
                message,
                command.is_none(),
                &mut metrics,
                pending_batches,
                pending_hpcc,
            )?;
        } else {
            unreachable!("the static wait selects only command and owner-inbox channels");
        }
    }
}

/// A static worker's view of its owner inbox while it waits for the next command.
struct OwnerInbox<'wait> {
    completed_round: u64,
    remote_floor_ns: u128,
    placement: &'wait StaticPlacement,
    routes: &'wait [StaticOwnerRoute],
}

impl OwnerInbox<'_> {
    /// Merge completed batches, hold future ones, and save returned buffers for reuse.
    fn take<const HPCC: bool>(
        &self,
        shard: &mut WorkerShard<'_>,
        message: OwnerMessage,
        early: bool,
        metrics: &mut InboundMergeMetrics,
        pending_batches: &mut VecDeque<StaticOwnerBatch>,
        pending_hpcc: &mut Vec<(u64, Vec<OutboundHpccInt>)>,
    ) -> Result<(), ExecutionError> {
        match message {
            OwnerMessage::Returned { owner, buffer } => {
                shard.keep_returned(owner, buffer);
                Ok(())
            }
            OwnerMessage::SprayChoices(choices) => {
                shard.merge_spray_choices(&choices, |slot| self.placement.locate(slot))
            }
            OwnerMessage::Batch(batch) if batch.round == self.completed_round => {
                merge_static_owner_batch(
                    shard,
                    batch,
                    self.remote_floor_ns,
                    self.placement,
                    early,
                    metrics,
                    self.routes,
                )
            }
            OwnerMessage::Batch(batch) if batch.round == self.completed_round.saturating_add(1) => {
                pending_batches.push_back(batch);
                Ok(())
            }
            OwnerMessage::Batch(_) => Err(ExecutionError::WorkerChannelDisconnected),
            OwnerMessage::Hpcc { round, mut items } if HPCC && round == self.completed_round => {
                shard.merge_hpcc_int(&mut items, &|global_slot| {
                    self.placement.locate(global_slot)
                })
            }
            OwnerMessage::Hpcc { round, items }
                if HPCC && round == self.completed_round.saturating_add(1) =>
            {
                pending_hpcc.push((round, items));
                Ok(())
            }
            OwnerMessage::Hpcc { .. } => Err(ExecutionError::WorkerChannelDisconnected),
        }
    }
}

fn expected_inbound_batches(command: OwnedWorkerCommand) -> u64 {
    match command {
        OwnedWorkerCommand::RunRound {
            expected_inbound_batches,
            ..
        }
        | OwnedWorkerCommand::Finish {
            expected_inbound_batches,
        } => expected_inbound_batches,
    }
}

fn merge_static_owner_batch(
    shard: &mut WorkerShard<'_>,
    batch: StaticOwnerBatch,
    remote_floor_ns: u128,
    placement: &StaticPlacement,
    early: bool,
    metrics: &mut InboundMergeMetrics,
    routes: &[StaticOwnerRoute],
) -> Result<(), ExecutionError> {
    let started = Instant::now();
    let StaticOwnerBatch {
        source,
        mut envelopes,
        ..
    } = batch;
    // The merge leaves the batch empty; its buffer is sized by the batch it carried.
    let carried = envelopes.len();
    let (frontier_updates, heap_pops, physical_lp_probes) =
        shard.merge_static_remote(&mut envelopes, None, remote_floor_ns, placement)?;
    shard.give_back(source, envelopes, carried, routes);
    debug_assert_eq!(heap_pops, 0, "a merge pops no frontier entry");
    metrics.frontier_updates = metrics.frontier_updates.saturating_add(frontier_updates);
    metrics.physical_lp_probes = metrics
        .physical_lp_probes
        .saturating_add(physical_lp_probes);
    let busy_ns = elapsed_ns(started);
    metrics.busy_ns = metrics.busy_ns.saturating_add(busy_ns);
    metrics.batches = metrics
        .batches
        .checked_add(1)
        .ok_or(ExecutionError::CounterOverflow(NodeId(0)))?;
    if early {
        metrics.early_batches = metrics
            .early_batches
            .checked_add(1)
            .ok_or(ExecutionError::CounterOverflow(NodeId(0)))?;
        metrics.early_busy_ns = metrics.early_busy_ns.saturating_add(busy_ns);
    }
    Ok(())
}

struct WorkChunk<'image> {
    class: WorkClass,
    items: Vec<ActiveLp<'image>>,
}

struct RoundAssignment<'image> {
    partition: WorkPartition,
    straggler_chunks: VecDeque<WorkChunk<'image>>,
    bulk_chunks: VecDeque<WorkChunk<'image>>,
    dedicated_workers: Vec<usize>,
    bulk_workers: Vec<usize>,
}

struct RoundExecution<'image> {
    executed: Vec<ExecutedLp>,
    returned_by_owner: Vec<Vec<ReturnedLp<'image>>>,
    remote_by_source_and_owner: Vec<Vec<DynamicOwnerBatch>>,
    hpcc_by_source_and_owner: Vec<Vec<Vec<OutboundHpccInt>>>,
}

impl RoundExecution<'_> {
    fn new(workers: usize) -> Self {
        Self {
            executed: Vec::new(),
            returned_by_owner: (0..workers).map(|_| Vec::new()).collect(),
            remote_by_source_and_owner: (0..workers)
                .map(|_| (0..workers).map(|_| DynamicOwnerBatch::default()).collect())
                .collect(),
            hpcc_by_source_and_owner: Vec::new(),
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn run_coordinator<'image>(
    image: &'image SimulationImage,
    config: CpuConfig,
    run_end: u128,
    minimum_lookahead_ns: Option<u64>,
    commands: &[Sender<WorkerCommand<'image>>],
    replies: &Receiver<WorkerReply<'image>>,
    routes: &[OwnerRoutes],
    observation_mode: ObservationMode,
    mut progress: Option<RoundProgress<'_>>,
    #[cfg(feature = "viz")] mut tap: impl crate::viz::Collect,
) -> Result<CollectedCpuRun, ExecutionError> {
    let mut previous_horizon = None;
    let mut metrics = CpuMetricsCollector::new(config.round_records);
    let mut round_number = 0_u64;
    let mut minima = vec![None; config.workers];
    for _ in 0..config.workers {
        match receive_reply(replies)? {
            WorkerReply::Ready { worker, minimum_ns } => minima[worker] = minimum_ns,
            WorkerReply::Failed { error } => return Err(error),
            _ => return Err(ExecutionError::WorkerChannelDisconnected),
        }
    }

    loop {
        let round_start = Instant::now();
        let mut worker_busy_ns = vec![0_u64; config.workers];
        let mut frontier_heap_pops = 0_u64;
        let mut physical_lp_probes = 0_u64;
        let Some(frontier_ns) = minima.iter().copied().flatten().min() else {
            break;
        };
        if u128::from(frontier_ns) >= run_end {
            break;
        }
        let lookahead_end = minimum_lookahead_ns.map_or(TIME_AFTER_U64_MAX, |delay| {
            (u128::from(frontier_ns) + u128::from(delay)).min(TIME_AFTER_U64_MAX)
        });
        let exclusive_horizon_ns = run_end.min(lookahead_end);
        let horizon_advance_ns = exclusive_horizon_ns
            .saturating_sub(previous_horizon.unwrap_or(u128::from(frontier_ns)));

        for command in commands {
            send_command(
                command,
                WorkerCommand::Extract {
                    round: round_number,
                    exclusive_horizon_ns,
                },
            )?;
        }
        let mut active_by_owner = (0..config.workers)
            .map(|_| None)
            .collect::<Vec<Option<Vec<ActiveLp<'image>>>>>();
        for _ in 0..config.workers {
            match receive_reply_spin(replies, config.spin_before_park)? {
                WorkerReply::Active {
                    worker,
                    round,
                    active,
                    heap_pops,
                    physical_lp_probes: probes,
                    busy_ns,
                } if round == round_number => {
                    active_by_owner[worker] = Some(active);
                    worker_busy_ns[worker] = worker_busy_ns[worker].saturating_add(busy_ns);
                    frontier_heap_pops = frontier_heap_pops.saturating_add(heap_pops);
                    physical_lp_probes = physical_lp_probes.saturating_add(probes);
                }
                WorkerReply::Failed { error } => return Err(error),
                _ => return Err(ExecutionError::WorkerChannelDisconnected),
            }
        }
        let active = active_by_owner
            .into_iter()
            .flatten()
            .flatten()
            .collect::<Vec<_>>();
        let assignment = partition_round(active, config)?;
        let partition = assignment.partition.clone();
        let round_chunks = partition
            .stragglers
            .len()
            .saturating_add(partition.bulk_chunks.len());
        let mut execution = execute_assignment(
            assignment,
            round_number,
            round_start,
            exclusive_horizon_ns,
            config,
            commands,
            replies,
            &mut worker_busy_ns,
        )?;

        let executed_lps = std::mem::take(&mut execution.executed);
        let round_lps = match metrics.records() {
            CpuRoundRecords::PerRound => {
                let mut round_lps = per_round_lps(executed_lps, false, config.workers)?;
                round_lps.partition = partition;
                round_lps
            }
            CpuRoundRecords::Totals => {
                let mut gathered = RoundLpsGathered::new();
                for executed in &executed_lps {
                    gathered.tally.add(executed)?;
                }
                let mut round_lps = tallied_round_lps(&gathered, false);
                round_lps.lists.straggler_lps = partition.stragglers.len() as u64;
                round_lps.lists.bulk_chunks = partition.bulk_chunks.len() as u64;
                round_lps
            }
        };

        let mut owner_batch_messages = 0_u64;
        for batches_by_owner in execution.remote_by_source_and_owner {
            for (owner, batch) in batches_by_owner.into_iter().enumerate() {
                if batch.is_empty() {
                    continue;
                }
                routes[owner]
                    .remote
                    .send(batch)
                    .map_err(|_| ExecutionError::WorkerChannelDisconnected)?;
                owner_batch_messages = owner_batch_messages.saturating_add(1);
            }
        }
        if !execution.hpcc_by_source_and_owner.is_empty() {
            for hpcc_by_owner in execution.hpcc_by_source_and_owner {
                for (owner, hpcc) in hpcc_by_owner.into_iter().enumerate() {
                    if hpcc.is_empty() {
                        continue;
                    }
                    let Some(tx) = &routes[owner].hpcc else {
                        return Err(ExecutionError::WorkerChannelDisconnected);
                    };
                    tx.send(hpcc)
                        .map_err(|_| ExecutionError::WorkerChannelDisconnected)?;
                }
            }
        }
        #[cfg(feature = "viz")]
        let sample = tap.request(round_start);
        for (worker, command) in commands.iter().enumerate() {
            #[rustfmt::skip]
            send_command(command,
                WorkerCommand::RestoreAndMerge {
                    round: round_number, exclusive_horizon_ns, workers: config.workers, #[cfg(feature = "viz")] sample,
                    returned: std::mem::take(&mut execution.returned_by_owner[worker]),
                },
            )?;
        }
        let mut frontier_updates = 0_u64;
        let mut next_minima = vec![None; config.workers];
        for _ in 0..config.workers {
            match receive_reply_spin(replies, config.spin_before_park)? {
                WorkerReply::MergeComplete {
                    worker,
                    round,
                    frontier_updates: updates,
                    heap_pops,
                    physical_lp_probes: probes,
                    minimum_ns,
                    busy_ns,
                } if round == round_number => {
                    frontier_updates = frontier_updates.saturating_add(updates);
                    frontier_heap_pops = frontier_heap_pops.saturating_add(heap_pops);
                    physical_lp_probes = physical_lp_probes.saturating_add(probes);
                    worker_busy_ns[worker] = worker_busy_ns[worker].saturating_add(busy_ns);
                    next_minima[worker] = minimum_ns;
                }
                WorkerReply::Failed { error } => return Err(error),
                _ => return Err(ExecutionError::WorkerChannelDisconnected),
            }
        }
        minima = next_minima;
        #[cfg(feature = "viz")]
        round_lps.publish(&mut tap, round_number, frontier_ns, exclusive_horizon_ns);
        let RoundLps {
            partition,
            lp_work,
            lp_timings,
            events_processed,
            active_lp_count,
            max_work,
            messages_exchanged,
            lp_time_parallel_efficiency,
            lists,
        } = round_lps;
        let parallel_efficiency = if active_lp_count == 0 || max_work == 0 {
            1.0
        } else {
            events_processed as f64 / (active_lp_count as f64 * max_work as f64)
        };
        let worker_parallel_efficiency = efficiency(worker_busy_ns.iter().copied(), config.workers);
        let round_wall_time_ns = elapsed_ns(round_start);
        let mut worker_timings = metrics.worker_timings_buffer(config.workers);
        worker_timings.extend(worker_busy_ns.iter().copied().enumerate().map(
            |(worker, busy_ns)| WorkerRoundTiming {
                worker,
                busy_ns,
                idle_ns: round_wall_time_ns.saturating_sub(busy_ns),
            },
        ));
        let total_worker_busy = worker_busy_ns
            .iter()
            .copied()
            .fold(0_u128, |total, busy| total + u128::from(busy));
        let available_worker_time =
            u128::from(round_wall_time_ns).saturating_mul(config.workers as u128);
        let worker_utilization = if available_worker_time == 0 {
            1.0
        } else {
            total_worker_busy as f64 / available_worker_time as f64
        };
        metrics.push(
            round_number,
            CpuRoundMetrics {
                semantic: RoundMetrics {
                    frontier_ns,
                    exclusive_horizon_ns,
                    horizon_advance_ns,
                    events_processed,
                    active_lp_count,
                    lp_work,
                    parallel_efficiency,
                    messages_exchanged,
                    frontier_updates,
                    frontier_heap_pops,
                    physical_lp_probes,
                },
                partition,
                owner_batch_messages,
                worker_wake_messages: u64::try_from(
                    config
                        .workers
                        .saturating_mul(2)
                        .saturating_add(round_chunks),
                )
                .unwrap_or(u64::MAX),
                worker_completion_messages: u64::try_from(
                    config
                        .workers
                        .saturating_mul(2)
                        .saturating_add(round_chunks.saturating_mul(2)),
                )
                .unwrap_or(u64::MAX),
                chunk_request_messages: 0,
                classification_presence_messages: 0,
                classification_work_messages: 0,
                classification_return_messages: 0,
                owner_delivery_messages: owner_batch_messages,
                owner_batches_merged: 0,
                early_owner_batches_merged: 0,
                owner_merge_ns: 0,
                early_owner_merge_ns: 0,
                lp_timings,
                worker_timings,
                lp_time_parallel_efficiency,
                worker_parallel_efficiency,
                worker_utilization,
                coordinator_partition_ns: 0,
                worker_wait_ns: 0,
                coordinator_exchange_ns: 0,
                round_wall_time_ns,
            },
            lists,
        )?;
        if let Some(progress) = &mut progress {
            progress.completed(exclusive_horizon_ns, events_processed);
        }
        previous_horizon = Some(exclusive_horizon_ns);
        round_number = round_number
            .checked_add(1)
            .ok_or(ExecutionError::CounterOverflow(NodeId(0)))?;
    }
    finish_workers(image, commands, replies, observation_mode, metrics)
}
#[allow(clippy::too_many_arguments)]
fn run_owned_static_coordinator<'image>(
    image: &'image SimulationImage,
    config: CpuConfig,
    run_end: u128,
    minimum_lookahead_ns: Option<u64>,
    commands: &[Sender<OwnedWorkerCommand>],
    replies: &Receiver<OwnedWorkerReply<'image>>,
    observation_mode: ObservationMode,
    mut progress: Option<RoundProgress<'_>>,
    #[cfg(feature = "viz")] mut tap: impl crate::viz::Collect,
) -> Result<CollectedCpuRun, ExecutionError> {
    let mut minima = vec![None; config.workers];
    let mut ready = vec![false; config.workers];
    for _ in 0..config.workers {
        match receive_owned_reply(replies, 0)? {
            OwnedWorkerReply::Ready { worker, minimum_ns } if !ready[worker] => {
                ready[worker] = true;
                minima[worker] = minimum_ns;
            }
            OwnedWorkerReply::Failed { error } => return Err(error),
            _ => return Err(ExecutionError::WorkerChannelDisconnected),
        }
    }

    let classified = config.straggler_threshold_events.is_some();
    // Per-round scratch, allocated once: the coordinator allocates nothing per round.
    let mut expected_inbound_batches = vec![0_u64; config.workers];
    let mut completed = vec![false; config.workers];
    let mut worker_busy_ns = vec![0_u64; config.workers];
    let mut inbound_busy_by_worker = vec![0_u64; config.workers];
    let mut previous_horizon = None;
    let mut metrics = CpuMetricsCollector::new(config.round_records);
    let mut round_number = 0_u64;
    while let Some(frontier_ns) = minima.iter().copied().flatten().min() {
        if u128::from(frontier_ns) >= run_end {
            break;
        }
        let round_start = Instant::now();
        let lookahead_end = minimum_lookahead_ns.map_or(TIME_AFTER_U64_MAX, |delay| {
            (u128::from(frontier_ns) + u128::from(delay)).min(TIME_AFTER_U64_MAX)
        });
        let exclusive_horizon_ns = run_end.min(lookahead_end);
        let horizon_advance_ns = exclusive_horizon_ns
            .saturating_sub(previous_horizon.unwrap_or(u128::from(frontier_ns)));
        let partition_started = Instant::now();
        #[cfg(feature = "viz")]
        let sample = tap.request(round_start);
        for (worker, command) in commands.iter().enumerate() {
            #[rustfmt::skip]
            send_command(command, OwnedWorkerCommand::RunRound {
                    expected_inbound_batches: expected_inbound_batches[worker],
                    exclusive_horizon_ns, #[cfg(feature = "viz")] sample,
                })?;
        }
        let coordinator_partition_ns = elapsed_ns(partition_started);
        #[cfg(feature = "viz")]
        tap.flush();
        // The commands carry the previous counts. Fold replies into fresh counts.
        let wait_started = Instant::now();
        expected_inbound_batches.fill(0);
        completed.fill(false);
        worker_busy_ns.fill(0);
        inbound_busy_by_worker.fill(0);
        let mut executed_lps = RoundLpsGathered::new();
        let mut inbound_frontier_updates = 0_u64;
        let mut inbound_physical_lp_probes = 0_u64;
        let mut inbound_batches = 0_u64;
        let mut inbound_early_batches = 0_u64;
        let mut inbound_early_busy_ns = 0_u64;
        let mut frontier_updates = 0_u64;
        let mut frontier_heap_pops = 0_u64;
        let mut physical_lp_probes = 0_u64;
        let mut owner_batch_messages = 0_u64;
        for _ in 0..config.workers {
            match receive_owned_reply(replies, config.spin_before_park)? {
                OwnedWorkerReply::RoundComplete {
                    worker,
                    round,
                    executed,
                    outbound_owners,
                    inbound,
                    frontier_updates: updates,
                    heap_pops,
                    physical_lp_probes: probes,
                    minimum_ns,
                    busy_ns,
                    ..
                } if round == round_number && !completed[worker] => {
                    completed[worker] = true;
                    minima[worker] = minimum_ns;
                    worker_busy_ns[worker] = busy_ns;
                    executed_lps.gather(executed)?;
                    owner_batch_messages = owner_batch_messages
                        .checked_add(outbound_owners.len())
                        .ok_or(ExecutionError::CounterOverflow(NodeId(0)))?;
                    if !classified {
                        let mut overflow = false;
                        outbound_owners.for_each(|owner| {
                            match expected_inbound_batches[owner].checked_add(1) {
                                Some(count) => expected_inbound_batches[owner] = count,
                                None => overflow = true,
                            }
                        });
                        if overflow {
                            return Err(ExecutionError::CounterOverflow(NodeId(0)));
                        }
                    }
                    inbound_frontier_updates =
                        inbound_frontier_updates.saturating_add(inbound.frontier_updates);
                    inbound_physical_lp_probes =
                        inbound_physical_lp_probes.saturating_add(inbound.physical_lp_probes);
                    inbound_busy_by_worker[worker] = inbound.busy_ns;
                    inbound_batches = inbound_batches.saturating_add(inbound.batches);
                    inbound_early_batches =
                        inbound_early_batches.saturating_add(inbound.early_batches);
                    inbound_early_busy_ns =
                        inbound_early_busy_ns.saturating_add(inbound.early_busy_ns);
                    frontier_updates = frontier_updates.saturating_add(updates);
                    frontier_heap_pops = frontier_heap_pops.saturating_add(heap_pops);
                    physical_lp_probes = physical_lp_probes.saturating_add(probes);
                }
                OwnedWorkerReply::Failed { error } => return Err(error),
                _ => return Err(ExecutionError::WorkerChannelDisconnected),
            }
        }
        #[cfg(feature = "viz")]
        tap.completed();
        let worker_wait_ns = elapsed_ns(wait_started);
        // Charge inbox work to its producing round, keeping elapsed time on this wake.
        if let Some(previous) = round_number
            .checked_sub(1)
            .and_then(|round| metrics.retained_mut(round))
        {
            previous.semantic.frontier_updates = previous
                .semantic
                .frontier_updates
                .saturating_add(inbound_frontier_updates);
            previous.semantic.physical_lp_probes = previous
                .semantic
                .physical_lp_probes
                .saturating_add(inbound_physical_lp_probes);
            previous.owner_batches_merged = previous
                .owner_batches_merged
                .saturating_add(inbound_batches);
            previous.early_owner_batches_merged = previous
                .early_owner_batches_merged
                .saturating_add(inbound_early_batches);
            previous.owner_merge_ns = previous.owner_merge_ns.saturating_add(
                inbound_busy_by_worker
                    .iter()
                    .copied()
                    .fold(0_u64, u64::saturating_add),
            );
            previous.early_owner_merge_ns = previous
                .early_owner_merge_ns
                .saturating_add(inbound_early_busy_ns);
            add_worker_merge_timings(previous, &inbound_busy_by_worker);
        }
        // The exchange (next minima and per-owner batch counts) was folded into the replies.
        let coordinator_exchange_ns = 0;
        let round_lps = match metrics.records() {
            CpuRoundRecords::PerRound => {
                per_round_lps(executed_lps.per_lp, classified, config.workers)?
            }
            CpuRoundRecords::Totals => tallied_round_lps(&executed_lps, classified),
        };
        #[cfg(feature = "viz")]
        round_lps.publish(&mut tap, round_number, frontier_ns, exclusive_horizon_ns);
        let RoundLps {
            partition,
            lp_work,
            lp_timings,
            events_processed,
            active_lp_count,
            max_work,
            messages_exchanged,
            lp_time_parallel_efficiency,
            lists,
        } = round_lps;
        let parallel_efficiency = if active_lp_count == 0 || max_work == 0 {
            1.0
        } else {
            events_processed as f64 / (active_lp_count as f64 * max_work as f64)
        };
        let worker_parallel_efficiency = efficiency(worker_busy_ns.iter().copied(), config.workers);
        let round_wall_time_ns = elapsed_ns(round_start);
        let mut worker_timings = metrics.worker_timings_buffer(config.workers);
        worker_timings.extend(worker_busy_ns.iter().copied().enumerate().map(
            |(worker, busy_ns)| WorkerRoundTiming {
                worker,
                busy_ns,
                idle_ns: round_wall_time_ns.saturating_sub(busy_ns),
            },
        ));
        let total_worker_busy = worker_busy_ns
            .iter()
            .copied()
            .fold(0_u128, |total, busy| total + u128::from(busy));
        let available_worker_time =
            u128::from(round_wall_time_ns).saturating_mul(config.workers as u128);
        let worker_utilization = if available_worker_time == 0 {
            1.0
        } else {
            total_worker_busy as f64 / available_worker_time as f64
        };
        metrics.push(
            round_number,
            CpuRoundMetrics {
                semantic: RoundMetrics {
                    frontier_ns,
                    exclusive_horizon_ns,
                    horizon_advance_ns,
                    events_processed,
                    active_lp_count,
                    lp_work,
                    parallel_efficiency,
                    messages_exchanged,
                    frontier_updates,
                    frontier_heap_pops,
                    physical_lp_probes,
                },
                partition,
                owner_batch_messages,
                worker_wake_messages: config.workers as u64,
                worker_completion_messages: config.workers as u64,
                chunk_request_messages: 0,
                classification_presence_messages: if classified {
                    u64::try_from(config.workers.saturating_mul(config.workers)).unwrap_or(u64::MAX)
                } else {
                    0
                },
                classification_work_messages: if classified {
                    u64::try_from(config.workers.saturating_mul(config.workers)).unwrap_or(u64::MAX)
                } else {
                    0
                },
                classification_return_messages: if classified {
                    u64::try_from(config.workers.saturating_mul(config.workers)).unwrap_or(u64::MAX)
                } else {
                    0
                },
                owner_delivery_messages: owner_batch_messages,
                owner_batches_merged: if classified { owner_batch_messages } else { 0 },
                early_owner_batches_merged: 0,
                owner_merge_ns: 0,
                early_owner_merge_ns: 0,
                lp_timings,
                worker_timings,
                lp_time_parallel_efficiency,
                worker_parallel_efficiency,
                worker_utilization,
                coordinator_partition_ns,
                worker_wait_ns,
                coordinator_exchange_ns,
                round_wall_time_ns,
            },
            lists,
        )?;
        if let Some(progress) = &mut progress {
            progress.completed(exclusive_horizon_ns, events_processed);
        }
        previous_horizon = Some(exclusive_horizon_ns);
        round_number = round_number
            .checked_add(1)
            .ok_or(ExecutionError::CounterOverflow(NodeId(0)))?;
    }
    for (worker, command) in commands.iter().enumerate() {
        send_command(
            command,
            OwnedWorkerCommand::Finish {
                expected_inbound_batches: expected_inbound_batches[worker],
            },
        )?;
    }
    #[cfg(feature = "viz")]
    tap.flush();
    let mut lps = Vec::with_capacity(image.nodes.len());
    let mut finished = vec![false; config.workers];
    let mut inbound_frontier_updates = 0_u64;
    let mut inbound_physical_lp_probes = 0_u64;
    inbound_busy_by_worker.fill(0);
    let mut inbound_batches = 0_u64;
    let mut inbound_early_batches = 0_u64;
    let mut inbound_early_busy_ns = 0_u64;
    for _ in 0..config.workers {
        match receive_owned_reply(replies, 0)? {
            #[rustfmt::skip]
            OwnedWorkerReply::Finished {
                worker, lps: worker_lps, inbound, ..
            } if !finished[worker] => {
                finished[worker] = true;
                lps.extend(worker_lps);
                inbound_frontier_updates =
                    inbound_frontier_updates.saturating_add(inbound.frontier_updates);
                inbound_physical_lp_probes =
                    inbound_physical_lp_probes.saturating_add(inbound.physical_lp_probes);
                inbound_busy_by_worker[worker] = inbound.busy_ns;
                inbound_batches = inbound_batches.saturating_add(inbound.batches);
                inbound_early_batches = inbound_early_batches.saturating_add(inbound.early_batches);
                inbound_early_busy_ns = inbound_early_busy_ns.saturating_add(inbound.early_busy_ns);
            }
            OwnedWorkerReply::Failed { error } => return Err(error),
            _ => return Err(ExecutionError::WorkerChannelDisconnected),
        }
    }
    // Messages at or beyond run_end are merged only for final-state assembly.
    if let Some(last) = round_number
        .checked_sub(1)
        .and_then(|round| metrics.retained_mut(round))
    {
        last.semantic.frontier_updates = last
            .semantic
            .frontier_updates
            .saturating_add(inbound_frontier_updates);
        last.semantic.physical_lp_probes = last
            .semantic
            .physical_lp_probes
            .saturating_add(inbound_physical_lp_probes);
        last.owner_batches_merged = last.owner_batches_merged.saturating_add(inbound_batches);
        last.early_owner_batches_merged = last
            .early_owner_batches_merged
            .saturating_add(inbound_early_batches);
        last.owner_merge_ns = last.owner_merge_ns.saturating_add(
            inbound_busy_by_worker
                .iter()
                .copied()
                .fold(0_u64, u64::saturating_add),
        );
        last.early_owner_merge_ns = last
            .early_owner_merge_ns
            .saturating_add(inbound_early_busy_ns);
        add_worker_merge_timings(last, &inbound_busy_by_worker);
    }
    Ok(CollectedCpuRun {
        result: assemble_result(image, lps, observation_mode)?,
        metrics,
    })
}

/// One round's per-LP outcome as the coordinator records it.
struct RoundLps {
    partition: WorkPartition,
    lp_work: Vec<LpRoundWork>,
    lp_timings: Vec<LpExecutionTiming>,
    events_processed: u64,
    active_lp_count: usize,
    max_work: u64,
    messages_exchanged: u64,
    lp_time_parallel_efficiency: f64,
    lists: RoundLists,
}

/// `PerRound`: every executed LP's record, sorted by node.
fn per_round_lps(
    executed_lps: Vec<ExecutedLp>,
    classified: bool,
    workers: usize,
) -> Result<RoundLps, ExecutionError> {
    let partition = static_work_partition(&executed_lps, classified, workers);
    let mut lp_work = Vec::with_capacity(executed_lps.len());
    let mut lp_timings = Vec::new();
    let mut events_processed = 0_u64;
    let mut messages_exchanged = 0_u64;
    for executed in executed_lps {
        events_processed = events_processed
            .checked_add(executed.work.events_processed)
            .ok_or(ExecutionError::CounterOverflow(executed.work.node))?;
        messages_exchanged = messages_exchanged
            .checked_add(executed.messages_exchanged)
            .ok_or(ExecutionError::CounterOverflow(executed.work.node))?;
        lp_work.push(executed.work);
        if executed.timing_sampled {
            lp_timings.push(executed.timing);
        }
    }
    radix_sort_by_node(&mut lp_work, |work| work.node);
    radix_sort_by_node(&mut lp_timings, |timing| timing.node);
    let active_lp_count = lp_work.len();
    let max_work = lp_work
        .iter()
        .map(|work| work.events_processed)
        .max()
        .unwrap_or(0);
    let lp_time_parallel_efficiency = efficiency(
        lp_timings.iter().map(|timing| timing.busy_ns),
        active_lp_count,
    );
    Ok(RoundLps {
        partition,
        lp_work,
        lp_timings,
        events_processed,
        active_lp_count,
        max_work,
        messages_exchanged,
        lp_time_parallel_efficiency,
        lists: RoundLists::default(),
    })
}

/// `Totals`: the workers' tallies, folded; no per-LP list.
fn tallied_round_lps(gathered: &RoundLpsGathered, classified: bool) -> RoundLps {
    let tally = gathered.tally;
    RoundLps {
        partition: WorkPartition::default(),
        lp_work: Vec::new(),
        lp_timings: Vec::new(),
        events_processed: tally.events,
        active_lp_count: tally.active_lps as usize,
        max_work: tally.max_lp_events,
        messages_exchanged: tally.messages,
        lp_time_parallel_efficiency: efficiency_of(
            u128::from(tally.lp_busy_ns),
            tally.lp_busy_max_ns,
            tally.active_lps as usize,
        ),
        lists: RoundLists {
            max_lp_events: tally.max_lp_events,
            same_time_continuations: u128::from(tally.same_time_continuations),
            timed_lps: u64::from(tally.timed_lps),
            lp_busy_ns: u128::from(tally.lp_busy_ns),
            straggler_lps: if classified {
                u64::from(tally.straggler_lps)
            } else {
                0
            },
            bulk_chunks: if classified { gathered.bulk_workers } else { 0 },
        },
    }
}

/// Adds each worker's late owner-merge time to `round`'s worker timings, then recomputes the
/// round's worker efficiency and utilization once, from the final timings.
fn add_worker_merge_timings(round: &mut CpuRoundMetrics, busy_by_worker: &[u64]) {
    let mut changed = false;
    for (worker, busy_ns) in busy_by_worker.iter().copied().enumerate() {
        if busy_ns == 0 {
            continue;
        }
        let Some(timing) = round.worker_timings.get_mut(worker) else {
            continue;
        };
        timing.busy_ns = timing.busy_ns.saturating_add(busy_ns);
        timing.idle_ns = round.round_wall_time_ns.saturating_sub(timing.busy_ns);
        changed = true;
    }
    if !changed {
        return;
    }
    round.worker_parallel_efficiency = efficiency(
        round.worker_timings.iter().map(|timing| timing.busy_ns),
        round.worker_timings.len(),
    );
    let total_busy = round
        .worker_timings
        .iter()
        .fold(0_u128, |total, timing| total + u128::from(timing.busy_ns));
    let available =
        u128::from(round.round_wall_time_ns).saturating_mul(round.worker_timings.len() as u128);
    round.worker_utilization = if available == 0 {
        1.0
    } else {
        total_busy as f64 / available as f64
    };
}

fn static_work_partition(
    executed: &[ExecutedLp],
    classification_enabled: bool,
    workers: usize,
) -> WorkPartition {
    if !classification_enabled {
        return WorkPartition::default();
    }
    let mut stragglers = executed
        .iter()
        .filter(|item| item.timing.class == WorkClass::Straggler)
        .map(|item| LpWorkEstimate {
            node: item.work.node,
            estimated_events: item.estimated_events,
        })
        .collect::<Vec<_>>();
    stragglers.sort_by(|left, right| {
        right
            .estimated_events
            .cmp(&left.estimated_events)
            .then_with(|| left.node.cmp(&right.node))
    });
    let mut bulk_chunks = (0..workers)
        .map(|_| Vec::new())
        .collect::<Vec<Vec<LpWorkEstimate>>>();
    let mut reserved_straggler_workers = Vec::new();
    for item in executed {
        match item.timing.class {
            WorkClass::Straggler => reserved_straggler_workers.push(item.timing.worker),
            WorkClass::Bulk => bulk_chunks[item.timing.worker].push(LpWorkEstimate {
                node: item.work.node,
                estimated_events: item.estimated_events,
            }),
        }
    }
    reserved_straggler_workers.sort_unstable();
    reserved_straggler_workers.dedup();
    for chunk in &mut bulk_chunks {
        chunk.sort_by_key(|item| item.node);
    }
    bulk_chunks.retain(|chunk| !chunk.is_empty());
    WorkPartition {
        stragglers,
        bulk_chunks,
        reserved_straggler_workers,
    }
}

fn partition_round<'image>(
    mut active: Vec<ActiveLp<'image>>,
    config: CpuConfig,
) -> Result<RoundAssignment<'image>, ExecutionError> {
    radix_order_lpt(&mut active);
    let mut stragglers = Vec::new();
    let mut bulk = Vec::new();
    for item in active {
        if config
            .straggler_threshold_events
            .is_some_and(|threshold| item.estimated_events > threshold)
        {
            stragglers.push(item);
        } else {
            bulk.push(item);
        }
    }

    let dedicated_count = if stragglers.is_empty() {
        0
    } else {
        let available = if bulk.is_empty() {
            config.workers
        } else {
            config.workers.saturating_sub(1).max(1)
        };
        config
            .dedicated_straggler_workers
            .min(stragglers.len())
            .min(available)
    };
    let dedicated_workers = (0..dedicated_count).collect::<Vec<_>>();
    let mut bulk_workers = (dedicated_count..config.workers).collect::<Vec<_>>();
    if bulk_workers.is_empty() && !bulk.is_empty() {
        bulk_workers.push(0);
    }

    let bulk_chunk_size = match config.granularity {
        ChunkGranularity::Static => {
            let divisor = bulk_workers.len().max(1);
            bulk.len().div_ceil(divisor).max(1)
        }
        ChunkGranularity::Fixed(size) => size,
    };
    let mut bulk_chunks = VecDeque::new();
    let mut bulk = bulk.into_iter();
    loop {
        let items = bulk.by_ref().take(bulk_chunk_size).collect::<Vec<_>>();
        if items.is_empty() {
            break;
        }
        bulk_chunks.push_back(WorkChunk {
            class: WorkClass::Bulk,
            items,
        });
    }
    let straggler_chunks = stragglers
        .into_iter()
        .map(|item| WorkChunk {
            class: WorkClass::Straggler,
            items: vec![item],
        })
        .collect::<VecDeque<_>>();
    let partition = WorkPartition {
        stragglers: straggler_chunks
            .iter()
            .flat_map(|chunk| &chunk.items)
            .map(work_estimate)
            .collect(),
        bulk_chunks: bulk_chunks
            .iter()
            .map(|chunk| chunk.items.iter().map(work_estimate).collect())
            .collect(),
        reserved_straggler_workers: dedicated_workers.clone(),
    };
    Ok(RoundAssignment {
        partition,
        straggler_chunks,
        bulk_chunks,
        dedicated_workers,
        bulk_workers,
    })
}

fn radix_order_lpt(items: &mut Vec<ActiveLp<'_>>) {
    if items.len() < 2 {
        return;
    }
    let mut source = items.drain(..).map(Some).collect::<Vec<_>>();
    let mut scratch = (0..source.len()).map(|_| None).collect::<Vec<_>>();
    for pass in 0..8 {
        let mut counts = [0_usize; 256];
        for item in source.iter().flatten() {
            let inverted = u64::MAX - item.estimated_events;
            counts[((inverted >> (pass * 8)) & 0xff) as usize] += 1;
        }
        let mut offset = 0;
        for count in &mut counts {
            let next = offset + *count;
            *count = offset;
            offset = next;
        }
        for item in &mut source {
            let item = item.take().expect("radix source slots are populated");
            let inverted = u64::MAX - item.estimated_events;
            let byte = ((inverted >> (pass * 8)) & 0xff) as usize;
            scratch[counts[byte]] = Some(item);
            counts[byte] += 1;
        }
        std::mem::swap(&mut source, &mut scratch);
    }
    items.extend(
        source
            .into_iter()
            .map(|item| item.expect("radix output slots are populated")),
    );
}

fn work_estimate(item: &ActiveLp<'_>) -> LpWorkEstimate {
    LpWorkEstimate {
        node: item.lp.node.id,
        estimated_events: item.estimated_events,
    }
}

#[allow(clippy::too_many_arguments)]
fn execute_assignment<'image>(
    mut assignment: RoundAssignment<'image>,
    round: u64,
    round_start: Instant,
    exclusive_horizon_ns: u128,
    config: CpuConfig,
    commands: &[Sender<WorkerCommand<'image>>],
    replies: &Receiver<WorkerReply<'image>>,
    worker_busy_ns: &mut [u64],
) -> Result<RoundExecution<'image>, ExecutionError> {
    let total_chunks = assignment.straggler_chunks.len() + assignment.bulk_chunks.len();
    let mut execution = RoundExecution::new(config.workers);
    if total_chunks == 0 {
        return Ok(execution);
    }
    let mut inflight = vec![None; config.workers];
    let mut bulk_worker = vec![false; config.workers];
    for worker in assignment.bulk_workers.iter().copied() {
        bulk_worker[worker] = true;
    }
    let mut dispatch_order = 0_u64;
    let mut awaiting_straggler_start = vec![false; config.workers];
    let mut awaiting_straggler_starts = 0_usize;
    for worker in assignment.dedicated_workers.iter().copied() {
        if let Some(chunk) = assignment.straggler_chunks.pop_front() {
            awaiting_straggler_start[worker] = true;
            awaiting_straggler_starts += 1;
            dispatch_chunk(
                worker,
                chunk,
                round,
                round_start,
                exclusive_horizon_ns,
                config,
                commands,
                &mut inflight,
                &mut dispatch_order,
            )?;
        }
    }

    let mut deferred_completions = VecDeque::new();
    while awaiting_straggler_starts != 0 {
        match receive_reply_spin(replies, config.spin_before_park)? {
            WorkerReply::ChunkStarted {
                worker,
                round: reply_round,
                class: WorkClass::Straggler,
            } if reply_round == round && awaiting_straggler_start[worker] => {
                awaiting_straggler_start[worker] = false;
                awaiting_straggler_starts -= 1;
            }
            completion @ WorkerReply::ChunkComplete {
                round: reply_round, ..
            } if reply_round == round => deferred_completions.push_back(completion),
            WorkerReply::Failed { error } => return Err(error),
            _ => return Err(ExecutionError::WorkerChannelDisconnected),
        }
    }

    for worker in assignment.bulk_workers.iter().copied() {
        if inflight[worker].is_none() {
            if let Some(chunk) = assignment.bulk_chunks.pop_front() {
                dispatch_chunk(
                    worker,
                    chunk,
                    round,
                    round_start,
                    exclusive_horizon_ns,
                    config,
                    commands,
                    &mut inflight,
                    &mut dispatch_order,
                )?;
            }
        }
    }

    let mut completed_chunks = 0_usize;
    while completed_chunks < total_chunks {
        let reply = deferred_completions
            .pop_front()
            .map_or_else(|| receive_reply_spin(replies, config.spin_before_park), Ok)?;
        match reply {
            WorkerReply::ChunkStarted {
                worker,
                round: reply_round,
                class,
            } if reply_round == round && inflight[worker] == Some(class) => {}
            WorkerReply::ChunkComplete {
                worker,
                round: reply_round,
                class,
                executed,
                returned,
                remote_by_owner,
                hpcc_by_owner,
                busy_ns,
            } if reply_round == round && inflight[worker] == Some(class) => {
                inflight[worker] = None;
                worker_busy_ns[worker] = worker_busy_ns[worker].saturating_add(busy_ns);
                completed_chunks += 1;
                execution.executed.extend(executed);
                for state in returned {
                    execution.returned_by_owner[state.owner_worker].push(state);
                }
                for (owner, batch) in remote_by_owner.into_iter().enumerate() {
                    let target = &mut execution.remote_by_source_and_owner[worker][owner];
                    target.envelopes.extend(batch.envelopes);
                    target.spray_choices.extend(batch.spray_choices);
                }
                if let Some(hpcc_by_owner) = hpcc_by_owner {
                    if execution.hpcc_by_source_and_owner.is_empty() {
                        let workers = execution.returned_by_owner.len();
                        execution.hpcc_by_source_and_owner = (0..workers)
                            .map(|_| (0..workers).map(|_| Vec::new()).collect())
                            .collect();
                    }
                    for (owner, batch) in hpcc_by_owner.into_iter().enumerate() {
                        execution.hpcc_by_source_and_owner[worker][owner].extend(batch);
                    }
                }

                let next = match class {
                    WorkClass::Straggler => assignment.straggler_chunks.pop_front(),
                    WorkClass::Bulk => assignment.bulk_chunks.pop_front(),
                };
                if let Some(chunk) = next {
                    dispatch_chunk(
                        worker,
                        chunk,
                        round,
                        round_start,
                        exclusive_horizon_ns,
                        config,
                        commands,
                        &mut inflight,
                        &mut dispatch_order,
                    )?;
                } else if class == WorkClass::Straggler
                    && assignment.straggler_chunks.is_empty()
                    && !assignment.bulk_chunks.is_empty()
                    && bulk_worker[worker]
                {
                    let chunk = assignment
                        .bulk_chunks
                        .pop_front()
                        .expect("bulk work was established");
                    dispatch_chunk(
                        worker,
                        chunk,
                        round,
                        round_start,
                        exclusive_horizon_ns,
                        config,
                        commands,
                        &mut inflight,
                        &mut dispatch_order,
                    )?;
                }
            }
            WorkerReply::Failed { error } => return Err(error),
            _ => return Err(ExecutionError::WorkerChannelDisconnected),
        }
    }
    Ok(execution)
}

#[allow(clippy::too_many_arguments)]
fn dispatch_chunk<'image>(
    worker: usize,
    chunk: WorkChunk<'image>,
    round: u64,
    round_start: Instant,
    exclusive_horizon_ns: u128,
    config: CpuConfig,
    commands: &[Sender<WorkerCommand<'image>>],
    inflight: &mut [Option<WorkClass>],
    dispatch_order: &mut u64,
) -> Result<(), ExecutionError> {
    if inflight[worker].is_some() {
        return Err(ExecutionError::WorkerFailed { worker, round });
    }
    let item_count =
        u64::try_from(chunk.items.len()).map_err(|_| ExecutionError::CounterOverflow(NodeId(0)))?;
    send_command(
        &commands[worker],
        WorkerCommand::Execute {
            round,
            round_start,
            exclusive_horizon_ns,
            class: chunk.class,
            first_dispatch_order: *dispatch_order,
            items: chunk.items,
            outbox_capacity: config.max_outbox_events_per_lp,
            fault: config.fault_injection,
            workers: config.workers,
        },
    )?;
    inflight[worker] = Some(chunk.class);
    *dispatch_order = dispatch_order
        .checked_add(item_count)
        .ok_or(ExecutionError::CounterOverflow(NodeId(0)))?;
    Ok(())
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
        if event.kind != crate::EventKind::TxReady
            || !matches!(descriptor.kind, crate::PacketKind::TcpData(_))
        {
            packets[lp_slot].insert(descriptor.id, **descriptor);
            *holder = Some(holder.map_or(lp_slot, |slot| slot.min(lp_slot)));
        }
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

fn partition_initial_ownership<'image>(
    lps: Vec<CpuLp<'image>>,
    workers: usize,
) -> Result<Vec<WorkerShard<'image>>, ExecutionError> {
    let mut owned = (0..workers)
        .map(|_| Vec::new())
        .collect::<Vec<Vec<CpuLp<'image>>>>();
    for lp in lps {
        owned[lp.lp_slot % workers].push(lp);
    }
    owned
        .into_iter()
        .enumerate()
        .map(|(worker, lps)| WorkerShard::new(worker, lps))
        .collect()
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
    let mut remote_tcp_ready = Vec::new();
    if foreign_owner {
        for event in &image.initial_events {
            if event.kind != crate::EventKind::TxReady
                || owner_workers[event.target.0 as usize] != workers
            {
                continue;
            }
            if let Some(token) = crate::scalar::tcp_ready_token(image, event.payload) {
                let source = image.flows[token.flow.0 as usize].source.0 as usize;
                let worker = owner_workers[source];
                if worker != workers {
                    remote_tcp_ready.push((
                        worker,
                        owner_slots[source],
                        event.key.time_ns,
                        token.id,
                    ));
                }
            }
        }
    }
    let shards = owned
        .into_iter()
        .enumerate()
        .map(|(worker, lps)| WorkerShard::new(worker, lps))
        .collect::<Result<Vec<_>, _>>()?;
    Ok((
        shards,
        StaticPlacement {
            remote_tcp_ready,
            workers: workers + usize::from(foreign_owner),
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

fn finish_workers<'image>(
    image: &SimulationImage,
    commands: &[Sender<WorkerCommand<'image>>],
    replies: &Receiver<WorkerReply<'image>>,
    observation_mode: ObservationMode,
    metrics: CpuMetricsCollector,
) -> Result<CollectedCpuRun, ExecutionError> {
    for command in commands {
        send_command(command, WorkerCommand::Finish)?;
    }
    let mut by_worker = (0..commands.len())
        .map(|_| None)
        .collect::<Vec<Option<Vec<CpuLp<'image>>>>>();
    for _ in commands {
        match receive_reply(replies)? {
            WorkerReply::Finished { worker, lps } => by_worker[worker] = Some(lps),
            WorkerReply::Failed { error } => return Err(error),
            _ => return Err(ExecutionError::WorkerChannelDisconnected),
        }
    }
    let lps = by_worker
        .into_iter()
        .flatten()
        .flatten()
        .collect::<Vec<_>>();
    Ok(CollectedCpuRun {
        result: assemble_result(image, lps, observation_mode)?,
        metrics,
    })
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

    let partitioned = lps.len() < image.nodes.len();
    let mut ready = crate::scalar::TcpReadyTokens::default();
    for lp in lps {
        let mut referenced = lp.pinned_packets;
        if partitioned {
            // Imported TCP pins belong to readback only. Do not count
            // them as live packets when resolving surviving copies.
            referenced.retain(|&id| {
                if let Some(token) = crate::scalar::tcp_ready_token(image, id) {
                    ready.push(token);
                    false
                } else {
                    true
                }
            });
        }
        let lp_pending = lp.futures.into_sorted_vec()?;
        for event in &lp_pending {
            if event.kind == crate::EventKind::TxReady {
                if let Some(token) = crate::scalar::tcp_ready_token(image, event.payload) {
                    ready.push(token);
                }
            } else {
                referenced.insert(event.payload);
            }
        }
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
    if !ready.is_empty() {
        for segment in tcp_segment_ledger.values() {
            ready.record_segment(segment);
        }
        // The sender alone exports the ledger and all associated
        // controls. An actual wire copy in any slice wins by payload ID.
        for token in ready.finish(image, &resident_packets, |slot| host_states[slot].as_ref()) {
            tcp_segment_ledger.insert(token.id, token);
        }
    }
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

fn radix_sort_by_node<T: Copy>(items: &mut Vec<T>, node: impl Fn(T) -> NodeId + Copy) {
    if items.len() < 2 {
        return;
    }
    let mut scratch = vec![items[0]; items.len()];
    for pass in 0..8 {
        let mut counts = [0_usize; 256];
        for item in items.iter().copied() {
            let byte = ((node(item).0 >> (pass * 8)) & 0xff) as u8;
            counts[usize::from(byte)] += 1;
        }
        let mut offset = 0;
        for count in &mut counts {
            let next = offset + *count;
            *count = offset;
            offset = next;
        }
        for item in items.iter().copied() {
            let byte = ((node(item).0 >> (pass * 8)) & 0xff) as u8;
            let index = usize::from(byte);
            scratch[counts[index]] = item;
            counts[index] += 1;
        }
        std::mem::swap(items, &mut scratch);
    }
}

fn efficiency(values: impl Iterator<Item = u64>, count: usize) -> f64 {
    let (total, maximum) = values.fold((0_u128, 0_u64), |(total, maximum), value| {
        (total + u128::from(value), maximum.max(value))
    });
    efficiency_of(total, maximum, count)
}

/// `efficiency` of values with this sum and maximum.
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

fn send_command<T>(sender: &Sender<T>, command: T) -> Result<(), ExecutionError> {
    sender
        .send(command)
        .map_err(|_| ExecutionError::WorkerChannelDisconnected)
}

fn receive_reply<T>(receiver: &Receiver<T>) -> Result<T, ExecutionError> {
    receiver
        .recv()
        .map_err(|_| ExecutionError::WorkerChannelDisconnected)
}

fn receive_reply_spin<T>(
    receiver: &Receiver<T>,
    spin_before_park: u32,
) -> Result<T, ExecutionError> {
    receive_spin_then_park(receiver, spin_before_park)
        .map_err(|_| ExecutionError::WorkerChannelDisconnected)
}

fn receive_owned_reply<'image>(
    receiver: &Receiver<OwnedWorkerReply<'image>>,
    spin_before_park: u32,
) -> Result<OwnedWorkerReply<'image>, ExecutionError> {
    receive_spin_then_park(receiver, spin_before_park)
        .map_err(|_| ExecutionError::WorkerChannelDisconnected)
}

fn drain_owned_worker_errors(
    receiver: &Receiver<OwnedWorkerReply<'_>>,
    initial: ExecutionError,
) -> ExecutionError {
    let mut selected = initial;
    while let Ok(reply) = receiver.recv() {
        if let OwnedWorkerReply::Failed { error } = reply {
            selected = prefer_worker_error(selected, error);
        }
    }
    selected
}

fn drain_worker_errors(
    receiver: &Receiver<WorkerReply<'_>>,
    initial: ExecutionError,
) -> ExecutionError {
    let mut selected = initial;
    while let Ok(reply) = receiver.recv() {
        if let WorkerReply::Failed { error } = reply {
            selected = prefer_worker_error(selected, error);
        }
    }
    selected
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

impl<'image> WorkerShard<'image> {
    fn new(worker: usize, lps: Vec<CpuLp<'image>>) -> Result<Self, ExecutionError> {
        let mut frontier = OwnerFrontierIndex::new(lps.len());
        let mut setup_physical_lp_probes = 0;
        for (owner_slot, lp) in lps.iter().enumerate() {
            frontier.update(
                owner_slot,
                lp.node.id,
                lp.next_key(),
                &mut setup_physical_lp_probes,
            )?;
        }
        let lp_count = lps.len();
        let hpcc_enabled = lps.first().is_some_and(|lp| lp.transitions.has_hpcc());
        let has_spray = lps.first().is_some_and(|lp| lp.transitions.has_spray());
        Ok(Self {
            worker,
            hpcc_enabled,
            has_spray,
            lps: lps.into_iter().map(Some).collect(),
            frontier,
            merge_marks: vec![false; lp_count],
            merge_touched: Vec::new(),
            drain_scratch: DrainScratch::default(),
            outboxes: Vec::new(),
            hpcc_outboxes: Vec::new(),
            spray_outboxes: Vec::new(),
            returned_buffers: Vec::new(),
        })
    }

    fn extract(
        &mut self,
        exclusive_horizon_ns: u128,
    ) -> Result<(Vec<ActiveLp<'image>>, u64, u64), ExecutionError> {
        let mut heap_pops = 0;
        let mut physical_lp_probes = 0_u64;
        let mut active = Vec::new();
        while let Some(entry) = self.frontier.pop_before(
            exclusive_horizon_ns,
            &mut heap_pops,
            &mut physical_lp_probes,
        ) {
            physical_lp_probes = physical_lp_probes.saturating_add(1);
            let lp = self.lps[entry.owner_slot]
                .take()
                .expect("a live frontier entry owns a resident LP");
            let estimated_events = lp.estimated_work(exclusive_horizon_ns)?;
            active.push(ActiveLp {
                owner_worker: self.worker,
                owner_slot: entry.owner_slot,
                estimated_events,
                lp,
            });
        }
        Ok((active, heap_pops, physical_lp_probes))
    }

    fn restore_and_merge(
        &mut self,
        ingress: &OwnerIngress,
        states: Vec<ReturnedLp<'image>>,
        exclusive_horizon_ns: u128,
        workers: usize,
    ) -> Result<(u64, u64, u64, Option<u64>), ExecutionError> {
        let mut frontier_updates = 0_u64;
        let mut heap_pops = 0_u64;
        let mut physical_lp_probes = 0_u64;
        let mut inbox = Vec::new();
        let mut spray_inbox = Vec::new();
        for batch in ingress.remote.try_iter() {
            inbox.extend(batch.envelopes);
            spray_inbox.extend(batch.spray_choices);
        }
        let mut hpcc_inbox = Vec::new();
        if let Some(hpcc_rx) = &ingress.hpcc {
            for mut hpcc in hpcc_rx.try_iter() {
                hpcc_inbox.append(&mut hpcc);
            }
        }
        for state in states {
            let node = state.lp.node.id;
            let next = state.lp.next_key();
            physical_lp_probes = physical_lp_probes.saturating_add(1);
            if self.lps[state.owner_slot].replace(state.lp).is_some() {
                return Err(ExecutionError::WorkerFailed {
                    worker: self.worker,
                    round: 0,
                });
            }
            self.frontier
                .update(state.owner_slot, node, next, &mut physical_lp_probes)?;
            frontier_updates = frontier_updates.saturating_add(1);
        }

        // The dynamic path places LP `slot` on worker `slot % workers`, at `slot / workers`.
        let hpcc_opt = (!hpcc_inbox.is_empty()).then_some(&mut hpcc_inbox);
        let (remote_updates, _, remote_probes) =
            self.merge_remote_with(&mut inbox, hpcc_opt, exclusive_horizon_ns, |global_slot| {
                Some((global_slot % workers, global_slot / workers))
            })?;
        if !spray_inbox.is_empty() {
            self.merge_spray_choices(&spray_inbox, |global_slot| {
                Some((global_slot % workers, global_slot / workers))
            })?;
        }
        frontier_updates = frontier_updates.saturating_add(remote_updates);
        physical_lp_probes = physical_lp_probes.saturating_add(remote_probes);

        let minimum_ns = if let Some(entry) = self
            .frontier
            .peek_min(&mut heap_pops, &mut physical_lp_probes)
        {
            if u128::from(entry.time_ns) < exclusive_horizon_ns {
                let key = self.lps[entry.owner_slot]
                    .as_ref()
                    .and_then(CpuLp::next_key)
                    .expect("a live frontier entry has a pending event");
                return Err(ExecutionError::EventBelowHorizonAfterDrain {
                    key,
                    exclusive_horizon_ns,
                });
            }
            Some(entry.time_ns)
        } else {
            None
        };
        Ok((frontier_updates, heap_pops, physical_lp_probes, minimum_ns))
    }
}

#[cfg(test)]
use crate::{Backend, validate};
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

/// The executor's unit-test binary counts the allocations each thread makes, for the merge
/// allocation guard below. Library builds and integration tests do not see it.
#[cfg(test)]
mod test_allocations {
    use std::alloc::{GlobalAlloc, Layout, System};
    use std::cell::Cell;

    thread_local! {
        static ALLOCATIONS: Cell<u64> = const { Cell::new(0) };
    }

    pub(super) fn allocations() -> u64 {
        ALLOCATIONS.with(Cell::get)
    }

    struct ThreadCounting;

    // SAFETY: every method forwards to `System` unchanged and only adds bookkeeping.
    unsafe impl GlobalAlloc for ThreadCounting {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            let _ = ALLOCATIONS.try_with(|count| count.set(count.get() + 1));
            // SAFETY: forwarded with the caller's layout.
            unsafe { System.alloc(layout) }
        }

        unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
            let _ = ALLOCATIONS.try_with(|count| count.set(count.get() + 1));
            // SAFETY: forwarded with the caller's layout.
            unsafe { System.alloc_zeroed(layout) }
        }

        unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
            // SAFETY: forwarded with the caller's pointer and layout.
            unsafe { System.dealloc(pointer, layout) }
        }

        unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
            let _ = ALLOCATIONS.try_with(|count| count.set(count.get() + 1));
            // SAFETY: forwarded with the caller's pointer, layout and size.
            unsafe { System.realloc(pointer, layout, new_size) }
        }
    }

    #[global_allocator]
    static ALLOCATOR: ThreadCounting = ThreadCounting;
}

/// First outbox from the three-LP shard, with one envelope per receiver.
#[cfg(test)]
fn merge_test_shard(
    image: &SimulationImage,
) -> (WorkerShard<'_>, StaticPlacement, [RemoteEnvelope; 2]) {
    let mut source = build_lps(image, ObservationMode::Summary)
        .unwrap()
        .into_iter()
        .next()
        .unwrap();
    #[rustfmt::skip]
    let (_, outbox, _, _) = source.drain::<false>(4, None, None, 0, 0, #[cfg(feature = "viz")] &mut ()).unwrap();
    let template = |target: u64| {
        *outbox
            .iter()
            .find(|envelope| envelope.event.target == NodeId(target))
            .expect("LP 0 sends to LPs 1 and 2")
    };
    let templates = [template(1), template(2)];
    let lps = build_lps(image, ObservationMode::Summary).unwrap();
    let config = CpuConfig {
        workers: 1,
        ..CpuConfig::default()
    };
    let (mut shards, placement) = partition_static_ownership(lps, image, config).unwrap();
    (shards.remove(0), placement, templates)
}

/// `count` envelopes for LPs 1 and 2 alternately, with fresh keys from `first_seq`; with
/// `distinct_payloads`, each carries its own packet identity.
#[cfg(test)]
fn merge_test_batch(
    templates: [RemoteEnvelope; 2],
    count: u64,
    first_seq: u64,
    distinct_payloads: bool,
) -> Vec<RemoteEnvelope> {
    (0..count)
        .map(|index| {
            let mut envelope = templates[(index % 2) as usize];
            let seq = first_seq + index;
            envelope.event.key.time_ns = 1_000 + seq;
            envelope.event.key.origin_seq = seq;
            if distinct_payloads {
                envelope.event.payload = PayloadId(1_000_000 + seq);
                envelope.packet.id = envelope.event.payload;
            }
            envelope
        })
        .collect()
}

/// A deterministic shuffle (xorshift Fisher-Yates).
#[cfg(test)]
fn merge_test_shuffle(batch: &mut [RemoteEnvelope], mut state: u64) {
    for index in (1..batch.len()).rev() {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        batch.swap(index, (state % (index as u64 + 1)) as usize);
    }
}

/// Owners merge batches in arrival order. Shuffling a batch must preserve the queue drained
/// in key order, resident packets, frontier minimum and frontier counts of a target-then-key merge.
#[cfg(test)]
#[test]
fn a_shuffled_batch_merges_to_the_same_queues_stores_and_frontier() {
    let image = target_interleaved_outbox_image();
    let outcome = |order: &dyn Fn(&mut Vec<RemoteEnvelope>)| {
        let (mut shard, placement, templates) = merge_test_shard(&image);
        let mut batch = merge_test_batch(templates, 600, 100, true);
        let payloads = batch
            .iter()
            .map(|envelope| envelope.event.payload)
            .collect::<Vec<_>>();
        order(&mut batch);
        let counts = shard
            .merge_static_remote(&mut batch, None, 0, &placement)
            .unwrap();
        let mut probes = 0;
        let mut pops = 0;
        let frontier = shard.frontier.peek_min(&mut pops, &mut probes);
        let mut queues = Vec::new();
        let mut packets = Vec::new();
        for lp in shard.lps.iter_mut().map(|lp| lp.as_mut().unwrap()) {
            for payload in &payloads {
                packets.push(lp.transitions.packet_descriptor(*payload).ok());
            }
            queues.push(std::mem::take(&mut lp.futures).into_sorted_vec().unwrap());
        }
        (counts, frontier, queues, packets)
    };
    let sorted = outcome(&|batch| batch.sort_by_key(|e| (e.event.target, e.event.key)));
    for seed in [1, 7, 0x2545_f491_4f6c_dd1d] {
        let shuffled = outcome(&|batch| merge_test_shuffle(batch, seed));
        assert_eq!(shuffled.0, sorted.0, "frontier counts, seed {seed}");
        assert_eq!(shuffled.1, sorted.1, "frontier minimum, seed {seed}");
        assert_eq!(shuffled.2, sorted.2, "LP queues, seed {seed}");
        assert_eq!(shuffled.3, sorted.3, "resident packets, seed {seed}");
    }
    assert!(sorted.2.iter().map(Vec::len).sum::<usize>() >= 600);
}

/// Once the queue and store have enough capacity, merging 1,000 shuffled envelopes allocates
/// nothing. A stable sort would allocate a scratch buffer.
#[cfg(test)]
#[test]
fn a_warm_merge_allocates_nothing() {
    let image = target_interleaved_outbox_image();
    let (mut shard, placement, templates) = merge_test_shard(&image);
    let mut first = merge_test_batch(templates, 1_000, 100, false);
    shard
        .merge_static_remote(&mut first, None, 0, &placement)
        .unwrap();
    for lp in shard.lps.iter_mut().map(|lp| lp.as_mut().unwrap()) {
        while lp.futures.pop().unwrap().is_some() {}
    }
    let mut second = merge_test_batch(templates, 1_000, 5_000, false);
    merge_test_shuffle(&mut second, 3);
    let before = test_allocations::allocations();
    shard
        .merge_static_remote(&mut second, None, 0, &placement)
        .unwrap();
    let allocations = test_allocations::allocations() - before;
    assert_eq!(allocations, 0, "a warm merge of 1,000 envelopes allocated");
}

#[cfg(test)]
#[test]
fn cpu_channel_and_lp_sizes_keep_main_budget() {
    assert_eq!(std::mem::size_of::<StaticOwnerBatch>(), 40);
    assert_eq!(std::mem::size_of::<OwnerMessage>(), 40);
    // Test hooks add probes to `TransitionState`, whose production size is at most 512 B.
    let probes = std::mem::size_of::<TransitionState<'static>>().saturating_sub(512);
    let size = std::mem::size_of::<CpuLp<'static>>();
    assert!(size <= 608 + probes, "CpuLp grew to {size} B");
}

/// The owner reuses a batch buffer at its current capacity up to four times the batch length
/// (counting at least 64 envelopes). Above that threshold it requests twice that length.
#[cfg(test)]
#[test]
fn a_returned_batch_buffer_keeps_its_capacity_unless_far_larger_than_its_batch() {
    let image = target_interleaved_outbox_image();
    // (batch length, buffer capacity, least and most capacity kept)
    for (length, capacity, least, most) in [
        (300, 400, 400, 400),
        (300, 10_000, 300, 1_200),
        (10, 200, 200, 200),
        (10, 1_000, 10, 256),
    ] {
        let (mut shard, placement, templates) = merge_test_shard(&image);
        shard.returned_buffers.resize_with(1, Vec::new);
        let mut envelopes = Vec::with_capacity(capacity);
        envelopes.extend(merge_test_batch(templates, length, 100, false));
        let batch = StaticOwnerBatch {
            round: 0,
            source: 0,
            envelopes,
        };
        let mut metrics = InboundMergeMetrics::default();
        merge_static_owner_batch(&mut shard, batch, 0, &placement, true, &mut metrics, &[])
            .unwrap();
        let kept = shard.returned_buffers[0][0].capacity();
        assert!(
            (least..=most).contains(&kept),
            "a {length}-envelope batch in a {capacity}-envelope buffer kept {kept}"
        );
    }
}

#[cfg(test)]
#[test]
fn one_lp_outbox_is_event_key_ordered_not_target_major() {
    let image = target_interleaved_outbox_image();
    validate(&image, Backend::Scalar).unwrap();
    validate(&image, Backend::Cpu { workers: 1 }).unwrap();
    let mut source = build_lps(&image, ObservationMode::Summary)
        .unwrap()
        .into_iter()
        .next()
        .unwrap();
    #[rustfmt::skip]
    let (work, outbox, _, _) = source.drain::<false>(4, None, None, 0, 0, #[cfg(feature = "viz")] &mut ()).unwrap();

    assert_eq!(
        work,
        LpRoundWork {
            node: NodeId(0),
            events_processed: 9,
            same_time_continuations: 2,
            fallback_classified_pushes: 0,
        }
    );
    assert_eq!(
        outbox
            .iter()
            .map(|envelope| {
                (
                    envelope.event.target,
                    envelope.event.payload,
                    envelope.event.key,
                )
            })
            .collect::<Vec<_>>(),
        vec![
            (
                NodeId(2),
                PayloadId(0),
                EventKey {
                    time_ns: 1,
                    phase: event_phase(EventKind::RemoteArrival),
                    origin_node: NodeId(0),
                    origin_seq: 5,
                },
            ),
            (
                NodeId(1),
                PayloadId(5),
                EventKey {
                    time_ns: 2,
                    phase: event_phase(EventKind::RemoteArrival),
                    origin_node: NodeId(0),
                    origin_seq: 8,
                },
            ),
            (
                NodeId(2),
                PayloadId(10),
                EventKey {
                    time_ns: 3,
                    phase: event_phase(EventKind::RemoteArrival),
                    origin_node: NodeId(0),
                    origin_seq: 11,
                },
            ),
        ]
    );
    assert!(
        outbox
            .windows(2)
            .all(|pair| pair[0].event.key < pair[1].event.key)
    );
    assert!(
        (outbox[0].event.target, outbox[0].event.key)
            > (outbox[1].event.target, outbox[1].event.key)
    );
    // Per-target runs retain key order, but one LP's outbox can interleave targets.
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

/// The coordinator copies a reply on every worker wake, so its size matters on every round.
#[test]
fn a_round_reply_fits_its_budget() {
    assert!(
        std::mem::size_of::<OwnedWorkerReply<'static>>() <= 192,
        "OwnedWorkerReply is {} B",
        std::mem::size_of::<OwnedWorkerReply<'static>>()
    );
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
        let mut seen = Vec::new();
        set.for_each(|owner| seen.push(owner));
        assert_eq!(seen, owners, "workers={workers}");
        assert_eq!(set.len(), owners.len() as u64);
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

impl<'image> WorkerShard<'image> {
    #[allow(clippy::too_many_arguments)]
    fn drain_owned_round<const HPCC: bool, const SPRAY: bool>(
        &mut self,
        exclusive_horizon_ns: u128,
        outbox_capacity: Option<usize>,
        fault: Option<CpuFaultInjection>,
        round: u64,
        placement: &StaticPlacement,
        straggler_threshold_events: Option<u64>,
        measure_lp_wall: bool,
        records: CpuRoundRecords,
        #[cfg(feature = "viz")] tap: &mut impl crate::viz::Drain,
    ) -> Result<OwnedRoundDrain, ExecutionError> {
        let round_started = measure_lp_wall.then(Instant::now);
        let mut executed = ExecutedLps::new(records);
        if self.outboxes.len() != placement.workers {
            self.outboxes.resize_with(placement.workers, Vec::new);
            self.returned_buffers
                .resize_with(placement.workers, Vec::new);
        }
        if SPRAY && self.spray_outboxes.len() != placement.workers {
            self.spray_outboxes.resize_with(placement.workers, Vec::new);
        }
        let mut frontier_updates = 0_u64;
        let mut heap_pops = 0_u64;
        let mut physical_lp_probes = 0_u64;
        let mut dispatch_order = 0_u64;

        while let Some(entry) = self.frontier.pop_before(
            exclusive_horizon_ns,
            &mut heap_pops,
            &mut physical_lp_probes,
        ) {
            let lp_started = measure_lp_wall.then(Instant::now);
            let started_after_ns = match (lp_started, round_started) {
                (Some(lp_started), Some(round_started)) => {
                    duration_ns(lp_started.saturating_duration_since(round_started))
                }
                _ => 0,
            };
            physical_lp_probes = physical_lp_probes.saturating_add(1);
            let lp = self.lps[entry.owner_slot]
                .as_mut()
                .expect("a live frontier entry owns a resident static LP");
            let estimated_events = if straggler_threshold_events.is_some() {
                lp.estimated_work(exclusive_horizon_ns)?
            } else {
                0
            };
            #[cfg(feature = "viz")]
            tap.next(self.frontier.heap.first().map(|e| e.time_ns));
            // Lowering refuses Swift flows in a sprayed image. A static LP checks its own tag.
            #[rustfmt::skip]
            let work = if !HPCC && !SPRAY && lp.transitions.has_swift() {
                lp.drain_with_mode::<false, false, true>(
                    &mut self.drain_scratch, exclusive_horizon_ns, outbox_capacity,
                    fault, self.worker, round,
                    #[cfg(feature = "viz")] tap,
                )
            } else {
                lp.drain_with_mode::<HPCC, SPRAY, false>(
                    &mut self.drain_scratch, exclusive_horizon_ns, outbox_capacity,
                    fault, self.worker, round,
                    #[cfg(feature = "viz")] tap,
                )
            }?;
            let outbox = &mut self.drain_scratch.outbox;
            let messages_exchanged = u64::try_from(outbox.len())
                .map_err(|_| ExecutionError::CounterOverflow(lp.node.id))?;
            for envelope in outbox.drain(..) {
                let target_slot = usize::try_from(envelope.event.target.0)
                    .map_err(|_| ExecutionError::UnknownNode(envelope.event.target))?;
                let (owner_worker, _) = placement
                    .locate(target_slot)
                    .ok_or(ExecutionError::UnknownNode(envelope.event.target))?;
                self.outboxes[owner_worker].push(envelope);
            }
            if HPCC && !self.drain_scratch.hpcc_outbound.is_empty() {
                if self.hpcc_outboxes.len() != placement.workers {
                    self.hpcc_outboxes.resize_with(placement.workers, Vec::new);
                }
                for item in self.drain_scratch.hpcc_outbound.drain(..) {
                    let target_slot = usize::try_from(item.target.0)
                        .map_err(|_| ExecutionError::UnknownNode(item.target))?;
                    let (owner_worker, _) = placement
                        .locate(target_slot)
                        .ok_or(ExecutionError::UnknownNode(item.target))?;
                    self.hpcc_outboxes[owner_worker].push(item);
                }
            }
            if SPRAY {
                for (target, choice) in self.drain_scratch.spray_choices.drain(..) {
                    let target_slot = usize::try_from(target.0)
                        .map_err(|_| ExecutionError::UnknownNode(target))?;
                    let (owner_worker, _) = placement
                        .locate(target_slot)
                        .ok_or(ExecutionError::UnknownNode(target))?;
                    self.spray_outboxes[owner_worker].push((target, choice));
                }
            }
            let node = lp.node.id;
            let next = lp.next_key();
            let timing = LpExecutionTiming {
                node,
                worker: self.worker,
                class: if straggler_threshold_events
                    .is_some_and(|threshold| estimated_events > threshold)
                {
                    WorkClass::Straggler
                } else {
                    WorkClass::Bulk
                },
                dispatch_order,
                started_after_ns,
                busy_ns: lp_started.map_or(0, elapsed_ns),
            };
            dispatch_order = dispatch_order
                .checked_add(1)
                .ok_or(ExecutionError::CounterOverflow(node))?;
            executed.record(ExecutedLp {
                work,
                estimated_events,
                messages_exchanged,
                timing,
                timing_sampled: measure_lp_wall,
            })?;
            self.frontier
                .update(entry.owner_slot, node, next, &mut physical_lp_probes)?;
            frontier_updates = frontier_updates.saturating_add(1);
        }

        let minimum_ns = self
            .frontier
            .peek_min(&mut heap_pops, &mut physical_lp_probes)
            .map(|entry| entry.time_ns);
        if minimum_ns.is_some_and(|time_ns| u128::from(time_ns) < exclusive_horizon_ns) {
            let entry = self
                .frontier
                .peek_min(&mut heap_pops, &mut physical_lp_probes)
                .expect("minimum was established");
            let key = self.lps[entry.owner_slot]
                .as_ref()
                .and_then(CpuLp::next_key)
                .expect("a live owner frontier entry has a pending event");
            return Err(ExecutionError::EventBelowHorizonAfterDrain {
                key,
                exclusive_horizon_ns,
            });
        }
        Ok(OwnedRoundDrain {
            executed,
            frontier_updates,
            heap_pops,
            physical_lp_probes,
            minimum_ns,
        })
    }

    /// Hands an emptied batch buffer, which carried `carried` envelopes, back to its `source`:
    /// kept here when this worker sent it to itself, otherwise sent in a message. A buffer more
    /// than four times its batch (or 64 envelopes) is first cut to twice that, so a burst does
    /// not pin memory after it.
    fn give_back(
        &mut self,
        source: usize,
        mut buffer: Vec<RemoteEnvelope>,
        carried: usize,
        routes: &[StaticOwnerRoute],
    ) {
        let used = carried.max(64);
        buffer.clear();
        if buffer.capacity() > 4 * used {
            buffer.shrink_to(2 * used);
        }
        if source == self.worker {
            self.keep_returned(source, buffer);
        } else if let Some(route) = routes.get(source) {
            // A source that has already finished drops the message, and the buffer with it.
            let _ = route.remote.send(OwnerMessage::Returned {
                owner: self.worker,
                buffer,
            });
        }
    }

    /// Keeps a handed-back buffer for the next batch to `owner`; beyond two per owner it is
    /// dropped.
    fn keep_returned(&mut self, owner: usize, buffer: Vec<RemoteEnvelope>) {
        let Some(kept) = self.returned_buffers.get_mut(owner) else {
            return;
        };
        if kept.len() < 2 {
            kept.push(buffer);
        } else {
            #[cfg(feature = "planner-test-hooks")]
            count_batch_buffer(1);
        }
    }

    fn merge_static_remote(
        &mut self,
        inbox: &mut Vec<RemoteEnvelope>,
        hpcc_inbox: Option<&mut Vec<OutboundHpccInt>>,
        remote_floor_ns: u128,
        placement: &StaticPlacement,
    ) -> Result<(u64, u64, u64), ExecutionError> {
        self.merge_remote_with(inbox, hpcc_inbox, remote_floor_ns, |global_slot| {
            placement.locate(global_slot)
        })
    }

    fn restore_classified_round(
        &mut self,
        states: Vec<ReturnedLp<'image>>,
        mut inbox: Vec<RemoteEnvelope>,
        mut hpcc_inbox: Vec<OutboundHpccInt>,
        spray_inbox: Vec<(NodeId, crate::SprayPacketChoice)>,
        exclusive_horizon_ns: u128,
        placement: &StaticPlacement,
    ) -> Result<(u64, u64, u64, Option<u64>), ExecutionError> {
        let mut frontier_updates = 0_u64;
        let mut heap_pops = 0_u64;
        let mut physical_lp_probes = 0_u64;
        for state in states {
            if state.owner_worker != self.worker {
                return Err(ExecutionError::UnknownNode(state.lp.node.id));
            }
            let node = state.lp.node.id;
            let next = state.lp.next_key();
            physical_lp_probes = physical_lp_probes.saturating_add(1);
            if self.lps[state.owner_slot].replace(state.lp).is_some() {
                return Err(ExecutionError::WorkerFailed {
                    worker: self.worker,
                    round: 0,
                });
            }
            self.frontier
                .update(state.owner_slot, node, next, &mut physical_lp_probes)?;
            frontier_updates = frontier_updates.saturating_add(1);
        }
        let hpcc_opt = (!hpcc_inbox.is_empty()).then_some(&mut hpcc_inbox);
        let (remote_updates, remote_heap_pops, remote_probes) =
            self.merge_static_remote(&mut inbox, hpcc_opt, exclusive_horizon_ns, placement)?;
        if !spray_inbox.is_empty() {
            self.merge_spray_choices(&spray_inbox, |global_slot| placement.locate(global_slot))?;
        }
        frontier_updates = frontier_updates.saturating_add(remote_updates);
        heap_pops = heap_pops.saturating_add(remote_heap_pops);
        physical_lp_probes = physical_lp_probes.saturating_add(remote_probes);

        let minimum_ns = if let Some(entry) = self
            .frontier
            .peek_min(&mut heap_pops, &mut physical_lp_probes)
        {
            if u128::from(entry.time_ns) < exclusive_horizon_ns {
                let key = self.lps[entry.owner_slot]
                    .as_ref()
                    .and_then(CpuLp::next_key)
                    .expect("a live classified frontier entry has a pending event");
                return Err(ExecutionError::EventBelowHorizonAfterDrain {
                    key,
                    exclusive_horizon_ns,
                });
            }
            Some(entry.time_ns)
        } else {
            None
        };
        Ok((frontier_updates, heap_pops, physical_lp_probes, minimum_ns))
    }

    fn merge_remote_with(
        &mut self,
        inbox: &mut Vec<RemoteEnvelope>,
        hpcc_inbox: Option<&mut Vec<OutboundHpccInt>>,
        remote_floor_ns: u128,
        locate: impl Fn(usize) -> Option<(usize, usize)>,
    ) -> Result<(u64, u64, u64), ExecutionError> {
        let mut frontier_updates = 0_u64;
        let heap_pops = 0_u64;
        let mut physical_lp_probes = 0_u64;
        debug_assert!(self.merge_touched.is_empty());
        let merged = self.merge_envelopes(inbox, remote_floor_ns, &locate, &mut physical_lp_probes);
        inbox.clear();
        let hpcc_merged = if let Some(hpcc_inbox) = hpcc_inbox {
            if merged.is_ok() && !hpcc_inbox.is_empty() {
                self.merge_hpcc_int(hpcc_inbox, &locate)
            } else {
                hpcc_inbox.clear();
                Ok(())
            }
        } else {
            Ok(())
        };
        // The touched LPs are cleared even when the merge failed, so the scratch stays empty.
        let touched = std::mem::take(&mut self.merge_touched);
        for owner_slot in &touched {
            self.merge_marks[*owner_slot] = false;
        }
        merged?;
        hpcc_merged?;
        for owner_slot in touched.iter().copied() {
            let lp = self.lps[owner_slot]
                .as_ref()
                .expect("a merged LP is resident");
            let (node, next) = (lp.node.id, lp.next_key());
            self.frontier
                .update(owner_slot, node, next, &mut physical_lp_probes)?;
            frontier_updates = frontier_updates.saturating_add(1);
        }
        self.merge_touched = touched;
        self.merge_touched.clear();
        Ok((frontier_updates, heap_pops, physical_lp_probes))
    }

    #[cold]
    #[inline(never)]
    fn merge_hpcc_int(
        &mut self,
        hpcc_inbox: &mut Vec<OutboundHpccInt>,
        locate: &impl Fn(usize) -> Option<(usize, usize)>,
    ) -> Result<(), ExecutionError> {
        for item in hpcc_inbox.drain(..) {
            let target = item.target;
            let global_slot =
                usize::try_from(target.0).map_err(|_| ExecutionError::UnknownNode(target))?;
            let Some((owner_worker, owner_slot)) = locate(global_slot) else {
                return Err(ExecutionError::UnknownNode(target));
            };
            if owner_worker != self.worker {
                return Err(ExecutionError::UnknownNode(target));
            }
            let lp = self
                .lps
                .get_mut(owner_slot)
                .and_then(Option::as_mut)
                .filter(|lp| lp.node.id == target)
                .ok_or(ExecutionError::UnknownNode(target))?;
            lp.transitions.install_hpcc_int(item.packet, item.record)?;
        }
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn merge_spray_choices(
        &mut self,
        spray_choices: &[(NodeId, crate::SprayPacketChoice)],
        locate: impl Fn(usize) -> Option<(usize, usize)>,
    ) -> Result<(), ExecutionError> {
        for &(target, choice) in spray_choices {
            let global_slot =
                usize::try_from(target.0).map_err(|_| ExecutionError::UnknownNode(target))?;
            let Some((owner_worker, owner_slot)) = locate(global_slot) else {
                return Err(ExecutionError::UnknownNode(target));
            };
            if owner_worker != self.worker {
                return Err(ExecutionError::UnknownNode(target));
            }
            let lp = self
                .lps
                .get_mut(owner_slot)
                .and_then(Option::as_mut)
                .filter(|lp| lp.node.id == target)
                .ok_or(ExecutionError::UnknownNode(target))?;
            lp.transitions
                .install_spray_choice(choice.payload, choice.value);
        }
        Ok(())
    }

    fn merge_envelopes(
        &mut self,
        inbox: &[RemoteEnvelope],
        remote_floor_ns: u128,
        locate: &impl Fn(usize) -> Option<(usize, usize)>,
        physical_lp_probes: &mut u64,
    ) -> Result<(), ExecutionError> {
        for envelope in inbox {
            let target = envelope.event.target;
            let global_slot =
                usize::try_from(target.0).map_err(|_| ExecutionError::UnknownNode(target))?;
            let Some((owner_worker, owner_slot)) = locate(global_slot) else {
                return Err(ExecutionError::UnknownNode(target));
            };
            if owner_worker != self.worker {
                return Err(ExecutionError::UnknownNode(target));
            }
            let lp = self
                .lps
                .get_mut(owner_slot)
                .and_then(Option::as_mut)
                .filter(|lp| lp.node.id == target)
                .ok_or(ExecutionError::UnknownNode(target))?;
            if !self.merge_marks[owner_slot] {
                self.merge_marks[owner_slot] = true;
                self.merge_touched.push(owner_slot);
                *physical_lp_probes = physical_lp_probes.saturating_add(1);
            }
            if u128::from(envelope.event.key.time_ns) < remote_floor_ns {
                return Err(ExecutionError::RemoteEventBeforeHorizon {
                    key: envelope.event.key,
                    exclusive_horizon_ns: remote_floor_ns,
                });
            }
            lp.transitions.install_packet(envelope.packet)?;
            lp.futures.insert(envelope.event)?;
        }
        Ok(())
    }

    fn into_lps(self) -> Result<Vec<CpuLp<'image>>, ExecutionError> {
        self.lps
            .into_iter()
            .map(|lp| {
                lp.ok_or(ExecutionError::WorkerFailed {
                    worker: self.worker,
                    round: u64::MAX,
                })
            })
            .collect()
    }
}

#[cfg(feature = "viz")]
pub(crate) fn observed(
    image: &SimulationImage,
    cut: Option<u64>,
    config: CpuConfig,
    tap: impl crate::viz::Collect,
) -> Result<CpuRun, ExecutionError> {
    let run = run_cpu_collecting_metrics(image, cut, config, ObservationMode::Summary, None, tap)?;
    let (totals, rounds) = run.metrics.finish();
    Ok(CpuRun {
        result: run.result,
        totals,
        rounds,
    })
}

#[cfg(feature = "viz")]
impl RoundLps {
    fn publish(&self, tap: &mut impl crate::viz::Collect, round: u64, f: u64, h: u128) {
        tap.merged(round, f, h, self.events_processed, self.messages_exchanged);
    }
}

#[cfg(feature = "viz")]
impl WorkerShard<'_> {
    fn respond(&self, tap: &mut impl crate::viz::Drain, round: u64, sample: bool) {
        if sample {
            self.capture(tap);
        }
        tap.reply(round);
    }

    fn capture(&self, tap: &mut impl crate::viz::Drain) {
        tap.sample(
            self.lps
                .iter()
                .flatten()
                .map(|lp| (lp.node, &lp.transitions)),
        );
    }
}
/// Sprayed choices travel in their own boxed message, so they widen no static batch.
#[cfg(target_pointer_width = "64")]
#[test]
fn spray_choices_do_not_widen_the_owner_message() {
    assert_eq!(size_of::<StaticOwnerBatch>(), 40);
    assert_eq!(size_of::<OwnerMessage>(), 40);
}
