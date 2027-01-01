//! The partitioned run: the driver, its configuration and its output.

use std::collections::BTreeMap;
use std::fmt;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::time::Instant;

use crate::SimulationImage;
use crate::cpu::partitioned::{CpuPartitionTask, RunnerEnd, run_cpu_partition};
use crate::cpu::{CpuConfig, CpuPinning, CpuRunTotals, run_cpu_with_observations};
#[cfg(feature = "cuda")]
use crate::cuda::partitioned::{DeviceEnd, DeviceRetry, DeviceTask, run_device_partitions};
use crate::partition::map::{PartitionHint, PartitionMap, PartitionPolicy};
use crate::partition::protocol::{CapacityFault, PeerLinks};
use crate::partition::slice::{FnvWriter, RunResultSlice, concatenate, fingerprint_slices};
use crate::scalar::{ExecutionError, ObservationMode, RunResult};

/// What runs one partition.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[allow(clippy::large_enum_variant)] // A configuration, held once per partition.
pub enum PartitionKind {
    /// A CPU worker pool restricted to the partition's LPs: the CPU pool of `run_cpu`.
    Cpu { config: CpuConfig },
    /// A plan on CUDA device `config.device_index` holding the partition's LPs. All partitions
    /// on one device share a runner. Device configurations may differ only in device index.
    #[cfg(feature = "cuda")]
    Cuda { config: crate::cuda::CudaConfig },
}

/// Why a partitioned run failed.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PartitionError {
    Execution(ExecutionError),
    /// A device partition's error, or a capacity fault beyond its retry budget.
    #[cfg(feature = "cuda")]
    Cuda(crate::cuda::CudaError),
    /// A partition's plan needs more memory than its CUDA device has.
    #[cfg(feature = "cuda")]
    DeviceMemory {
        device: usize,
        planned_bytes: usize,
        limit_bytes: usize,
        /// The restarts before this plan; empty when the first plan does not fit.
        restarts: Vec<crate::CapacityRetryRecord<crate::cuda::CudaArena>>,
    },
}

impl From<ExecutionError> for PartitionError {
    fn from(error: ExecutionError) -> Self {
        Self::Execution(error)
    }
}

#[cfg(feature = "cuda")]
impl From<crate::cuda::CudaError> for PartitionError {
    fn from(error: crate::cuda::CudaError) -> Self {
        Self::Cuda(error)
    }
}

impl fmt::Display for PartitionError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Execution(error) => write!(formatter, "{error}"),
            #[cfg(feature = "cuda")]
            Self::Cuda(error) => write!(formatter, "{error}"),
            #[cfg(feature = "cuda")]
            Self::DeviceMemory {
                device,
                planned_bytes,
                limit_bytes,
                restarts,
            } => {
                write!(
                    formatter,
                    "CUDA device {device} cannot hold its part of the run: the plan needs \
                     {planned_bytes} bytes and {limit_bytes} bytes are free"
                )?;
                if !restarts.is_empty() {
                    write!(
                        formatter,
                        "; the run started again with larger arenas after {restarts:?}"
                    )?;
                }
                Ok(())
            }
        }
    }
}

impl std::error::Error for PartitionError {}

/// One partition's record of one round.
#[derive(Clone, Debug)]
pub(crate) struct PartitionRoundRecord {
    pub(crate) frontier_ns: u64,
    pub(crate) exclusive_horizon_ns: u128,
    pub(crate) events: u64,
    /// This partition's frames, ascending by target.
    pub(crate) frames: Vec<FrameRecord>,
    pub(crate) post_import_minimum_ns: Option<u64>,
}

/// What a device partition planned and how full two arenas became during the run. A CPU partition
/// has zeros.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct PartitionMemory {
    pub planned_bytes: u64,
    /// The largest capacity of an LP's fallback event heap, and the most events one heap held.
    pub heap_capacity: u64,
    pub heap_peak: u64,
    /// The channel ring that held the most events: its capacity and that number, counted after the
    /// receiver took its events of a round. The producer checks the capacity before that, so a
    /// ring can need more than its peak. Zeros when no cap clipped a ring: the kernels then
    /// record no occupancy.
    pub channel_capacity: u64,
    pub channel_peak: u64,
    /// The peak of each kind of channel in [`CHANNEL_KINDS`].
    pub channel_peaks: [u64; 5],
}

/// Channels by the ends of their link. A leaf switch is one with a link to a host; in a network of
/// more than two tiers every link between switches that does not end at a leaf is `leaf_to_spine`.
pub const CHANNEL_KINDS: [&str; 5] = [
    "host_to_host",
    "host_to_leaf",
    "leaf_to_spine",
    "spine_to_leaf",
    "leaf_to_host",
];

/// What one partition's runner returns from a completed attempt.
pub(crate) struct PartitionOutcome {
    pub(crate) slice: RunResultSlice,
    pub(crate) memory: PartitionMemory,
    pub(crate) seeded_events: u64,
    pub(crate) rounds: u64,
    pub(crate) events: u128,
    pub(crate) cross_records: u128,
    pub(crate) records: Vec<PartitionRoundRecord>,
    /// A device partition's round relaunches; 0 for a CPU partition.
    pub(crate) relaunches: u64,
}

/// A runner's failure: its own error, or a peer's (it stopped because a peer failed).
#[derive(Clone, Debug)]
pub(crate) struct RunnerError {
    pub(crate) exchange: u64,
    pub(crate) error: PartitionError,
    pub(crate) peer: bool,
    /// Among failures at one exchange, the one a single device would report ranks first: a
    /// device partition's errored LP with the least index. `u64::MAX` for every other failure.
    pub(crate) rank: u64,
}

impl RunnerError {
    pub(crate) fn own(exchange: u64, error: PartitionError) -> Self {
        Self {
            exchange,
            error,
            peer: false,
            rank: u64::MAX,
        }
    }

    pub(crate) fn peer(exchange: u64) -> Self {
        Self {
            exchange,
            error: ExecutionError::WorkerChannelDisconnected.into(),
            peer: true,
            rank: u64::MAX,
        }
    }
}

/// A partitioned run's configuration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PartitionedConfig {
    /// One kind per partition; their count is the partition count `k`.
    pub kinds: Vec<PartitionKind>,
    pub policy: PartitionPolicy,
    pub hint: Option<PartitionHint>,
    /// Keep one `PartitionedRound` per round (tests and probes). At k = 1 on CPU this
    /// requests the CPU's per-round metrics even when the pool defaults to totals.
    /// On CUDA, recording uses the partitioned module and requires streams_enabled.
    pub round_records: bool,
    /// Measure the round loop and the host frame exchange when there is more than one partition.
    pub timing: bool,
    /// Test-only: the records one cross-partition channel may carry in one round's frame, like a
    /// device shadow ring's capacity. Exceeding it is a capacity fault that restarts every
    /// partition from the window start with that channel's floor raised.
    #[doc(hidden)]
    pub cross_channel_capacity: Option<u64>,
}

impl PartitionedConfig {
    /// `partitions` CPU partitions, each a pool configured by `cpu`.
    pub fn cpu(partitions: usize, policy: PartitionPolicy, cpu: CpuConfig) -> Self {
        Self {
            kinds: vec![PartitionKind::Cpu { config: cpu }; partitions],
            policy,
            hint: None,
            round_records: false,
            timing: false,
            cross_channel_capacity: None,
        }
    }
}

/// A partitioned run's complete state: whole at `k = 1` (today's CPU path), sliced otherwise.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PartitionedResult {
    Whole(Box<RunResult>),
    /// One slice per partition, ascending by partition.
    Sliced(Vec<RunResultSlice>),
}

/// One frame a round sent.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FrameRecord {
    pub source: usize,
    pub target: usize,
    pub segments: u64,
    pub records: u64,
    pub fnv1a64: u64,
}

/// One round of a partitioned run.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PartitionedRound {
    pub round: u64,
    pub frontier_ns: u64,
    pub exclusive_horizon_ns: u128,
    /// Events every partition processed this round.
    pub events: u64,
    /// The round's frames, ascending by (source, target).
    pub frames: Vec<FrameRecord>,
    /// The least pending time over every partition's LPs after the preceding
    /// round's frames were imported, before this round's drain. The root-cache audit
    /// requires it to equal `frontier_ns`. Multi-partition CPU runs need planner test hooks
    /// to retain these minima.
    pub post_import_minimum_ns: Option<u64>,
}

/// Totals of a partitioned run.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct PartitionedTotals {
    pub rounds: u64,
    pub events: u128,
    /// Total records sent across partitions in all frames of the successful attempt.
    pub cross_records: u128,
    /// Number of times the run restarted after a capacity fault.
    pub capacity_restarts: u64,
    /// The device memory of each partition in the successful attempt, ascending by partition.
    /// Empty when one backend runs the whole image directly.
    pub partition_memory: Vec<PartitionMemory>,
    /// The image events each partition seeded into its LPs; they sum to the image's events.
    pub seeded_events: Vec<u64>,
    /// Device rounds launched again because a launch left an LP unfinished (its transitions per
    /// launch are bounded), over every device partition.
    pub relaunches: u64,
    /// Clocks for the successful attempt, ascending by partition. Empty if timing is off or
    /// there is only one partition.
    pub partition_clocks: Vec<PartitionClock>,
}

/// Elapsed nanoseconds during the partitioned round loop.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct PartitionClock {
    /// One wall interval in `Runner::drive` or `DeviceRunner::drive`, from the start of the
    /// first round through the last round's exchange. Every partition on one CUDA runner shares
    /// that runner-wide value. Excludes setup, upload, capture, CUDA's terminal import, state
    /// readback and fingerprinting. Zero if the attempt runs no rounds.
    pub loop_wall_ns: u64,
    /// Same-stream CUDA event time around each `DeviceRunner::launch_round` graph launch,
    /// including relaunches and the import, start and export kernels inside the graph.
    /// `None` on CPU.
    pub graph_device_ns: Option<u64>,
    /// Host wall time for `DeviceRunner::arm`'s import-table and frame-record `write_words`
    /// calls and `DeviceRunner::complete`'s outbound frame `screen_plane_words` calls. The latter
    /// include their existing synchronization. Excludes control copies and the terminal import.
    /// `None` on CPU.
    pub frame_copy_ns: Option<u64>,
    /// CPU wall time in `Runner::drive` from `collect_exports` through frame construction,
    /// `exchange` and `import`. CUDA wall time in `DeviceRunner::arm` frame preparation,
    /// `DeviceRunner::complete` frame decoding and `DeviceRunner::exchange` frame handling.
    /// Excludes frame copies and peer waits.
    pub exchange_host_ns: u64,
    /// Wall time in `PeerLinks::receive`'s blocking receive calls after an empty inbox check.
    pub exchange_wait_ns: u64,
}

pub(crate) fn elapsed_ns(started: Instant) -> u64 {
    started.elapsed().as_nanos().min(u128::from(u64::MAX)) as u64
}

/// A partitioned run's output.
#[derive(Clone, Debug)]
pub struct PartitionedRun {
    pub map: PartitionMap,
    pub result: PartitionedResult,
    pub totals: PartitionedTotals,
    /// One record per round when `round_records` was set; otherwise empty.
    pub rounds: Vec<PartitionedRound>,
    /// At `k = 1` on a CPU partition: the CPU run's own totals.
    pub cpu_totals: Option<CpuRunTotals>,
    /// Device capacity faults that triggered restarts, in order. A single device running
    /// directly provides its own retry trace.
    #[cfg(feature = "cuda")]
    pub device_retry_trace: Vec<crate::CapacityRetryRecord<crate::cuda::CudaArena>>,
}

impl PartitionedResult {
    /// The whole run's `RunResult`: the canonical concatenation of the slices.
    pub fn into_run_result(self, image: &SimulationImage) -> Result<RunResult, PartitionError> {
        match self {
            Self::Whole(result) => Ok(*result),
            Self::Sliced(slices) => {
                concatenate(image.host_states.len(), image.switch_states.len(), slices)
                    .map_err(Into::into)
            }
        }
    }

    /// FNV-1a-64 and byte count of the result's pretty `Debug` text, streamed from the slices.
    pub fn fingerprint(&self, image: &SimulationImage) -> Result<(u64, u64), PartitionError> {
        match self {
            Self::Whole(result) => {
                let mut writer = FnvWriter::new();
                fmt::Write::write_fmt(&mut writer, format_args!("{result:#?}"))
                    .map_err(|_| ExecutionError::InvalidPartition("rendering failed"))?;
                Ok(writer.finish())
            }
            Self::Sliced(slices) => {
                fingerprint_slices(image.host_states.len(), image.switch_states.len(), slices)
                    .map_err(Into::into)
            }
        }
    }
}

/// Runs `image` to `exclusive_horizon_ns` on the partitions `config` names.
///
/// The map is computed once from the image, the partition count, the policy and the hint. At
/// `k = 1` the backend runs directly, except when CUDA needs the partitioned module's
/// per-round records. At `k > 1` one runner per CPU partition drives its pool and one
/// runner per CUDA device drives every partition placed on it. A capacity retry raises the
/// affected floors and restarts every partition from the window start.
pub fn run_partitioned(
    image: &SimulationImage,
    exclusive_horizon_ns: Option<u64>,
    config: &PartitionedConfig,
    observation_mode: ObservationMode,
    #[cfg(feature = "viz")] observer: Option<&mut crate::viz::VizObserver>,
) -> Result<PartitionedRun, PartitionError> {
    if config
        .kinds
        .iter()
        .any(|kind| matches!(kind, PartitionKind::Cpu { config } if config.pin_workers == CpuPinning::Always))
    {
        return Err(ExecutionError::InvalidCpuConfig(
            "worker pinning is unavailable for CPU partitions",
        )
        .into());
    }
    let partitions = config.kinds.len();
    if image.has_bbr() {
        return Err(PartitionError::Execution(ExecutionError::InvalidPartition(
            "partitioned execution does not support BBR",
        )));
    }
    if image.has_sack() {
        return Err(PartitionError::Execution(ExecutionError::InvalidPartition(
            "partitioned execution does not support TCP SACK",
        )));
    }
    if image.trim_config().is_some() {
        return Err(PartitionError::Execution(ExecutionError::InvalidPartition(
            "partitioned execution does not support switch.trim",
        )));
    }
    if image.has_falcon() {
        return Err(PartitionError::Execution(ExecutionError::InvalidPartition(
            "partitioned execution does not support Falcon",
        )));
    }
    if image.has_plb() {
        return Err(PartitionError::Execution(ExecutionError::InvalidPartition(
            "partitioned execution does not support PLB",
        )));
    }
    if partitions > 1 && image.has_spray() {
        return Err(PartitionError::Execution(ExecutionError::InvalidPartition(
            if image.has_adaptive() {
                "partitioned execution does not support Adaptive routing"
            } else {
                "partitioned execution does not support per-packet spraying"
            },
        )));
    }
    if partitions == 1 {
        // Zero cost when unused: the one partition owns every LP, so no policy runs.
        let map = PartitionMap::single(image.nodes.len());
        return match config.kinds[0] {
            PartitionKind::Cpu { config: mut cpu } => {
                cpu.pin_workers = CpuPinning::Never;
                if config.round_records {
                    cpu.round_records = crate::CpuRoundRecords::PerRound;
                }
                #[cfg(feature = "viz")]
                let run = match observer {
                    Some(tap) => crate::viz::single(image, exclusive_horizon_ns, cpu, tap)?,
                    None => run_cpu_with_observations(
                        image,
                        exclusive_horizon_ns,
                        cpu,
                        observation_mode,
                    )?,
                };
                #[cfg(not(feature = "viz"))]
                let run =
                    run_cpu_with_observations(image, exclusive_horizon_ns, cpu, observation_mode)?;
                let rounds = if config.round_records {
                    run.rounds()
                        .iter()
                        .enumerate()
                        .map(|(round, metrics)| {
                            let semantic = &metrics.semantic;
                            PartitionedRound {
                                round: round as u64,
                                frontier_ns: semantic.frontier_ns,
                                exclusive_horizon_ns: semantic.exclusive_horizon_ns,
                                events: semantic.events_processed,
                                frames: Vec::new(),
                                // With no peers, the CPU's own minimum starts the round.
                                post_import_minimum_ns: Some(semantic.frontier_ns),
                            }
                        })
                        .collect()
                } else {
                    Vec::new()
                };
                Ok(PartitionedRun {
                    map,
                    result: PartitionedResult::Whole(Box::new(run.result)),
                    totals: PartitionedTotals {
                        rounds: run.totals.rounds,
                        events: run.totals.events,
                        cross_records: 0,
                        capacity_restarts: 0,
                        partition_memory: Vec::new(),
                        seeded_events: vec![image.initial_events.len() as u64],
                        relaunches: 0,
                        partition_clocks: Vec::new(),
                    },
                    rounds,
                    cpu_totals: Some(run.totals),
                    #[cfg(feature = "cuda")]
                    device_retry_trace: Vec::new(),
                })
            }
            #[cfg(feature = "cuda")]
            PartitionKind::Cuda { config: cuda } => {
                // The direct shortcut is still a request through the partitioned API.
                crate::cuda::validate_partitioned_nscc(image)?;
                if config.round_records {
                    // The direct device graph reports totals only. Drive the same device
                    // one round at a time, with all LPs owned here and no peer frames.
                    let mut run = run_with_exchange(
                        image,
                        exclusive_horizon_ns,
                        config,
                        observation_mode,
                        map,
                        #[cfg(feature = "viz")]
                        std::iter::repeat(()),
                    )?;
                    run.result =
                        PartitionedResult::Whole(Box::new(run.result.into_run_result(image)?));
                    return Ok(run);
                }
                let run = crate::cuda::run_cuda_with_observations(
                    image,
                    exclusive_horizon_ns,
                    cuda,
                    observation_mode,
                )?;
                Ok(PartitionedRun {
                    map,
                    totals: PartitionedTotals {
                        rounds: run.rounds,
                        events: u128::from(run.transitions),
                        cross_records: 0,
                        capacity_restarts: run.capacity_retry_trace.len() as u64,
                        partition_memory: Vec::new(),
                        seeded_events: vec![image.initial_events.len() as u64],
                        relaunches: run.continuation_relaunches,
                        partition_clocks: Vec::new(),
                    },
                    result: PartitionedResult::Whole(Box::new(run.result)),
                    rounds: Vec::new(),
                    cpu_totals: None,
                    device_retry_trace: run.capacity_retry_trace,
                })
            }
        };
    }
    let map = PartitionMap::compute(image, partitions, config.policy, config.hint.as_ref())?;
    #[cfg(feature = "viz")]
    if let Some(tap) = observer {
        let mut workers = Vec::new();
        if workers.try_reserve_exact(partitions).is_ok() {
            workers.extend(config.kinds.iter().map(|kind| match kind {
                PartitionKind::Cpu { config } => config.workers,
                #[cfg(all(feature = "viz", feature = "cuda"))]
                PartitionKind::Cuda { .. } => {
                    unreachable!("device observation refused before setup")
                }
            }));
            if let Some(mut session) =
                crate::viz::Session::new(image, exclusive_horizon_ns, tap, &workers, partitions)
            {
                // CPU ranks have one runner each and cannot restart after admission.
                return run_with_exchange(
                    image,
                    exclusive_horizon_ns,
                    config,
                    observation_mode,
                    map,
                    session.ranks(),
                );
            }
        }
        tap.invalidate(3);
    }
    run_with_exchange(
        image,
        exclusive_horizon_ns,
        config,
        observation_mode,
        map,
        #[cfg(feature = "viz")]
        std::iter::repeat(()),
    )
}

#[cfg(feature = "viz")]
pub(crate) fn run_partitioned_observed(
    image: &SimulationImage,
    exclusive_horizon_ns: Option<u64>,
    config: &PartitionedConfig,
    observer: &mut crate::viz::VizObserver,
) -> Result<PartitionedRun, PartitionError> {
    // Device ranks and the test-only frame-capacity restart mechanism have no
    // CPU-only observation contract. Refuse the feed before exposing an attempt.
    if config.cross_channel_capacity.is_some()
        || config
            .kinds
            .iter()
            .any(|kind| !matches!(kind, PartitionKind::Cpu { .. }))
    {
        observer.invalidate(3);
        return super::run_partitioned(
            image,
            exclusive_horizon_ns,
            config,
            ObservationMode::Summary,
        );
    }
    let result = run_partitioned(
        image,
        exclusive_horizon_ns,
        config,
        ObservationMode::Summary,
        Some(observer),
    );
    // Include deferred imports, Finish and slice assembly in the attempt.
    if result.is_err() {
        observer.invalidate(2);
    }
    result
}

fn run_with_exchange(
    image: &SimulationImage,
    exclusive_horizon_ns: Option<u64>,
    config: &PartitionedConfig,
    observation_mode: ObservationMode,
    map: PartitionMap,
    #[cfg(feature = "viz")] mut taps: impl Iterator<Item = impl crate::viz::Collect>,
) -> Result<PartitionedRun, PartitionError> {
    // The device partitions share one retry state, as one device's attempts do.
    #[cfg(feature = "cuda")]
    let mut device_retry: Option<DeviceRetry> = None;
    for kind in &config.kinds {
        match kind {
            PartitionKind::Cpu { config: cpu } => crate::cpu::validate_config(*cpu)?,
            #[cfg(feature = "cuda")]
            PartitionKind::Cuda { config: cuda } => match &mut device_retry {
                Some(retry) => retry.admit(*cuda)?,
                None => {
                    crate::validate(image, crate::Backend::Cuda)
                        .map_err(|error| crate::cuda::CudaError::Validation(error.to_string()))?;
                    crate::cuda::validate_partitioned_nscc(image)?;
                    // Round recording also uses the partitioned module at k = 1.
                    // Only the direct CUDA module has a credit specialization.
                    if crate::device_pfc::image_has_credit(image) {
                        return Err(crate::cuda::CudaError::Validation(
                            "partitioned CUDA does not support hop-by-hop credit flow control"
                                .into(),
                        )
                        .into());
                    }
                    if crate::device_mechanism::mechanism_flags(image)
                        & crate::device_mechanism::MECHANISM_SWIFT
                        != 0
                    {
                        return Err(crate::cuda::CudaError::Validation(
                            "partitioned CUDA does not support Swift delay-based RoCE".into(),
                        )
                        .into());
                    }
                    if crate::device_hpcc::image_has_hpcc(image) {
                        return Err(crate::cuda::CudaError::Validation(
                            "partitioned CUDA does not support INT-based HPCC".into(),
                        )
                        .into());
                    }
                    device_retry = Some(DeviceRetry::new(*cuda)?);
                }
            },
        }
    }
    let minimum_lookahead_ns = image
        .channels
        .iter()
        .map(|channel| channel.min_delay_ns)
        .min();
    if minimum_lookahead_ns == Some(0) {
        return Err(ExecutionError::NonPositiveLookahead.into());
    }
    let run_end = crate::cpu::run_end(image, exclusive_horizon_ns)?;

    let mut floors = BTreeMap::new();
    let mut capacity_restarts = 0_u64;
    loop {
        let shared = Shared {
            image,
            map: &map,
            config,
            observation_mode,
            #[cfg(feature = "cuda")]
            exclusive_horizon_ns,
            run_end,
            minimum_lookahead_ns,
            floors: &floors,
            #[cfg(feature = "cuda")]
            device_retry: device_retry.as_ref(),
        };
        let attempted = attempt(
            &shared,
            #[cfg(feature = "viz")]
            &mut taps,
        );
        // As on one device, an error after capacity retries carries their trace.
        #[cfg(feature = "cuda")]
        let attempted = attempted.map_err(|error| match (error, device_retry.as_ref()) {
            (PartitionError::Cuda(error), Some(retry)) => {
                PartitionError::Cuda(error.with_retry_trace(retry.trace()))
            }
            (error, _) => error,
        });
        match attempted? {
            Attempt::Capacity {
                faults,
                #[cfg(feature = "cuda")]
                planned,
            } => {
                #[cfg(feature = "cuda")]
                let mut device_fault = None;
                for fault in faults {
                    match fault {
                        CapacityFault::Channel { channel, records } => {
                            let floor = floors.entry(channel).or_insert(0);
                            *floor = (*floor).max(records);
                        }
                        // The faults are in rank order: the first is the one a single device
                        // would have reported.
                        #[cfg(feature = "cuda")]
                        CapacityFault::Device(fault) => {
                            device_fault.get_or_insert(fault);
                        }
                    }
                }
                #[cfg(feature = "cuda")]
                if let (Some(fault), Some(retry)) = (device_fault, device_retry.as_mut()) {
                    retry.apply(planned.map(|planned| *planned), *fault)?;
                }
                capacity_restarts += 1;
            }
            Attempt::Done(outcomes, partition_clocks) => {
                return finish(
                    image,
                    map,
                    outcomes,
                    partition_clocks,
                    capacity_restarts,
                    config,
                    #[cfg(feature = "cuda")]
                    device_retry,
                );
            }
        }
    }
}

/// What every runner of an attempt reads.
struct Shared<'run> {
    image: &'run SimulationImage,
    map: &'run PartitionMap,
    config: &'run PartitionedConfig,
    observation_mode: ObservationMode,
    #[cfg(feature = "cuda")]
    exclusive_horizon_ns: Option<u64>,
    run_end: u128,
    minimum_lookahead_ns: Option<u64>,
    floors: &'run BTreeMap<usize, u64>,
    #[cfg(feature = "cuda")]
    device_retry: Option<&'run DeviceRetry>,
}

enum Attempt {
    /// Every partition's outcome, ascending by partition.
    Done(Vec<PartitionOutcome>, Vec<PartitionClock>),
    Capacity {
        faults: Vec<CapacityFault>,
        /// The device retry state the attempt planned with (its floors record each planned
        /// entity's base capacity, which a retry step checks).
        #[cfg(feature = "cuda")]
        planned: Option<Box<DeviceRetry>>,
    },
}

/// What one runner thread returns.
enum Ended {
    Done(Vec<PartitionOutcome>),
    TimedDone(Box<TimedOutcomes>),
    Capacity(Vec<CapacityFault>),
    #[cfg(feature = "cuda")]
    DeviceCapacity(Vec<CapacityFault>, Box<DeviceRetry>),
}

struct TimedOutcomes {
    outcomes: Vec<PartitionOutcome>,
    clocks: Vec<(usize, PartitionClock)>,
}

/// Startup only. Closing the sender lets the next ordinal acquire its device guard.
#[derive(Default)]
pub(crate) struct DeviceTurn {
    previous: Option<crossbeam::channel::Receiver<()>>,
    next: Option<crossbeam::channel::Sender<()>>,
}

impl DeviceTurn {
    #[cfg(feature = "cuda")]
    pub(crate) fn wait(self) -> Option<crossbeam::channel::Sender<()>> {
        if let Some(previous) = self.previous {
            let _ = previous.recv();
        }
        self.next
    }
}

#[derive(Default)]
struct Runner {
    partitions: Vec<usize>,
    links: Vec<PeerLinks>,
    turn: DeviceTurn,
}

/// Link adjacent CUDA workers in ascending device order, independent of partition placement.
/// A CPU worker or a lone CUDA device needs no channel.
fn order_device_runners(devices: &BTreeMap<usize, usize>, runners: &mut [Runner]) {
    for (&lower, &higher) in devices.values().zip(devices.values().skip(1)) {
        let (release, wait) = crossbeam::channel::bounded(0);
        runners[lower].turn.next = Some(release);
        runners[higher].turn.previous = Some(wait);
    }
}

/// Start every runner at the window boundary. Each CPU partition gets its own runner,
/// and partitions on the same CUDA device share a runner.
fn attempt(
    shared: &Shared<'_>,
    #[cfg(feature = "viz")] taps: &mut impl Iterator<Item = impl crate::viz::Collect>,
) -> Result<Attempt, PartitionError> {
    let mut links = PeerLinks::mesh(shared.map.partitions())
        .into_iter()
        .map(Some)
        .collect::<Vec<_>>();
    let mut runners = Vec::<Runner>::new();
    let mut devices = BTreeMap::<usize, usize>::new();
    for (partition, kind) in shared.config.kinds.iter().enumerate() {
        let link = links[partition].take().expect("one link per partition");
        let ordinal = match kind {
            PartitionKind::Cpu { .. } => None,
            #[cfg(feature = "cuda")]
            PartitionKind::Cuda { config } => Some(config.device_index),
        };
        let runner = ordinal.map_or(runners.len(), |device| {
            *devices.entry(device).or_insert(runners.len())
        });
        if runner == runners.len() {
            runners.push(Runner {
                partitions: vec![partition],
                links: vec![link],
                turn: DeviceTurn::default(),
            });
        } else {
            runners[runner].partitions.push(partition);
            runners[runner].links.push(link);
        }
    }
    order_device_runners(&devices, &mut runners);
    let ends = crossbeam::scope(|scope| {
        let handles = runners
            .into_iter()
            .map(|mut runner| {
                #[cfg(feature = "viz")]
                let tap = taps.next().expect("one collector per CPU runner");
                scope.spawn(move |_| {
                    let first = runner.partitions[0];
                    let end = catch_unwind(AssertUnwindSafe(|| {
                        run_one(
                            shared,
                            &runner.partitions,
                            &mut runner.links,
                            runner.turn,
                            #[cfg(feature = "viz")]
                            tap,
                        )
                    }));
                    match end {
                        Ok(end) => end,
                        Err(_) => {
                            // The peers may be waiting on this runner's partitions: tell them.
                            for link in &runner.links {
                                link.broadcast_failure(u64::MAX);
                            }
                            Err(vec![(
                                first,
                                RunnerError::own(
                                    u64::MAX,
                                    ExecutionError::WorkerPanicked { worker: first }.into(),
                                ),
                            )])
                        }
                    }
                })
            })
            .collect::<Vec<_>>();
        handles
            .into_iter()
            .map(|handle| handle.join())
            .collect::<Vec<_>>()
    })
    .map_err(|_| ExecutionError::WorkerChannelDisconnected)?;

    let mut done = Vec::new();
    let mut clocks = Vec::new();
    let mut capacity = None;
    #[cfg(feature = "cuda")]
    let mut planned = None;
    #[cfg(feature = "cuda")]
    let mut channel_faults = crate::device_capacity::ChannelFaults::default();
    let mut failures = Vec::new();
    for end in ends {
        match end.map_err(|_| ExecutionError::WorkerChannelDisconnected)? {
            Ok(Ended::Done(outcomes)) => done.extend(outcomes),
            Ok(Ended::TimedDone(timed)) => {
                done.extend(timed.outcomes);
                clocks.extend(timed.clocks);
            }
            Ok(Ended::Capacity(faults)) => capacity = Some(faults),
            #[cfg(feature = "cuda")]
            Ok(Ended::DeviceCapacity(faults, retry)) => {
                // Regular rounds broadcast the same reports to each runner; final imports
                // report only that runner's partitions. Union by global stream in either case.
                for fault in &faults {
                    if let CapacityFault::Device(fault) = fault {
                        channel_faults.extend(&fault.failure.channel_faults);
                    }
                }
                capacity = Some(faults);
                planned.get_or_insert(retry);
            }
            Err(errors) => failures.extend(errors),
        }
    }
    if let Some(error) = select_failure(&failures) {
        return Err(error);
    }
    #[cfg(feature = "cuda")]
    if let Some(CapacityFault::Device(primary)) = capacity
        .iter_mut()
        .flatten()
        .find(|fault| matches!(fault, CapacityFault::Device(_)))
    {
        primary.failure.channel_faults = channel_faults;
    }
    if let Some(faults) = capacity {
        return Ok(Attempt::Capacity {
            faults,
            #[cfg(feature = "cuda")]
            planned,
        });
    }
    done.sort_by_key(|outcome| outcome.slice.partition);
    if done.len() != shared.map.partitions() {
        return Err(ExecutionError::WorkerChannelDisconnected.into());
    }
    clocks.sort_unstable_by_key(|&(partition, _)| partition);
    Ok(Attempt::Done(
        done,
        clocks.into_iter().map(|(_, clock)| clock).collect(),
    ))
}

/// Runs one runner: a CPU partition, or every partition of one device.
fn run_one(
    shared: &Shared<'_>,
    partitions: &[usize],
    links: &mut [PeerLinks],
    _turn: DeviceTurn,
    #[cfg(feature = "viz")] tap: impl crate::viz::Collect,
) -> Result<Ended, Vec<(usize, RunnerError)>> {
    match shared.config.kinds[partitions[0]] {
        PartitionKind::Cpu { config: cpu } => {
            let task = CpuPartitionTask {
                image: shared.image,
                map: shared.map,
                config: cpu,
                observation_mode: shared.observation_mode,
                run_end: shared.run_end,
                minimum_lookahead_ns: shared.minimum_lookahead_ns,
                round_records: shared.config.round_records,
                timing: shared.config.timing,
                cross_channel_capacity: shared.config.cross_channel_capacity,
                capacity_floors: shared.floors,
            };
            match run_cpu_partition(
                &task,
                &mut links[0],
                #[cfg(feature = "viz")]
                tap,
                #[cfg(not(feature = "viz"))]
                (),
            ) {
                Ok(RunnerEnd::Done(outcome, None)) => Ok(Ended::Done(vec![*outcome])),
                Ok(RunnerEnd::Done(outcome, Some(clock))) => {
                    Ok(Ended::TimedDone(Box::new(TimedOutcomes {
                        outcomes: vec![*outcome],
                        clocks: vec![(partitions[0], clock)],
                    })))
                }
                Ok(RunnerEnd::Capacity(faults)) => Ok(Ended::Capacity(faults)),
                Err(error) => Err(vec![(partitions[0], error)]),
            }
        }
        #[cfg(feature = "cuda")]
        PartitionKind::Cuda { config } => {
            let task = DeviceTask {
                image: shared.image,
                map: shared.map,
                config,
                partitions,
                observation_mode: shared.observation_mode,
                exclusive_horizon_ns: shared.exclusive_horizon_ns,
                run_end: shared.run_end,
                minimum_lookahead_ns: shared.minimum_lookahead_ns,
                round_records: shared.config.round_records,
                timing: shared.config.timing && shared.map.partitions() > 1,
                retry: shared
                    .device_retry
                    .expect("a device partition has a retry state")
                    .clone(),
            };
            match run_device_partitions(task, links, _turn) {
                Ok(DeviceEnd::Done(outcomes, clocks)) if clocks.is_empty() => {
                    Ok(Ended::Done(outcomes))
                }
                Ok(DeviceEnd::Done(outcomes, clocks)) => {
                    Ok(Ended::TimedDone(Box::new(TimedOutcomes {
                        outcomes,
                        clocks,
                    })))
                }
                Ok(DeviceEnd::Capacity(faults, retry)) => Ok(Ended::DeviceCapacity(faults, retry)),
                Err(errors) => Err(errors),
            }
        }
    }
}

/// The error a failed attempt reports: the earliest failure, ties to the one a single device
/// would report (the least errored LP of a device partition), then to the lowest partition. A
/// runner that stopped because a peer failed reports nothing of its own, and a lost channel (a
/// peer that had already stopped) only when no partition reports a cause.
fn select_failure(failures: &[(usize, RunnerError)]) -> Option<PartitionError> {
    failures
        .iter()
        .filter(|(_, failure)| !failure.peer)
        .min_by_key(|(partition, failure)| {
            (
                failure.error
                    == PartitionError::Execution(ExecutionError::WorkerChannelDisconnected),
                failure.exchange,
                failure.rank,
                *partition,
            )
        })
        .map(|(_, failure)| failure.error.clone())
}

/// The run's output from every partition's outcome (ascending by partition).
fn finish(
    image: &SimulationImage,
    map: PartitionMap,
    outcomes: Vec<PartitionOutcome>,
    partition_clocks: Vec<PartitionClock>,
    capacity_restarts: u64,
    config: &PartitionedConfig,
    #[cfg(feature = "cuda")] device_retry: Option<DeviceRetry>,
) -> Result<PartitionedRun, PartitionError> {
    let round_records = config.round_records;
    let disagree = ExecutionError::InvalidPartition("partitions disagree on the rounds");
    let rounds = outcomes[0].rounds;
    if outcomes.iter().any(|outcome| outcome.rounds != rounds) {
        return Err(disagree.into());
    }
    let seeded_events = outcomes
        .iter()
        .map(|outcome| outcome.seeded_events)
        .collect::<Vec<_>>();
    if seeded_events.iter().sum::<u64>() != image.initial_events.len() as u64 {
        return Err(
            ExecutionError::InvalidPartition("every image event is seeded exactly once").into(),
        );
    }
    let mut records = Vec::new();
    if round_records {
        for round in 0..rounds as usize {
            let first = &outcomes[0].records[round];
            let mut merged = PartitionedRound {
                round: round as u64,
                frontier_ns: first.frontier_ns,
                exclusive_horizon_ns: first.exclusive_horizon_ns,
                events: 0,
                frames: Vec::new(),
                post_import_minimum_ns: None,
            };
            for outcome in &outcomes {
                let record = &outcome.records[round];
                if (record.frontier_ns, record.exclusive_horizon_ns)
                    != (merged.frontier_ns, merged.exclusive_horizon_ns)
                {
                    return Err(disagree.into());
                }
                merged.events += record.events;
                merged.frames.extend(record.frames.iter().copied());
                merged.post_import_minimum_ns =
                    match (merged.post_import_minimum_ns, record.post_import_minimum_ns) {
                        (Some(left), Some(right)) => Some(left.min(right)),
                        (left, right) => left.or(right),
                    };
            }
            records.push(merged);
        }
    }
    let totals = PartitionedTotals {
        partition_memory: outcomes.iter().map(|outcome| outcome.memory).collect(),
        rounds,
        events: outcomes.iter().map(|outcome| outcome.events).sum(),
        cross_records: outcomes.iter().map(|outcome| outcome.cross_records).sum(),
        capacity_restarts,
        seeded_events,
        relaunches: outcomes.iter().map(|outcome| outcome.relaunches).sum(),
        partition_clocks,
    };
    // Devices produce no diagnostic planes. Omit them from every slice of a run with device
    // partitions so a partial certificate cannot pass as complete.
    let any_device = config
        .kinds
        .iter()
        .any(|kind| !matches!(kind, PartitionKind::Cpu { .. }));
    Ok(PartitionedRun {
        map,
        result: PartitionedResult::Sliced(
            outcomes
                .into_iter()
                .map(|outcome| {
                    let mut slice = outcome.slice;
                    if any_device {
                        slice.diagnostics = None;
                    }
                    slice
                })
                .collect(),
        ),
        totals,
        rounds: records,
        cpu_totals: None,
        #[cfg(feature = "cuda")]
        device_retry_trace: device_retry
            .map(DeviceRetry::into_trace)
            .unwrap_or_default(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(feature = "viz")]
    #[test]
    fn viz_exchange_requires_all_production_but_no_peer_receipt() {
        use crate::partition::frame::FrameBuilder;
        use crate::partition::protocol::{Exchanged, RoundStatus};
        use crate::viz::{Collect, Drain, Record, Session, VizObserver};

        let image = crate::stage_sizing::tests::local_request_reply_image();
        let task = CpuPartitionTask {
            image: &image,
            map: &PartitionMap::from_owners(vec![0, 1], 2).unwrap(),
            config: CpuConfig::default(),
            observation_mode: ObservationMode::Summary,
            run_end: 5,
            minimum_lookahead_ns: Some(25),
            round_records: false,
            timing: false,
            cross_channel_capacity: None,
            capacity_floors: &BTreeMap::new(),
        };
        // Split the idle peer's real exchange to control both orderings without sleeps.
        for delay_send in [true, false] {
            let (tap, mut rx) = VizObserver::channel(vec![], 1);
            let mut tap = tap.with_host_headroom(1 << 20);
            let mut session = Session::new(&image, Some(5), &mut tap, &[1, 1], 2).unwrap();
            let mut ranks = session.ranks();
            let publisher = ranks.next().unwrap();
            let mut idle = ranks.next().unwrap();
            assert!(matches!(rx.try_recv(), Some(Record::Start { .. })));
            std::thread::scope(|scope| {
                let mut links = PeerLinks::mesh(2).into_iter();
                let mut rank0 = links.next().unwrap();
                let mut peer = links.next().unwrap();
                let task = &task;
                let runner = scope.spawn(move || run_cpu_partition(task, &mut rank0, publisher));
                assert!(matches!(
                    peer.exchange(0, RoundStatus::Running, None, vec![], None),
                    Ok(Exchanged::Continue {
                        frontier_ns: Some(4),
                        ..
                    })
                ));
                let receive = |peer: &mut PeerLinks| {
                    assert!(matches!(
                        peer.receive(1, RoundStatus::Running, None, None),
                        Ok(Exchanged::Continue {
                            frontier_ns: Some(29),
                            ..
                        })
                    ));
                };
                if delay_send {
                    receive(&mut peer);
                    assert!(rx.try_recv().is_none());
                }
                let mut worker = idle.worker(0);
                worker.root(None);
                worker.reply(0);
                idle.production(0, 4, 5, 0, Some(0), None);
                let frame = FrameBuilder::new(0, 1, 0, vec![]).finish();
                peer.send(1, &RoundStatus::Running, None, vec![Some(frame), None]);
                assert!(matches!(runner.join().unwrap(), Ok(RunnerEnd::Done(..))));
                assert!(matches!(
                    rx.try_recv(), Some(Record::Round(r))
                    if r.round == 0 && r.events == 1 && r.messages == 1
                        && r.partitions[0].sent == Some(29) && r.partitions[1].local.is_none()
                ));
                assert!(rx.try_recv().is_none());
                if !delay_send {
                    receive(&mut peer);
                }
            });
        }
    }

    #[cfg(feature = "viz")]
    #[test]
    fn viz_terminal_import_failure_invalidates_published_round() {
        use crate::viz::{Record, VizObserver};

        let mut image = crate::stage_sizing::tests::local_request_reply_image();
        // The emitted event crosses ranks after the cut. Only final slice assembly
        // sees both its imported key and the identical key already at the target.
        let collision = crate::run_scalar(&image, Some(5)).unwrap().pending_events[0];
        image.initial_events.push(collision);
        let config = PartitionedConfig::cpu(2, PartitionPolicy::Lpt, CpuConfig::default());
        let (tap, mut rx) = VizObserver::channel(vec![], 1);
        let mut tap = tap.with_host_headroom(1 << 20);
        let failure = run_partitioned_observed(&image, Some(5), &config, &mut tap).unwrap_err();
        assert_eq!(
            failure,
            PartitionError::Execution(ExecutionError::DuplicateEventKey(collision.key))
        );
        assert!(matches!(rx.try_recv(), Some(Record::Start { .. })));
        assert!(matches!(rx.try_recv(), Some(Record::Round(r)) if r.round == 0));
        assert!(matches!(
            rx.try_recv(),
            Some(Record::Invalidate { reason: 2, .. })
        ));
        assert!(rx.try_recv().is_none());
    }

    #[test]
    fn single_cpu_records_match_the_direct_run_and_scalar_rounds() {
        let image = crate::stage_sizing::tests::local_request_reply_image();
        for cut in [Some(0), Some(5), None] {
            let scalar = crate::run_scalar_rounds(&image, cut).unwrap();
            for workers in [1, 2] {
                let cpu = CpuConfig {
                    workers,
                    ..CpuConfig::default()
                };
                let mut config = PartitionedConfig::cpu(1, PartitionPolicy::Lpt, cpu);
                config.timing = true;
                let run = |config: &PartitionedConfig| {
                    crate::partition::run_partitioned(&image, cut, config, ObservationMode::Summary)
                        .unwrap()
                };
                let direct = run(&config);
                assert_eq!(direct.rounds.capacity(), 0);
                assert_eq!(
                    direct.result.clone().into_run_result(&image).unwrap(),
                    scalar.result
                );

                config.round_records = true;
                let recorded = run(&config);
                assert_eq!(recorded.result, direct.result);
                assert_eq!(recorded.totals, direct.totals);
                assert!(recorded.cpu_totals.is_some());
                assert_eq!(recorded.rounds.len(), scalar.rounds.len());
                assert_eq!(recorded.rounds.len() as u64, recorded.totals.rounds);
                for (index, (actual, expected)) in
                    recorded.rounds.iter().zip(&scalar.rounds).enumerate()
                {
                    assert_eq!(actual.round, index as u64);
                    assert_eq!(actual.frontier_ns, expected.frontier_ns);
                    assert_eq!(actual.exclusive_horizon_ns, expected.exclusive_horizon_ns);
                    assert_eq!(actual.events, expected.events_processed);
                    assert_eq!(actual.post_import_minimum_ns, Some(expected.frontier_ns));
                    assert_eq!(actual.frames.capacity(), 0);
                }
            }
        }
    }

    #[test]
    fn higher_device_runners_wait_for_the_lower_ordinals() {
        use crossbeam::channel::TryRecvError::{Disconnected, Empty};

        // GPU 0 is runner 3, GPU 2 is runner 0 and GPU 5 is runner 2. Runner 1 is CPU.
        let mut runners = [(); 4].map(|_| Runner::default());
        order_device_runners(&BTreeMap::from([(5, 2), (0, 3), (2, 0)]), &mut runners);
        let [middle, cpu, high, low] = runners.map(|runner| runner.turn);
        assert!(cpu.previous.is_none() && cpu.next.is_none());
        assert!(low.previous.is_none() && high.next.is_none());
        let middle_wait = middle.previous.as_ref().unwrap();
        let high_wait = high.previous.as_ref().unwrap();
        assert_eq!(middle_wait.try_recv(), Err(Empty));
        assert_eq!(high_wait.try_recv(), Err(Empty));

        drop(low);
        assert_eq!(middle_wait.try_recv(), Err(Disconnected));
        assert_eq!(high_wait.try_recv(), Err(Empty));
        drop(middle);
        assert_eq!(high_wait.try_recv(), Err(Disconnected));

        let mut lone = [Runner::default()];
        order_device_runners(&BTreeMap::from([(5, 0)]), &mut lone);
        assert!(lone[0].turn.previous.is_none() && lone[0].turn.next.is_none());
    }

    fn failure(exchange: u64, error: ExecutionError, peer: bool) -> RunnerError {
        RunnerError {
            exchange,
            error: error.into(),
            peer,
            rank: u64::MAX,
        }
    }

    /// A partition that fails tells its peers and stops; a peer that then cannot reach it sees a
    /// lost channel at the same exchange. The run reports the failure, not the lost channel,
    /// whichever partition index each has.
    #[test]
    fn a_lost_channel_never_hides_the_failure_that_caused_it() {
        let failed = ExecutionError::WorkerFailed {
            worker: 0,
            round: 3,
        };
        let lost = ExecutionError::WorkerChannelDisconnected;
        let failures = [
            (0, failure(4, lost, false)),
            (1, failure(4, lost, true)),
            (2, failure(4, failed, false)),
        ];
        assert_eq!(select_failure(&failures), Some(failed.into()));
        let earlier = ExecutionError::UnknownNode(crate::NodeId(7));
        let failures = [
            (0, failure(5, failed, false)),
            (1, failure(4, earlier, false)),
        ];
        assert_eq!(
            select_failure(&failures),
            Some(earlier.into()),
            "the earliest exchange wins"
        );
        let failures = [(0, failure(4, lost, false)), (1, failure(4, lost, true))];
        assert_eq!(
            select_failure(&failures),
            Some(lost.into()),
            "only a lost channel"
        );
    }
}
