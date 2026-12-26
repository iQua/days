//! Metal execution in bounded waves of safe-horizon rounds.
//!
//! The device derives each horizon, builds a stable worklist of active LPs and assigns one
//! lane to drain each LP in chronological order. Producers write remote events to channel
//! rings or stage them in an outbox. Targets merge those events only at the round boundary.
//! During execution the host waits once per wave. [`MetalRun`] records these waits separately
//! from the number of semantic rounds.

use std::collections::{BTreeMap, HashSet};
use std::error::Error;
use std::fmt;
use std::sync::{Arc, Mutex, MutexGuard};
use std::time::{Duration, Instant};

use objc2::rc::Retained;
use objc2::runtime::ProtocolObject;
use objc2_foundation::{NSArray, NSString};
use objc2_metal::{
    MTLBuffer, MTLCommandBuffer, MTLCommandBufferStatus, MTLCommandEncoder, MTLCommandQueue,
    MTLComputeCommandEncoder, MTLComputePipelineDescriptor, MTLComputePipelineState,
    MTLCreateSystemDefaultDevice, MTLDataType, MTLDevice, MTLDispatchType, MTLFunction,
    MTLFunctionConstantValues, MTLFunctionDescriptor, MTLFunctionOptions, MTLGPUFamily, MTLLibrary,
    MTLLinkedFunctions, MTLPipelineOption, MTLResourceOptions, MTLSize, MTLVisibleFunctionTable,
    MTLVisibleFunctionTableDescriptor,
};

use crate::device_capacity::{ChannelCapacityFloors, ChannelFaults};
use crate::device_compaction::{
    CompactionEntity, CompactionPlan, CompactionShape, metadata_region,
};
use crate::device_event_record::{
    CHANNEL_EVENT_WORDS, EVENT_WORDS, GENERATOR_EVENT_WORDS, SERVICE_EVENT_WORDS, StoredEventClass,
    decode_event_record,
};
use crate::device_mechanism::RoundKernel;
use crate::device_plane::ZeroPlane;
use crate::device_scheduler::{
    QUEUE_META_WORDS, prepare_device_schedulers, restore_device_scheduler,
};
use crate::device_sizing::{
    ACTIVE_STREAM_ENTRY_WORDS, ARENA_META_WORDS, ARRIVAL_WORDS, CHANNEL_BATCH_WORDS,
    DEPARTURE_WORDS, FLOW_WORDS, GENERATOR_WORDS, LINK_WORDS, LP_STATE_WORDS, LP_STREAM_META_WORDS,
    NODE_WORDS, OBSERVATION_META_WORDS, OBSERVED_WORDS, OUTBOUND_ENTRY_WORDS, OUTBOUND_META_WORDS,
    SUMMARY_COUNTERS, TCP_RANGE_WORDS, TCP_RECEIVER_WORDS,
};
use crate::planner_capacity::{
    PlannerCapacityContext, PlannerCapacityMode, StreamLayout, StreamState, TcpMinimumPacketSize,
};
use crate::{
    ArrivalDisposition, Backend, CapacityRetryRecord, CapacityWarmStart, DeviceCapacityCaps,
    DeviceCapacityFloors, Event, EventKey, EventKind, FlowGeneratorKind, FlowId, GeneratorStatus,
    GeneratorTermination, NodeId, NodeKind, ObservationMode, PacketArrivalObservation,
    PacketDeparture, PacketDescriptor, PacketKind, PayloadId, RunImage, RunResult, RunSummary,
    SimulationImage, TcpAckHeader, TcpCongestionControl, TcpDataHeader, TcpPhase, TcpReceiveRange,
    TcpTimerState,
};

const LANES: usize = 1_024;
// LP word 3 counts winning service children unless a capacity fault needs its arena.
const LP_SAME_TIME_CONTINUATIONS: usize = 3;
use crate::tcp_ledger_ring::{
    LEDGER_META_HEAD, LEDGER_META_HIGH_WATER, TCP_LEDGER_META_WORDS, TCP_LEDGER_RECORD_WORDS,
    ledger_high_water_vector,
};

/// One failed device attempt, carrying the retry-sizing evidence the failure produced.
///
/// Capacity faults carry the observed channel overflows and, for a ledger fault, the per-flow
/// occupancy vector from the failed attempt.
struct AttemptFailure {
    error: MetalError,
    ledger_high_water: Option<Vec<u32>>,
    channel_faults: ChannelFaults,
}

impl From<MetalError> for AttemptFailure {
    fn from(error: MetalError) -> Self {
        Self {
            error,
            ledger_high_water: None,
            channel_faults: ChannelFaults::default(),
        }
    }
}
// Bound each lane's work while allowing ordinary LP drains to finish in one dispatch.
const DEFAULT_TRANSITIONS_PER_DISPATCH: usize = 4_096;
// Eight SIMD32 groups amortize dispatch overhead without consuming the maximum 1,024-thread
// residency footprint. Work assignment depends only on compacted LP rank, so this is tunable.
const DEFAULT_ROUND_THREADS_PER_THREADGROUP: usize = 256;
// Command buffers retain the proven 16,384-attempt cap. Waves are deliberately much shorter:
// every attempt contains wide dispatches even after C_DONE makes them no-ops, so a 64-attempt
// device-state check bounds speculative tail waste while still amortizing one host synchronization
// across many semantic rounds. MAX_COMMAND_BUFFERS remains the absolute buffer-count bound when
// callers deliberately request shorter buffers.
const MAX_ENCODED_PAIRS_PER_COMMAND_BUFFER: usize = 16_384;
const MAX_ENCODED_PAIRS_PER_WAVE: usize = 64;
// Each gather thread copies one entity's live records. The group width is a multiple of
// the SIMD width and affects scheduling only. The plan fixes every destination offset.
const COMPACT_THREADS_PER_THREADGROUP: usize = 256;
const DEFAULT_ROUNDS_PER_COMMAND_BUFFER: usize = MAX_ENCODED_PAIRS_PER_COMMAND_BUFFER;
const MAX_COMMAND_BUFFERS: usize = 64;

static METAL_DEVICE_EXECUTION: Mutex<()> = Mutex::new(());
// Index by `(credit, selective, spray, swift, hpcc)`. Ordinary runs never compile optional
// libraries. A spray library also compiles selective recovery. Admission refuses Swift with
// spraying, and HPCC with selective recovery, spraying or Swift, so those slots stay empty.
type PipelineCache = [Mutex<Option<Arc<DirectMetal>>>; 32];
static METAL_DIRECT: PipelineCache = [const { Mutex::new(None) }; 32];

#[inline(always)]
const fn pipeline_cache_slot(
    credit: bool,
    selective: bool,
    spray: bool,
    swift: bool,
    hpcc: bool,
) -> usize {
    (credit as usize)
        | ((selective as usize) << 1)
        | ((spray as usize) << 2)
        | ((swift as usize) << 3)
        | ((hpcc as usize) << 4)
}

#[cfg(feature = "metal-test-hooks")]
std::thread_local! {
    static PANIC_AFTER_NEXT_EXECUTION: std::cell::Cell<bool> =
        const { std::cell::Cell::new(false) };
    /// High-water occupancy of the three dominant record arenas in the last completed run.
    ///
    /// The device counters live beyond the production control-buffer extent and exist only when
    /// `metal-test-hooks` is enabled. They are diagnostics, never decoded semantic state.
    static DOMINANT_ARENA_HIGH_WATER: std::cell::RefCell<Option<DominantArenaHighWater>> =
        const { std::cell::RefCell::new(None) };
}

/// Per-entity capacity and maximum live record count in one dominant device arena.
#[cfg(feature = "metal-test-hooks")]
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ArenaOccupancyHighWater {
    pub capacities: Vec<u64>,
    pub high_water: Vec<u64>,
}

/// Per-entity occupancy high-water for the three dominant device arenas.
///
/// This type and its readback exist only on the Metal test-hook surface. Vector order is planner
/// order: all channel/service/generator streams, all LP remote-staging rows, and all LP queues.
#[cfg(feature = "metal-test-hooks")]
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DominantArenaHighWater {
    pub stream_records: ArenaOccupancyHighWater,
    pub remote_staging: ArenaOccupancyHighWater,
    pub queue_records: ArenaOccupancyHighWater,
}

/// Acquires the supported process-wide Metal execution envelope.
///
/// The guard schedules device access rather than protecting Rust state, so a panic must not
/// prevent later callers from executing.
pub(crate) fn metal_device_execution_guard() -> MutexGuard<'static, ()> {
    METAL_DEVICE_EXECUTION
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// Arms a one-shot panic after this thread's next successful Metal execution.
///
/// This test-only hook fires before readback while the process-wide execution guard remains held.
#[cfg(feature = "metal-test-hooks")]
#[doc(hidden)]
pub fn panic_after_next_execution_for_testing() {
    PANIC_AFTER_NEXT_EXECUTION.with(|armed| armed.set(true));
}

#[cfg(feature = "metal-test-hooks")]
fn panic_after_execution_if_requested() {
    if PANIC_AFTER_NEXT_EXECUTION.with(std::cell::Cell::take) {
        panic!("injected panic after Metal execution");
    }
}

/// Returns and clears the dominant-arena occupancy high-water from the last completed run.
#[cfg(feature = "metal-test-hooks")]
#[doc(hidden)]
pub fn take_dominant_arena_high_water_for_testing() -> Option<DominantArenaHighWater> {
    DOMINANT_ARENA_HIGH_WATER.with(|high_water| high_water.borrow_mut().take())
}

#[cfg(feature = "metal-test-hooks")]
fn reset_dominant_arena_high_water() {
    DOMINANT_ARENA_HIGH_WATER.with(|high_water| *high_water.borrow_mut() = None);
}

/// One dispatch in a round attempt, in encoding order.
///
/// A full-grid sweep writes one partial per threadgroup. A single threadgroup then combines
/// the partials. The serial compute encoder orders those dispatches, just as it orders
/// `days_round_prepare` before `days_round` reads the worklist. No kernel needs a barrier
/// between threadgroups.
///
/// [`AttemptKernel::encoded`] selects all twelve dispatches for heap plans. Stream producers
/// write directly to channel rings and `TargetMerge` publishes their writes, so stream plans
/// skip `ExchangePrefix` and `ExchangeScatter`. This leaves ten dispatches under Full
/// observation. Summary also skips `FinalControlSweep`, leaving nine.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum AttemptKernel {
    HorizonSweep,
    Horizon,
    RoundReset,
    Compaction,
    DrainExecute,
    ContinuationControlSweep,
    ContinuationControl,
    ExchangePrefix,
    ExchangeScatter,
    TargetMerge,
    FinalControlSweep,
    FinalControl,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum DispatchGeometry {
    FixedControl,
    /// [`crate::device_sizing::CONTROL_SWEEP_BLOCKS`] threadgroups of [`LANES`] threads.
    ControlSweep,
    ActiveWorklist,
    Parallel,
}

impl DispatchGeometry {
    const fn threads_per_threadgroup(self, parallel_threads: usize) -> usize {
        match self {
            Self::FixedControl | Self::ControlSweep => LANES,
            Self::ActiveWorklist | Self::Parallel => parallel_threads,
        }
    }
}

const ATTEMPT_DISPATCHES: [(AttemptKernel, DispatchGeometry); 12] = [
    (AttemptKernel::HorizonSweep, DispatchGeometry::ControlSweep),
    (AttemptKernel::Horizon, DispatchGeometry::FixedControl),
    (AttemptKernel::RoundReset, DispatchGeometry::Parallel),
    (AttemptKernel::Compaction, DispatchGeometry::Parallel),
    (
        AttemptKernel::DrainExecute,
        DispatchGeometry::ActiveWorklist,
    ),
    (
        AttemptKernel::ContinuationControlSweep,
        DispatchGeometry::ControlSweep,
    ),
    (
        AttemptKernel::ContinuationControl,
        DispatchGeometry::FixedControl,
    ),
    (
        AttemptKernel::ExchangePrefix,
        DispatchGeometry::FixedControl,
    ),
    (AttemptKernel::ExchangeScatter, DispatchGeometry::Parallel),
    (AttemptKernel::TargetMerge, DispatchGeometry::Parallel),
    (
        AttemptKernel::FinalControlSweep,
        DispatchGeometry::ControlSweep,
    ),
    (AttemptKernel::FinalControl, DispatchGeometry::FixedControl),
];

impl AttemptKernel {
    const fn metal_kernel(self) -> MetalKernel {
        match self {
            Self::HorizonSweep => MetalKernel::HorizonSweep,
            Self::Horizon => MetalKernel::Horizon,
            Self::RoundReset => MetalKernel::RoundReset,
            Self::Compaction => MetalKernel::RoundPrepare,
            Self::DrainExecute => MetalKernel::Round,
            Self::ContinuationControlSweep => MetalKernel::ControlSweep,
            Self::ContinuationControl => MetalKernel::Control,
            Self::ExchangePrefix => MetalKernel::ExchangePrefix,
            Self::ExchangeScatter => MetalKernel::ExchangeScatter,
            Self::TargetMerge => MetalKernel::ExchangeMerge,
            Self::FinalControlSweep => MetalKernel::FinalizeSweep,
            Self::FinalControl => MetalKernel::Finalize,
        }
    }

    /// Whether a plan encodes this dispatch. Both inputs are lowered-plan policy
    /// ([`crate::device_sizing::finalize_sweep_required`],
    /// [`crate::device_sizing::staged_exchange_required`]), decided once per run.
    const fn encoded(self, finalize_sweep_required: bool, staged_exchange_required: bool) -> bool {
        match self {
            Self::FinalControlSweep => finalize_sweep_required,
            Self::ExchangePrefix | Self::ExchangeScatter => staged_exchange_required,
            _ => true,
        }
    }

    /// The pipeline this dispatch uses in a run whose round kernel build is `round_kernel`.
    const fn metal_kernel_for(self, round_kernel: RoundKernel) -> MetalKernel {
        match (self.metal_kernel(), round_kernel) {
            (MetalKernel::Round, RoundKernel::Mechanisms) => MetalKernel::RoundMechanisms,
            (kernel, _) => kernel,
        }
    }
}

/// The executor stores each pipeline at index `kernel as usize`. The plan's link
/// control selects the ordinary or credit library. Each specializes `days_round` for both
/// values of `DAYS_MECHANISMS`. Capped runs can also specialize the exchange merge to track
/// channel occupancy.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum MetalKernel {
    /// Scan the future-event list roots across the full grid.
    HorizonSweep,
    Horizon,
    /// Reset per-LP and per-channel state and count eligible LPs by threadgroup.
    RoundReset,
    RoundPrepare,
    /// Plain `days_round` with the optional mechanisms compiled out (`DAYS_MECHANISMS = false`).
    Round,
    /// Scan round-control state across the full grid.
    ControlSweep,
    Control,
    ExchangePrefix,
    ExchangeScatter,
    ExchangeMerge,
    /// Scan finalization state across the full grid.
    FinalizeSweep,
    Finalize,
    /// [`DirectMetal::compact`] gathers live records only after the attempt passes error
    /// screening. This dispatch runs outside the round loop.
    CompactGather,
    /// `days_round` with `DAYS_MECHANISMS = true`. Images with DCQCN, RoCE, stages, ECN
    /// marking, PFC or hop-by-hop credits use this pipeline in place of [`Self::Round`].
    RoundMechanisms,
}

impl MetalKernel {
    /// In discriminant order, so `ALL[kernel as usize] == kernel`.
    const ALL: [Self; 14] = [
        Self::HorizonSweep,
        Self::Horizon,
        Self::RoundReset,
        Self::RoundPrepare,
        Self::Round,
        Self::ControlSweep,
        Self::Control,
        Self::ExchangePrefix,
        Self::ExchangeScatter,
        Self::ExchangeMerge,
        Self::FinalizeSweep,
        Self::Finalize,
        Self::CompactGather,
        Self::RoundMechanisms,
    ];

    const fn entry_point(self) -> &'static str {
        match self {
            Self::HorizonSweep => "days_horizon_sweep",
            Self::Horizon => "days_horizon",
            Self::RoundReset => "days_round_reset",
            Self::RoundPrepare => "days_round_prepare",
            Self::Round | Self::RoundMechanisms => "days_round",
            Self::ControlSweep => "days_round_control_sweep",
            Self::Control => "days_round_control",
            Self::ExchangePrefix => "days_exchange_prefix",
            Self::ExchangeScatter => "days_exchange_scatter",
            Self::ExchangeMerge => "days_exchange_merge",
            Self::FinalizeSweep => "days_round_finalize_sweep",
            Self::Finalize => "days_round_finalize",
            Self::CompactGather => "days_compact_gather",
        }
    }

    /// The `DAYS_MECHANISMS` function-constant value this pipeline is specialized with, for the
    /// `days_round` builds; `None` for every entry point that does not read that constant.
    const fn mechanisms_constant(self) -> Option<bool> {
        match self {
            Self::Round => Some(false),
            Self::RoundMechanisms => Some(true),
            _ => None,
        }
    }

    /// Whether a run whose round kernel build is `round_kernel` can dispatch this pipeline.
    const fn dispatched_by(self, round_kernel: RoundKernel) -> bool {
        !matches!(
            (self, round_kernel),
            (Self::Round, RoundKernel::Mechanisms) | (Self::RoundMechanisms, RoundKernel::Plain)
        )
    }

    /// The pipeline's name in diagnostics: its entry point, and for the mechanisms build of
    /// `days_round` the function constant as well.
    const fn label(self) -> &'static str {
        match self {
            Self::RoundMechanisms => "days_round[DAYS_MECHANISMS]",
            _ => self.entry_point(),
        }
    }

    /// The width every dispatch of this kernel uses; [`ATTEMPT_DISPATCHES`] must agree.
    const fn threadgroup_width(self) -> ThreadgroupWidth {
        match self {
            Self::HorizonSweep
            | Self::Horizon
            | Self::ControlSweep
            | Self::Control
            | Self::ExchangePrefix
            | Self::FinalizeSweep
            | Self::Finalize => ThreadgroupWidth::Lanes,
            Self::RoundReset
            | Self::RoundPrepare
            | Self::Round
            | Self::RoundMechanisms
            | Self::ExchangeScatter
            | Self::ExchangeMerge => ThreadgroupWidth::Round,
            Self::CompactGather => ThreadgroupWidth::Compact,
        }
    }

    /// Checks this kernel's pipeline against the threadgroup it is dispatched with.
    ///
    /// The host sets no dynamic threadgroup memory, so the pipeline's static allocation is its
    /// whole threadgroup-memory demand. `round_threads` is `None` at pipeline creation, when only
    /// the fixed widths are known; every run checks again with its configured width. A fixed
    /// width or memory demand the device cannot meet is `Unavailable`; a configured round width a
    /// pipeline cannot run is a `Validation` error.
    fn check_limits(
        self,
        limits: PipelineLimits,
        round_threads: Option<usize>,
    ) -> Result<(), MetalError> {
        let name = self.label();
        if limits.static_threadgroup_memory > limits.device_threadgroup_memory {
            return Err(MetalError::Unavailable(format!(
                "{name} pipeline needs {} bytes of threadgroup memory, but the device exposes \
                 only {}",
                limits.static_threadgroup_memory, limits.device_threadgroup_memory
            )));
        }
        let width = self.threadgroup_width();
        let Some(threads) = width.threads(round_threads) else {
            return Ok(());
        };
        if threads <= limits.max_total_threads {
            return Ok(());
        }
        Err(match width {
            ThreadgroupWidth::Round => MetalError::Validation(format!(
                "round_threads_per_threadgroup {threads} exceeds the supported maximum {} of the \
                 {name} pipeline",
                limits.max_total_threads
            )),
            ThreadgroupWidth::Lanes | ThreadgroupWidth::Compact => {
                MetalError::Unavailable(format!(
                    "{name} pipeline supports only {} threads per threadgroup, but is dispatched \
                     with {threads}",
                    limits.max_total_threads
                ))
            }
        })
    }
}

/// The threadgroup width a pipeline is dispatched with.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ThreadgroupWidth {
    /// [`LANES`]: the control scans and their full-grid sweeps.
    Lanes,
    /// [`MetalConfig::round_threads_per_threadgroup`], known only per run.
    Round,
    /// [`COMPACT_THREADS_PER_THREADGROUP`]: the readback gather.
    Compact,
}

impl ThreadgroupWidth {
    const fn threads(self, round_threads: Option<usize>) -> Option<usize> {
        match self {
            Self::Lanes => Some(LANES),
            Self::Round => round_threads,
            Self::Compact => Some(COMPACT_THREADS_PER_THREADGROUP),
        }
    }
}

/// What Metal reports for one pipeline on one device.
#[derive(Clone, Copy, Debug)]
struct PipelineLimits {
    max_total_threads: usize,
    static_threadgroup_memory: usize,
    device_threadgroup_memory: usize,
}
const NONE: u64 = u64::MAX;
const PACKET_ECN_FLAG: u64 = 1_u64 << 63;
const PACKET_KIND_MASK: u64 =
    !(PACKET_ECN_FLAG | crate::device_spray::PK_SPRAY_VALID | crate::device_spray::PK_SPRAY_MASK);
/// Params word holding the absolute word offset of the per-flow receiver state in `tcp_state`.
const PARAM_RECEIVER_OFFSET: usize = 28;
/// Params word holding the absolute word offset of the per-flow ledger metadata in `tcp_state`.
const PARAM_LEDGER_META_OFFSET: usize = 29;
/// Offset in `scheduler_state` for PFC (untagged) or credits (tagged), or `NONE` for neither.
const PARAM_PFC_OFFSET: usize = 32;
/// Offset of the RoCE receiver region in `tcp_state`, or `NONE` without queue-pair receivers.
const PARAM_ROCE_OFFSET: usize = 33;
/// Offset of the stage region in `tcp_state`, or `NONE` without stages.
/// The test-hook high-water words follow it.
const PARAM_STAGE_OFFSET: usize = 34;
const PARAM_SPRAY_OFFSET: usize = 40;
/// HPCC region offset in `tcp_state`. It shares the spray word, because no image has both.
const PARAM_HPCC_OFFSET: usize = PARAM_SPRAY_OFFSET;
const PARAM_ROUND_THREADS: usize = 30;

const CONTROL_ERROR: usize = 0;
const CONTROL_ERROR_ARENA: usize = 1;
const CONTROL_ERROR_NODE: usize = 2;
const CONTROL_ERROR_CAPACITY: usize = 3;
const CONTROL_ERROR_DEMAND: usize = 19;
/// The kernels store a semantic fault as `ERROR_SEMANTIC + code` in the error word.
const ERROR_SEMANTIC: u64 = 3;
/// Semantic code 42 (raw word 45) identifies a channel ordering violation by channel stream
/// index or a TCP ledger sequence overflow by `NONE`. Neither value identifies an LP.
const ERROR_CHANNEL_ORDER: u64 = ERROR_SEMANTIC + 42;
const CONTROL_DONE: usize = 4;
const CONTROL_RUN_END_LO: usize = 7;
const CONTROL_RUN_END_HI: usize = 8;
const CONTROL_ROUNDS: usize = 9;
const CONTROL_FRONTIER: usize = 16;
const CONTROL_CONTINUATION: usize = 17;
const CONTROL_RELAUNCHES: usize = 18;
const CONTROL_WORDS: usize = 20;
const CONTROL_INDIRECT_OFFSET_WORDS: usize = CONTROL_WORDS;
const CONTROL_STORAGE_WORDS: usize = CONTROL_WORDS + 2;

type RawMetalBuffer = Retained<ProtocolObject<dyn MTLBuffer>>;
type MetalPipeline = Retained<ProtocolObject<dyn MTLComputePipelineState>>;

/// Bounded device arena reported by a production Metal capacity fault.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MetalArena {
    Fel,
    ChannelInbox,
    ServiceStream,
    GeneratorStream,
    Queue,
    Outbox,
    Worklist,
    ObservedPackets,
    Departures,
    Arrivals,
    TcpReceiverRanges,
    TcpSegmentLedger,
    RemoteStaging,
}

impl fmt::Display for MetalArena {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::Fel => "FEL",
            Self::ChannelInbox => "channel inbox stream",
            Self::ServiceStream => "service stream",
            Self::GeneratorStream => "generator stream",
            Self::Queue => "queue",
            Self::Outbox => "remote outbox",
            Self::Worklist => "active worklist",
            Self::ObservedPackets => "observed-packet log",
            Self::Departures => "departure log",
            Self::Arrivals => "arrival log",
            Self::TcpReceiverRanges => "TCP receiver range arena",
            Self::TcpSegmentLedger => "TCP segment ledger",
            Self::RemoteStaging => "per-LP remote staging",
        })
    }
}

/// Production Metal execution failure. No partial [`RunResult`] is returned.
#[derive(Debug, Eq, PartialEq)]
pub enum MetalError {
    Validation(String),
    Unavailable(String),
    CapacityExceeded {
        arena: MetalArena,
        node: Option<NodeId>,
        flow: Option<FlowId>,
        stream: Option<usize>,
        capacity: usize,
        demand: usize,
    },
    RetryFailed {
        error: Box<MetalError>,
        capacity_retry_trace: Vec<CapacityRetryRecord<MetalArena>>,
    },
    TransitionLimitExceeded {
        node: NodeId,
        capacity: usize,
    },
    RoundLimitExceeded {
        capacity: usize,
    },
    /// The host detected a stage, link-control region, DCQCN or RoCE row, or live packet
    /// requiring the mechanisms kernel in a plan selected for the plain kernel. It rejects
    /// the plan before upload (`device_mechanism::plain_round_kernel_refusal`).
    MechanismsKernelRequired {
        node: Option<NodeId>,
    },
    DeviceExecution {
        code: u64,
        node: Option<NodeId>,
    },
    /// The plan exceeds the device's recommended working set or a lower configured
    /// [`MetalConfig::max_device_bytes`]. Refuse it before allocating device buffers.
    /// Exceeding the working set can cause a command buffer to fail or complete with
    /// missing writes, leaving the round loop unable to make progress.
    DeviceMemoryExceeded {
        planned_bytes: usize,
        limit_bytes: usize,
    },
}

impl fmt::Display for MetalError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Validation(message) => write!(formatter, "invalid Metal image: {message}"),
            Self::Unavailable(message) => write!(formatter, "Metal backend unavailable: {message}"),
            Self::CapacityExceeded {
                arena,
                node,
                flow,
                stream,
                capacity,
                demand,
            } => {
                if let Some(stream) = stream {
                    write!(
                        formatter,
                        "Metal {arena} capacity of {capacity} records exceeded at stream {stream}; observed demand {demand}"
                    )
                } else if let Some(flow) = flow {
                    write!(
                        formatter,
                        "Metal {arena} capacity of {capacity} records exceeded at flow {flow:?}; observed demand {demand}"
                    )
                } else if let Some(node) = node {
                    write!(
                        formatter,
                        "Metal {arena} capacity of {capacity} records exceeded at LP {node:?}; observed demand {demand}"
                    )
                } else {
                    write!(
                        formatter,
                        "Metal {arena} capacity of {capacity} records exceeded; observed demand {demand}"
                    )
                }
            }
            Self::RetryFailed {
                error,
                capacity_retry_trace,
            } => write!(
                formatter,
                "Metal execution failed after {} capacity retries: {error}",
                capacity_retry_trace.len()
            ),
            Self::TransitionLimitExceeded { node, capacity } => write!(
                formatter,
                "Metal LP {node:?} exceeded the per-round transition continuation capacity of \
                 {capacity}"
            ),
            Self::RoundLimitExceeded { capacity } => write!(
                formatter,
                "Metal bounded-wave encoding exhausted its capacity of {capacity} rounds before \
                 termination"
            ),
            Self::MechanismsKernelRequired { node } => {
                write!(
                    formatter,
                    "Metal plain round kernel refused: the plan holds DCQCN or PFC state"
                )?;
                if let Some(node) = node {
                    write!(formatter, " at LP {node:?}")?;
                }
                write!(
                    formatter,
                    "; the image requires the mechanisms round kernel"
                )
            }
            Self::DeviceMemoryExceeded {
                planned_bytes,
                limit_bytes,
            } => write!(
                formatter,
                "Metal plan needs {planned_bytes} bytes of device memory, over its limit of \
                 {limit_bytes} bytes; cut the run earlier, use Summary observation, or cap the \
                 arenas"
            ),
            Self::DeviceExecution { code, node } => {
                write!(
                    formatter,
                    "Metal transition kernel reported semantic error {code}"
                )?;
                if let Some(node) = node {
                    write!(formatter, " at LP {node:?}")?;
                }
                Ok(())
            }
        }
    }
}

impl Error for MetalError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::RetryFailed { error, .. } => Some(error.as_ref()),
            _ => None,
        }
    }
}

impl MetalError {
    fn with_retry_trace(self, capacity_retry_trace: &[CapacityRetryRecord<MetalArena>]) -> Self {
        if capacity_retry_trace.is_empty() {
            self
        } else {
            Self::RetryFailed {
                error: Box::new(self),
                capacity_retry_trace: capacity_retry_trace.to_vec(),
            }
        }
    }
}

/// Physical capacity and bounded-wave encoding policy for one Metal run.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MetalConfig {
    /// Enables the stream-decomposed FEL. When false, every event uses the retained exact heap and
    /// the original target-owned exchange merge, providing an identical-binary ablation.
    pub streams_enabled: bool,
    /// Optional caps for large capacities derived from the complete image. Exact legacy
    /// `max_*` overrides below retain precedence when both forms are specified.
    pub capacity_caps: DeviceCapacityCaps,
    /// Internal lower bounds raised by deterministic capacity retries. Callers normally leave
    /// these zeroed.
    #[doc(hidden)]
    pub capacity_floors: DeviceCapacityFloors,
    /// Maximum number of all-or-nothing replacement attempts after capacity faults. Zero selects
    /// strict single-shot execution. Each retry can grow several observed channel overflows.
    pub max_capacity_retries: usize,
    /// Optional exact per-LP FEL capacity override. Raising the derived default consumes more
    /// device memory; lowering it retains an explicit device capacity fault on overflow.
    pub max_fel_events_per_lp: Option<usize>,
    /// Optional exact starting capacity applied independently to every incoming-channel stream.
    /// Lowering it retains an explicit device capacity fault; targeted retries raise the observed streams.
    /// This has no effect when streams are disabled.
    pub max_channel_events_per_stream: Option<usize>,
    /// Optional exact per-LP packet-queue capacity override, with the same memory/fault tradeoff.
    pub max_queue_packets_per_lp: Option<usize>,
    /// Optional bound for all remote children produced in one round.
    pub max_outbox_events: Option<usize>,
    /// Optional bound applied independently to full-mode observed, departure, and arrival logs.
    pub max_observations: Option<usize>,
    /// Physical transition budget for each active LP lane in one `days_round` dispatch. Exhausting
    /// the budget relaunches the same semantic round with its horizon, worklist, FELs, and
    /// producer-local outboxes preserved.
    pub max_transitions_per_lp_per_round: usize,
    /// Threads per threadgroup for parallel round and exchange dispatches. Correctness is
    /// independent of this geometry; the value must be a nonzero multiple of the device execution
    /// width and no larger than the round pipelines support.
    pub round_threads_per_threadgroup: usize,
    /// Requested encoded round attempts per command buffer. Production execution clamps this to
    /// 16,384 independently of caller configuration.
    pub rounds_per_command_buffer: usize,
    /// Optional hard cap overriding the conservative encoded round bound.
    pub max_rounds: Option<usize>,
    /// Optional limit on the bytes one plan may place on the device, below the device's own
    /// recommended working set (which always applies). A plan over the limit is refused with
    /// [`MetalError::DeviceMemoryExceeded`] before any buffer is allocated.
    pub max_device_bytes: Option<usize>,
    /// Test-only: dispatch this round kernel build instead of the one the image selects. Forcing
    /// [`RoundKernel::Plain`] onto an image with DCQCN, PFC or credit state must fail closed.
    #[doc(hidden)]
    #[cfg(feature = "metal-test-hooks")]
    pub round_kernel_override: Option<RoundKernel>,
}

impl Default for MetalConfig {
    fn default() -> Self {
        Self {
            streams_enabled: true,
            capacity_caps: DeviceCapacityCaps::default(),
            capacity_floors: DeviceCapacityFloors::default(),
            max_capacity_retries: 16,
            max_fel_events_per_lp: None,
            max_channel_events_per_stream: None,
            max_queue_packets_per_lp: None,
            max_outbox_events: None,
            max_observations: None,
            max_transitions_per_lp_per_round: DEFAULT_TRANSITIONS_PER_DISPATCH,
            round_threads_per_threadgroup: DEFAULT_ROUND_THREADS_PER_THREADGROUP,
            rounds_per_command_buffer: DEFAULT_ROUNDS_PER_COMMAND_BUFFER,
            max_rounds: None,
            max_device_bytes: None,
            #[cfg(feature = "metal-test-hooks")]
            round_kernel_override: None,
        }
    }
}

impl MetalConfig {
    fn raise_capacity(&mut self, arena: MetalArena, capacity: usize, grown: usize) {
        match arena {
            MetalArena::Fel => {
                crate::device_capacity::raise_override_cap_or_floor(
                    &mut self.max_fel_events_per_lp,
                    &mut self.capacity_caps.fallback_fel_events_per_lp,
                    &mut self.capacity_floors.fallback_fel_events_per_lp,
                    capacity,
                    grown,
                );
            }
            MetalArena::ChannelInbox => {
                unreachable!("channel capacity retries use per-stream floors")
            }
            MetalArena::ServiceStream => {
                self.capacity_floors.service_events_per_stream =
                    self.capacity_floors.service_events_per_stream.max(grown);
            }
            MetalArena::GeneratorStream => {
                self.capacity_floors.generator_events_per_stream =
                    self.capacity_floors.generator_events_per_stream.max(grown);
            }
            MetalArena::Queue => {
                crate::device_capacity::raise_override_cap_or_floor(
                    &mut self.max_queue_packets_per_lp,
                    &mut self.capacity_caps.queue_packets_per_lp,
                    &mut self.capacity_floors.queue_packets_per_lp,
                    capacity,
                    grown,
                );
            }
            MetalArena::Outbox => {
                crate::device_capacity::raise_override_cap_or_floor(
                    &mut self.max_outbox_events,
                    &mut self.capacity_caps.outbox_events_total,
                    &mut self.capacity_floors.outbox_events_total,
                    capacity,
                    grown,
                );
            }
            MetalArena::Worklist => {
                self.capacity_floors.worklist_entries_total =
                    self.capacity_floors.worklist_entries_total.max(grown);
            }
            MetalArena::ObservedPackets | MetalArena::Departures | MetalArena::Arrivals => {
                crate::device_capacity::raise_override_cap_or_floor(
                    &mut self.max_observations,
                    &mut self.capacity_caps.observation_events_per_lp,
                    &mut self.capacity_floors.observation_events,
                    capacity,
                    grown,
                );
            }
            MetalArena::TcpReceiverRanges | MetalArena::TcpSegmentLedger => {
                unreachable!("TCP capacity retries use per-flow floors")
            }
            MetalArena::RemoteStaging => {
                crate::device_capacity::raise_override_cap_or_floor(
                    &mut self.max_outbox_events,
                    &mut self.capacity_caps.remote_staging_events_per_lp,
                    &mut self.capacity_floors.remote_staging_events_per_lp,
                    capacity,
                    grown,
                );
            }
        }
    }
}

/// Replay max(override, floor) for each arena. The outbox override sizes two
/// arenas. Per-flow and per-stream capacities travel in their own vectors.
fn converged_capacity_floors(config: &MetalConfig) -> DeviceCapacityFloors {
    let floors = config.capacity_floors;
    let producer = config.max_outbox_events.unwrap_or(0);
    DeviceCapacityFloors {
        fallback_fel_events_per_lp: floors
            .fallback_fel_events_per_lp
            .max(config.max_fel_events_per_lp.unwrap_or(0)),
        queue_packets_per_lp: floors
            .queue_packets_per_lp
            .max(config.max_queue_packets_per_lp.unwrap_or(0)),
        channel_events_per_stream: floors
            .channel_events_per_stream
            .max(config.max_channel_events_per_stream.unwrap_or(0)),
        remote_staging_events_per_lp: floors.remote_staging_events_per_lp.max(producer),
        outbox_events_total: floors.outbox_events_total.max(producer),
        observation_events: floors
            .observation_events
            .max(config.max_observations.unwrap_or(0)),
        ..floors
    }
}

/// Exact planned Metal event-arena footprint for one run.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct MetalMemoryLayout {
    pub streams_enabled: bool,
    pub legacy_heap_event_slots: usize,
    pub fallback_heap_event_slots: usize,
    /// Every unproven initial/checkpoint pending is loaded into the fallback heap.
    pub checkpoint_fallback_events: usize,
    pub channel_stream_event_slots: usize,
    pub service_stream_event_slots: usize,
    pub generator_stream_event_slots: usize,
    pub heap_arena_bytes: usize,
    pub stream_arena_bytes: usize,
    pub legacy_heap_arena_bytes: usize,
}

impl MetalMemoryLayout {
    pub fn total_event_arena_bytes(self) -> usize {
        self.heap_arena_bytes
            .saturating_add(self.stream_arena_bytes)
    }

    pub fn delta_from_legacy_heap_bytes(self) -> i128 {
        self.total_event_arena_bytes() as i128 - self.legacy_heap_arena_bytes as i128
    }
}

/// Complete production Metal result and bounded-wave submission diagnostics.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MetalRun {
    pub result: RunResult,
    /// Capacity faults from discarded attempts, in deterministic retry order.
    pub capacity_retry_trace: Vec<CapacityRetryRecord<MetalArena>>,
    /// Pass this run's converged sizing hints to
    /// [MetalExecutor::run_with_observations_warm_started] on the same image.
    pub capacity_warm_start: CapacityWarmStart,
    /// Ascending final-plan channel capacity levels after all targeted retries.
    pub channel_stream_capacity_distribution: Vec<crate::ChannelStreamCapacityLevel>,
    pub rounds: u64,
    pub transitions: u64,
    /// Same-time `TxReady` children that win the next selection after `TxComplete`,
    /// including those requeued at the transition limit.
    pub same_time_continuations: u64,
    /// Physical round attempts encoded into submitted command buffers, including termination and
    /// speculative no-op tail attempts.
    pub encoded_attempts: u64,
    /// Encoded `days_round` continuation dispatches beyond the first launch per round.
    pub continuation_relaunches: u64,
    /// `waitUntilCompleted()` calls, exactly one after each committed bounded wave, including the
    /// final completion wait.
    pub wave_boundary_syncs: u64,
    /// Wave-boundary waits after which the next wave resumed the same semantic round.
    pub mid_round_wave_boundary_syncs: u64,
    /// Host time spent encoding and committing bounded command-buffer waves.
    pub host_encode_submit_ns: u64,
    /// Sum of Metal command-buffer GPU timestamp intervals.
    pub device_ns: u64,
    /// Wall time from the first encode through final device completion. Image planning, pipeline
    /// creation, and final Rust result normalization are intentionally outside this interval.
    pub wall_ns: u64,
    /// Exact record and metadata bytes planned for the fallback heap and monotone streams.
    pub memory_layout: MetalMemoryLayout,
    /// The plain or mechanisms round kernel dispatched for this run.
    pub round_kernel: RoundKernel,
}

/// Run Metal Summary. Calls serialize through readback and share cached pipelines.
pub fn run_metal<'image>(
    image: impl Into<RunImage<'image>>,
    exclusive_horizon_ns: Option<u64>,
    config: MetalConfig,
) -> Result<MetalRun, MetalError> {
    run_metal_with_observations(
        image,
        exclusive_horizon_ns,
        config,
        ObservationMode::Summary,
    )
}

/// Run with explicit retention. Execution serializes through readback.
pub fn run_metal_with_observations<'image>(
    image: impl Into<RunImage<'image>>,
    exclusive_horizon_ns: Option<u64>,
    config: MetalConfig,
    observation_mode: ObservationMode,
) -> Result<MetalRun, MetalError> {
    let run_image = image.into();
    let img = run_image.image();
    let credit = crate::device_pfc::image_has_credit(img);
    let selective = img.has_selective_roce();
    let spray = img.has_spray();
    let swift = crate::device_mechanism::mechanism_flags(img)
        & crate::device_mechanism::MECHANISM_SWIFT
        != 0;
    let hpcc = crate::device_hpcc::image_has_hpcc(img);
    MetalExecutor::cached(credit, selective, spray, swift, hpcc)?.run_with_observations(
        run_image,
        exclusive_horizon_ns,
        config,
        observation_mode,
    )
}

/// Cached production pipelines and queue. Execution serializes through readback.
/// Every run uses fresh state buffers, isolating faults between runs.
pub struct MetalExecutor {
    direct: Arc<DirectMetal>,
    initialization_timings: MetalInitializationTimings,
}

/// One-time costs paid while constructing a reusable [`MetalExecutor`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MetalInitializationTimings {
    /// Device, queue, capability validation, and other non-pipeline initialization.
    pub device_queue_setup_ns: u64,
    /// Runtime MSL library compilation and compute-pipeline creation for all production phases.
    pub pipeline_creation_ns: u64,
    /// Whether this wrapper reused the process-wide compiled executor.
    pub reused_cached_executor: bool,
}

impl MetalExecutor {
    /// Only the first successful call pays for initialization.
    /// Cache hits report zero initialization times.
    pub fn new() -> Result<Self, MetalError> {
        Self::cached(false, false, false, false, false)
    }

    /// Selects the cached library matching `image`'s link-control, recovery, spraying and HPCC
    /// features so CLI runs do not compile unused Metal libraries up front.
    pub fn for_image(image: &SimulationImage) -> Result<Self, MetalError> {
        Self::cached(
            crate::device_pfc::image_has_credit(image),
            image.has_selective_roce(),
            image.has_spray(),
            crate::device_mechanism::mechanism_flags(image)
                & crate::device_mechanism::MECHANISM_SWIFT
                != 0,
            crate::device_hpcc::image_has_hpcc(image),
        )
    }

    fn cached(
        credit: bool,
        selective: bool,
        spray: bool,
        swift: bool,
        hpcc: bool,
    ) -> Result<Self, MetalError> {
        let selective = selective || spray;
        let mut cached = METAL_DIRECT[pipeline_cache_slot(credit, selective, spray, swift, hpcc)]
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        if let Some(direct) = cached.as_ref() {
            return Ok(Self {
                direct: Arc::clone(direct),
                initialization_timings: MetalInitializationTimings {
                    device_queue_setup_ns: 0,
                    pipeline_creation_ns: 0,
                    reused_cached_executor: true,
                },
            });
        }
        let direct = Arc::new(DirectMetal::new(
            credit,
            selective,
            spray,
            swift,
            hpcc,
            #[cfg(feature = "viz")]
            false,
        )?);
        let initialization_timings = direct.initialization_timings;
        *cached = Some(Arc::clone(&direct));
        Ok(Self {
            direct,
            initialization_timings,
        })
    }

    /// Runs the production reset and worklist pipelines over synthetic future-event list
    /// roots at the requested threadgroup width. Returns the active count and the stable
    /// prefix of eligible LPs.
    #[cfg(feature = "metal-test-hooks")]
    #[doc(hidden)]
    pub fn worklist_compaction_for_testing(
        &self,
        eligible: &[bool],
        threads_per_threadgroup: usize,
    ) -> Result<(u64, Vec<u64>), MetalError> {
        if !(1..=LANES).contains(&threads_per_threadgroup) {
            return Err(MetalError::Validation(format!(
                "worklist test threads per threadgroup must be in 1..={LANES}"
            )));
        }
        let execution_width = self
            .direct
            .pipeline(MetalKernel::RoundReset)
            .threadExecutionWidth()
            .max(
                self.direct
                    .pipeline(MetalKernel::RoundPrepare)
                    .threadExecutionWidth(),
            );
        if !threads_per_threadgroup.is_multiple_of(execution_width) {
            return Err(MetalError::Validation(format!(
                "worklist test threads per threadgroup must be a multiple of execution width \
                 {execution_width}"
            )));
        }
        let supported = self
            .direct
            .pipeline(MetalKernel::RoundReset)
            .maxTotalThreadsPerThreadgroup()
            .min(
                self.direct
                    .pipeline(MetalKernel::RoundPrepare)
                    .maxTotalThreadsPerThreadgroup(),
            );
        if threads_per_threadgroup > supported {
            return Err(MetalError::Validation(format!(
                "worklist test threads per threadgroup {threads_per_threadgroup} exceeds supported \
                 maximum {supported}"
            )));
        }

        let node_count = eligible.len();
        let groups = node_count.div_ceil(threads_per_threadgroup).max(1);
        let mut control = vec![0_u64; CONTROL_STORAGE_WORDS];
        control[5] = 1;
        let mut params = vec![0_u64; 35];
        params[0] = node_count as u64;
        params[4] = node_count.max(1) as u64;
        params[13] = 1;
        params[PARAM_ROUND_THREADS] = threads_per_threadgroup as u64;
        let scratch_words =
            crate::device_sizing::round_scratch_words(node_count).ok_or_else(|| {
                MetalError::Validation("worklist test scratch overflows usize".into())
            })?;
        let mut stream_state = vec![0_u64; scratch_words];
        for (node, present) in eligible.iter().copied().enumerate() {
            stream_state[node * crate::device_sizing::ROUND_SCRATCH_CACHE_WORDS + 1] =
                u64::from(present);
        }

        let mut host_planes = (0..28).map(|_| vec![0_u64]).collect::<Vec<_>>();
        host_planes[0] = control;
        host_planes[1] = params;
        host_planes[13] = vec![NONE; node_count.max(1)];
        host_planes[18] = vec![0; node_count.saturating_mul(LP_STATE_WORDS).max(1)];
        host_planes[19] = vec![0; node_count.saturating_mul(ARENA_META_WORDS).max(1)];
        host_planes[25] = stream_state;

        let _execution_guard = metal_device_execution_guard();
        let planes = host_planes
            .into_iter()
            .map(|words| SharedBuffer::new(&self.direct.device, words))
            .collect::<Result<Vec<_>, _>>()?;
        let tcp_state = SharedBuffer::new(&self.direct.device, vec![0])?;
        let command_buffer = self.direct.queue.commandBuffer().ok_or_else(|| {
            MetalError::Unavailable("worklist test command buffer creation failed".into())
        })?;
        let encoder = command_buffer
            .computeCommandEncoderWithDispatchType(MTLDispatchType::Serial)
            .ok_or_else(|| {
                MetalError::Unavailable("worklist test encoder creation failed".into())
            })?;
        for (index, plane) in planes.iter().enumerate() {
            unsafe {
                encoder.setBuffer_offset_atIndex(Some(&plane.raw), 0, index);
            }
        }
        unsafe {
            encoder.setBuffer_offset_atIndex(Some(&tcp_state.raw), 0, 30);
        }
        let grid = MTLSize {
            width: groups,
            height: 1,
            depth: 1,
        };
        let group = MTLSize {
            width: threads_per_threadgroup,
            height: 1,
            depth: 1,
        };
        for pipeline in [
            self.direct.pipeline(MetalKernel::RoundReset),
            self.direct.pipeline(MetalKernel::RoundPrepare),
        ] {
            encoder.setComputePipelineState(pipeline);
            encoder.dispatchThreadgroups_threadsPerThreadgroup(grid, group);
        }
        encoder.endEncoding();
        command_buffer.commit();
        command_buffer.waitUntilCompleted();
        if command_buffer.status() != MTLCommandBufferStatus::Completed {
            let detail = command_buffer
                .error()
                .map(|error| error.localizedDescription().to_string())
                .unwrap_or_else(|| "no NSError detail".into());
            return Err(MetalError::Unavailable(format!(
                "worklist test command buffer status {:?}: {detail}",
                command_buffer.status()
            )));
        }

        let control = planes[0].read();
        if control[0] != 0 {
            return Err(decode_device_error(&control));
        }
        let worklist = planes[13].read();
        let active = usize::try_from(control[15]).map_err(|_| {
            MetalError::Validation("worklist test active count exceeds usize".into())
        })?;
        if active > worklist.len() {
            return Err(MetalError::Validation(format!(
                "worklist test active count {active} exceeds capacity {}",
                worklist.len()
            )));
        }
        Ok((active as u64, worklist[..active].to_vec()))
    }

    /// Runs with summary observations under the process-wide Metal execution envelope.
    pub fn run<'image>(
        &self,
        image: impl Into<RunImage<'image>>,
        exclusive_horizon_ns: Option<u64>,
        config: MetalConfig,
    ) -> Result<MetalRun, MetalError> {
        self.run_with_observations(
            image,
            exclusive_horizon_ns,
            config,
            ObservationMode::Summary,
        )
    }

    /// Returns the one-time initialization split measured when this reusable executor was built.
    pub const fn initialization_timings(&self) -> MetalInitializationTimings {
        self.initialization_timings
    }

    /// Runs with explicit observation retention under the process-wide Metal execution envelope.
    pub fn run_with_observations<'image>(
        &self,
        image: impl Into<RunImage<'image>>,
        exclusive_horizon_ns: Option<u64>,
        config: MetalConfig,
        observation_mode: ObservationMode,
    ) -> Result<MetalRun, MetalError> {
        Self::run_with_observations_mode(
            #[cfg(not(feature = "viz"))]
            self,
            #[cfg(feature = "viz")]
            viz::Driver::ordinary(&self.direct),
            image,
            exclusive_horizon_ns,
            config,
            observation_mode,
            &CapacityWarmStart::default(),
            None,
        )
    }

    /// Replay [MetalRun::capacity_warm_start] on the same image to avoid repeated
    /// planning, upload and readback. Capacity affects retries only. See [CapacityWarmStart].
    pub fn run_with_observations_warm_started<'image>(
        &self,
        image: impl Into<RunImage<'image>>,
        exclusive_horizon_ns: Option<u64>,
        config: MetalConfig,
        observation_mode: ObservationMode,
        warm_start: &CapacityWarmStart,
    ) -> Result<MetalRun, MetalError> {
        self.run_with_progress(
            image,
            exclusive_horizon_ns,
            config,
            observation_mode,
            warm_start,
            None,
        )
    }

    /// Sample the simulated frontier and event count on the driver at completed wave boundaries.
    /// A capacity retry restarts the simulation and its counters from the input image.
    pub fn run_with_progress<'image>(
        &self,
        image: impl Into<RunImage<'image>>,
        exclusive_horizon_ns: Option<u64>,
        config: MetalConfig,
        observation_mode: ObservationMode,
        warm_start: &CapacityWarmStart,
        progress: Option<&mut dyn crate::Progress>,
    ) -> Result<MetalRun, MetalError> {
        Self::run_with_observations_mode(
            #[cfg(not(feature = "viz"))]
            self,
            #[cfg(feature = "viz")]
            viz::Driver::ordinary(&self.direct),
            image,
            exclusive_horizon_ns,
            config,
            observation_mode,
            warm_start,
            progress,
        )
    }

    fn run_with_observations_mode<'image>(
        #[cfg(not(feature = "viz"))] &self,
        #[cfg(feature = "viz")] mut direct: viz::Driver<'_, '_>,
        image: impl Into<RunImage<'image>>,
        exclusive_horizon_ns: Option<u64>,
        config: MetalConfig,
        observation_mode: ObservationMode,
        warm_start: &CapacityWarmStart,
        mut progress: Option<&mut dyn crate::Progress>,
    ) -> Result<MetalRun, MetalError> {
        #[cfg(feature = "metal-test-hooks")]
        {
            reset_dominant_arena_high_water();
            crate::merge_audit::reset();
        }
        // Reuse a Metal validation only while the image still owns its validated state tables.
        let mut run_image = image.into();
        run_image
            .validate_for(Backend::Metal)
            .map_err(|error| MetalError::Validation(error.to_string()))?;
        crate::phase_marks::mark("validated", 0);
        let image = run_image.image();
        validate_config(config)?;
        let round_kernel = selected_round_kernel(image, config);

        let retry_budget = config.max_capacity_retries;
        let mut attempt_config = config;
        attempt_config.capacity_floors = config.capacity_floors.merged_with(warm_start.floors);
        let mut channel_capacity_floors =
            crate::device_capacity::ChannelCapacityFloors::warm_started(
                &warm_start.channel_events_by_stream,
            );
        let mut tcp_capacity_floors = crate::device_capacity::TcpCapacityFloors::warm_started(
            &warm_start.tcp_receiver_ranges_by_base,
            &warm_start.tcp_ledger_segments_by_flow,
            image.flows.len(),
        );
        let mut retry_trace = Vec::new();
        let mut high_water_pipeline = None;
        loop {
            let attempt = (|| {
                let image = run_image.image();
                let mut planning = attempt_config;
                #[cfg(not(feature = "viz"))]
                {
                    planning.max_device_bytes = Some(
                        self.direct
                            .device_memory_limit(attempt_config.max_device_bytes),
                    );
                }
                #[cfg(feature = "viz")]
                direct.limit(&mut planning);
                let plan = MetalPlan::new_with_entity_capacity_floors(
                    image,
                    exclusive_horizon_ns,
                    planning,
                    observation_mode,
                    &mut channel_capacity_floors,
                    &mut tcp_capacity_floors,
                )?;
                crate::phase_marks::mark("planned", 0);
                // Check the encoded plan before upload. The plain kernel has no device-side
                // guard against dispatching a packet that needs a mechanism transition.
                if round_kernel == RoundKernel::Plain {
                    plan.refuse_plain_round_kernel()?;
                }
                let planned_bytes = plan.device_bytes();
                #[cfg(not(feature = "viz"))]
                let (buffers, active) = {
                    let tag = plan.params[PARAM_PFC_OFFSET];
                    let credit = crate::device_credit::credit_region_offset(tag).is_some();
                    let selective = image.has_selective_roce();
                    let spray = image.has_spray();
                    let swift = crate::device_mechanism::mechanism_flags(image)
                        & crate::device_mechanism::MECHANISM_SWIFT
                        != 0;
                    let hpcc = plan.hpcc_offset.is_some();
                    let active = if credit || selective || spray || swift || hpcc {
                        Self::cached(credit, selective, spray, swift, hpcc)?.direct
                    } else {
                        Arc::clone(&self.direct)
                    };
                    (MetalBuffers::new(&active.device, plan)?, active)
                };
                #[cfg(feature = "viz")]
                let buffers = MetalBuffers::new(direct.device, plan)?;
                crate::phase_marks::mark("uploaded", planned_bytes);
                let _execution_guard = metal_device_execution_guard();
                #[cfg(feature = "viz")]
                let (buffers, timing, direct) = direct.execute(
                    buffers,
                    image,
                    planning,
                    planned_bytes,
                    round_kernel,
                    &mut high_water_pipeline,
                    &mut progress,
                )?;
                #[cfg(not(feature = "viz"))]
                let timing = active.run(
                    &buffers,
                    attempt_config,
                    round_kernel,
                    &mut high_water_pipeline,
                    &mut progress,
                )?;
                crate::phase_marks::mark("executed", planned_bytes);
                #[cfg(feature = "metal-test-hooks")]
                panic_after_execution_if_requested();
                let run = buffers.finish(
                    #[cfg(not(feature = "viz"))]
                    &active,
                    #[cfg(feature = "viz")]
                    direct,
                    &mut run_image,
                    observation_mode,
                    timing,
                    &channel_capacity_floors,
                )?;
                crate::phase_marks::mark("read_back", planned_bytes);
                Ok(run)
            })();
            match attempt {
                Ok(mut run) => {
                    run.capacity_retry_trace = retry_trace;
                    run.capacity_warm_start = CapacityWarmStart {
                        floors: converged_capacity_floors(&attempt_config),
                        channel_events_by_stream: run.capacity_warm_start.channel_events_by_stream,
                        tcp_receiver_ranges_by_base: tcp_capacity_floors
                            .converged_receiver_ranges(),
                        tcp_ledger_segments_by_flow: tcp_capacity_floors
                            .converged_ledger_segments(),
                    };
                    return Ok(run);
                }
                Err(failure) => {
                    let AttemptFailure {
                        error,
                        ledger_high_water,
                        channel_faults,
                    } = failure;
                    let (arena, node, flow, stream, capacity, demand) = match error {
                        MetalError::CapacityExceeded {
                            arena,
                            node,
                            flow,
                            stream,
                            capacity,
                            demand,
                        } => (arena, node, flow, stream, capacity, demand),
                        error => return Err(error.with_retry_trace(&retry_trace)),
                    };
                    if retry_trace.len() == retry_budget {
                        return Err(MetalError::CapacityExceeded {
                            arena,
                            node,
                            flow,
                            stream,
                            capacity,
                            demand,
                        }
                        .with_retry_trace(&retry_trace));
                    }
                    let grown_capacity = match arena {
                        MetalArena::ChannelInbox => crate::device_capacity::grown_capacity(
                            capacity,
                            stream.map_or(demand, |stream| channel_faults.demand(stream, demand)),
                        ),
                        MetalArena::TcpReceiverRanges => {
                            crate::device_capacity::grown_capacity_with_slack(
                                capacity,
                                demand,
                                crate::device_capacity::TCP_RECEIVER_RETRY_SLACK,
                            )
                        }
                        MetalArena::TcpSegmentLedger => {
                            crate::device_capacity::grown_ledger_capacity(
                                capacity,
                                demand,
                                crate::device_capacity::observed_ledger_high_water(
                                    ledger_high_water.as_deref(),
                                    flow,
                                ),
                            )
                        }
                        _ => crate::device_capacity::grown_capacity(capacity, demand),
                    };
                    if grown_capacity <= capacity {
                        return Err(MetalError::CapacityExceeded {
                            arena,
                            node,
                            flow,
                            stream,
                            capacity,
                            demand,
                        }
                        .with_retry_trace(&retry_trace));
                    }
                    let entity_floor_raised = match (arena, flow, stream) {
                        (MetalArena::ChannelInbox, None, Some(stream)) => {
                            channel_capacity_floors.raise(stream, capacity, grown_capacity)
                        }
                        (MetalArena::ChannelInbox, _, None) => {
                            return Err(MetalError::Validation(
                                "channel capacity fault omitted its stream identity".into(),
                            )
                            .with_retry_trace(&retry_trace));
                        }
                        (MetalArena::TcpReceiverRanges, Some(flow), None) => {
                            tcp_capacity_floors.raise_receiver(flow, capacity, grown_capacity)
                        }
                        (MetalArena::TcpSegmentLedger, Some(flow), None) => {
                            // The faulting flow's own floor first, so its base/floor equality
                            // check still sees the capacity the attempt actually planned; then
                            // the vector, which sizes every other flow in the same replan.
                            let raised =
                                tcp_capacity_floors.raise_ledger(flow, capacity, grown_capacity);
                            if let (true, Some(high_water)) = (raised, ledger_high_water.as_deref())
                            {
                                tcp_capacity_floors.raise_ledger_from_occupancy(high_water);
                            }
                            raised
                        }
                        (MetalArena::TcpReceiverRanges | MetalArena::TcpSegmentLedger, None, _) => {
                            return Err(MetalError::Validation(
                                "TCP capacity fault omitted its flow identity".into(),
                            )
                            .with_retry_trace(&retry_trace));
                        }
                        _ => {
                            attempt_config.raise_capacity(arena, capacity, grown_capacity);
                            true
                        }
                    };
                    if !entity_floor_raised
                        || !channel_faults.raise_others(&mut channel_capacity_floors, stream)
                    {
                        return Err(MetalError::Validation(
                            "capacity fault did not match its immutable planned entity".into(),
                        )
                        .with_retry_trace(&retry_trace));
                    }
                    #[cfg(feature = "viz")]
                    direct.retry();
                    retry_trace.push(CapacityRetryRecord {
                        retry: retry_trace.len() + 1,
                        arena,
                        node,
                        flow,
                        stream,
                        capacity,
                        demand,
                        grown_capacity,
                    });
                }
            }
        }
    }
}

/// Asserts that the linear-table planner produces the complete legacy host plan bit-for-bit.
#[cfg(feature = "planner-test-hooks")]
#[doc(hidden)]
pub fn assert_metal_planner_bit_equal_for_testing(
    image: &SimulationImage,
    exclusive_horizon_ns: Option<u64>,
    config: MetalConfig,
    observation_mode: ObservationMode,
) -> Result<(), MetalError> {
    crate::validate(image, Backend::Metal)
        .map_err(|error| MetalError::Validation(error.to_string()))?;
    validate_config(config)?;
    let (packet_counts, feedback_counts) = flow_packet_counts(image)?;
    let data_counts = packet_counts
        .iter()
        .zip(&feedback_counts)
        .map(|(total, feedback)| total.saturating_sub(*feedback))
        .collect::<Vec<_>>();
    let lookahead = image
        .channels
        .iter()
        .map(|channel| channel.min_delay_ns)
        .min();
    if !PlannerCapacityContext::matches_legacy(
        image,
        &data_counts,
        lookahead,
        crate::device_sizing::planning_horizon_ns(image.stop_time_ns, exclusive_horizon_ns),
        TcpMinimumPacketSize::One,
    ) {
        return Err(MetalError::Validation(
            "linear lookup tables differ from the legacy helpers".into(),
        ));
    }
    let precomputed = MetalPlan::new_with_capacity_mode(
        image,
        exclusive_horizon_ns,
        config,
        observation_mode,
        PlannerCapacityMode::Precomputed,
    )?;
    let legacy = MetalPlan::new_with_capacity_mode(
        image,
        exclusive_horizon_ns,
        config,
        observation_mode,
        PlannerCapacityMode::Legacy,
    )?;
    if precomputed != legacy {
        return Err(MetalError::Validation(
            "linear-table planner differs from the legacy planner".into(),
        ));
    }
    Ok(())
}

#[cfg(feature = "planner-test-hooks")]
#[doc(hidden)]
/// Reports DCQCN and RoCE receiver rows, RoCE storage and PFC layout in a Summary plan.
/// The PFC region size and class words exclude tagged credit state.
pub fn mechanism_plane_words_metal_for_testing(
    image: &SimulationImage,
    config: MetalConfig,
) -> Result<crate::MechanismPlaneWords, MetalError> {
    crate::validate(image, Backend::Metal)
        .map_err(|error| MetalError::Validation(error.to_string()))?;
    validate_config(config)?;
    let plan = MetalPlan::new(image, None, config, ObservationMode::Summary)?;
    let pfc_offset = crate::device_credit::pfc_region_offset(plan.params[PARAM_PFC_OFFSET]);
    let receiver_offset = plan.params[PARAM_RECEIVER_OFFSET] as usize;
    let receiver_markers = |marker: fn(u64) -> bool| {
        (0..image.flows.len())
            .filter(|flow| marker(plan.tcp_state[receiver_offset + flow * TCP_RECEIVER_WORDS]))
            .count()
    };
    Ok(crate::MechanismPlaneWords {
        pfc_region_words: pfc_offset.map_or(0, |offset| plan.scheduler_state.len() - offset),
        dcqcn_receiver_rows: receiver_markers(|marker| {
            marker == crate::device_mechanism::DCQCN_RECEIVER_NO_CNP
                || marker == crate::device_mechanism::DCQCN_RECEIVER_LAST_CNP
        }),
        pfc_params_words: 1,
        roce_region_words: if plan.params[PARAM_ROCE_OFFSET] == NONE {
            0
        } else {
            plan.swift_region
                .map_or(plan.tcp_state.len(), |region| region.offset)
                - plan.params[PARAM_ROCE_OFFSET] as usize
        },
        roce_receiver_rows: receiver_markers(|marker| {
            marker == crate::device_mechanism::ROCE_RECEIVER_MARKER
                || marker == crate::device_mechanism::ROCE_SELECTIVE_RECEIVER_MARKER
        }),
        pfc_class_words: pfc_offset.map_or_else(Vec::new, |offset| {
            let start = offset + image.nodes.len();
            plan.scheduler_state[start..start + image.flows.len()].to_vec()
        }),
    })
}

/// Returns the exact production-plan plane lengths without creating a Metal device.
#[cfg(feature = "planner-test-hooks")]
#[doc(hidden)]
pub fn size_metal_plan_for_testing(
    image: &SimulationImage,
    exclusive_horizon_ns: Option<u64>,
    config: MetalConfig,
    observation_mode: ObservationMode,
) -> Result<crate::DeviceSizingReport, MetalError> {
    crate::validate(image, Backend::Metal)
        .map_err(|error| MetalError::Validation(error.to_string()))?;
    validate_config(config)?;
    let plan = MetalPlan::new(image, exclusive_horizon_ns, config, observation_mode)?;
    let words = plan.plane_words();
    crate::device_sizing::exact_plan_report(
        words,
        plan.tcp_state.len(),
        crate::DeviceEventArenaSizing {
            legacy_heap_event_slots: plan.memory_layout.legacy_heap_event_slots,
            fallback_heap_event_slots: plan.memory_layout.fallback_heap_event_slots,
            channel_stream_event_slots: plan.memory_layout.channel_stream_event_slots,
            service_stream_event_slots: plan.memory_layout.service_stream_event_slots,
            generator_stream_event_slots: plan.memory_layout.generator_stream_event_slots,
            heap_arena_bytes: plan.memory_layout.heap_arena_bytes,
            stream_arena_bytes: plan.memory_layout.stream_arena_bytes,
            legacy_heap_arena_bytes: plan.memory_layout.legacy_heap_arena_bytes,
        },
        plan.channel_stream_capacity_distribution,
    )
    .map_err(|error| MetalError::Validation(error.to_string()))
}

fn validate_config(config: MetalConfig) -> Result<(), MetalError> {
    if config.rounds_per_command_buffer == 0 {
        return Err(MetalError::Validation(
            "rounds_per_command_buffer must be nonzero".into(),
        ));
    }
    if config.max_transitions_per_lp_per_round == 0 {
        return Err(MetalError::Validation(
            "max_transitions_per_lp_per_round must be nonzero".into(),
        ));
    }
    if config.round_threads_per_threadgroup == 0 {
        return Err(MetalError::Validation(
            "round_threads_per_threadgroup must be nonzero".into(),
        ));
    }
    Ok(())
}

fn encoding_limits(rounds_per_command_buffer: usize) -> (usize, usize) {
    let pairs_per_command_buffer =
        rounds_per_command_buffer.min(MAX_ENCODED_PAIRS_PER_COMMAND_BUFFER);
    let pairs_per_wave = pairs_per_command_buffer
        .saturating_mul(MAX_COMMAND_BUFFERS)
        .min(MAX_ENCODED_PAIRS_PER_WAVE);
    (pairs_per_command_buffer, pairs_per_wave)
}

impl MetalPlan {
    /// Words of the 28 established planes, in plane order.
    fn plane_words(&self) -> [usize; 28] {
        [
            self.control.len(),
            self.params.len(),
            self.node_state.len(),
            self.generators.len(),
            self.flows.len(),
            self.routes.len(),
            self.links.len(),
            self.fel_meta.len(),
            self.fel_records.len(),
            self.queue_meta.len(),
            self.queue_records.len(),
            self.in_service.len(),
            self.outbox.len(),
            self.worklist.len(),
            self.summary.len(),
            self.observed.len(),
            self.departures.len(),
            self.arrivals.len(),
            self.lp_state.len(),
            self.remote_meta.len(),
            self.remote_staging.len(),
            self.observation_meta.len(),
            self.inbound_meta.len(),
            self.inbound_producers.len(),
            self.merge_cursors.len(),
            self.stream_state.len(),
            self.stream_records.len(),
            self.scheduler_state.len(),
        ]
    }

    /// Planned device bytes across all planes including `tcp_state`, as reported by
    /// `size_metal_plan_for_testing`.
    fn device_bytes(&self) -> usize {
        crate::device_sizing::device_bytes(&self.plane_words(), self.tcp_state.len())
            .expect("the planner checked every device plane before packing")
    }

    /// Before upload, check region offsets, generator and receiver rows, and live packets
    /// for state the plain kernel cannot handle. The shared offset covers PFC and credit.
    /// Image selection checks ECN policy separately. See
    /// [`crate::device_mechanism::plain_round_kernel_refusal`].
    fn refuse_plain_round_kernel(&self) -> Result<(), MetalError> {
        let plan = crate::device_mechanism::UploadedPlan {
            pfc_offset: self.params[PARAM_PFC_OFFSET],
            roce_offset: self.params[PARAM_ROCE_OFFSET],
            stage_offset: self.params[PARAM_STAGE_OFFSET],
            spray_offset: self.params.get(PARAM_SPRAY_OFFSET).copied().unwrap_or(NONE),
            hpcc_offset: self.hpcc_offset.map_or(NONE, |offset| offset as u64),
            receiver_offset: self.params[PARAM_RECEIVER_OFFSET],
            // `P_NODE_COUNT` and `P_FLOW_COUNT`.
            node_count: self.params[0] as usize,
            flow_count: self.params[1] as usize,
            node_state: &self.node_state,
            generators: &self.generators,
            flows: &self.flows,
            fel_meta: &self.fel_meta,
            fel_records: &self.fel_records,
            queue_meta: &self.queue_meta,
            queue_records: &self.queue_records,
            in_service: &self.in_service,
            stream_state: &self.stream_state,
            // Stream rings start empty. With no backing records here, any attempt to
            // read a live stream record makes the plain-kernel check reject the plan.
            stream_records: &[],
            stream_count: self.stream_layout.stream_count,
            service_stream_base: self.stream_layout.service_stream_base,
            generator_stream_base: self.stream_layout.generator_stream_base,
            tcp_state: &self.tcp_state,
        };
        match crate::device_mechanism::plain_round_kernel_refusal(&plan) {
            None => Ok(()),
            // Fail closed on a plan the check cannot read, but do not call it mechanism state.
            Some(crate::device_mechanism::PlainKernelRefusal::MalformedPlan) => {
                Err(MetalError::Validation(
                    "plain round kernel plan check: a plan meta or row points outside its plane"
                        .into(),
                ))
            }
            Some(refusal) => Err(MetalError::MechanismsKernelRequired {
                node: refusal.node(),
            }),
        }
    }
}

#[derive(Eq, PartialEq)]
struct MetalPlan {
    control: Vec<u64>,
    params: Vec<u64>,
    node_state: Vec<u64>,
    generators: Vec<u64>,
    flows: Vec<u64>,
    routes: Vec<u64>,
    links: Vec<u64>,
    fel_meta: Vec<u64>,
    fel_records: Vec<u64>,
    queue_meta: Vec<u64>,
    queue_records: Vec<u64>,
    in_service: Vec<u64>,
    outbox: ZeroPlane,
    worklist: ZeroPlane,
    summary: ZeroPlane,
    observed: ZeroPlane,
    departures: ZeroPlane,
    arrivals: ZeroPlane,
    lp_state: ZeroPlane,
    remote_meta: Vec<u64>,
    remote_staging: ZeroPlane,
    observation_meta: Vec<u64>,
    inbound_meta: Vec<u64>,
    inbound_producers: Vec<u64>,
    merge_cursors: ZeroPlane,
    stream_state: Vec<u64>,
    stream_records: ZeroPlane,
    scheduler_state: Vec<u64>,
    tcp_state: Vec<u64>,
    hpcc_offset: Option<usize>,
    stream_layout: StreamLayout,
    memory_layout: MetalMemoryLayout,
    channel_stream_capacity_distribution: Vec<crate::ChannelStreamCapacityLevel>,
    orphan_packets: Vec<PacketDescriptor>,
    swift_region: Option<crate::device_mechanism::SwiftRegionLayout>,
    round_capacity: usize,
    dispatch_capacity: usize,
}

struct PreparedStreams {
    state: StreamState,
    records: ZeroPlane,
    layout: StreamLayout,
    memory_layout: MetalMemoryLayout,
    channel_stream_capacity_distribution: Vec<crate::ChannelStreamCapacityLevel>,
}

#[derive(Clone, Copy, Debug, Default)]
struct TcpStateLayout {
    receiver_offset: usize,
    ledger_meta_offset: usize,
    /// The RoCE receiver region, a tail of `tcp_state`; `None` without queue-pair receivers.
    roce_offset: Option<usize>,
    /// Stage region before the RoCE region, or `None` without stages.
    stage_offset: Option<usize>,
    /// Optional Swift receiver and flow-scaling table region appended after RoCE.
    swift_region: Option<crate::device_mechanism::SwiftRegionLayout>,
    /// Per-packet spraying region at the tail of `tcp_state`, or `None` on static images.
    spray_offset: Option<usize>,
    /// HPCC INT/history region at the tail of `tcp_state`, or `None` without HPCC.
    hpcc_offset: Option<usize>,
}

struct PreparedTcpState {
    words: Vec<u64>,
    layout: TcpStateLayout,
    swift_scale_offsets: BTreeMap<usize, u64>,
}

impl MetalPlan {
    #[cfg(feature = "planner-test-hooks")]
    fn new(
        image: &SimulationImage,
        exclusive_horizon_ns: Option<u64>,
        config: MetalConfig,
        observation_mode: ObservationMode,
    ) -> Result<Self, MetalError> {
        let mut channel_capacity_floors = crate::device_capacity::ChannelCapacityFloors::default();
        let mut tcp_capacity_floors = crate::device_capacity::TcpCapacityFloors::default();
        Self::new_with_entity_capacity_floors(
            image,
            exclusive_horizon_ns,
            config,
            observation_mode,
            &mut channel_capacity_floors,
            &mut tcp_capacity_floors,
        )
    }

    fn new_with_entity_capacity_floors(
        image: &SimulationImage,
        exclusive_horizon_ns: Option<u64>,
        config: MetalConfig,
        observation_mode: ObservationMode,
        channel_capacity_floors: &mut crate::device_capacity::ChannelCapacityFloors,
        tcp_capacity_floors: &mut crate::device_capacity::TcpCapacityFloors,
    ) -> Result<Self, MetalError> {
        Self::new_with_capacity_mode_and_tcp_floors(
            image,
            exclusive_horizon_ns,
            config,
            observation_mode,
            PlannerCapacityMode::Precomputed,
            channel_capacity_floors,
            tcp_capacity_floors,
        )
    }

    #[cfg(feature = "planner-test-hooks")]
    fn new_with_capacity_mode(
        image: &SimulationImage,
        exclusive_horizon_ns: Option<u64>,
        config: MetalConfig,
        observation_mode: ObservationMode,
        capacity_mode: PlannerCapacityMode,
    ) -> Result<Self, MetalError> {
        let mut channel_capacity_floors = crate::device_capacity::ChannelCapacityFloors::default();
        let mut tcp_capacity_floors = crate::device_capacity::TcpCapacityFloors::default();
        Self::new_with_capacity_mode_and_tcp_floors(
            image,
            exclusive_horizon_ns,
            config,
            observation_mode,
            capacity_mode,
            &mut channel_capacity_floors,
            &mut tcp_capacity_floors,
        )
    }

    fn new_with_capacity_mode_and_tcp_floors(
        image: &SimulationImage,
        exclusive_horizon_ns: Option<u64>,
        config: MetalConfig,
        observation_mode: ObservationMode,
        capacity_mode: PlannerCapacityMode,
        channel_capacity_floors: &mut crate::device_capacity::ChannelCapacityFloors,
        tcp_capacity_floors: &mut crate::device_capacity::TcpCapacityFloors,
    ) -> Result<Self, MetalError> {
        let node_count = image.nodes.len();
        let (flow_packet_counts, flow_feedback_counts) = flow_packet_counts(image)?;
        let minimum_lookahead_ns = image
            .channels
            .iter()
            .map(|channel| channel.min_delay_ns)
            .min();
        let flow_data_counts = flow_packet_counts
            .iter()
            .zip(&flow_feedback_counts)
            .map(|(total, feedback)| total.saturating_sub(*feedback))
            .collect::<Vec<_>>();
        let capacity_context = PlannerCapacityContext::new(
            image,
            &flow_data_counts,
            minimum_lookahead_ns,
            crate::device_sizing::planning_horizon_ns(image.stop_time_ns, exclusive_horizon_ns),
            TcpMinimumPacketSize::One,
            capacity_mode,
        );
        // Group unfinished stages by host once for the plan. Images without stages or
        // windowed queue pairs need no concurrency table.
        let concurrency = crate::stage_sizing::SizingConcurrency::for_image(image);
        let initial_by_payload = image
            .initial_packets
            .iter()
            .copied()
            .map(|packet| (packet.id, packet))
            .collect::<BTreeMap<_, _>>();
        let mut orphan_packets = crate::tcp_ledger::initial_non_tcp_orphan_packets(image);
        // Retain each queue pair's pacing token even when no live event references it.
        // Readback restores these tokens with the orphan packets.
        orphan_packets.extend(crate::device_mechanism::queue_pair_tokens(
            image,
            &initial_by_payload,
        ));

        let mut queue_caps = vec![1_usize; node_count];
        let mut aggregate_queue_packets = vec![0_usize; node_count];
        let mut minimum_queue_packet_bytes = vec![u64::MAX; node_count];
        let mut legacy_fel_caps = vec![8_usize; node_count];
        let mut initial_fel_counts = vec![0_usize; node_count];
        let mut queue_charges = crate::stage_sizing::ConcurrentCharges::default();
        let mut fel_charges = crate::stage_sizing::ConcurrentCharges::default();
        let run_end = exclusive_horizon_ns
            .map(u128::from)
            .unwrap_or(1_u128 << 64)
            .min(u128::from(image.stop_time_ns) + 1);
        let mut earliest_event_ns = u64::MAX;
        for event in &image.initial_events {
            let target = event.target.0 as usize;
            legacy_fel_caps[target] = legacy_fel_caps[target].saturating_add(1);
            initial_fel_counts[target] = initial_fel_counts[target].saturating_add(1);
            earliest_event_ns = earliest_event_ns.min(event.key.time_ns);
        }
        let first_event_ns = (!image.initial_events.is_empty()).then_some(earliest_event_ns);
        let mut route_bound = 0_usize;
        for (flow_index, flow) in image.flows.iter().enumerate() {
            route_bound = route_bound
                .saturating_add(flow.route.len())
                .saturating_add(flow.reverse_route.len());
            let packet_count = flow_packet_counts[flow_index];
            let feedback_count = flow_feedback_counts[flow_index];
            let data_count = packet_count.saturating_sub(feedback_count);
            let source_slot = flow.source.0 as usize;
            let group = concurrency
                .as_ref()
                .and_then(|concurrency| concurrency.group(flow_index));
            // For windowed pairs without retransmission timers, charge a window of data at
            // the sender and a window of feedback at the receiver. A NACK can cause a rewind
            // and a capacity retry.
            let window = concurrency
                .as_ref()
                .and_then(|concurrency| concurrency.window_packets(flow_index));
            crate::stage_sizing::charge(
                &mut queue_caps,
                &mut queue_charges,
                concurrency
                    .as_ref()
                    .and_then(|concurrency| concurrency.host_queue_group(flow_index)),
                source_slot,
                crate::stage_sizing::CLASS_DATA,
                window.map_or_else(
                    || capacity_context.source_queue_packet_bound(image, flow_index, data_count),
                    |window| data_count.min(window),
                ),
            );
            if let Some(window) = window {
                crate::stage_sizing::charge(
                    &mut queue_caps,
                    &mut queue_charges,
                    group,
                    flow.target.0 as usize,
                    crate::stage_sizing::CLASS_FEEDBACK,
                    feedback_count.min(window),
                );
            }
            legacy_fel_caps[source_slot] = legacy_fel_caps[source_slot].saturating_add(4);
            if capacity_context.dcqcn_generator(image, flow_index) {
                // Only the pacer needs a timer. The DCQCN controller advances on demand.
                legacy_fel_caps[source_slot] = legacy_fel_caps[source_slot].saturating_add(1);
            }
            if capacity_context.roce_generator(image, flow_index) {
                // A queue-pair source owns two live timers: pacing and the retransmission
                // timeout (one live record under the live-state contract).
                legacy_fel_caps[source_slot] = legacy_fel_caps[source_slot].saturating_add(2);
            }
            if capacity_context.swift_generator(image, flow_index) {
                // Swift owns pacing + RTO timers at the source and a single drain timer at target.
                legacy_fel_caps[source_slot] = legacy_fel_caps[source_slot].saturating_add(2);
                let target_slot = flow.target.0 as usize;
                legacy_fel_caps[target_slot] = legacy_fel_caps[target_slot].saturating_add(1);
            }
            if capacity_context.tcp_generator(image, flow_index).is_some() {
                // TCP timeouts use the fallback heap. Each transition removes a superseded
                // timeout before rearming, so each source flow needs one live timer slot.
                // The initial-event floor in `device_sizing` covers imported timeouts that
                // no armed timer owns.
                legacy_fel_caps[source_slot] = legacy_fel_caps[source_slot].saturating_add(
                    capacity_context.tcp_fallback_timer_bound(image, flow_index, data_count),
                );
            }

            let mut route_capacities = FlowRouteCapacities {
                lookahead: minimum_lookahead_ns,
                group,
                fel_charges: &mut fel_charges,
                fel: &mut legacy_fel_caps,
                queue: &mut queue_caps,
                aggregate_queue_packets: &mut aggregate_queue_packets,
                minimum_queue_packet_bytes: &mut minimum_queue_packet_bytes,
            };
            add_flow_route_capacities(
                image,
                &capacity_context,
                flow_index,
                data_count,
                PacketKind::Data,
                &mut route_capacities,
            );
            add_flow_route_capacities(
                image,
                &capacity_context,
                flow_index,
                feedback_count,
                PacketKind::Feedback,
                &mut route_capacities,
            );
        }
        if let Some(concurrency) = &concurrency {
            queue_charges.apply(concurrency, &mut queue_caps);
            fel_charges.apply(concurrency, &mut legacy_fel_caps);
            concurrency.add_compute_timers(&mut legacy_fel_caps);
        }
        // An unfired stage notification needs a source timer. Its arrival uses the
        // lane's stream when enabled and the target heap otherwise.
        let notify = crate::device_sizing::notify_capacities(image);
        if let Some(notify) = &notify {
            for &(node, count) in notify.sources.iter().chain(&notify.targets) {
                legacy_fel_caps[node] = legacy_fel_caps[node].saturating_add(count);
            }
        }

        // Whether a switch sends PFC frames, a link uses credit, and a host has a card.
        let mut has_pfc = false;
        let mut has_credit = false;
        let mut has_card = false;
        for node in &image.nodes {
            let slot = node.id.0 as usize;
            match node.kind {
                NodeKind::Host => {
                    let state = &image.host_states[node.state_slot as usize];
                    has_card |= state.pfc.is_some();
                    has_credit |= state.credit_state().is_some();
                    queue_caps[slot] = queue_caps[slot].max(state.queue.len());
                }
                NodeKind::Switch => {
                    let state = &image.switch_states[node.state_slot as usize];
                    let queue = state.queues.first();
                    has_pfc |= queue.is_some_and(|q| q.pfc_state().is_some());
                    has_credit |= queue.is_some_and(|q| q.credit_state().is_some());
                    let initial = queue.map_or(0, |queue| queue.queue.len());
                    aggregate_queue_packets[slot] = aggregate_queue_packets[slot].max(initial);
                    if let Some(queue) = queue {
                        for payload in &queue.queue {
                            minimum_queue_packet_bytes[slot] = minimum_queue_packet_bytes[slot]
                                .min(packet_for(&initial_by_payload, *payload)?.size_bytes);
                        }
                    }
                    queue_caps[slot] = queue_caps[slot].max(initial);
                    if let Some(queue) = queue {
                        match queue.drop_mark {
                            crate::DropMarkPolicy::TailDrop
                                if queue.queue_capacity_packets != 0 =>
                            {
                                queue_caps[slot] = queue_caps[slot].min(
                                    usize::try_from(queue.queue_capacity_packets)
                                        .unwrap_or(usize::MAX),
                                );
                            }
                            crate::DropMarkPolicy::EcnRamp(policy) => {
                                queue_caps[slot] = crate::device_sizing::ecn_queue_packet_bound(
                                    aggregate_queue_packets[slot],
                                    policy,
                                    minimum_queue_packet_bytes[slot],
                                )
                                .max(initial)
                                .max(1);
                            }
                            crate::DropMarkPolicy::TailDrop => {}
                        }
                    }
                }
            }
            if let Some(limit) = config.max_queue_packets_per_lp {
                queue_caps[slot] = limit.max(config.capacity_floors.queue_packets_per_lp);
            } else {
                let resident = match node.kind {
                    NodeKind::Host => image.host_states[node.state_slot as usize].queue.len(),
                    NodeKind::Switch => image.switch_states[node.state_slot as usize]
                        .queues
                        .first()
                        .map_or(0, |queue| queue.queue.len()),
                };
                queue_caps[slot] = crate::device_capacity::bound_derived_capacity(
                    queue_caps[slot],
                    config.capacity_caps.queue_packets_per_lp,
                    config.capacity_floors.queue_packets_per_lp,
                    resident,
                );
            }
        }

        if let Some(limit) = config.max_fel_events_per_lp {
            legacy_fel_caps.fill(limit.max(config.capacity_floors.fallback_fel_events_per_lp));
        } else {
            for (capacity, resident) in legacy_fel_caps
                .iter_mut()
                .zip(initial_fel_counts.iter().copied())
            {
                *capacity = crate::device_capacity::bound_derived_capacity(
                    *capacity,
                    config.capacity_caps.fallback_fel_events_per_lp,
                    config.capacity_floors.fallback_fel_events_per_lp,
                    resident,
                );
            }
        }
        let mut fel_caps = if config.streams_enabled {
            let mut capacities = vec![1_usize; node_count];
            for event in &image.initial_events {
                let target = event.target.0 as usize;
                capacities[target] = capacities[target].saturating_add(1);
            }
            for (flow, descriptor) in image.flows.iter().enumerate() {
                if capacity_context.dcqcn_generator(image, flow) {
                    let source = descriptor.source.0 as usize;
                    capacities[source] = capacities[source]
                        .saturating_add(crate::device_sizing::DCQCN_FALLBACK_SLOTS);
                }
                if capacity_context.roce_generator(image, flow) {
                    let source = descriptor.source.0 as usize;
                    capacities[source] = capacities[source]
                        .saturating_add(crate::device_sizing::ROCE_FALLBACK_SLOTS);
                }
                if capacity_context.swift_generator(image, flow) {
                    let source = descriptor.source.0 as usize;
                    capacities[source] = capacities[source]
                        .saturating_add(crate::device_sizing::ROCE_FALLBACK_SLOTS);
                    let target = descriptor.target.0 as usize;
                    capacities[target] = capacities[target]
                        .saturating_add(crate::device_sizing::SWIFT_DRAIN_FALLBACK_SLOTS);
                }
                if capacity_context.tcp_generator(image, flow).is_some() {
                    let attempts = capacity_context.tcp_fallback_timer_bound(
                        image,
                        flow,
                        flow_packet_counts[flow].saturating_sub(flow_feedback_counts[flow]),
                    );
                    let source = descriptor.source.0 as usize;
                    capacities[source] = capacities[source].saturating_add(attempts);
                }
            }
            if let Some(concurrency) = &concurrency {
                concurrency.add_compute_timers(&mut capacities);
            }
            if let Some(notify) = &notify {
                for &(node, count) in &notify.sources {
                    capacities[node] = capacities[node].saturating_add(count);
                }
            }
            capacities
        } else {
            legacy_fel_caps.clone()
        };
        if let Some(limit) = config.max_fel_events_per_lp {
            fel_caps.fill(limit.max(config.capacity_floors.fallback_fel_events_per_lp));
        } else {
            for (capacity, resident) in fel_caps.iter_mut().zip(initial_fel_counts.iter().copied())
            {
                *capacity = crate::device_capacity::bound_derived_capacity(
                    *capacity,
                    config.capacity_caps.fallback_fel_events_per_lp,
                    config.capacity_floors.fallback_fel_events_per_lp,
                    resident,
                );
            }
        }

        let mut remote_capacities = derived_remote_capacities(
            image,
            &capacity_context,
            concurrency.as_ref(),
            &flow_packet_counts,
            &flow_feedback_counts,
            minimum_lookahead_ns,
        );
        if let Some(notify) = &notify {
            for &(node, count) in &notify.sources {
                remote_capacities[node] = remote_capacities[node].saturating_add(count);
            }
        }
        // The derived outbox capacity is the whole-plan sum of the per-producer capacities (their
        // seed of 2 per node included), before any cap or floor.
        let remote_bound = remote_capacities
            .iter()
            .fold(0_usize, |total, capacity| total.saturating_add(*capacity));
        let outbox_capacity = config.max_outbox_events.map_or_else(
            || {
                crate::device_capacity::bound_derived_capacity(
                    remote_bound.max(1),
                    config.capacity_caps.outbox_events_total,
                    config.capacity_floors.outbox_events_total,
                    0,
                )
            },
            |capacity| capacity.max(config.capacity_floors.outbox_events_total),
        );
        // Both paths upload `P_OUTBOX_CAPACITY`. Only the staged exchange allocates the
        // full arena and reads that limit in `days_exchange_prefix`.
        let outbox_records = if config.streams_enabled {
            crate::device_sizing::STREAMS_OUTBOX_RECORD_SLOTS
        } else {
            outbox_capacity
        };
        if let Some(capacity) = config.max_outbox_events {
            remote_capacities
                .fill(capacity.max(config.capacity_floors.remote_staging_events_per_lp));
        } else {
            for capacity in &mut remote_capacities {
                *capacity = crate::device_capacity::bound_derived_capacity(
                    *capacity,
                    config.capacity_caps.remote_staging_events_per_lp,
                    config.capacity_floors.remote_staging_events_per_lp,
                    0,
                );
            }
        }
        // With streams, `append_remote` writes directly into channel rings. Only the
        // heap path needs staging space.
        if config.streams_enabled {
            remote_capacities.fill(0);
        }
        let remote_staging_slots = checked_sum_usize(&remote_capacities, "remote staging slots")?;
        let streams = prepare_streams(
            image,
            &capacity_context,
            &flow_packet_counts,
            &flow_feedback_counts,
            minimum_lookahead_ns,
            config,
            &legacy_fel_caps,
            &fel_caps,
            remote_staging_slots,
            channel_capacity_floors,
            notify.as_ref(),
        )?;
        let (event_bound, tcp_execution_bound) = derived_transition_bound(
            image,
            &flow_packet_counts,
            exclusive_horizon_ns,
            has_pfc,
            has_credit,
            first_event_ns,
        )?;
        let observation_capacity = if observation_mode == ObservationMode::Full {
            config
                .max_observations
                .unwrap_or(event_bound.max(1))
                .max(config.capacity_floors.observation_events)
        } else {
            0
        };
        let mut observation_capacities = if observation_mode == ObservationMode::Full {
            let (counts, feedback_counts) = crate::planner_capacity::observation_packet_counts(
                image,
                &flow_packet_counts,
                &flow_feedback_counts,
                exclusive_horizon_ns,
            );
            crate::planner_capacity::derived_observation_capacities(
                image,
                &counts,
                &feedback_counts,
            )
        } else {
            vec![0; node_count]
        };
        if let Some(capacity) = config.max_observations {
            observation_capacities.fill(capacity.max(config.capacity_floors.observation_events));
        } else {
            for capacity in &mut observation_capacities {
                *capacity = crate::device_capacity::bound_derived_capacity(
                    *capacity,
                    config.capacity_caps.observation_events_per_lp,
                    config.capacity_floors.observation_events,
                    0,
                );
            }
        }
        let observation_slots = checked_sum_usize(&observation_capacities, "observation slots")?;
        let queue_slots = checked_sum_usize(&queue_caps, "queue slots")?;
        let (inbound, max_controllers) =
            crate::device_sizing::inbound_producers(image, notify.as_ref(), has_pfc, has_credit);
        // A host with a card has a row in the PFC region also when no switch sends PFC frames.
        let controllers = max_controllers.or((has_card && !has_credit).then_some(0));
        let inbound_words = inbound.iter().map(|row| row.len()).sum();
        let has_stages = concurrency.as_ref().is_some_and(|c| c.has_stages());
        let worklist_capacity = node_count
            .max(1)
            .max(config.capacity_floors.worklist_entries_total);
        let metadata_words = image
            .flows
            .len()
            .checked_mul(TCP_LEDGER_META_WORDS + TCP_RECEIVER_WORDS)
            .ok_or_else(|| MetalError::Validation("TCP metadata size overflows usize".into()))?;
        let mut storage = capacity_context
            .tcp_storage(
                image,
                &flow_data_counts,
                config.capacity_caps,
                config.capacity_floors,
                tcp_capacity_floors,
                metadata_words,
                has_stages,
                |_| true,
                |_| true,
            )
            .map_err(MetalError::Validation)?;
        let hpcc_region_plan = crate::device_hpcc::plan_hpcc_region(
            image,
            &queue_caps,
            &fel_caps,
            &streams.state.channel_caps,
            &remote_capacities,
            config.streams_enabled,
        )
        .map_err(|error| MetalError::Validation(error.to_owned()))?;
        let hpcc_words = hpcc_region_plan.as_ref().map_or(0, |plan| plan.total_words);
        storage.total_words = storage
            .total_words
            .checked_add(hpcc_words)
            .ok_or_else(|| MetalError::Validation("TCP state plane overflows usize".into()))?;

        // Admit the entire upload before allocating any capacity-sized plane.
        let dimensions = crate::device_sizing::PlanDimensions {
            control: CONTROL_STORAGE_WORDS,
            params: if image.has_spray() || hpcc_region_plan.is_some() {
                PARAM_SPRAY_OFFSET + 1
            } else {
                PARAM_STAGE_OFFSET + 1
            },
            generator_rows: image.flows.len().max(1),
            routes: route_bound,
            fel_slots: streams.memory_layout.fallback_heap_event_slots,
            queue_slots,
            outbox_slots: outbox_records,
            worklist: worklist_capacity,
            observations: observation_slots,
            staging_slots: remote_staging_slots,
            inbound: inbound_words,
            stream_state: streams.state.words,
            stream_records: streams.records.len(),
            scheduler: crate::planner_capacity::scheduler_words(image, controllers)
                .map_err(MetalError::Validation)?,
        };
        let (planned_bytes, limit_bytes) = crate::planner_capacity::plan_budget(
            image,
            &dimensions,
            storage.total_words,
            None,
            |_| config.max_device_bytes.unwrap_or(usize::MAX),
        )
        .map_err(|error| MetalError::Validation(error.to_string()))?;
        if planned_bytes > limit_bytes {
            return Err(MetalError::DeviceMemoryExceeded {
                planned_bytes,
                limit_bytes,
            });
        }

        let mut fel_meta = vec![0_u64; node_count * ARENA_META_WORDS];
        let mut queue_meta = vec![0_u64; node_count * QUEUE_META_WORDS];
        let fel_slots = assign_arena_offsets(&mut fel_meta, &fel_caps)?;
        assign_queue_offsets(&mut queue_meta, &queue_caps)?;
        let mut fel_records = zero_words(fel_slots, EVENT_WORDS)?;
        let mut queue_records = zero_words(queue_slots, EVENT_WORDS)?;
        let mut in_service = zero_words(node_count, EVENT_WORDS)?;
        let mut node_state = vec![0_u64; node_count * NODE_WORDS];
        let mut generators = vec![0_u64; image.flows.len().max(1) * GENERATOR_WORDS];

        let mut scheduler_state =
            prepare_device_schedulers(image).map_err(MetalError::Validation)?;
        let pfc_param = if (has_pfc || has_card) && !has_credit {
            scheduler_state.reserve_exact(dimensions.scheduler - scheduler_state.len());
            let offset = crate::device_pfc::append_pfc_region(image, &mut scheduler_state)
                .map_err(MetalError::Validation)?;
            debug_assert_eq!(scheduler_state.len(), dimensions.scheduler);
            offset.map_or(NONE, |offset| offset as u64)
        } else if has_credit {
            scheduler_state.reserve_exact(dimensions.scheduler - scheduler_state.len());
            let offset = crate::device_credit::append_credit_region(image, &mut scheduler_state)
                .map_err(MetalError::Validation)?;
            debug_assert_eq!(scheduler_state.len(), dimensions.scheduler);
            match offset {
                Some(offset) => crate::device_credit::encode_credit_region_offset(offset)
                    .map_err(MetalError::Validation)?,
                None => NONE,
            }
        } else {
            NONE
        };
        let pfc_region = crate::device_credit::pfc_region_offset(pfc_param);

        for node in &image.nodes {
            let slot = node.id.0 as usize;
            let base = slot * NODE_WORDS;
            node_state[base] = node.kind as u64;
            match node.kind {
                NodeKind::Host => {
                    let state = &image.host_states[node.state_slot as usize];
                    node_state[base + 1] = state.egress_link.0;
                    node_state[base + 2] = 0;
                    node_state[base + 3] = u64::from(state.tx_ready_pending);
                    node_state[base + 4] = u64::from(state.in_service.is_some());
                    node_state[base + 5] = state.next_origin_seq;
                    node_state[base + 6] = state.next_payload_seq;
                    node_state[base + 7] = state.sourced_packets;
                    node_state[base + 8] = state.departed_packets;
                    node_state[base + 9] = state.received_packets;
                    for payload in &state.queue {
                        let packet = packet_for(&initial_by_payload, *payload)?;
                        let mut record = packet_record(packet);
                        record[10] |= crate::device_spray::encode_spray_bits(image, packet.id);
                        queue_push_host(slot, record, false, &mut queue_meta, &mut queue_records)?;
                    }
                    if let Some(payload) = state.in_service {
                        let packet = packet_for(&initial_by_payload, payload)?;
                        let mut record = packet_record(packet);
                        record[10] |= crate::device_spray::encode_spray_bits(image, packet.id);
                        write_record(&mut in_service, slot, record);
                    }
                    for generator in &state.generators {
                        let index = generator.flow.0 as usize;
                        let offset = index * GENERATOR_WORDS;
                        generators[offset] = 1;
                        generators[offset + 1] = node.id.0;
                        generators[offset + 2] = generator.packets_emitted;
                        generators[offset + 3] = generator.bytes_emitted;
                        generators[offset + 4] = generator.next_emission.status as u64;
                        generators[offset + 5] = generator.next_emission.departure_time_ns;
                        generators[offset + 6] = generator.next_emission.payload.0;
                        generators[offset + 7] = generator.rng_state;
                        generators[offset + 8] = generator.feedback.arrivals;
                        generators[offset + 9] = generator.feedback.outstanding_bytes;
                        generators[offset + 10] = generator.feedback.unacknowledged_bytes;
                        match generator.kind {
                            FlowGeneratorKind::Constant(constant) => {
                                generators[offset + 11] = 0;
                                generators[offset + 12] = constant.first_departure_ns;
                                generators[offset + 13] = constant.interval_ns;
                                generators[offset + 14] = constant.packet_size_bytes;
                                let (kind, value) = match constant.termination {
                                    GeneratorTermination::Bytes(bytes) => (0, bytes),
                                    GeneratorTermination::DurationNs(duration) => (1, duration),
                                };
                                generators[offset + 15] = kind;
                                generators[offset + 16] = value;
                            }
                            FlowGeneratorKind::Tcp(tcp) => {
                                generators[offset + 11] = 1;
                                encode_tcp_generator(
                                    tcp,
                                    &mut generators[offset..offset + GENERATOR_WORDS],
                                );
                            }
                            FlowGeneratorKind::Rate(rate) => {
                                generators[offset + 11] = 2;
                                generators[offset + 12] = rate.first_pacing_time_ns;
                                generators[offset + 13] = rate.pacing_interval_ns;
                                generators[offset + 14] = rate.packet_size_bytes;
                                generators[offset + 15] = rate.total_bytes;
                                generators[offset + 16] = rate.rate_numerator_bits_per_second;
                                generators[offset + 17] = rate.rate_denominator;
                                generators[offset + 18] = rate.credit_quanta as u64;
                                generators[offset + 19] = (rate.credit_quanta >> 64) as u64;
                            }
                            FlowGeneratorKind::Dcqcn(dcqcn) => {
                                crate::device_mechanism::encode_dcqcn_generator(
                                    &dcqcn,
                                    &mut generators[offset..offset + GENERATOR_WORDS],
                                );
                            }
                            FlowGeneratorKind::Roce(roce) => {
                                crate::device_mechanism::encode_roce_generator(
                                    &roce,
                                    &mut generators[offset..offset + GENERATOR_WORDS],
                                );
                            }
                            FlowGeneratorKind::Swift(swift) => {
                                crate::device_mechanism::encode_swift_generator(
                                    &swift,
                                    NONE,
                                    &mut generators[offset..offset + GENERATOR_WORDS],
                                );
                            }
                            FlowGeneratorKind::Hpcc(hpcc) => {
                                crate::device_hpcc::encode_hpcc_generator(
                                    &hpcc,
                                    &mut generators[offset..offset + GENERATOR_WORDS],
                                );
                            }
                        }
                    }
                }
                NodeKind::Switch => {
                    let state = &image.switch_states[node.state_slot as usize];
                    let queue = state.queues.first();
                    node_state[base + 1] = queue
                        .and_then(|queue| queue.egress_link)
                        .map_or(NONE, |link| link.0);
                    node_state[base + 2] = queue.map_or(0, |queue| queue.queue_capacity_packets);
                    node_state[base + 3] =
                        u64::from(queue.is_some_and(|queue| queue.tx_ready_pending));
                    node_state[base + 4] =
                        u64::from(queue.is_some_and(|queue| queue.in_service.is_some()));
                    node_state[base + 5] = state.next_origin_seq;
                    node_state[base + 7] = state.arrived_packets;
                    node_state[base + 8] = state.dropped_packets;
                    node_state[base + 9] = state.departed_packets;
                    node_state[base + 10] = state.physical_switch;
                    if let Some(queue) = queue {
                        for payload in &queue.queue {
                            let packet = packet_for(&initial_by_payload, *payload)?;
                            let mut record = packet_record(packet);
                            record[4] = crate::device_pfc::packet_monitor(
                                image,
                                &scheduler_state,
                                pfc_region,
                                packet,
                                node.id,
                            );
                            record[10] |= crate::device_spray::encode_spray_bits(image, packet.id);
                            queue_push_host(
                                slot,
                                record,
                                true,
                                &mut queue_meta,
                                &mut queue_records,
                            )?;
                        }
                        if let Some(payload) = queue.in_service {
                            let packet = packet_for(&initial_by_payload, payload)?;
                            let mut record = packet_record(packet);
                            record[10] |= crate::device_spray::encode_spray_bits(image, packet.id);
                            write_record(&mut in_service, slot, record);
                        }
                    }
                }
            }
        }

        for event in &image.initial_events {
            // As in Scalar's `host_retransmission_timeout`, a RoCE or HPCC timeout carries the
            // pair's resident pacing token. The other timeouts belong to TCP.
            let queue_pair_token = (event.kind == EventKind::RetransmissionTimeout)
                .then(|| initial_by_payload.get(&event.payload))
                .flatten()
                .filter(|token| {
                    matches!(
                        token.kind,
                        PacketKind::RocePacingTimer
                            | PacketKind::SwiftPacingTimer
                            | PacketKind::HpccPacingTimer
                    )
                })
                .copied();
            let packet = if event.kind == EventKind::RetransmissionTimeout {
                queue_pair_token
            } else {
                Some(packet_for(&initial_by_payload, event.payload)?)
            };
            let mut record = event_record(*event, packet);
            if let Some(packet) = packet {
                record[10] |= crate::device_spray::encode_spray_bits(image, packet.id);
            }
            if event.kind == EventKind::RetransmissionTimeout && queue_pair_token.is_none() {
                let node = &image.nodes[event.target.0 as usize];
                let timer_flow = image.host_states[node.state_slot as usize]
                    .generators
                    .iter()
                    .find_map(|generator| match generator.kind {
                        FlowGeneratorKind::Tcp(tcp)
                            if tcp.active_timer.is_some_and(|timer| {
                                timer.attempt == event.payload
                                    && timer.deadline_ns == event.key.time_ns
                            }) =>
                        {
                            Some(generator.flow)
                        }
                        _ => None,
                    });
                record[8] = timer_flow.map_or(NONE, |flow| flow.0);
            }
            heap_push_host(
                event.target.0 as usize,
                record,
                &mut fel_meta,
                &mut fel_records,
            )?;
        }

        // Identical routes share one copy in the `routes` plane.
        let mut routes = crate::device_plane::RoutePlane::new();
        let mut flows = vec![0_u64; image.flows.len().max(1) * FLOW_WORDS];
        for flow in &image.flows {
            let offset = flow.id.0 as usize * FLOW_WORDS;
            flows[offset] = flow.source.0;
            flows[offset + 1] = flow.target.0;
            flows[offset + 2] = routes.place(&flow.route);
            flows[offset + 3] = flow.route.len() as u64;
            flows[offset + 4] = routes.place(&flow.reverse_route);
            flows[offset + 5] = flow.reverse_route.len() as u64;
        }
        let routes = routes.into_words();
        let mut links = vec![0_u64; image.links.len().max(1) * LINK_WORDS];
        for link in &image.links {
            let offset = link.id.0 as usize * LINK_WORDS;
            links[offset] = link.source.0;
            links[offset + 1] = link.target.0;
            links[offset + 2] = link.rate_bps;
            links[offset + 3] = link.propagation_ns;
        }

        let mut remote_meta = vec![0_u64; node_count * ARENA_META_WORDS];
        assign_arena_offsets(&mut remote_meta, &remote_capacities)?;
        let mut observation_meta = vec![0_u64; node_count * OBSERVATION_META_WORDS];
        assign_observation_offsets(&mut observation_meta, &observation_capacities)?;
        let stream_state = streams.state.pack(streams.layout, &fel_meta, &fel_records);
        let mut tcp_state = prepare_tcp_state(
            image,
            has_stages,
            hpcc_region_plan.as_ref(),
            &capacity_context,
            storage,
            tcp_capacity_floors,
        )?;
        for (&flow_index, &scale_offset) in &tcp_state.swift_scale_offsets {
            generators
                [flow_index * GENERATOR_WORDS + crate::device_mechanism::G_SWIFT_SCALE_OFFSET] =
                scale_offset;
        }
        publish_live_timer_slots(
            &mut fel_meta,
            &fel_records,
            node_count,
            tcp_state.layout.ledger_meta_offset,
            &mut tcp_state.words,
        );
        let (inbound_meta, inbound_producers) =
            crate::planner_capacity::pack_inbound(inbound, inbound_words);
        let execution_event_bound = event_bound
            .saturating_add(
                concurrency
                    .as_ref()
                    .map_or(0, crate::stage_sizing::SizingConcurrency::stage_event_bound),
            )
            .saturating_add(tcp_execution_bound);
        let round_capacity = config
            .max_rounds
            .unwrap_or_else(|| {
                derived_round_bound(
                    image,
                    exclusive_horizon_ns,
                    execution_event_bound,
                    first_event_ns,
                )
            })
            .max(1);
        let dispatch_capacity = round_capacity.saturating_add(
            execution_event_bound.div_ceil(config.max_transitions_per_lp_per_round),
        );
        let mut control = vec![0_u64; CONTROL_STORAGE_WORDS];
        control[CONTROL_RUN_END_LO] = run_end as u64;
        control[CONTROL_RUN_END_HI] = (run_end >> 64) as u64;
        let mut params = vec![
            node_count as u64,
            image.flows.len() as u64,
            image.links.len() as u64,
            outbox_capacity as u64,
            worklist_capacity as u64,
            observation_capacity as u64,
            observation_capacity as u64,
            observation_capacity as u64,
            u64::from(observation_mode == ObservationMode::Full),
            minimum_lookahead_ns.unwrap_or(0),
            config.max_transitions_per_lp_per_round as u64,
            image.stop_time_ns,
            u64::from(minimum_lookahead_ns.is_some()),
            round_capacity as u64,
            u64::from(config.streams_enabled),
            streams.layout.stream_count as u64,
            streams.layout.channel_count as u64,
            streams.layout.service_stream_base as u64,
            streams.layout.generator_stream_base as u64,
            streams.layout.lp_stream_meta_offset as u64,
            streams.layout.lp_stream_ids_offset as u64,
            streams.layout.lp_active_ids_offset as u64,
            streams.layout.outbound_meta_offset as u64,
            streams.layout.outbound_entries_offset as u64,
            streams.layout.channel_batch_offset as u64,
            streams.layout.staging_channel_offset as u64,
            streams.layout.channel_high_water_offset as u64,
            u64::from(cfg!(debug_assertions)),
            tcp_state.layout.receiver_offset as u64,
            tcp_state.layout.ledger_meta_offset as u64,
            config.round_threads_per_threadgroup as u64,
            streams.layout.round_scratch_offset as u64,
            pfc_param,
            tcp_state
                .layout
                .roce_offset
                .map_or(NONE, |offset| offset as u64),
            tcp_state
                .layout
                .stage_offset
                .map_or(NONE, |offset| offset as u64),
        ];
        if let Some(spray_offset) = tcp_state.layout.spray_offset {
            params.resize(PARAM_SPRAY_OFFSET + 1, 0);
            params[PARAM_SPRAY_OFFSET] = spray_offset as u64;
        }

        if node_count.div_ceil(config.round_threads_per_threadgroup) > u32::MAX as usize {
            return Err(MetalError::Validation(
                "active-worklist threadgroup count exceeds the Metal indirect-dispatch limit"
                    .into(),
            ));
        }
        debug_assert_eq!(
            params[PARAM_ROUND_THREADS],
            config.round_threads_per_threadgroup as u64
        );

        let plan = Self {
            control,
            params,
            node_state,
            generators,
            flows,
            routes,
            links,
            fel_meta,
            fel_records,
            queue_meta,
            queue_records,
            in_service,
            outbox: zero_plane(outbox_records, EVENT_WORDS)?,
            worklist: ZeroPlane::words(worklist_capacity),
            summary: ZeroPlane::words(node_count.max(1) * SUMMARY_COUNTERS * 2),
            observed: zero_plane(observation_slots, OBSERVED_WORDS)?,
            departures: zero_plane(observation_slots, DEPARTURE_WORDS)?,
            arrivals: zero_plane(observation_slots, ARRIVAL_WORDS)?,
            lp_state: ZeroPlane::words(node_count.max(1) * LP_STATE_WORDS),
            remote_meta,
            remote_staging: zero_plane(remote_staging_slots, EVENT_WORDS)?,
            observation_meta,
            inbound_meta,
            merge_cursors: ZeroPlane::words(inbound_producers.len()),
            inbound_producers,
            stream_state,
            stream_records: streams.records,
            scheduler_state,
            tcp_state: tcp_state.words,
            hpcc_offset: tcp_state.layout.hpcc_offset,
            stream_layout: streams.layout,
            memory_layout: streams.memory_layout,
            channel_stream_capacity_distribution: streams.channel_stream_capacity_distribution,
            orphan_packets,
            swift_region: tcp_state.layout.swift_region,
            round_capacity,
            dispatch_capacity,
        };
        debug_assert!(plan.device_bytes() <= planned_bytes);
        Ok(plan)
    }
}

fn flow_packet_counts(image: &SimulationImage) -> Result<(Vec<usize>, Vec<usize>), MetalError> {
    let live_payloads = crate::tcp_ledger::initial_live_payloads(image);
    let mut data_counts = vec![0_usize; image.flows.len()];
    let mut feedback_counts = vec![0_usize; image.flows.len()];
    for packet in &image.initial_packets {
        if matches!(packet.kind, PacketKind::TcpData(_)) && !live_payloads.contains(&packet.id) {
            continue;
        }
        if !crate::device_sizing::initial_packet_is_routed(packet) {
            continue;
        }
        let counts = if packet.kind.is_data() {
            &mut data_counts
        } else {
            &mut feedback_counts
        };
        counts[packet.flow.0 as usize] = counts[packet.flow.0 as usize].saturating_add(1);
    }
    let pacing_timer_tokens = image
        .initial_events
        .iter()
        .filter(|event| event.kind == EventKind::PacingTimer)
        .map(|event| (event.target, event.payload, event.key.time_ns))
        .collect::<HashSet<_>>();
    for state in &image.host_states {
        for generator in &state.generators {
            let index = generator.flow.0 as usize;
            if let FlowGeneratorKind::Rate(rate) = generator.kind {
                let work = crate::device_sizing::rate_device_work(image, generator, rate)
                    .map_err(|error| MetalError::Validation(error.to_string()))?;
                let owns_timer_token = pacing_timer_tokens.contains(&(
                    image.flows[index].source,
                    generator.next_emission.payload,
                    generator.next_emission.departure_time_ns,
                ));
                if owns_timer_token {
                    data_counts[index] = data_counts[index].saturating_sub(1);
                }
                data_counts[index] = data_counts[index].saturating_add(work.packets);
                continue;
            }
            if let FlowGeneratorKind::Dcqcn(dcqcn) = generator.kind {
                let work = crate::device_sizing::dcqcn_device_work(image, generator, dcqcn);
                let owns_timer_token = pacing_timer_tokens.contains(&(
                    image.flows[index].source,
                    generator.next_emission.payload,
                    generator.next_emission.departure_time_ns,
                ));
                if owns_timer_token {
                    data_counts[index] = data_counts[index].saturating_sub(1);
                }
                data_counts[index] = data_counts[index].saturating_add(work.packets);
                continue;
            }
            if let FlowGeneratorKind::Roce(roce) = generator.kind {
                // Estimate fresh packets and one resend of the outstanding window.
                // Extra resends can trigger a capacity retry. The initial count excludes
                // the zero-byte pacing token.
                data_counts[index] = data_counts[index].saturating_add(
                    crate::device_sizing::roce_data_packet_estimate(image, generator, roce),
                );
                continue;
            }
            if let FlowGeneratorKind::Swift(swift) = generator.kind {
                data_counts[index] = data_counts[index].saturating_add(
                    crate::device_sizing::swift_data_packet_estimate(generator, swift),
                );
                continue;
            }
            if let FlowGeneratorKind::Hpcc(hpcc) = generator.kind {
                data_counts[index] = data_counts[index].saturating_add(
                    crate::device_hpcc::hpcc_data_packet_estimate(image, generator, hpcc),
                );
                continue;
            }
            let FlowGeneratorKind::Constant(constant) = generator.kind else {
                let FlowGeneratorKind::Tcp(tcp) = generator.kind else {
                    unreachable!()
                };
                // Validation rejects the open-loop Stopped state for TCP. A Finished sender has
                // no future attempts, but any genuinely live initial packets were counted above.
                if generator.next_emission.status == GeneratorStatus::Finished {
                    continue;
                }
                data_counts[index] = data_counts[index].saturating_add(
                    crate::device_sizing::tcp_future_data_attempt_bound(generator, tcp),
                );
                continue;
            };
            if generator.next_emission.status != GeneratorStatus::Scheduled {
                continue;
            }
            let termination_count = match constant.termination {
                GeneratorTermination::Bytes(bytes) => {
                    if generator.bytes_emitted >= bytes {
                        0
                    } else {
                        let remaining = bytes - generator.bytes_emitted;
                        remaining.div_ceil(constant.packet_size_bytes)
                    }
                }
                GeneratorTermination::DurationNs(duration) => {
                    let end = constant
                        .first_departure_ns
                        .checked_add(duration)
                        .ok_or_else(|| {
                            MetalError::Validation("generator duration endpoint overflows".into())
                        })?;
                    if generator.next_emission.departure_time_ns >= end {
                        0
                    } else {
                        1 + (end - 1 - generator.next_emission.departure_time_ns)
                            / constant.interval_ns
                    }
                }
            };
            let stop_count = if generator.next_emission.departure_time_ns > image.stop_time_ns {
                0_u128
            } else {
                1_u128
                    + u128::from(image.stop_time_ns - generator.next_emission.departure_time_ns)
                        / u128::from(constant.interval_ns)
            };
            let future = usize::try_from(u128::from(termination_count).min(stop_count))
                .unwrap_or(usize::MAX);
            data_counts[index] = data_counts[index].saturating_add(future.saturating_sub(1));
        }
    }
    for state in &image.host_states {
        for generator in &state.generators {
            // Allow one TCP ACK or at most one DCQCN CNP per packet. A RoCE arrival
            // produces at most one ACK or NACK, with no separate CNP.
            let per_packet = match generator.kind {
                FlowGeneratorKind::Tcp(_)
                | FlowGeneratorKind::Dcqcn(_)
                | FlowGeneratorKind::Roce(_)
                | FlowGeneratorKind::Swift(_)
                | FlowGeneratorKind::Hpcc(_) => 1,
                FlowGeneratorKind::Constant(_) | FlowGeneratorKind::Rate(_) => 0,
            };
            if per_packet != 0 {
                let flow = generator.flow.0 as usize;
                feedback_counts[flow] = feedback_counts[flow]
                    .saturating_add(data_counts[flow].saturating_mul(per_packet));
            }
        }
    }
    let totals = data_counts
        .into_iter()
        .zip(&feedback_counts)
        .map(|(data, feedback)| data.saturating_add(*feedback))
        .collect();
    Ok((totals, feedback_counts))
}

struct FlowRouteCapacities<'a> {
    lookahead: Option<u64>,
    /// Concurrency group for an unfinished stage, if any.
    group: Option<u32>,
    fel_charges: &'a mut crate::stage_sizing::ConcurrentCharges,
    fel: &'a mut [usize],
    queue: &'a mut [usize],
    aggregate_queue_packets: &'a mut [usize],
    minimum_queue_packet_bytes: &'a mut [u64],
}

fn add_flow_route_capacities(
    image: &SimulationImage,
    capacity_context: &PlannerCapacityContext,
    flow_index: usize,
    packet_count: usize,
    packet_kind: PacketKind,
    capacities: &mut FlowRouteCapacities<'_>,
) {
    if packet_count == 0 {
        return;
    }
    let flow = &image.flows[flow_index];
    if image.spray.is_some() && packet_kind.is_data() {
        let spray = image.spray.as_deref().unwrap();
        let sf = &spray.flows[flow_index];
        let mut hops = Vec::new();
        if sf.routed {
            crate::spray::collect_pair_forward_hops(
                &spray.fabric,
                sf.src_slot as usize,
                sf.dst_slot as usize,
                &mut hops,
            );
        }
        for &(link_id, next_link) in &hops {
            let target = next_link.map_or(flow.target, |next| image.links[next.0 as usize].source);
            let target_slot = target.0 as usize;
            let burst = flow_link_fel_bound(
                image,
                capacity_context,
                flow_index,
                packet_count,
                packet_kind,
                link_id,
                capacities.lookahead,
            );
            crate::stage_sizing::charge(
                capacities.fel,
                capacities.fel_charges,
                capacities.group,
                target_slot,
                crate::stage_sizing::charge_class(packet_kind),
                burst,
            );
            if image.nodes[target_slot].kind == NodeKind::Switch {
                capacities.aggregate_queue_packets[target_slot] =
                    capacities.aggregate_queue_packets[target_slot].saturating_add(packet_count);
                capacities.minimum_queue_packet_bytes[target_slot] = capacities
                    .minimum_queue_packet_bytes[target_slot]
                    .min(capacity_context.minimum_packet_size(image, flow_index, packet_kind));
                let queue = image.switch_states[image.nodes[target_slot].state_slot as usize]
                    .queues
                    .first();
                let contribution = if queue.is_some_and(|queue| {
                    matches!(queue.drop_mark, crate::DropMarkPolicy::EcnRamp(_))
                }) {
                    capacity_context.horizon_queue_packet_bound(
                        image,
                        flow_index,
                        packet_count,
                        packet_kind,
                        image.links[link_id.0 as usize],
                        capacities.lookahead,
                    )
                } else {
                    packet_count
                };
                capacities.queue[target_slot] =
                    capacities.queue[target_slot].saturating_add(contribution);
            }
        }
        return;
    }
    let (route, terminal) = match packet_kind {
        PacketKind::Data | PacketKind::TcpData(_) => (flow.route.as_slice(), flow.target),
        PacketKind::Feedback | PacketKind::TcpAck(_) => {
            (flow.reverse_route.as_slice(), flow.source)
        }
        PacketKind::Pfc(_) | PacketKind::CreditReturn(_) => {
            unreachable!(
                "PFC and credit-return frames travel on control lanes, never on a flow route"
            )
        }
        PacketKind::DcqcnCnp(_) => (flow.reverse_route.as_slice(), flow.source),
        PacketKind::RoceData(_) | PacketKind::SwiftData(_) | PacketKind::HpccData(_) => {
            (flow.route.as_slice(), flow.target)
        }
        PacketKind::RoceAck(_)
        | PacketKind::RoceNack(_)
        | PacketKind::RoceSelectiveAck(_)
        | PacketKind::RoceSelectiveNack(_)
        | PacketKind::SwiftAck(_)
        | PacketKind::SwiftNack(_)
        | PacketKind::SwiftResourceNack(_)
        | PacketKind::HpccAck(_)
        | PacketKind::HpccNack(_) => (flow.reverse_route.as_slice(), flow.source),
        PacketKind::RocePacingTimer
        | PacketKind::SwiftPacingTimer
        | PacketKind::SwiftDrainTimer
        | PacketKind::HpccPacingTimer => {
            unreachable!("zero-byte RoCE, Swift and HPCC timer tokens are never routed")
        }
        PacketKind::StageNotify => {
            unreachable!("a stage notify crosses its host pair's lane, never a flow route")
        }
    };
    for index in 0..route.len() {
        let target = route
            .get(index + 1)
            .map(|next| image.links[next.0 as usize].source)
            .unwrap_or(terminal);
        let target_slot = target.0 as usize;
        let burst = flow_link_fel_bound(
            image,
            capacity_context,
            flow_index,
            packet_count,
            packet_kind,
            route[index],
            capacities.lookahead,
        );
        crate::stage_sizing::charge(
            capacities.fel,
            capacities.fel_charges,
            capacities.group,
            target_slot,
            crate::stage_sizing::charge_class(packet_kind),
            burst,
        );
        if image.nodes[target_slot].kind == NodeKind::Switch {
            capacities.aggregate_queue_packets[target_slot] =
                capacities.aggregate_queue_packets[target_slot].saturating_add(packet_count);
            capacities.minimum_queue_packet_bytes[target_slot] = capacities
                .minimum_queue_packet_bytes[target_slot]
                .min(capacity_context.minimum_packet_size(image, flow_index, packet_kind));
            let queue = image.switch_states[image.nodes[target_slot].state_slot as usize]
                .queues
                .first();
            let contribution = if queue
                .is_some_and(|queue| matches!(queue.drop_mark, crate::DropMarkPolicy::EcnRamp(_)))
            {
                capacity_context.horizon_queue_packet_bound(
                    image,
                    flow_index,
                    packet_count,
                    packet_kind,
                    image.links[route[index].0 as usize],
                    capacities.lookahead,
                )
            } else {
                packet_count
            };
            capacities.queue[target_slot] =
                capacities.queue[target_slot].saturating_add(contribution);
        }
    }
}

fn flow_link_serialization_ns(
    image: &SimulationImage,
    capacity_context: &PlannerCapacityContext,
    flow_index: usize,
    packet_kind: PacketKind,
    link: crate::LinkDescriptor,
) -> u64 {
    let minimum_size = capacity_context.minimum_packet_size(image, flow_index, packet_kind);
    crate::time::serialization_time_ns(minimum_size, link.rate_bps)
        .expect("Metal validation established a positive finite serialization interval")
}

fn flow_link_round_bound(
    image: &SimulationImage,
    capacity_context: &PlannerCapacityContext,
    flow_index: usize,
    packet_count: usize,
    packet_kind: PacketKind,
    link_id: crate::LinkId,
    lookahead: Option<u64>,
) -> usize {
    if packet_count == 0 {
        return 0;
    }
    let link = image.links[link_id.0 as usize];
    let source = image.nodes[link.source.0 as usize];
    let (current_queue, queue_capacity) = match source.kind {
        NodeKind::Host => {
            let state = &image.host_states[source.state_slot as usize];
            let capacity =
                if packet_kind == PacketKind::Data && source.id == image.flows[flow_index].source {
                    capacity_context.source_queue_packet_bound(image, flow_index, packet_count)
                } else {
                    packet_count
                };
            (state.queue.len(), capacity)
        }
        NodeKind::Switch => {
            let queue = image.switch_states[source.state_slot as usize]
                .queues
                .first();
            let current = queue.map_or(0, |queue| queue.queue.len());
            let capacity = queue
                .map(|queue| queue.queue_capacity_packets)
                .filter(|capacity| *capacity != 0)
                .and_then(|capacity| usize::try_from(capacity).ok())
                .unwrap_or(packet_count);
            (current, capacity)
        }
    };
    let queue_bound = current_queue.max(queue_capacity);
    let serialization =
        flow_link_serialization_ns(image, capacity_context, flow_index, packet_kind, link);
    let service_burst = lookahead.map_or(packet_count, |lookahead| {
        usize::try_from(lookahead.div_ceil(serialization)).unwrap_or(usize::MAX)
    });
    let generator_burst =
        if packet_kind == PacketKind::Data && link.source == image.flows[flow_index].source {
            capacity_context.generator_round_burst(image, flow_index, packet_count, lookahead)
        } else {
            0
        };

    // For finite lookahead L and serialization S, one horizon can expose the proven checkpoint
    // queue bound Q, one separately stored in-service packet, ceil(L/S) service completions, and
    // floor(L/I)+1 generator emissions. Each component rounds outward, saturating arithmetic
    // cannot shrink the result, and the whole-flow count remains the absolute cap.
    packet_count.min(
        queue_bound
            .saturating_add(1)
            .saturating_add(service_burst)
            .saturating_add(generator_burst),
    )
}

fn flow_link_fel_bound(
    image: &SimulationImage,
    capacity_context: &PlannerCapacityContext,
    flow_index: usize,
    packet_count: usize,
    packet_kind: PacketKind,
    link_id: crate::LinkId,
    lookahead: Option<u64>,
) -> usize {
    if packet_count == 0 {
        return 0;
    }
    let link = image.links[link_id.0 as usize];
    let serialization =
        flow_link_serialization_ns(image, capacity_context, flow_index, packet_kind, link);
    let in_flight =
        usize::try_from(link.propagation_ns.div_ceil(serialization)).unwrap_or(usize::MAX);

    packet_count.min(
        flow_link_round_bound(
            image,
            capacity_context,
            flow_index,
            packet_count,
            packet_kind,
            link_id,
            lookahead,
        )
        .saturating_add(in_flight),
    )
}

/// Reserve two staging slots per producer, then add the round bound for each flow on each
/// link it crosses. Apply the concurrency groups for each host's unfinished stages.
fn derived_remote_capacities(
    image: &SimulationImage,
    capacity_context: &PlannerCapacityContext,
    concurrency: Option<&crate::stage_sizing::SizingConcurrency>,
    counts: &[usize],
    feedback_counts: &[usize],
    lookahead: Option<u64>,
) -> Vec<usize> {
    let mut capacities = vec![2_usize; image.nodes.len()];
    let mut charges = crate::stage_sizing::ConcurrentCharges::default();
    for (index, flow) in image.flows.iter().enumerate() {
        let feedback_count = feedback_counts[index];
        let data_count = counts[index].saturating_sub(feedback_count);
        let group = concurrency.and_then(|concurrency| concurrency.group(index));
        // For pairs without a retransmission timer, the window estimate can reduce the
        // per-link charge for both data and feedback.
        let window = concurrency.and_then(|concurrency| concurrency.window_packets(index));
        if let Some(spray) = image.spray.as_deref() {
            let sf = &spray.flows[index];
            if sf.routed && data_count != 0 {
                let mut hops = Vec::new();
                let mut seen = std::collections::BTreeSet::new();
                crate::spray::collect_pair_forward_hops(
                    &spray.fabric,
                    sf.src_slot as usize,
                    sf.dst_slot as usize,
                    &mut hops,
                );
                for &(link_id, _) in &hops {
                    if !seen.insert(link_id) {
                        continue;
                    }
                    let producer = image.links[link_id.0 as usize].source.0 as usize;
                    let bound = flow_link_round_bound(
                        image,
                        capacity_context,
                        index,
                        data_count,
                        PacketKind::Data,
                        link_id,
                        lookahead,
                    );
                    crate::stage_sizing::charge(
                        &mut capacities,
                        &mut charges,
                        group,
                        producer,
                        crate::stage_sizing::charge_class(PacketKind::Data),
                        window.map_or(bound, |window| bound.min(window)),
                    );
                }
            }
            for link_id in &flow.reverse_route {
                let producer = image.links[link_id.0 as usize].source.0 as usize;
                let bound = flow_link_round_bound(
                    image,
                    capacity_context,
                    index,
                    feedback_count,
                    PacketKind::Feedback,
                    *link_id,
                    lookahead,
                );
                crate::stage_sizing::charge(
                    &mut capacities,
                    &mut charges,
                    group,
                    producer,
                    crate::stage_sizing::charge_class(PacketKind::Feedback),
                    window.map_or(bound, |window| bound.min(window)),
                );
            }
            continue;
        }
        for (route, packet_count, packet_kind) in [
            (flow.route.as_slice(), data_count, PacketKind::Data),
            (
                flow.reverse_route.as_slice(),
                feedback_count,
                PacketKind::Feedback,
            ),
        ] {
            for link_id in route {
                let producer = image.links[link_id.0 as usize].source.0 as usize;
                let bound = flow_link_round_bound(
                    image,
                    capacity_context,
                    index,
                    packet_count,
                    packet_kind,
                    *link_id,
                    lookahead,
                );
                crate::stage_sizing::charge(
                    &mut capacities,
                    &mut charges,
                    group,
                    producer,
                    crate::stage_sizing::charge_class(packet_kind),
                    window.map_or(bound, |window| bound.min(window)),
                );
            }
        }
    }
    if let Some(concurrency) = concurrency {
        charges.apply(concurrency, &mut capacities);
    }
    capacities
}

/// Classifies every v1 runtime event source at prepare time.
///
/// Each declared `RemoteChannel` owns one inbox ring, each LP owns one alternating
/// `TxReady`/`TxComplete` service ring, and each `FlowId` with a generator owns one generator
/// ring. The closed v1 transition set emits no other runtime source; future or otherwise
/// unclassified kinds fall through to the exact heap in `classified_push`. Initial events are
/// deliberately never classified because an image may be a partial-history checkpoint.
#[allow(clippy::too_many_arguments)] // One prepare-time boundary owns all arena sizing inputs.
fn prepare_streams(
    image: &SimulationImage,
    capacity_context: &PlannerCapacityContext,
    counts: &[usize],
    feedback_counts: &[usize],
    lookahead: Option<u64>,
    config: MetalConfig,
    legacy_fel_caps: &[usize],
    fallback_fel_caps: &[usize],
    remote_staging_slots: usize,
    channel_capacity_floors: &mut crate::device_capacity::ChannelCapacityFloors,
    notify: Option<&crate::device_sizing::NotifyCapacities>,
) -> Result<PreparedStreams, MetalError> {
    let legacy_heap_event_slots = checked_sum_usize(legacy_fel_caps, "legacy FEL slots")?;
    let fallback_heap_event_slots = checked_sum_usize(fallback_fel_caps, "fallback FEL slots")?;
    let heap_arena_bytes = event_arena_bytes(
        fallback_heap_event_slots,
        image.nodes.len() * ARENA_META_WORDS,
    )?;
    let legacy_heap_arena_bytes = event_arena_bytes(
        legacy_heap_event_slots,
        image.nodes.len() * ARENA_META_WORDS,
    )?;
    if !config.streams_enabled {
        // In both exchange modes, `days_horizon_sweep` caches the earliest event for each LP.
        // The worklist count and write passes use that snapshot. Without stream metadata,
        // the cache starts at offset zero.
        let round_scratch_words = crate::device_sizing::round_scratch_words(image.nodes.len())
            .ok_or_else(|| MetalError::Validation("round scratch size overflows usize".into()))?;
        return Ok(PreparedStreams {
            state: StreamState {
                words: round_scratch_words.max(1),
                ..Default::default()
            },
            records: ZeroPlane::words(1),
            layout: StreamLayout {
                round_scratch_offset: 0,
                ..StreamLayout::default()
            },
            memory_layout: MetalMemoryLayout {
                streams_enabled: false,
                legacy_heap_event_slots,
                fallback_heap_event_slots,
                checkpoint_fallback_events: image.initial_events.len(),
                heap_arena_bytes,
                legacy_heap_arena_bytes,
                ..MetalMemoryLayout::default()
            },
            channel_stream_capacity_distribution: Vec::new(),
        });
    }

    let node_count = image.nodes.len();
    let channel_count = image.channels.len();
    let service_stream_base = channel_count;
    let generator_stream_base = service_stream_base
        .checked_add(node_count)
        .ok_or_else(|| MetalError::Validation("service stream count overflows usize".into()))?;
    let stream_count = generator_stream_base
        .checked_add(image.flows.len())
        .ok_or_else(|| MetalError::Validation("generator stream count overflows usize".into()))?;
    let mut channel_caps = derived_channel_stream_capacities(
        image,
        capacity_context,
        counts,
        feedback_counts,
        lookahead,
    )?;
    let track_high_water = channel_capacity_floors
        .plan_channels(
            &mut channel_caps,
            notify.map_or(&[], |notify| notify.lanes.as_slice()),
            config.max_channel_events_per_stream,
            config.capacity_caps.channel_events_per_stream,
            config.capacity_floors.channel_events_per_stream,
            |_| true,
        )
        .map_err(|stream| {
            MetalError::Validation(format!(
                "channel stream {stream} starting capacity changed between retry attempts"
            ))
        })?;
    let channel_stream_capacity_distribution =
        crate::device_capacity::channel_capacity_distribution(&channel_caps);
    let service_caps =
        vec![2_usize.max(config.capacity_floors.service_events_per_stream); node_count];
    let generator_capacity = crate::device_sizing::generator_ring_records(image)
        .max(config.capacity_floors.generator_events_per_stream);
    let mut lp_streams = vec![Vec::<u64>::new(); node_count];
    for (channel, descriptor) in image.channels.iter().enumerate() {
        lp_streams[descriptor.target.0 as usize].push(channel as u64);
    }
    for (node, streams) in lp_streams.iter_mut().enumerate() {
        streams.push((service_stream_base + node) as u64);
    }
    for state in &image.host_states {
        for generator in &state.generators {
            let stream = generator_stream_base
                .checked_add(generator.flow.0 as usize)
                .ok_or_else(|| {
                    MetalError::Validation("generator stream identifier overflows usize".into())
                })?;
            lp_streams[image.flows[generator.flow.0 as usize].source.0 as usize]
                .push(stream as u64);
        }
    }
    for streams in &mut lp_streams {
        streams.sort_unstable();
        streams.dedup();
    }

    let mut outbound = vec![Vec::<(u64, u64)>::new(); node_count];
    for (channel, descriptor) in image.channels.iter().enumerate() {
        outbound[descriptor.source.0 as usize].push((descriptor.target.0, channel as u64));
    }
    for entries in &mut outbound {
        entries.sort_unstable();
        if entries.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(MetalError::Validation(
                "stream classification requires one channel per source-target LP pair".into(),
            ));
        }
    }

    // Store the sorted prefix that `days_exchange_merge` reads, through the service
    // stream after all inbound channels. Keep the full stream count in LP metadata
    // to size the active list for every owned stream plus the heap.
    let lp_stream_id_prefix =
        |streams: &[u64]| streams.partition_point(|&stream| stream < generator_stream_base as u64);
    let lp_stream_id_words = lp_streams
        .iter()
        .try_fold(0_usize, |total, streams| {
            total.checked_add(lp_stream_id_prefix(streams))
        })
        .ok_or_else(|| MetalError::Validation("LP stream-list size overflows usize".into()))?;
    let lp_active_id_words = lp_streams
        .iter()
        .try_fold(0_usize, |total, streams| {
            total.checked_add(
                streams
                    .len()
                    .saturating_add(1)
                    .saturating_mul(ACTIVE_STREAM_ENTRY_WORDS),
            )
        })
        .ok_or_else(|| MetalError::Validation("active stream-list size overflows usize".into()))?;
    let outbound_entry_count = outbound
        .iter()
        .try_fold(0_usize, |total, entries| total.checked_add(entries.len()))
        .ok_or_else(|| {
            MetalError::Validation("outbound channel-list size overflows usize".into())
        })?;

    let mut next = stream_count
        .checked_mul(ARENA_META_WORDS)
        .ok_or_else(|| MetalError::Validation("stream metadata size overflows usize".into()))?;
    // Reuse the retired channel identity table. Adjacency lets successful readback copy ring
    // metadata and high-water together. A zero offset selects the ordinary merge pipeline.
    let channel_high_water_offset = take_words(&mut next, channel_count, 1)?;
    let channel_high_water_offset = if track_high_water {
        channel_high_water_offset
    } else {
        0
    };
    let lp_stream_meta_offset = take_words(&mut next, node_count, LP_STREAM_META_WORDS)?;
    let lp_stream_ids_offset = take_words(&mut next, lp_stream_id_words, 1)?;
    let lp_active_ids_offset = take_words(&mut next, lp_active_id_words, 1)?;
    let outbound_meta_offset = take_words(&mut next, node_count, OUTBOUND_META_WORDS)?;
    let outbound_entries_offset =
        take_words(&mut next, outbound_entry_count, OUTBOUND_ENTRY_WORDS)?;
    let channel_batch_offset = take_words(&mut next, channel_count, CHANNEL_BATCH_WORDS)?;
    let staging_channel_offset = take_words(&mut next, remote_staging_slots, 1)?;
    // Cache the root time and validity flag for each LP for this round.
    let round_scratch_offset = take_words(
        &mut next,
        crate::device_sizing::round_scratch_words(node_count)
            .ok_or_else(|| MetalError::Validation("round scratch size overflows usize".into()))?,
        1,
    )?;

    // Direct ring writes never stage records.
    debug_assert_eq!(remote_staging_slots, 0);
    let channel_stream_event_slots = checked_sum_usize(&channel_caps, "channel stream slots")?;
    let service_stream_event_slots = checked_sum_usize(&service_caps, "service stream slots")?;
    let generator_stream_event_slots = generator_capacity
        .checked_mul(stream_count - generator_stream_base)
        .ok_or_else(|| MetalError::Validation("generator stream slots overflow usize".into()))?;
    let stream_record_words = crate::device_sizing::stream_record_words(
        channel_stream_event_slots,
        service_stream_event_slots,
        generator_stream_event_slots,
    )
    .ok_or_else(|| MetalError::Validation("stream record words overflow usize".into()))?;
    let stream_arena_bytes = stream_record_words
        .checked_mul(std::mem::size_of::<u64>())
        .and_then(|bytes| {
            next.checked_mul(std::mem::size_of::<u64>())
                .and_then(|meta| bytes.checked_add(meta))
        })
        .ok_or_else(|| MetalError::Validation("stream arena byte size overflows usize".into()))?;

    Ok(PreparedStreams {
        state: StreamState {
            words: next,
            channel_caps,
            service_caps,
            generator_capacity,
            lp_streams,
            outbound,
        },
        records: ZeroPlane::words(stream_record_words),
        layout: StreamLayout {
            stream_count,
            channel_count,
            service_stream_base,
            generator_stream_base,
            lp_stream_meta_offset,
            lp_stream_ids_offset,
            lp_active_ids_offset,
            outbound_meta_offset,
            outbound_entries_offset,
            channel_batch_offset,
            staging_channel_offset,
            channel_high_water_offset,
            round_scratch_offset,
        },
        memory_layout: MetalMemoryLayout {
            streams_enabled: true,
            legacy_heap_event_slots,
            fallback_heap_event_slots,
            checkpoint_fallback_events: image.initial_events.len(),
            channel_stream_event_slots,
            service_stream_event_slots,
            generator_stream_event_slots,
            heap_arena_bytes,
            stream_arena_bytes,
            legacy_heap_arena_bytes,
        },
        channel_stream_capacity_distribution,
    })
}

fn derived_channel_stream_capacities(
    image: &SimulationImage,
    capacity_context: &PlannerCapacityContext,
    counts: &[usize],
    feedback_counts: &[usize],
    lookahead: Option<u64>,
) -> Result<Vec<usize>, MetalError> {
    // A serial non-preemptive producer can emit at most ceil(horizon/serialization)+1 events per
    // horizon. Constant propagation can retain at most ceil(propagation/serialization) older
    // events, and two additional records provide outward-rounded slack. The channel's finite
    // whole-run packet count remains an absolute cap on semantic events, before slack.
    let channels = crate::device_sizing::packet_channel_indices(image);
    let mut packet_counts = vec![0_usize; image.channels.len()];
    let mut minimum_serialization = vec![None::<u64>; image.channels.len()];
    let mut spray_hops = Vec::new();
    for (flow_index, flow) in image.flows.iter().enumerate() {
        let feedback_count = feedback_counts[flow_index];
        let data_count = counts[flow_index].saturating_sub(feedback_count);
        if let Some(spray) = image.spray.as_deref() {
            if data_count != 0 && spray.flows[flow_index].routed {
                let sf = &spray.flows[flow_index];
                spray_hops.clear();
                crate::spray::collect_pair_forward_hops(
                    &spray.fabric,
                    sf.src_slot as usize,
                    sf.dst_slot as usize,
                    &mut spray_hops,
                );
                for &(link_id, next_link) in &spray_hops {
                    let target =
                        next_link.map_or(flow.target, |next| image.links[next.0 as usize].source);
                    let channel = channels.get(&(link_id, target)).copied().ok_or_else(|| {
                        MetalError::Validation(format!(
                            "no stream classification for link {link_id:?} to node {target:?}"
                        ))
                    })?;
                    packet_counts[channel] = packet_counts[channel].saturating_add(data_count);
                    let serialization = flow_link_serialization_ns(
                        image,
                        capacity_context,
                        flow_index,
                        PacketKind::Data,
                        image.links[link_id.0 as usize],
                    );
                    minimum_serialization[channel] = Some(
                        minimum_serialization[channel]
                            .map_or(serialization, |current| current.min(serialization)),
                    );
                }
            }
            if feedback_count != 0 {
                for (step, link_id) in flow.reverse_route.iter().enumerate() {
                    let target = flow
                        .reverse_route
                        .get(step + 1)
                        .map_or(flow.source, |next| image.links[next.0 as usize].source);
                    let channel = channels.get(&(*link_id, target)).copied().ok_or_else(|| {
                        MetalError::Validation(format!(
                            "no stream classification for link {link_id:?} to node {target:?}"
                        ))
                    })?;
                    packet_counts[channel] = packet_counts[channel].saturating_add(feedback_count);
                    let serialization = flow_link_serialization_ns(
                        image,
                        capacity_context,
                        flow_index,
                        PacketKind::Feedback,
                        image.links[link_id.0 as usize],
                    );
                    minimum_serialization[channel] = Some(
                        minimum_serialization[channel]
                            .map_or(serialization, |current| current.min(serialization)),
                    );
                }
            }
            continue;
        }
        for (route, terminal, packet_count, packet_kind) in [
            (
                flow.route.as_slice(),
                flow.target,
                data_count,
                PacketKind::Data,
            ),
            (
                flow.reverse_route.as_slice(),
                flow.source,
                feedback_count,
                PacketKind::Feedback,
            ),
        ] {
            if packet_count == 0 {
                continue;
            }
            for (step, link_id) in route.iter().enumerate() {
                let target = route
                    .get(step + 1)
                    .map_or(terminal, |next| image.links[next.0 as usize].source);
                let channel = channels.get(&(*link_id, target)).copied().ok_or_else(|| {
                    MetalError::Validation(format!(
                        "no stream classification for link {link_id:?} to node {target:?}"
                    ))
                })?;
                packet_counts[channel] = packet_counts[channel].saturating_add(packet_count);
                let serialization = flow_link_serialization_ns(
                    image,
                    capacity_context,
                    flow_index,
                    packet_kind,
                    image.links[link_id.0 as usize],
                );
                minimum_serialization[channel] = Some(
                    minimum_serialization[channel]
                        .map_or(serialization, |current| current.min(serialization)),
                );
            }
        }
    }
    crate::device_credit::count_credit_returns(image, &channels, &mut packet_counts);
    Ok(image
        .channels
        .iter()
        .enumerate()
        .map(|(channel, descriptor)| {
            let packet_count = packet_counts[channel];
            let Some(serialization) = minimum_serialization[channel] else {
                return packet_count.saturating_add(2);
            };
            let horizon_emissions = lookahead.map_or(packet_count, |horizon| {
                usize::try_from(horizon.div_ceil(serialization))
                    .unwrap_or(usize::MAX)
                    .saturating_add(1)
            });
            let propagation_residency = usize::try_from(
                image.links[descriptor.link.0 as usize]
                    .propagation_ns
                    .div_ceil(serialization),
            )
            .unwrap_or(usize::MAX);
            packet_count
                .min(horizon_emissions.saturating_add(propagation_residency))
                .saturating_add(2)
        })
        .collect())
}

fn checked_sum_usize(values: &[usize], label: &str) -> Result<usize, MetalError> {
    values.iter().try_fold(0_usize, |total, value| {
        total
            .checked_add(*value)
            .ok_or_else(|| MetalError::Validation(format!("{label} overflow usize")))
    })
}

fn event_arena_bytes(record_slots: usize, meta_words: usize) -> Result<usize, MetalError> {
    record_slots
        .checked_mul(EVENT_WORDS)
        .and_then(|words| words.checked_add(meta_words))
        .and_then(|words| words.checked_mul(std::mem::size_of::<u64>()))
        .ok_or_else(|| MetalError::Validation("event arena byte size overflows usize".into()))
}

fn take_words(next: &mut usize, records: usize, words: usize) -> Result<usize, MetalError> {
    let start = *next;
    *next =
        (*next)
            .checked_add(records.checked_mul(words).ok_or_else(|| {
                MetalError::Validation("stream state size overflows usize".into())
            })?)
            .ok_or_else(|| MetalError::Validation("stream state size overflows usize".into()))?;
    Ok(start)
}

fn derived_transition_bound(
    image: &SimulationImage,
    counts: &[usize],
    exclusive_horizon_ns: Option<u64>,
    has_pfc: bool,
    has_credit: bool,
    first_event_ns: Option<u64>,
) -> Result<(usize, usize), MetalError> {
    let pfc_frames = if has_pfc {
        crate::device_pfc::pfc_frame_transition_bound(image, counts)
    } else if has_credit {
        crate::device_credit::credit_frame_transition_bound(image, counts)
    } else {
        0
    };
    let network = image
        .flows
        .iter()
        .enumerate()
        .map(|(index, flow)| {
            counts[index].saturating_mul(1_usize.saturating_add(
                3_usize.saturating_mul(flow.route.len().max(flow.reverse_route.len())),
            ))
        })
        .fold(
            image
                .initial_events
                .len()
                .saturating_add(1)
                .saturating_add(pfc_frames),
            usize::saturating_add,
        );
    let mut tcp_execution = 0_usize;
    let event_bound = image
        .host_states
        .iter()
        .flat_map(|state| &state.generators)
        .try_fold(network, |bound, generator| match generator.kind {
            FlowGeneratorKind::Rate(rate) => {
                let work = crate::device_sizing::rate_device_work(image, generator, rate)
                    .map_err(|error| MetalError::Validation(error.to_string()))?;
                Ok(bound.saturating_add(work.pacing_ticks))
            }
            FlowGeneratorKind::Dcqcn(dcqcn) => {
                let work = crate::device_sizing::dcqcn_device_work(image, generator, dcqcn);
                Ok(bound.saturating_add(work.pacing_ticks))
            }
            FlowGeneratorKind::Roce(roce) => Ok(bound
                .saturating_add(crate::device_mechanism::roce_transition_bound(
                    image, generator, roce,
                ))
                .saturating_add(1)),
            FlowGeneratorKind::Swift(swift) => Ok(bound
                .saturating_add(crate::device_mechanism::swift_transition_bound(
                    image, generator, swift,
                ))
                .saturating_add(1)),
            FlowGeneratorKind::Hpcc(hpcc) => Ok(bound
                .saturating_add(crate::device_mechanism::sender_transition_bound(
                    image,
                    generator,
                    &hpcc.pacer,
                    hpcc.pacer_armed,
                    hpcc.rto_ns,
                ))
                .saturating_add(1)),
            FlowGeneratorKind::Tcp(tcp) => {
                tcp_execution = tcp_execution.saturating_add(
                    crate::device_sizing::tcp_execution_transition_bound(
                        image,
                        generator,
                        tcp,
                        counts[generator.flow.0 as usize],
                        first_event_ns,
                        exclusive_horizon_ns,
                        has_pfc || has_credit,
                    ),
                );
                Ok(bound)
            }
            FlowGeneratorKind::Constant(_) => Ok(bound),
        })?;
    Ok((event_bound, tcp_execution))
}

fn derived_round_bound(
    image: &SimulationImage,
    exclusive_horizon_ns: Option<u64>,
    event_bound: usize,
    first_event_ns: Option<u64>,
) -> usize {
    let Some(first) = first_event_ns else {
        return 1;
    };
    let Some(lookahead) = image
        .channels
        .iter()
        .map(|channel| channel.min_delay_ns)
        .min()
    else {
        return 2;
    };
    let run_end = exclusive_horizon_ns
        .map(u128::from)
        .unwrap_or(1_u128 << 64)
        .min(u128::from(image.stop_time_ns) + 1);
    let time_bound = run_end
        .saturating_sub(u128::from(first))
        .div_ceil(u128::from(lookahead))
        .saturating_add(2)
        .min(usize::MAX as u128) as usize;
    time_bound.min(event_bound.saturating_add(2)).max(1)
}

fn assign_arena_offsets(meta: &mut [u64], capacities: &[usize]) -> Result<usize, MetalError> {
    let mut offset = 0_usize;
    for (slot, capacity) in capacities.iter().copied().enumerate() {
        let base = slot * ARENA_META_WORDS;
        meta[base] = offset as u64;
        meta[base + 1] = capacity as u64;
        offset = offset
            .checked_add(capacity)
            .ok_or_else(|| MetalError::Validation("device arena size overflows usize".into()))?;
    }
    Ok(offset)
}

fn assign_queue_offsets(meta: &mut [u64], capacities: &[usize]) -> Result<usize, MetalError> {
    let mut offset = 0_usize;
    for (slot, capacity) in capacities.iter().copied().enumerate() {
        let base = slot * QUEUE_META_WORDS;
        meta[base] = offset as u64;
        meta[base + 1] = capacity as u64;
        offset = offset.checked_add(capacity).ok_or_else(|| {
            MetalError::Validation("device queue arena size overflows usize".into())
        })?;
    }
    Ok(offset)
}

fn assign_observation_offsets(meta: &mut [u64], capacities: &[usize]) -> Result<usize, MetalError> {
    let mut offset = 0_usize;
    for (slot, capacity) in capacities.iter().copied().enumerate() {
        let base = slot * OBSERVATION_META_WORDS;
        for log in 0..3 {
            let log_base = base + log * ARENA_META_WORDS;
            meta[log_base] = offset as u64;
            meta[log_base + 1] = capacity as u64;
        }
        offset = offset
            .checked_add(capacity)
            .ok_or_else(|| MetalError::Validation("observation arena size overflows".into()))?;
    }
    Ok(offset)
}

fn zero_words(records: usize, words: usize) -> Result<Vec<u64>, MetalError> {
    let length = records
        .checked_mul(words)
        .ok_or_else(|| MetalError::Validation("device buffer size overflows usize".into()))?;
    Ok(vec![0; length.max(1)])
}

/// Length of a zero-filled plane with `records` records of `words` words each.
fn zero_plane(records: usize, words: usize) -> Result<ZeroPlane, MetalError> {
    ZeroPlane::records(records, words)
        .ok_or_else(|| MetalError::Validation("device buffer size overflows usize".into()))
}

fn encode_tcp_generator(tcp: crate::TcpGenerator, row: &mut [u64]) {
    row[12] = tcp.total_bytes;
    row[13] = tcp.mss_bytes;
    row[14] = tcp.ack_size_bytes;
    row[15] = tcp.next_sequence;
    row[16] = tcp.highest_ack;
    row[17] = tcp.bytes_in_flight;
    row[18] = tcp.duplicate_acks;
    row[19] = tcp.recovery_high_sequence;
    row[20] = tcp.last_attempt.0;
    row[21] = tcp.timer_generation;
    if let Some(timer) = tcp.active_timer {
        row[22] = 1;
        row[23] = timer.attempt.0;
        row[24] = timer.sequence;
        row[25] = timer.deadline_ns;
        row[26] = timer.generation;
        row[27] = timer.rto_ns;
    }
    row[28] = tcp.srtt_ns;
    row[29] = tcp.rtt_var_ns;
    row[30] = tcp.rto_ns;
    crate::device_mechanism::encode_tcp_control(tcp.control, &mut row[31..43]);
}

#[allow(clippy::too_many_arguments)] // One prepare-time boundary owns the TCP-state sizing inputs.
fn prepare_tcp_state(
    image: &SimulationImage,
    has_stages: bool,
    hpcc_region_plan: Option<&crate::device_hpcc::HpccRegionPlan>,
    capacity_context: &PlannerCapacityContext,
    storage: crate::planner_capacity::TcpStorage,
    tcp_capacity_floors: &crate::device_capacity::TcpCapacityFloors,
) -> Result<PreparedTcpState, MetalError> {
    let receiver_offset = 0;
    let mut next = image.flows.len() * TCP_RECEIVER_WORDS;
    let ledger_meta_offset = next + storage.range_words;
    let mut words = vec![0_u64; storage.total_words];
    words.truncate(storage.packed_words);
    for (host_slot, state) in image.host_states.iter().enumerate() {
        if state.tcp_receivers.is_empty() {
            continue;
        }
        let owner = capacity_context
            .host_lp(image, host_slot)
            .ok_or_else(|| MetalError::Validation("TCP receiver owner is missing".into()))?;
        for receiver in &state.tcp_receivers {
            let flow = receiver.flow.0 as usize;
            let capacity = tcp_capacity_floors.planned_receiver(receiver.flow);
            let range_offset = next;
            next += capacity * TCP_RANGE_WORDS;
            let base = receiver_offset + flow * TCP_RECEIVER_WORDS;
            words[base] = if image.flows[flow].dctcp {
                crate::device_mechanism::DCTCP_RECEIVER_MARKER
            } else {
                1
            };
            words[base + 1] = owner.0;
            words[base + 2] = receiver.ack_size_bytes;
            words[base + 3] = receiver.next_expected_sequence;
            words[base + 4] = range_offset as u64;
            words[base + 5] = capacity as u64;
            words[base + 6] = receiver.out_of_order.len() as u64;
            for (index, range) in receiver.out_of_order.iter().enumerate() {
                let offset = range_offset + index * TCP_RANGE_WORDS;
                words[offset] = range.start;
                words[offset + 1] = range.end;
            }
        }
    }
    debug_assert_eq!(next, ledger_meta_offset);
    next += image.flows.len() * TCP_LEDGER_META_WORDS;
    for receiver in image
        .host_states
        .iter()
        .flat_map(|host| host.dcqcn_receivers_slice())
    {
        let base = receiver_offset + receiver.flow.0 as usize * TCP_RECEIVER_WORDS;
        crate::device_mechanism::encode_dcqcn_receiver(
            receiver,
            &mut words[base..base + TCP_RECEIVER_WORDS],
        );
    }
    for flow in 0..image.flows.len() {
        let capacity = tcp_capacity_floors.planned_ledger(FlowId(flow as u64));
        let record_offset = next;
        next += capacity * TCP_LEDGER_RECORD_WORDS;
        let base = ledger_meta_offset + flow * TCP_LEDGER_META_WORDS;
        words[base] = record_offset as u64;
        words[base + 1] = capacity as u64;
        let segments = storage.ledger.get(&crate::FlowId(flow as u64));
        let resident = segments.map_or(0, BTreeMap::len) as u64;
        words[base + 2] = resident;
        // The seeded ledger starts at head zero. Count its resident records toward the
        // peak even if the flow never appends another segment.
        words[base + LEDGER_META_HEAD] = 0;
        words[base + LEDGER_META_HIGH_WATER] = resident;
        if let Some(segments) = segments {
            for (index, packet) in segments.values().enumerate() {
                let PacketKind::TcpData(header) = packet.kind else {
                    unreachable!("TCP ledgers contain only TCP data")
                };
                let offset = record_offset + index * TCP_LEDGER_RECORD_WORDS;
                words[offset] = packet.id.0;
                words[offset + 1] = packet.size_bytes;
                words[offset + 2] = header.sequence;
                words[offset + 3] = header.sent_time_ns;
                words[offset + 4] = u64::from(header.retransmission);
            }
        }
    }
    debug_assert_eq!(next.max(1), storage.packed_words);
    // Append stages, then RoCE, then Swift receiver records and flow-scaling tables, or HPCC INT
    // and history state.
    let stage_offset = crate::device_stage::append_stage_region(image, has_stages, &mut words)
        .map_err(|error| MetalError::Validation(error.into()))?;
    let roce_offset =
        crate::device_mechanism::append_roce_region(image, receiver_offset, &mut words);
    let mut swift_scale_offsets = BTreeMap::new();
    let swift_region = crate::device_mechanism::append_swift_region(
        image,
        receiver_offset,
        &mut words,
        &mut swift_scale_offsets,
    );
    let spray_offset = crate::device_spray::append_spray_region(image, &mut words);
    let hpcc_offset = match hpcc_region_plan {
        Some(plan) => Some(
            crate::device_hpcc::append_hpcc_region(plan, image, &mut words)
                .map_err(|error| MetalError::Validation(error.into()))?,
        ),
        None => None,
    };
    Ok(PreparedTcpState {
        words,
        layout: TcpStateLayout {
            receiver_offset,
            ledger_meta_offset,
            roce_offset,
            stage_offset,
            swift_region,
            spray_offset,
            hpcc_offset,
        },
        swift_scale_offsets,
    })
}

fn packet_for(
    packets: &BTreeMap<PayloadId, PacketDescriptor>,
    payload: PayloadId,
) -> Result<PacketDescriptor, MetalError> {
    packets.get(&payload).copied().ok_or_else(|| {
        MetalError::Validation(format!("payload {payload:?} has no initial descriptor"))
    })
}

fn packet_record(packet: PacketDescriptor) -> [u64; EVENT_WORDS] {
    let mut record = [0_u64; EVENT_WORDS];
    record[6] = packet.id.0;
    record[7] = packet.id.0;
    record[8] = packet.flow.0;
    record[9] = packet.size_bytes;
    record[10] = encode_packet_kind_word(packet);
    encode_packet_metadata(packet.kind, &mut record[11..14]);
    record
}

fn event_record(event: Event, packet: Option<PacketDescriptor>) -> [u64; EVENT_WORDS] {
    let mut record = [0_u64; EVENT_WORDS];
    record[0] = event.key.time_ns;
    record[1] = u64::from(event.key.phase);
    record[2] = event.key.origin_node.0;
    record[3] = event.key.origin_seq;
    record[4] = event.target.0;
    record[5] = event.kind as u64;
    record[6] = event.payload.0;
    if let Some(packet) = packet {
        record[7] = packet.id.0;
        record[8] = packet.flow.0;
        record[9] = packet.size_bytes;
        record[10] = encode_packet_kind_word(packet);
        encode_packet_metadata(packet.kind, &mut record[11..14]);
    }
    record
}

fn encode_packet_kind_word(packet: PacketDescriptor) -> u64 {
    u64::from(packet.kind.code())
        | if packet.ecn_marked {
            PACKET_ECN_FLAG
        } else {
            0
        }
}

fn encode_packet_metadata(kind: PacketKind, words: &mut [u64]) {
    words.fill(0);
    match kind {
        PacketKind::Data | PacketKind::Feedback => {}
        PacketKind::TcpData(header) => {
            words[0] = header.sequence;
            words[1] = header.sent_time_ns;
            words[2] = u64::from(header.retransmission);
        }
        PacketKind::TcpAck(header) => {
            words[0] = header.acknowledgment;
            words[1] = header.acknowledged_bytes;
            words[2] = header.echoed_sent_time_ns;
        }
        PacketKind::Pfc(header) => {
            words[0] = header.controlled_link.0;
            words[1] = u64::from(header.priority);
            words[2] = u64::from(header.pause);
        }
        PacketKind::CreditReturn(header) => {
            words[0] = header.controlled_link.0;
            words[1] = header.credits;
        }
        PacketKind::DcqcnCnp(header) => words[0] = header.trigger_payload.0,
        PacketKind::RocePacingTimer
        | PacketKind::HpccPacingTimer
        | PacketKind::StageNotify
        | PacketKind::SwiftPacingTimer
        | PacketKind::SwiftDrainTimer => {}
        PacketKind::RoceData(header) => {
            words[0] = header.psn;
            words[1] = header.sent_time_ns;
            words[2] = u64::from(header.retransmission);
        }
        PacketKind::HpccData(header) => {
            words[0] = header.psn;
            words[1] = header.sent_time_ns;
            words[2] = crate::device_hpcc::hpcc_data_meta2(header);
        }
        PacketKind::RoceAck(header)
        | PacketKind::RoceNack(header)
        | PacketKind::RoceSelectiveNack(header)
        | PacketKind::HpccAck(header)
        | PacketKind::HpccNack(header) => {
            words[0] = header.acknowledgment;
            words[1] = header.echoed_sent_time_ns;
            words[2] = crate::device_mechanism::roce_ack_size_echo_word(header);
        }
        PacketKind::RoceSelectiveAck(header) => {
            words[0] = header.acknowledgment;
            words[1] = header.sack_bitmap;
            words[2] = crate::device_mechanism::roce_selective_ack_meta2(header);
        }
        PacketKind::SwiftData(header) => {
            words[0] = header.psn;
            words[1] = header.t1_ns;
            words[2] = crate::device_mechanism::swift_data_flags_word(header);
        }
        PacketKind::SwiftAck(header)
        | PacketKind::SwiftNack(header)
        | PacketKind::SwiftResourceNack(header) => {
            words[0] = header.acknowledgment;
            words[1] = header.t1_ns;
            words[2] = header.meta;
        }
    }
}

fn write_record(storage: &mut [u64], slot: usize, record: [u64; EVENT_WORDS]) {
    let offset = slot * EVENT_WORDS;
    storage[offset..offset + EVENT_WORDS].copy_from_slice(&record);
}

fn record_less(left: &[u64], right: &[u64]) -> bool {
    (left[0], left[1], left[2], left[3]) < (right[0], right[1], right[2], right[3])
}

/// Publishes each armed retransmission timer's fallback-heap slot into TCP ledger metadata word +3.
///
/// The kernel removes a superseded timer through this slot, so the import must apply the same
/// ownership rule the runtime does: a flow owns the canonically first heap record carrying its
/// armed identity. The stored value is `slot + 1` so that zero means "this flow owns no heap
/// record". Unowned records and later duplicates are legacy residue. Use the linear heap's
/// unused ring-head word (+2) to bound the deadlines that can collide with a future arm.
fn publish_live_timer_slots(
    fel_meta: &mut [u64],
    fel_records: &[u64],
    node_count: usize,
    ledger_meta_offset: usize,
    tcp_words: &mut [u64],
) {
    let mut owners: BTreeMap<u64, ([u64; 4], usize)> = BTreeMap::new();
    for node in 0..node_count {
        let base = node * ARENA_META_WORDS;
        let offset = fel_meta[base] as usize;
        let count = fel_meta[base + 3] as usize;
        for index in 0..count {
            let slot = offset + index;
            let record = slot * EVENT_WORDS;
            if fel_records[record + 5] != EventKind::RetransmissionTimeout as u64 {
                continue;
            }
            let flow = fel_records[record + 8];
            if flow == NONE {
                fel_meta[base + 2] = fel_meta[base + 2].max(fel_records[record]);
                continue;
            }
            let key = [
                fel_records[record],
                fel_records[record + 1],
                fel_records[record + 2],
                fel_records[record + 3],
            ];
            if let Some((owned, _)) = owners.get(&flow) {
                // Both candidates match the same armed deadline.
                fel_meta[base + 2] = fel_meta[base + 2].max(key[0]);
                if *owned <= key {
                    continue;
                }
            }
            owners.insert(flow, (key, slot));
        }
    }
    for (flow, (_, slot)) in owners {
        let base = ledger_meta_offset + flow as usize * TCP_LEDGER_META_WORDS;
        tcp_words[base + 3] = slot as u64 + 1;
    }
}

fn heap_push_host(
    lp: usize,
    record: [u64; EVENT_WORDS],
    meta: &mut [u64],
    storage: &mut [u64],
) -> Result<(), MetalError> {
    let base = lp * ARENA_META_WORDS;
    let offset = meta[base] as usize;
    let capacity = meta[base + 1] as usize;
    let mut count = meta[base + 3] as usize;
    if count == capacity {
        return Err(MetalError::CapacityExceeded {
            arena: MetalArena::Fel,
            node: Some(NodeId(lp as u64)),
            flow: None,
            stream: None,
            capacity,
            demand: count.saturating_add(1),
        });
    }
    write_record(storage, offset + count, record);
    count += 1;
    meta[base + 3] = count as u64;
    let mut child = count - 1;
    while child != 0 {
        let parent = (child - 1) / 2;
        let child_start = (offset + child) * EVENT_WORDS;
        let parent_start = (offset + parent) * EVENT_WORDS;
        if !record_less(
            &storage[child_start..child_start + EVENT_WORDS],
            &storage[parent_start..parent_start + EVENT_WORDS],
        ) {
            break;
        }
        for word in 0..EVENT_WORDS {
            storage.swap(child_start + word, parent_start + word);
        }
        child = parent;
    }
    Ok(())
}

fn queue_push_host(
    lp: usize,
    record: [u64; EVENT_WORDS],
    track_bytes: bool,
    meta: &mut [u64],
    storage: &mut [u64],
) -> Result<(), MetalError> {
    let base = lp * QUEUE_META_WORDS;
    let offset = meta[base] as usize;
    let capacity = meta[base + 1] as usize;
    let head = meta[base + 2] as usize;
    let count = meta[base + 3] as usize;
    if count == capacity {
        return Err(MetalError::CapacityExceeded {
            arena: MetalArena::Queue,
            node: Some(NodeId(lp as u64)),
            flow: None,
            stream: None,
            capacity,
            demand: count.saturating_add(1),
        });
    }
    if track_bytes {
        meta[base + 4] = meta[base + 4].checked_add(record[9]).ok_or_else(|| {
            MetalError::Validation(format!(
                "Metal queue byte total overflows u64 at LP {:?}",
                NodeId(lp as u64)
            ))
        })?;
    }
    let physical = (head + count) % capacity.max(1);
    write_record(storage, offset + physical, record);
    meta[base + 3] = (count + 1) as u64;
    Ok(())
}

/// Ring capacity is reserved in words. Only live records need initial contents.
enum PlaneSource {
    Host(Vec<u64>),
    Zero(ZeroPlane),
    Ring(usize),
}

struct SharedBuffer {
    raw: RawMetalBuffer,
    words: usize,
}

impl Drop for SharedBuffer {
    fn drop(&mut self) {
        crate::phase_marks::mark("device_free", self.words * std::mem::size_of::<u64>());
    }
}

impl SharedBuffer {
    fn new(device: &ProtocolObject<dyn MTLDevice>, words: Vec<u64>) -> Result<Self, MetalError> {
        let words = if words.is_empty() { vec![0] } else { words };
        let bytes = words
            .len()
            .checked_mul(std::mem::size_of::<u64>())
            .ok_or_else(|| MetalError::Validation("Metal buffer byte size overflows".into()))?;
        let raw = device
            .newBufferWithLength_options(bytes, MTLResourceOptions::StorageModeShared)
            .ok_or_else(|| {
                MetalError::Unavailable(format!("failed to allocate {bytes}-byte shared buffer"))
            })?;
        unsafe {
            std::ptr::copy_nonoverlapping(
                words.as_ptr(),
                raw.contents().as_ptr().cast::<u64>(),
                words.len(),
            );
        }
        crate::phase_marks::mark("device_alloc", bytes);
        Ok(Self {
            raw,
            words: words.len(),
        })
    }

    /// Allocates a shared plane and clears it in place without staging host-side zeros
    /// or assuming a fresh allocation contains zeros.
    fn zeroed(
        device: &ProtocolObject<dyn MTLDevice>,
        plane: ZeroPlane,
    ) -> Result<Self, MetalError> {
        let buffer = Self::uninitialized(device, plane.len())?;
        unsafe {
            std::ptr::write_bytes(
                buffer.raw.contents().as_ptr().cast::<u64>(),
                0,
                buffer.words,
            );
        }
        Ok(buffer)
    }

    /// Allocates `words` device words without staging a host-side zero buffer.
    ///
    /// Gather writes its whole destination. Ring slots must be filled before publication.
    fn uninitialized(
        device: &ProtocolObject<dyn MTLDevice>,
        words: usize,
    ) -> Result<Self, MetalError> {
        let words = words.max(1);
        let bytes = words
            .checked_mul(std::mem::size_of::<u64>())
            .ok_or_else(|| MetalError::Validation("Metal buffer byte size overflows".into()))?;
        let raw = device
            .newBufferWithLength_options(bytes, MTLResourceOptions::StorageModeShared)
            .ok_or_else(|| {
                MetalError::Unavailable(format!("failed to allocate {bytes}-byte shared buffer"))
            })?;
        crate::phase_marks::mark("device_alloc", bytes);
        Ok(Self { raw, words })
    }

    /// Borrows a fully initialized plane. Ring storage must be read only at live positions.
    fn as_slice(&self) -> &[u64] {
        unsafe {
            std::slice::from_raw_parts(self.raw.contents().cast::<u64>().as_ptr(), self.words)
        }
    }

    fn read(&self) -> Vec<u64> {
        self.as_slice().to_vec()
    }

    /// Copies `len` words starting at `start`, clamped to the buffer.
    ///
    /// A ledger capacity fault needs only the per-flow occupancy metadata from `tcp_state`.
    /// [`ledger_high_water_vector`] treats missing entries in a short read as zero. Complete
    /// readback validates metadata extents before calling this method.
    fn read_range(&self, start: usize, len: usize) -> Vec<u64> {
        let start = start.min(self.words);
        let len = len.min(self.words - start);
        unsafe {
            std::slice::from_raw_parts(self.raw.contents().cast::<u64>().as_ptr().add(start), len)
                .to_vec()
        }
    }

    fn word(&self, index: usize) -> u64 {
        assert!(index < self.words);
        unsafe { *self.raw.contents().cast::<u64>().as_ptr().add(index) }
    }
}

struct MetalBuffers {
    planes: Vec<SharedBuffer>,
    tcp_state: SharedBuffer,
    hpcc_offset: Option<usize>,
    orphan_packets: Vec<PacketDescriptor>,
    swift_region: Option<crate::device_mechanism::SwiftRegionLayout>,
    node_count: usize,
    /// Lowered-image policy: false only for streams + Summary observations.
    finalize_sweep_required: bool,
    stream_layout: StreamLayout,
    memory_layout: MetalMemoryLayout,
    channel_stream_capacity_distribution: Vec<crate::ChannelStreamCapacityLevel>,
    round_capacity: usize,
    dispatch_capacity: usize,
    #[cfg(feature = "metal-test-hooks")]
    dominant_arena_diagnostics: DominantArenaDiagnosticLayout,
}

#[cfg(feature = "metal-test-hooks")]
struct DominantArenaDiagnosticLayout {
    stream_high_water_offset: usize,
    stream_count: usize,
    remote_high_water_offset: usize,
    node_count: usize,
    queue_high_water_offset: usize,
    /// Start of the merge audit rows in `stream_state`.
    merge_audit_offset: usize,
}

/// Release these planes before decoding. The fault screen already consumed the control words.
/// The remaining planes hold routing inputs and exchange or worklist scratch space.
const UNREAD_PLANES: [usize; 11] = [0, 4, 5, 6, 12, 13, 19, 20, 22, 23, 24];

/// The planes readback reads whole or in a metadata prefix, before the gathered arenas.
const WHOLE_PLANES: [usize; 11] = [1, 2, 3, 7, 9, 11, 14, 18, 21, 25, 27];

/// A plane readback has not released yet.
fn live_plane(planes: &[Option<SharedBuffer>], index: usize) -> &SharedBuffer {
    planes[index]
        .as_ref()
        .expect("readback reads only planes it has not released")
}

/// Release the selected planes once readback no longer needs them.
fn release_planes(planes: &mut [Option<SharedBuffer>], indices: &[usize]) {
    for &index in indices {
        planes[index] = None;
    }
}

impl MetalBuffers {
    fn new(
        device: &ProtocolObject<dyn MTLDevice>,
        mut plan: MetalPlan,
    ) -> Result<Self, MetalError> {
        #[cfg(feature = "metal-test-hooks")]
        let dominant_arena_diagnostics = {
            let initial_stream_high_water = plan.stream_state[..plan
                .stream_layout
                .stream_count
                .saturating_mul(ARENA_META_WORDS)]
                .as_chunks::<ARENA_META_WORDS>()
                .0
                .iter()
                .map(|meta| meta[3])
                .collect::<Vec<_>>();
            let initial_remote_high_water = plan
                .remote_meta
                .as_chunks::<ARENA_META_WORDS>()
                .0
                .iter()
                .map(|meta| meta[3])
                .collect::<Vec<_>>();
            let initial_queue_high_water = plan
                .queue_meta
                .as_chunks::<QUEUE_META_WORDS>()
                .0
                .iter()
                .map(|meta| meta[3])
                .collect::<Vec<_>>();
            let stream_high_water_offset = plan.stream_state.len();
            plan.stream_state.extend(initial_stream_high_water);
            let remote_high_water_offset = plan.remote_meta.len();
            plan.remote_meta.extend(initial_remote_high_water);
            let queue_high_water_offset = plan.queue_meta.len();
            plan.queue_meta.extend(initial_queue_high_water);
            if plan.params.len() < 40 {
                plan.params.resize(40, 0);
            }
            plan.params[35] = stream_high_water_offset as u64;
            plan.params[36] = remote_high_water_offset as u64;
            plan.params[37] = queue_high_water_offset as u64;
            // Parameter word 39 locates the merge audit and its flow-source table.
            let merge_audit_offset = plan.stream_state.len();
            let region = crate::merge_audit::hook_region(
                plan.params[0] as usize,
                plan.params[1] as usize,
                &plan.flows,
                FLOW_WORDS,
                plan.stream_layout.channel_count,
            );
            plan.stream_state.extend(region);
            plan.params[39] = merge_audit_offset as u64;
            DominantArenaDiagnosticLayout {
                stream_high_water_offset,
                stream_count: plan.stream_layout.stream_count,
                remote_high_water_offset,
                node_count: plan.params[0] as usize,
                queue_high_water_offset,
                merge_audit_offset,
            }
        };
        let hpcc_offset = plan.hpcc_offset;
        if let Some(offset) = hpcc_offset {
            plan.params.resize(PARAM_HPCC_OFFSET, NONE);
            plan.params.push(offset as u64);
        }
        let round_capacity = plan.round_capacity;
        let dispatch_capacity = plan.dispatch_capacity;
        let orphan_packets = plan.orphan_packets;
        let swift_region = plan.swift_region;
        let stream_layout = plan.stream_layout;
        let memory_layout = plan.memory_layout;
        let channel_stream_capacity_distribution = plan.channel_stream_capacity_distribution;
        let node_count = plan.params[0] as usize;
        let finalize_sweep_required = hpcc_offset.is_some()
            || crate::device_sizing::finalize_sweep_required(
                plan.params[8] != 0,
                plan.params[14] != 0,
            );
        let tcp_state = SharedBuffer::new(device, plan.tcp_state)?;
        // Stream rings start empty, even on a checkpoint. Initial events are in the heap.
        let host = PlaneSource::Host;
        let zero = PlaneSource::Zero;
        let planes = [
            host(plan.control),
            host(plan.params),
            host(plan.node_state),
            host(plan.generators),
            host(plan.flows),
            host(plan.routes),
            host(plan.links),
            host(plan.fel_meta),
            host(plan.fel_records),
            host(plan.queue_meta),
            PlaneSource::Ring(plan.queue_records.len()),
            host(plan.in_service),
            zero(plan.outbox),
            zero(plan.worklist),
            zero(plan.summary),
            zero(plan.observed),
            zero(plan.departures),
            zero(plan.arrivals),
            zero(plan.lp_state),
            host(plan.remote_meta),
            zero(plan.remote_staging),
            host(plan.observation_meta),
            host(plan.inbound_meta),
            host(plan.inbound_producers),
            zero(plan.merge_cursors),
            host(plan.stream_state),
            PlaneSource::Ring(plan.stream_records.len()),
            host(plan.scheduler_state),
        ]
        .into_iter()
        .map(|source| match source {
            PlaneSource::Host(words) => SharedBuffer::new(device, words),
            PlaneSource::Zero(plane) => SharedBuffer::zeroed(device, plane),
            PlaneSource::Ring(words) => SharedBuffer::uninitialized(device, words),
        })
        .collect::<Result<Vec<_>, _>>()?;
        // Packing appends to each queue from slot zero. Ignore any trailing test counters.
        let packets = planes[10].raw.contents().cast::<u64>().as_ptr();
        for queue in
            planes[9].as_slice()[..node_count * QUEUE_META_WORDS].chunks_exact(QUEUE_META_WORDS)
        {
            if queue[3] == 0 {
                continue;
            }
            assert_eq!(queue[2], 0);
            let start = queue[0] as usize * EVENT_WORDS;
            let live = &plan.queue_records[start..][..queue[3] as usize * EVENT_WORDS];
            // The fresh plane has the same extent as the checked source, in a separate allocation.
            unsafe {
                std::ptr::copy_nonoverlapping(live.as_ptr(), packets.add(start), live.len());
            }
        }
        Ok(Self {
            planes,
            tcp_state,
            hpcc_offset,
            orphan_packets,
            swift_region,
            node_count,
            finalize_sweep_required,
            stream_layout,
            memory_layout,
            channel_stream_capacity_distribution,
            round_capacity,
            dispatch_capacity,
            #[cfg(feature = "metal-test-hooks")]
            dominant_arena_diagnostics,
        })
    }

    fn bind(&self, encoder: &ProtocolObject<dyn MTLComputeCommandEncoder>) {
        for (index, plane) in self.planes.iter().enumerate() {
            unsafe {
                encoder.setBuffer_offset_atIndex(Some(&plane.raw), 0, index);
            }
        }
        unsafe {
            encoder.setBuffer_offset_atIndex(Some(&self.tcp_state.raw), 0, 30);
        }
    }

    #[cfg(feature = "metal-test-hooks")]
    fn record_dominant_arena_high_water(&self) {
        fn arena(
            meta: Vec<u64>,
            meta_words: usize,
            high_water: Vec<u64>,
        ) -> ArenaOccupancyHighWater {
            let capacities = meta
                .chunks_exact(meta_words)
                .map(|row| row[1])
                .collect::<Vec<_>>();
            debug_assert_eq!(capacities.len(), high_water.len());
            ArenaOccupancyHighWater {
                capacities,
                high_water,
            }
        }

        let layout = &self.dominant_arena_diagnostics;
        let stream_records = arena(
            self.planes[25].read_range(0, layout.stream_count.saturating_mul(ARENA_META_WORDS)),
            ARENA_META_WORDS,
            self.planes[25].read_range(layout.stream_high_water_offset, layout.stream_count),
        );
        let remote_staging = arena(
            self.planes[19].read_range(0, layout.node_count.saturating_mul(ARENA_META_WORDS)),
            ARENA_META_WORDS,
            self.planes[19].read_range(layout.remote_high_water_offset, layout.node_count),
        );
        let queue_records = arena(
            self.planes[9].read_range(0, layout.node_count.saturating_mul(QUEUE_META_WORDS)),
            QUEUE_META_WORDS,
            self.planes[9].read_range(layout.queue_high_water_offset, layout.node_count),
        );
        DOMINANT_ARENA_HIGH_WATER.with(|high_water| {
            *high_water.borrow_mut() = Some(DominantArenaHighWater {
                stream_records,
                remote_staging,
                queue_records,
            });
        });
    }

    fn finish(
        self,
        direct: &DirectMetal,
        run_image: &mut RunImage<'_>,
        observation_mode: ObservationMode,
        timing: MetalTiming,
        channel_capacity_floors: &ChannelCapacityFloors,
    ) -> Result<MetalRun, AttemptFailure> {
        let image = run_image.image();
        // Check the control words before reading any result arena. Capacity faults need
        // LP errors and any tracked channel peaks. A segment-ledger fault also needs
        // per-flow occupancy data.
        let control = self.planes[0].read();
        if control[CONTROL_ERROR] != 0 {
            let error = decode_device_error(&control);
            // Read the ledger metadata for all source flows so one retry can grow
            // several ledgers from their individual peaks. The records stay on the device.
            let ledger_high_water = matches!(
                error,
                MetalError::CapacityExceeded {
                    arena: MetalArena::TcpSegmentLedger,
                    ..
                }
            )
            .then(|| {
                let meta_offset = self.planes[1].word(PARAM_LEDGER_META_OFFSET) as usize;
                let meta = self.tcp_state.read_range(
                    meta_offset,
                    image.flows.len().saturating_mul(TCP_LEDGER_META_WORDS),
                );
                ledger_high_water_vector(&meta, 0, image.flows.len())
            });
            let mut channel_faults = ChannelFaults::default();
            if matches!(error, MetalError::CapacityExceeded { .. }) {
                let offset = self.stream_layout.channel_high_water_offset;
                let high_water = if offset != 0 {
                    &self.planes[25].as_slice()[offset..offset + self.stream_layout.channel_count]
                } else {
                    &[]
                };
                for lp in self.planes[18].as_slice().as_chunks::<LP_STATE_WORDS>().0 {
                    channel_faults.observe_lp(lp, high_water);
                }
            }
            return Err(AttemptFailure {
                error,
                ledger_high_water,
                channel_faults,
            });
        }
        if control[CONTROL_DONE] == 0 {
            return Err(MetalError::RoundLimitExceeded {
                capacity: self.round_capacity,
            }
            .into());
        }
        #[cfg(feature = "metal-test-hooks")]
        {
            self.record_dominant_arena_high_water();
            let layout = &self.dominant_arena_diagnostics;
            crate::merge_audit::record(
                &self.planes[25].read_range(
                    layout.merge_audit_offset,
                    layout
                        .node_count
                        .saturating_mul(crate::merge_audit::MERGE_AUDIT_WORDS),
                ),
            );
        }

        // Release unused planes now and the others as their reads finish. This reduces
        // the memory held alongside the decoded result.
        let tcp_state = self.tcp_state;
        let mut planes = self.planes.into_iter().map(Some).collect::<Vec<_>>();
        release_planes(&mut planes, &UNREAD_PLANES);

        // Read the fixed-width planes and the metadata needed to locate live records.
        // Only the ring metadata and optional channel peaks are needed from `stream_state`.
        // For striped arenas, `compact` gathers each entity's live records into a dense buffer.
        // The gather uses the same ring arithmetic as `device_compaction`, preserving the
        // decoder's record order across wraparound.
        let params = live_plane(&planes, 1).read();
        let node_state = live_plane(&planes, 2).read();
        let generators = live_plane(&planes, 3).read();
        let fel_meta = live_plane(&planes, 7).read();
        let queue_meta = live_plane(&planes, 9).read();
        let in_service = live_plane(&planes, 11).read();
        let summary_words = live_plane(&planes, 14).read();
        let lp_state = live_plane(&planes, 18).read();
        let observation_meta = live_plane(&planes, 21).read();
        // The prefix contains ring metadata and, on capped plans, the adjacent high-water words.
        let meta_words = self.stream_layout.stream_count * ARENA_META_WORDS;
        let high_water_count = if self.stream_layout.channel_high_water_offset != 0 {
            self.stream_layout.channel_count
        } else {
            0
        };
        let stream_meta_range = metadata_region(
            live_plane(&planes, 25).words,
            0,
            meta_words + high_water_count,
            "per-stream ring metadata and channel high-water",
        )
        .map_err(compaction_error)?;
        let stream_state =
            live_plane(&planes, 25).read_range(stream_meta_range.start, stream_meta_range.len());
        let channel_events_by_stream =
            channel_capacity_floors.converged_with_high_water(&stream_state[meta_words..]);
        let scheduler_state = live_plane(&planes, 27).read();
        release_planes(&mut planes, &WHOLE_PLANES);

        let node_count = image.nodes.len();
        let flow_count = image.flows.len();
        let receiver_base = params[PARAM_RECEIVER_OFFSET] as usize;
        let ledger_meta_offset = params[PARAM_LEDGER_META_OFFSET] as usize;
        let receiver_range = metadata_region(
            tcp_state.words,
            receiver_base,
            flow_count.saturating_mul(TCP_RECEIVER_WORDS),
            "per-flow TCP receiver state",
        )
        .map_err(compaction_error)?;
        let receiver_state = tcp_state.read_range(receiver_range.start, receiver_range.len());
        let ledger_meta_range = metadata_region(
            tcp_state.words,
            ledger_meta_offset,
            flow_count.saturating_mul(TCP_LEDGER_META_WORDS),
            "per-flow TCP ledger metadata",
        )
        .map_err(compaction_error)?;
        let ledger_meta = tcp_state.read_range(ledger_meta_range.start, ledger_meta_range.len());
        // Read stage rows only when the plan includes a stage region.
        let stage_rows = if params[PARAM_STAGE_OFFSET] != NONE {
            let range = metadata_region(
                tcp_state.words,
                params[PARAM_STAGE_OFFSET] as usize,
                crate::device_stage::stage_row_words(image),
                "stage region rows",
            )
            .map_err(compaction_error)?;
            Some(tcp_state.read_range(range.start, range.len()))
        } else {
            None
        };
        // Read the RoCE receiver region only when present.
        let roce_region = if params[PARAM_ROCE_OFFSET] != NONE {
            let range = metadata_region(
                tcp_state.words,
                params[PARAM_ROCE_OFFSET] as usize,
                crate::device_mechanism::roce_region_words(image),
                "RoCE receiver region",
            )
            .map_err(compaction_error)?;
            Some(tcp_state.read_range(range.start, range.len()))
        } else {
            None
        };
        let swift_region = if let Some(layout) = self.swift_region {
            if layout.receiver_words > 0 {
                let range = metadata_region(
                    tcp_state.words,
                    layout.offset,
                    layout.receiver_words,
                    "Swift receiver region",
                )
                .map_err(compaction_error)?;
                Some(tcp_state.read_range(range.start, range.len()))
            } else {
                None
            }
        } else {
            None
        };
        let spray_region = if image.has_spray() && params[PARAM_SPRAY_OFFSET] != NONE {
            let base = params[PARAM_SPRAY_OFFSET] as usize;
            let words = crate::device_spray::spray_region_words(image).ok_or_else(|| {
                MetalError::Validation("spray region size overflows usize".into())
            })?;
            let range = metadata_region(tcp_state.words, base, words, "spray region")
                .map_err(compaction_error)?;
            Some((base, tcp_state.read_range(range.start, range.len())))
        } else {
            None
        };
        let hpcc_region = if let Some(offset) = self.hpcc_offset {
            let range = metadata_region(
                tcp_state.words,
                offset,
                tcp_state.words.saturating_sub(offset),
                "HPCC INT/history region",
            )
            .map_err(compaction_error)?;
            Some((offset, tcp_state.read_range(range.start, range.len())))
        } else {
            None
        };

        let fel_plan = arena_compaction_plan(
            "FEL record",
            CompactionShape::Linear,
            EVENT_WORDS,
            live_plane(&planes, 8).words,
            node_count,
            |lp| {
                let base = lp * ARENA_META_WORDS;
                (
                    fel_meta[base],
                    fel_meta[base + 1],
                    fel_meta[base + 2],
                    fel_meta[base + 3],
                )
            },
        )?;
        let queue_plan = arena_compaction_plan(
            "queue record",
            CompactionShape::Ring,
            EVENT_WORDS,
            live_plane(&planes, 10).words,
            node_count,
            |lp| {
                let base = lp * QUEUE_META_WORDS;
                (
                    queue_meta[base],
                    queue_meta[base + 1],
                    queue_meta[base + 2],
                    queue_meta[base + 3],
                )
            },
        )?;
        let channel_stream_plan = stream_compaction_plan(
            "channel stream record",
            CHANNEL_EVENT_WORDS,
            live_plane(&planes, 26).words,
            0..self.stream_layout.service_stream_base,
            &stream_state,
        )?;
        let service_stream_plan = stream_compaction_plan(
            "service stream record",
            SERVICE_EVENT_WORDS,
            live_plane(&planes, 26).words,
            self.stream_layout.service_stream_base..self.stream_layout.generator_stream_base,
            &stream_state,
        )?;
        let generator_stream_plan = stream_compaction_plan(
            "generator stream record",
            GENERATOR_EVENT_WORDS,
            live_plane(&planes, 26).words,
            self.stream_layout.generator_stream_base..self.stream_layout.stream_count,
            &stream_state,
        )?;
        // The two `tcp_state` record arenas already carry WORD offsets, so they are planned
        // directly rather than through `arena_compaction_plan`'s record-offset conversion.
        let ledger_plan = CompactionPlan::new(
            "TCP segment ledger",
            CompactionShape::Ring,
            TCP_LEDGER_RECORD_WORDS,
            (0..flow_count)
                .map(|flow| {
                    let base = flow * TCP_LEDGER_META_WORDS;
                    CompactionEntity {
                        source_words: ledger_meta[base],
                        capacity: ledger_meta[base + 1],
                        head: ledger_meta[base + LEDGER_META_HEAD],
                        count: ledger_meta[base + 2],
                    }
                })
                .collect(),
            tcp_state.words,
        )
        .map_err(compaction_error)?;
        let receiver_range_plan = CompactionPlan::new(
            "TCP receiver range",
            CompactionShape::Linear,
            TCP_RANGE_WORDS,
            (0..flow_count)
                .map(|flow| {
                    let base = flow * TCP_RECEIVER_WORDS;
                    CompactionEntity {
                        source_words: receiver_state[base + 4],
                        capacity: receiver_state[base + 5],
                        head: 0,
                        count: receiver_state[base + 6],
                    }
                })
                .collect(),
            tcp_state.words,
        )
        .map_err(compaction_error)?;
        let observation_plans = [
            ("observed packet", 0, OBSERVED_WORDS, 15),
            ("departure", ARENA_META_WORDS, DEPARTURE_WORDS, 16),
            ("arrival", 2 * ARENA_META_WORDS, ARRIVAL_WORDS, 17),
        ]
        .map(|(arena, log_meta_offset, record_words, plane)| {
            arena_compaction_plan(
                arena,
                CompactionShape::Linear,
                record_words,
                live_plane(&planes, plane).words,
                if observation_mode == ObservationMode::Full {
                    node_count
                } else {
                    0
                },
                |node| {
                    let base = node * OBSERVATION_META_WORDS + log_meta_offset;
                    (
                        observation_meta[base],
                        observation_meta[base + 1],
                        observation_meta[base + 2],
                        observation_meta[base + 3],
                    )
                },
            )
        });
        let [observed_plan, departure_plan, arrival_plan] = match observation_plans {
            [Ok(observed), Ok(departure), Ok(arrival)] => [observed, departure, arrival],
            [Err(error), _, _] | [_, Err(error), _] | [_, _, Err(error)] => return Err(error),
        };

        let gathered = direct.compact(&[
            (live_plane(&planes, 8), &fel_plan),
            (live_plane(&planes, 10), &queue_plan),
            (live_plane(&planes, 26), &channel_stream_plan),
            (live_plane(&planes, 26), &service_stream_plan),
            (live_plane(&planes, 26), &generator_stream_plan),
            (&tcp_state, &ledger_plan),
            (&tcp_state, &receiver_range_plan),
            (live_plane(&planes, 15), &observed_plan),
            (live_plane(&planes, 16), &departure_plan),
            (live_plane(&planes, 17), &arrival_plan),
        ])?;
        let [
            fel_records,
            queue_records,
            channel_stream_records,
            service_stream_records,
            generator_stream_records,
            ledger_records,
            receiver_ranges,
            observed_words,
            departure_words,
            arrival_words,
        ]: [Vec<u64>; 10] = gathered
            .try_into()
            .expect("compaction returns one buffer per request");
        // Every word the decode reads is on the host: the device plan is released before it.
        drop(planes);
        drop(tcp_state);

        // Reuse the consumed image's host and switch states or clone them for a borrowed
        // image. Each decoder must read the input state before overwriting it.
        let (mut host_states, mut switch_states) = run_image.take_states();
        let image = run_image.image();
        if let Some(rows) = &stage_rows {
            crate::device_stage::decode_stage_rows(rows, image, &mut host_states).map_err(
                |_| MetalError::DeviceExecution {
                    code: 96,
                    node: None,
                },
            )?;
        }
        if let Some(region) = &roce_region {
            crate::device_mechanism::decode_roce_receivers(region, &mut host_states).map_err(
                |_| MetalError::DeviceExecution {
                    code: 96,
                    node: None,
                },
            )?;
        }
        let mut resident = BTreeMap::new();
        let mut live_spray_choices = BTreeMap::new();
        let has_spray = spray_region.is_some();
        resident.extend(
            self.orphan_packets
                .iter()
                .map(|&packet| (packet.id, packet)),
        );
        for node in &image.nodes {
            let lp = node.id.0 as usize;
            let base = lp * NODE_WORDS;
            let queue = read_queue(&queue_plan, lp, &queue_records);
            if has_spray {
                let qbase = queue_plan.destination(lp);
                for index in 0..queue_plan.count(lp) {
                    let rec = read_record(&queue_records, qbase + index);
                    if let Some(val) = crate::device_spray::decode_spray_bits(rec[10]) {
                        live_spray_choices.insert(PayloadId(rec[7]), val);
                    }
                }
            }
            #[cfg(debug_assertions)]
            if node.kind == NodeKind::Switch {
                let derived_bytes = queue
                    .iter()
                    .try_fold(0_u64, |total, packet| total.checked_add(packet.size_bytes));
                debug_assert_eq!(
                    derived_bytes,
                    Some(queue_meta[lp * QUEUE_META_WORDS + 4]),
                    "Metal switch {:?} queue byte counter diverged from its contents",
                    node.id,
                );
            }
            for packet in &queue {
                resident.insert(packet.id, *packet);
            }
            let service = (node_state[base + 4] != 0).then(|| {
                if has_spray {
                    let rec = read_record(&in_service, lp);
                    if let Some(val) = crate::device_spray::decode_spray_bits(rec[10]) {
                        live_spray_choices.insert(PayloadId(rec[7]), val);
                    }
                }
                read_packet(&in_service, lp)
            });
            if let Some(packet) = service {
                resident.insert(packet.id, packet);
            }
            match node.kind {
                NodeKind::Host => {
                    let state = &mut host_states[node.state_slot as usize];
                    state.queue = queue.iter().map(|packet| packet.id).collect();
                    state.in_service = service.map(|packet| packet.id);
                    state.tx_ready_pending = node_state[base + 3] != 0;
                    state.next_origin_seq = node_state[base + 5];
                    state.next_payload_seq = node_state[base + 6];
                    state.sourced_packets = node_state[base + 7];
                    state.departed_packets = node_state[base + 8];
                    state.received_packets = node_state[base + 9];
                    for generator in &mut state.generators {
                        let offset = generator.flow.0 as usize * GENERATOR_WORDS;
                        generator.packets_emitted = generators[offset + 2];
                        generator.bytes_emitted = generators[offset + 3];
                        generator.next_emission.status =
                            decode_generator_status(generators[offset + 4])?;
                        generator.next_emission.departure_time_ns = generators[offset + 5];
                        generator.next_emission.payload = PayloadId(generators[offset + 6]);
                        generator.rng_state = generators[offset + 7];
                        generator.feedback.arrivals = generators[offset + 8];
                        generator.feedback.outstanding_bytes = generators[offset + 9];
                        generator.feedback.unacknowledged_bytes = generators[offset + 10];
                        match generators[offset + 11] {
                            0 => {}
                            1 => {
                                generator.kind = FlowGeneratorKind::Tcp(decode_tcp_generator(
                                    &generators[offset..offset + GENERATOR_WORDS],
                                )?);
                            }
                            2 => {
                                let FlowGeneratorKind::Rate(mut rate) = generator.kind else {
                                    return Err(MetalError::DeviceExecution {
                                        code: 96,
                                        node: Some(node.id),
                                    }
                                    .into());
                                };
                                rate.first_pacing_time_ns = generators[offset + 12];
                                rate.pacing_interval_ns = generators[offset + 13];
                                rate.packet_size_bytes = generators[offset + 14];
                                rate.total_bytes = generators[offset + 15];
                                rate.rate_numerator_bits_per_second = generators[offset + 16];
                                rate.rate_denominator = generators[offset + 17];
                                rate.credit_quanta = u128::from(generators[offset + 18])
                                    | (u128::from(generators[offset + 19]) << 64);
                                generator.kind = FlowGeneratorKind::Rate(rate);
                            }
                            crate::device_mechanism::GENERATOR_KIND_DCQCN => {
                                let FlowGeneratorKind::Dcqcn(dcqcn) = &mut generator.kind else {
                                    return Err(MetalError::DeviceExecution {
                                        code: 96,
                                        node: Some(node.id),
                                    }
                                    .into());
                                };
                                crate::device_mechanism::decode_dcqcn_generator(
                                    &generators[offset..offset + GENERATOR_WORDS],
                                    dcqcn,
                                )
                                .map_err(|_| {
                                    MetalError::DeviceExecution {
                                        code: 96,
                                        node: Some(node.id),
                                    }
                                })?;
                            }
                            crate::device_mechanism::GENERATOR_KIND_ROCE => {
                                let FlowGeneratorKind::Roce(roce) = &mut generator.kind else {
                                    return Err(MetalError::DeviceExecution {
                                        code: 96,
                                        node: Some(node.id),
                                    }
                                    .into());
                                };
                                crate::device_mechanism::decode_roce_generator(
                                    &generators[offset..offset + GENERATOR_WORDS],
                                    roce,
                                )
                                .map_err(|_| {
                                    MetalError::DeviceExecution {
                                        code: 96,
                                        node: Some(node.id),
                                    }
                                })?;
                            }
                            crate::device_mechanism::GENERATOR_KIND_SWIFT => {
                                let FlowGeneratorKind::Swift(swift) = &mut generator.kind else {
                                    return Err(MetalError::DeviceExecution {
                                        code: 96,
                                        node: Some(node.id),
                                    }
                                    .into());
                                };
                                crate::device_mechanism::decode_swift_generator(
                                    &generators[offset..offset + GENERATOR_WORDS],
                                    swift,
                                )
                                .map_err(|_| {
                                    MetalError::DeviceExecution {
                                        code: 96,
                                        node: Some(node.id),
                                    }
                                })?;
                            }
                            crate::device_hpcc::GENERATOR_KIND_HPCC => {
                                let FlowGeneratorKind::Hpcc(hpcc) = &mut generator.kind else {
                                    return Err(MetalError::DeviceExecution {
                                        code: 96,
                                        node: Some(node.id),
                                    }
                                    .into());
                                };
                                crate::device_hpcc::decode_hpcc_generator(
                                    &generators[offset..offset + GENERATOR_WORDS],
                                    hpcc,
                                )
                                .map_err(|_| {
                                    MetalError::DeviceExecution {
                                        code: 96,
                                        node: Some(node.id),
                                    }
                                })?;
                            }
                            _ => {
                                return Err(MetalError::DeviceExecution {
                                    code: 96,
                                    node: Some(node.id),
                                }
                                .into());
                            }
                        }
                    }
                    for receiver in &mut state.tcp_receivers {
                        // Index contiguous receiver rows from the start of the copied region.
                        // The gather packs their out-of-order ranges separately.
                        let flow = receiver.flow.0 as usize;
                        let base = flow * TCP_RECEIVER_WORDS;
                        if receiver_state[base] == 0 || receiver_state[base + 1] != node.id.0 {
                            return Err(MetalError::DeviceExecution {
                                code: 96,
                                node: Some(node.id),
                            }
                            .into());
                        }
                        receiver.ack_size_bytes = receiver_state[base + 2];
                        receiver.next_expected_sequence = receiver_state[base + 3];
                        let range_base = receiver_range_plan.destination(flow);
                        receiver.out_of_order = (0..receiver_range_plan.count(flow))
                            .map(|index| {
                                let offset = (range_base + index) * TCP_RANGE_WORDS;
                                TcpReceiveRange {
                                    start: receiver_ranges[offset],
                                    end: receiver_ranges[offset + 1],
                                }
                            })
                            .collect();
                    }
                    for receiver in state.dcqcn_receivers_slice_mut() {
                        let base = receiver.flow.0 as usize * TCP_RECEIVER_WORDS;
                        crate::device_mechanism::decode_dcqcn_receiver(
                            &receiver_state[base..base + TCP_RECEIVER_WORDS],
                            receiver,
                        )
                        .map_err(|_| MetalError::DeviceExecution {
                            code: 96,
                            node: Some(node.id),
                        })?;
                    }
                    if let Some(pfc_offset) =
                        crate::device_credit::pfc_region_offset(params[PARAM_PFC_OFFSET])
                    {
                        crate::device_pfc::restore_host_pfc(
                            &scheduler_state,
                            pfc_offset,
                            lp,
                            state,
                        )
                        .map_err(MetalError::Validation)?;
                    } else if let Some(credit_offset) =
                        crate::device_credit::credit_region_offset(params[PARAM_PFC_OFFSET])
                    {
                        crate::device_credit::restore_host_credit(
                            &scheduler_state,
                            credit_offset,
                            lp,
                            state,
                        )
                        .map_err(MetalError::Validation)?;
                    }
                }
                NodeKind::Switch => {
                    let state = &mut switch_states[node.state_slot as usize];
                    if let Some(switch_queue) = state.queues.first_mut() {
                        switch_queue.queue = queue.iter().map(|packet| packet.id).collect();
                        switch_queue.in_service = service.map(|packet| packet.id);
                        switch_queue.tx_ready_pending = node_state[base + 3] != 0;
                        restore_device_scheduler(lp, image.seed, &scheduler_state, switch_queue)
                            .map_err(MetalError::Validation)?;
                        if let Some(pfc_offset) =
                            crate::device_credit::pfc_region_offset(params[PARAM_PFC_OFFSET])
                        {
                            crate::device_pfc::restore_pfc_queue(
                                &scheduler_state,
                                pfc_offset,
                                lp,
                                switch_queue,
                            )
                            .map_err(MetalError::Validation)?;
                        } else if let Some(credit_offset) =
                            crate::device_credit::credit_region_offset(params[PARAM_PFC_OFFSET])
                        {
                            crate::device_credit::restore_credit_queue(
                                &scheduler_state,
                                credit_offset,
                                lp,
                                switch_queue,
                            )
                            .map_err(MetalError::Validation)?;
                        }
                    }
                    state.next_origin_seq = node_state[base + 5];
                    state.arrived_packets = node_state[base + 7];
                    state.dropped_packets = node_state[base + 8];
                    state.departed_packets = node_state[base + 9];
                }
            }
        }
        if let Some(region) = &swift_region {
            crate::device_mechanism::decode_swift_receivers(region, &mut host_states).map_err(
                |_| MetalError::DeviceExecution {
                    code: 96,
                    node: None,
                },
            )?;
        }
        if let Some((offset, region)) = &hpcc_region {
            crate::device_hpcc::decode_hpcc_region(
                region,
                *offset,
                image,
                &mut host_states,
                &mut switch_states,
            )
            .map_err(|_| MetalError::DeviceExecution {
                code: 96,
                node: None,
            })?;
        }

        let mut pending_events = Vec::new();
        for lp in 0..node_count {
            let base = fel_plan.destination(lp);
            for index in 0..fel_plan.count(lp) {
                let record = read_record(&fel_records, base + index);
                let (event, packet) = decode_event(record)?;
                if let Some(packet) = packet {
                    if has_spray && event.kind == EventKind::RemoteArrival {
                        if let Some(val) = crate::device_spray::decode_spray_bits(record[10]) {
                            live_spray_choices.insert(packet.id, val);
                        }
                    }
                    resident.insert(packet.id, packet);
                }
                pending_events.push(event);
            }
        }
        for (channel, descriptor) in image.channels[..self.stream_layout.service_stream_base]
            .iter()
            .enumerate()
        {
            let base = channel_stream_plan.destination(channel);
            let target = descriptor.target.0;
            for index in 0..channel_stream_plan.count(channel) {
                let slot = base + index;
                let offset = slot * CHANNEL_EVENT_WORDS;
                let record = decode_event_record(
                    &channel_stream_records[offset..offset + CHANNEL_EVENT_WORDS],
                    StoredEventClass::Channel,
                    target,
                    None,
                    None,
                );
                let (event, packet) = decode_event(&record)?;
                if let Some(packet) = packet {
                    if has_spray && event.kind == EventKind::RemoteArrival {
                        if let Some(val) = crate::device_spray::decode_spray_bits(record[10]) {
                            live_spray_choices.insert(packet.id, val);
                        }
                    }
                    resident.insert(packet.id, packet);
                }
                pending_events.push(event);
            }
        }
        for node in 0..node_count {
            let base = service_stream_plan.destination(node);
            let service: &[u64; EVENT_WORDS] = in_service
                [node * EVENT_WORDS..(node + 1) * EVENT_WORDS]
                .try_into()
                .expect("one fixed-width in-service record per node");
            for index in 0..service_stream_plan.count(node) {
                let slot = base + index;
                let offset = slot * SERVICE_EVENT_WORDS;
                let encoded = &service_stream_records[offset..offset + SERVICE_EVENT_WORDS];
                let service_valid = node_state[node * NODE_WORDS + 4] != 0;
                if !matches!(encoded[1], 1 | 2)
                    || (encoded[1] == 1 && (!service_valid || service[7] != encoded[4]))
                {
                    return Err(MetalError::DeviceExecution {
                        code: 96,
                        node: Some(NodeId(node as u64)),
                    }
                    .into());
                }
                let record = decode_event_record(
                    encoded,
                    StoredEventClass::Service,
                    node as u64,
                    None,
                    Some(service),
                );
                let kind = decode_event_kind(record[5])?;
                let event = decode_event_header(&record, kind)?;
                if kind == EventKind::TxComplete {
                    let packet = read_packet(&record, 0);
                    resident.insert(packet.id, packet);
                }
                pending_events.push(event);
            }
        }
        for (flow, descriptor) in image.flows.iter().enumerate() {
            let base = generator_stream_plan.destination(flow);
            let target = descriptor.source.0;
            for index in 0..generator_stream_plan.count(flow) {
                let slot = base + index;
                let offset = slot * GENERATOR_EVENT_WORDS;
                let record = decode_event_record(
                    &generator_stream_records[offset..offset + GENERATOR_EVENT_WORDS],
                    StoredEventClass::Generator,
                    target,
                    Some(flow as u64),
                    None,
                );
                let (event, packet) = decode_event(&record)?;
                if let Some(packet) = packet {
                    if has_spray && event.kind == EventKind::RemoteArrival {
                        if let Some(val) = crate::device_spray::decode_spray_bits(record[10]) {
                            live_spray_choices.insert(packet.id, val);
                        }
                    }
                    resident.insert(packet.id, packet);
                }
                pending_events.push(event);
            }
        }
        pending_events.sort_unstable_by_key(|event| event.key);

        for flow in 0..flow_count {
            // Canonical decode: logical order, not physical. The ring was already resolved by the
            // gather, which applies `tcp_ledger_ring::ledger_record_slot`'s own arithmetic.
            let base = ledger_plan.destination(flow);
            for index in 0..ledger_plan.count(flow) {
                let record = (base + index) * TCP_LEDGER_RECORD_WORDS;
                let packet = PacketDescriptor {
                    id: PayloadId(ledger_records[record]),
                    flow: crate::FlowId(flow as u64),
                    size_bytes: ledger_records[record + 1],
                    ecn_marked: false,
                    kind: PacketKind::TcpData(TcpDataHeader {
                        sequence: ledger_records[record + 2],
                        sent_time_ns: ledger_records[record + 3],
                        retransmission: ledger_records[record + 4] != 0,
                    }),
                };
                resident.entry(packet.id).or_insert(packet);
            }
        }

        let summary = decode_summary_rows(&summary_words, node_count);
        let mut observed_packets = BTreeMap::new();
        let mut departures = Vec::new();
        let mut arrivals = Vec::new();
        let mut spray_choices = BTreeMap::new();
        if observation_mode == ObservationMode::Full {
            // The gather already produced what `compact_lp_log` used to produce on the host: the
            // per-LP live prefixes, concatenated in LP order.
            for words in observed_words.as_chunks::<OBSERVED_WORDS>().0 {
                let packet = decode_packet_words(words)?;
                observed_packets
                    .entry(packet.id)
                    .and_modify(|existing: &mut PacketDescriptor| {
                        crate::device_mechanism::merge_observed_packet(existing, packet);
                    })
                    .or_insert(packet);
            }
            let mut keyed_departures = Vec::new();
            let mut keyed_arrivals = Vec::new();
            for words in departure_words.as_chunks::<DEPARTURE_WORDS>().0 {
                let key = decode_key(words)?;
                let packet = PacketDescriptor {
                    id: PayloadId(words[4]),
                    flow: crate::FlowId(words[6]),
                    size_bytes: words[7],
                    ecn_marked: words[8] & PACKET_ECN_FLAG != 0,
                    kind: decode_packet_kind(words[8], &words[9..12])?,
                };
                if has_spray {
                    spray_choices.extend(crate::device_spray::observed_choice(&packet, words[8]));
                }
                observed_packets
                    .entry(packet.id)
                    .and_modify(|existing| {
                        crate::device_mechanism::merge_observed_packet(existing, packet);
                    })
                    .or_insert(packet);
                keyed_departures.push((
                    key,
                    PacketDeparture {
                        payload: packet.id,
                        time_ns: words[5],
                    },
                ));
            }
            for words in arrival_words.as_chunks::<ARRIVAL_WORDS>().0 {
                let key = decode_key(words)?;
                let packet = PacketDescriptor {
                    id: PayloadId(words[4]),
                    flow: crate::FlowId(words[7]),
                    size_bytes: words[8],
                    ecn_marked: words[9] & PACKET_ECN_FLAG != 0,
                    kind: decode_packet_kind(words[9], &words[10..13])?,
                };
                if has_spray {
                    spray_choices.extend(crate::device_spray::observed_choice(&packet, words[9]));
                }
                observed_packets
                    .entry(packet.id)
                    .and_modify(|existing| {
                        crate::device_mechanism::merge_observed_packet(existing, packet);
                    })
                    .or_insert(packet);
                keyed_arrivals.push((
                    key,
                    PacketArrivalObservation {
                        payload: packet.id,
                        time_ns: words[5],
                        disposition: decode_disposition(words[6])?,
                    },
                ));
            }
            keyed_departures.sort_unstable_by_key(|(key, _)| *key);
            departures = keyed_departures
                .into_iter()
                .map(|(_, departure)| departure)
                .collect();
            keyed_arrivals.sort_unstable_by_key(|(key, _)| *key);
            arrivals = keyed_arrivals
                .into_iter()
                .map(|(_, arrival)| arrival)
                .collect();
        }

        let spray = spray_region.and_then(|(base, region)| {
            crate::device_spray::decode_spray_region(
                image,
                base,
                &region,
                live_spray_choices,
                spray_choices,
            )
        });
        Ok(MetalRun {
            result: RunResult {
                host_states,
                switch_states,
                summary,
                resident_packets: resident.into_values().collect(),
                observed_packets: observed_packets.into_values().collect(),
                departures,
                arrivals,
                diagnostics: None,
                pending_events,
                spray,
            },
            capacity_retry_trace: Vec::new(),
            capacity_warm_start: CapacityWarmStart {
                channel_events_by_stream,
                ..Default::default()
            },
            channel_stream_capacity_distribution: self.channel_stream_capacity_distribution.clone(),
            rounds: control[CONTROL_ROUNDS],
            transitions: lp_state
                .as_chunks::<LP_STATE_WORDS>()
                .0
                .iter()
                .take(image.nodes.len())
                .map(|state| state[1])
                .fold(0_u64, u64::saturating_add),
            same_time_continuations: lp_state
                .as_chunks::<LP_STATE_WORDS>()
                .0
                .iter()
                .take(image.nodes.len())
                .map(|state| state[LP_SAME_TIME_CONTINUATIONS])
                .fold(0_u64, u64::saturating_add),
            encoded_attempts: timing.encoded_attempts,
            continuation_relaunches: control[CONTROL_RELAUNCHES],
            wave_boundary_syncs: timing.wave_boundary_syncs,
            mid_round_wave_boundary_syncs: timing.mid_round_wave_boundary_syncs,
            host_encode_submit_ns: timing.host_encode_submit_ns,
            device_ns: timing.device_ns,
            wall_ns: timing.wall_ns,
            memory_layout: self.memory_layout,
            round_kernel: timing.round_kernel,
        })
    }
}

/// Invalid metadata or an unrepresentable gather size fails the attempt. Truncating a
/// region to fit the readback buffer would lose complete state.
fn compaction_error(error: crate::device_compaction::CompactionError) -> AttemptFailure {
    MetalError::Validation(format!("device readback compaction refused: {error}")).into()
}

/// Builds one arena's compaction plan from a per-entity `(offset, capacity, head, count)` meta
/// reader whose offset is a **record** index, which is how every plane except `tcp_state` stores it.
fn arena_compaction_plan(
    arena: &'static str,
    shape: CompactionShape,
    record_words: usize,
    source_plane_words: usize,
    entity_count: usize,
    meta: impl Fn(usize) -> (u64, u64, u64, u64),
) -> Result<CompactionPlan, AttemptFailure> {
    CompactionPlan::new(
        arena,
        shape,
        record_words,
        (0..entity_count)
            .map(|entity| {
                let (offset, capacity, head, count) = meta(entity);
                CompactionEntity {
                    // Saturating rather than checked: an offset this large is already past the
                    // source plane, and the plan's own bound check refuses it with the arena named.
                    source_words: offset.saturating_mul(record_words as u64),
                    capacity,
                    head,
                    count,
                }
            })
            .collect(),
        source_plane_words,
    )
    .map_err(compaction_error)
}

/// Builds a compaction plan for a class-homogeneous range of streams whose metadata offsets are
/// already expressed in words.
fn stream_compaction_plan(
    arena: &'static str,
    record_words: usize,
    source_plane_words: usize,
    streams: std::ops::Range<usize>,
    stream_state: &[u64],
) -> Result<CompactionPlan, AttemptFailure> {
    CompactionPlan::new(
        arena,
        CompactionShape::Ring,
        record_words,
        streams
            .map(|stream| {
                let base = stream * ARENA_META_WORDS;
                CompactionEntity {
                    source_words: stream_state[base],
                    capacity: stream_state[base + 1],
                    head: stream_state[base + 2],
                    count: stream_state[base + 3],
                }
            })
            .collect(),
        source_plane_words,
    )
    .map_err(compaction_error)
}

/// The round kernel build for this run: from the image, unless a test forces one.
fn selected_round_kernel(image: &SimulationImage, config: MetalConfig) -> RoundKernel {
    #[cfg(feature = "metal-test-hooks")]
    if let Some(forced) = config.round_kernel_override {
        return forced;
    }
    let _ = config;
    RoundKernel::for_image(image)
}

fn decode_device_error(control: &[u64]) -> MetalError {
    let identity = (control[CONTROL_ERROR_NODE] != NONE).then_some(control[CONTROL_ERROR_NODE]);
    let capacity = control[CONTROL_ERROR_CAPACITY] as usize;
    let demand = control[CONTROL_ERROR_DEMAND] as usize;
    match control[CONTROL_ERROR] {
        1 => {
            let arena = decode_arena(control[CONTROL_ERROR_ARENA]);
            let tcp = matches!(
                arena,
                MetalArena::TcpReceiverRanges | MetalArena::TcpSegmentLedger
            );
            let channel = arena == MetalArena::ChannelInbox;
            MetalError::CapacityExceeded {
                arena,
                node: if tcp || channel {
                    None
                } else {
                    identity.map(NodeId)
                },
                flow: if tcp { identity.map(FlowId) } else { None },
                stream: if channel {
                    identity.map(|stream| stream as usize)
                } else {
                    None
                },
                capacity,
                demand,
            }
        }
        2 => MetalError::TransitionLimitExceeded {
            node: identity.map(NodeId).unwrap_or(NodeId(0)),
            capacity,
        },
        // The identity is a channel stream index or `NONE`, never an LP.
        ERROR_CHANNEL_ORDER => MetalError::DeviceExecution {
            code: ERROR_CHANNEL_ORDER,
            node: None,
        },
        code => MetalError::DeviceExecution {
            code,
            node: identity.map(NodeId),
        },
    }
}

fn decode_arena(value: u64) -> MetalArena {
    match value {
        1 => MetalArena::Fel,
        2 => MetalArena::Queue,
        3 => MetalArena::Outbox,
        4 => MetalArena::Worklist,
        5 => MetalArena::ObservedPackets,
        6 => MetalArena::Departures,
        7 => MetalArena::Arrivals,
        8 => MetalArena::ChannelInbox,
        9 => MetalArena::ServiceStream,
        10 => MetalArena::GeneratorStream,
        11 => MetalArena::TcpReceiverRanges,
        12 => MetalArena::TcpSegmentLedger,
        13 => MetalArena::RemoteStaging,
        _ => MetalArena::Fel,
    }
}

fn read_record(storage: &[u64], slot: usize) -> &[u64] {
    let offset = slot * EVENT_WORDS;
    &storage[offset..offset + EVENT_WORDS]
}

fn read_packet(storage: &[u64], slot: usize) -> PacketDescriptor {
    let record = read_record(storage, slot);
    PacketDescriptor {
        id: PayloadId(record[7]),
        flow: crate::FlowId(record[8]),
        size_bytes: record[9],
        ecn_marked: record[10] & PACKET_ECN_FLAG != 0,
        kind: decode_packet_kind(record[10], &record[11..14])
            .expect("device error screening precedes packet readback"),
    }
}

/// Decodes one LP's queue out of the gathered queue records.
///
/// The gather restores logical ring order, placing record `i` at `destination(lp) + i`.
fn read_queue(plan: &CompactionPlan, lp: usize, records: &[u64]) -> Vec<PacketDescriptor> {
    let base = plan.destination(lp);
    (0..plan.count(lp))
        .map(|index| read_packet(records, base + index))
        .collect()
}

fn decode_event(record: &[u64]) -> Result<(Event, Option<PacketDescriptor>), MetalError> {
    let kind = decode_event_kind(record[5])?;
    let packet = (kind != EventKind::RetransmissionTimeout)
        .then(|| {
            Ok(PacketDescriptor {
                id: PayloadId(record[7]),
                flow: crate::FlowId(record[8]),
                size_bytes: record[9],
                ecn_marked: record[10] & PACKET_ECN_FLAG != 0,
                kind: decode_packet_kind(record[10], &record[11..14])?,
            })
        })
        .transpose()?;
    Ok((decode_event_header(record, kind)?, packet))
}

fn decode_event_header(record: &[u64], kind: EventKind) -> Result<Event, MetalError> {
    Ok(Event {
        key: EventKey {
            time_ns: record[0],
            phase: u16::try_from(record[1]).map_err(|_| MetalError::DeviceExecution {
                code: 90,
                node: None,
            })?,
            origin_node: NodeId(record[2]),
            origin_seq: record[3],
        },
        target: NodeId(record[4]),
        kind,
        payload: PayloadId(record[6]),
    })
}

fn decode_key(words: &[u64]) -> Result<EventKey, MetalError> {
    Ok(EventKey {
        time_ns: words[0],
        phase: u16::try_from(words[1]).map_err(|_| MetalError::DeviceExecution {
            code: 91,
            node: None,
        })?,
        origin_node: NodeId(words[2]),
        origin_seq: words[3],
    })
}

fn decode_event_kind(value: u64) -> Result<EventKind, MetalError> {
    match value {
        0 => Ok(EventKind::PacketArrival),
        1 => Ok(EventKind::TxReady),
        2 => Ok(EventKind::TxComplete),
        3 => Ok(EventKind::RemoteArrival),
        4 => Ok(EventKind::RetransmissionTimeout),
        5 => Ok(EventKind::PacingTimer),
        _ => Err(MetalError::DeviceExecution {
            code: 92,
            node: None,
        }),
    }
}

#[inline(always)]
fn decode_packet_kind(value: u64, metadata: &[u64]) -> Result<PacketKind, MetalError> {
    match value & PACKET_KIND_MASK {
        0 => Ok(PacketKind::Data),
        1 => Ok(PacketKind::Feedback),
        2 => Ok(PacketKind::TcpData(TcpDataHeader {
            sequence: metadata[0],
            sent_time_ns: metadata[1],
            retransmission: metadata[2] != 0,
        })),
        3 => Ok(PacketKind::TcpAck(TcpAckHeader {
            acknowledgment: metadata[0],
            acknowledged_bytes: metadata[1],
            echoed_sent_time_ns: metadata[2],
        })),
        4 if metadata[1] < 8 && metadata[2] <= 1 => Ok(PacketKind::Pfc(crate::PfcHeader {
            controlled_link: crate::LinkId(metadata[0]),
            priority: metadata[1] as u8,
            pause: metadata[2] != 0,
        })),
        5 if metadata[1..] == [0, 0] => Ok(PacketKind::DcqcnCnp(crate::DcqcnCnpHeader {
            trigger_payload: PayloadId(metadata[0]),
        })),
        7 if metadata[2] <= 1 => Ok(PacketKind::RoceData(crate::RoceDataHeader {
            psn: metadata[0],
            sent_time_ns: metadata[1],
            retransmission: metadata[2] != 0,
        })),
        8 => crate::device_mechanism::roce_ack_header_of_words(metadata)
            .map(PacketKind::RoceAck)
            .ok_or(MetalError::DeviceExecution {
                code: 93,
                node: None,
            }),
        9 => crate::device_mechanism::roce_ack_header_of_words(metadata)
            .map(PacketKind::RoceNack)
            .ok_or(MetalError::DeviceExecution {
                code: 93,
                node: None,
            }),
        10 if metadata == [0, 0, 0] => Ok(PacketKind::RocePacingTimer),
        11 if metadata == [0, 0, 0] => Ok(PacketKind::StageNotify),
        12 if metadata[1] != 0 && metadata[2] == 0 => {
            Ok(PacketKind::CreditReturn(crate::CreditReturnHeader {
                controlled_link: crate::LinkId(metadata[0]),
                credits: metadata[1],
            }))
        }
        13 => crate::device_mechanism::roce_selective_ack_header_of_words(metadata)
            .map(PacketKind::RoceSelectiveAck)
            .ok_or(MetalError::DeviceExecution {
                code: 93,
                node: None,
            }),
        14 => crate::device_mechanism::roce_ack_header_of_words(metadata)
            .map(PacketKind::RoceSelectiveNack)
            .ok_or(MetalError::DeviceExecution {
                code: 93,
                node: None,
            }),
        15 => crate::device_mechanism::swift_data_header_of_words(metadata)
            .map(PacketKind::SwiftData)
            .ok_or(MetalError::DeviceExecution {
                code: 93,
                node: None,
            }),
        16 => crate::device_mechanism::swift_ack_header_of_words(metadata)
            .map(PacketKind::SwiftAck)
            .ok_or(MetalError::DeviceExecution {
                code: 93,
                node: None,
            }),
        17 => crate::device_mechanism::swift_ack_header_of_words(metadata)
            .map(PacketKind::SwiftNack)
            .ok_or(MetalError::DeviceExecution {
                code: 93,
                node: None,
            }),
        18 => crate::device_mechanism::swift_ack_header_of_words(metadata)
            .map(PacketKind::SwiftResourceNack)
            .ok_or(MetalError::DeviceExecution {
                code: 93,
                node: None,
            }),
        19 if metadata == [0, 0, 0] => Ok(PacketKind::SwiftPacingTimer),
        20 if metadata == [0, 0, 0] => Ok(PacketKind::SwiftDrainTimer),
        21 => crate::device_hpcc::hpcc_data_header_of_words(metadata)
            .map(PacketKind::HpccData)
            .ok_or(MetalError::DeviceExecution {
                code: 93,
                node: None,
            }),
        22 => crate::device_mechanism::roce_ack_header_of_words(metadata)
            .map(PacketKind::HpccAck)
            .ok_or(MetalError::DeviceExecution {
                code: 93,
                node: None,
            }),
        23 => crate::device_mechanism::roce_ack_header_of_words(metadata)
            .map(PacketKind::HpccNack)
            .ok_or(MetalError::DeviceExecution {
                code: 93,
                node: None,
            }),
        24 if metadata == [0, 0, 0] => Ok(PacketKind::HpccPacingTimer),
        _ => Err(MetalError::DeviceExecution {
            code: 93,
            node: None,
        }),
    }
}

fn decode_generator_status(value: u64) -> Result<GeneratorStatus, MetalError> {
    match value {
        0 => Ok(GeneratorStatus::Scheduled),
        1 => Ok(GeneratorStatus::Blocked),
        2 => Ok(GeneratorStatus::Finished),
        3 => Ok(GeneratorStatus::Stopped),
        _ => Err(MetalError::DeviceExecution {
            code: 94,
            node: None,
        }),
    }
}

fn decode_disposition(value: u64) -> Result<ArrivalDisposition, MetalError> {
    match value {
        0 => Ok(ArrivalDisposition::Admitted),
        1 => Ok(ArrivalDisposition::Dropped),
        2 => Ok(ArrivalDisposition::Delivered),
        3 => Ok(ArrivalDisposition::Feedback),
        _ => Err(MetalError::DeviceExecution {
            code: 95,
            node: None,
        }),
    }
}

fn decode_packet_words(words: &[u64]) -> Result<PacketDescriptor, MetalError> {
    Ok(PacketDescriptor {
        id: PayloadId(words[0]),
        flow: crate::FlowId(words[1]),
        size_bytes: words[2],
        ecn_marked: words[3] & PACKET_ECN_FLAG != 0,
        kind: decode_packet_kind(words[3], &words[4..7])?,
    })
}

fn decode_tcp_phase(value: u64) -> Result<TcpPhase, MetalError> {
    match value {
        0 => Ok(TcpPhase::SlowStart),
        1 => Ok(TcpPhase::CongestionAvoidance),
        2 => Ok(TcpPhase::FastRecovery),
        _ => Err(MetalError::DeviceExecution {
            code: 97,
            node: None,
        }),
    }
}

fn decode_tcp_control(words: &[u64]) -> Result<TcpCongestionControl, MetalError> {
    crate::device_mechanism::decode_tcp_control(words, decode_tcp_phase(words[4])?).ok_or(
        MetalError::DeviceExecution {
            code: 98,
            node: None,
        },
    )
}

fn decode_tcp_generator(row: &[u64]) -> Result<crate::TcpGenerator, MetalError> {
    let active_timer = (row[22] != 0).then(|| TcpTimerState {
        attempt: PayloadId(row[23]),
        sequence: row[24],
        deadline_ns: row[25],
        generation: row[26],
        rto_ns: row[27],
    });
    Ok(crate::TcpGenerator {
        total_bytes: row[12],
        mss_bytes: row[13],
        ack_size_bytes: row[14],
        next_sequence: row[15],
        highest_ack: row[16],
        bytes_in_flight: row[17],
        duplicate_acks: row[18],
        recovery_high_sequence: row[19],
        last_attempt: PayloadId(row[20]),
        timer_generation: row[21],
        active_timer,
        srtt_ns: row[28],
        rtt_var_ns: row[29],
        rto_ns: row[30],
        control: decode_tcp_control(&row[31..43])?,
    })
}

fn decode_summary_rows(words: &[u64], node_count: usize) -> RunSummary {
    let counter = |index: usize| -> u128 {
        (0..node_count)
            .map(|node| {
                let offset = node * SUMMARY_COUNTERS * 2 + index * 2;
                u128::from(words[offset]) | (u128::from(words[offset + 1]) << 64)
            })
            .sum()
    };
    RunSummary {
        sourced_packets: counter(0),
        sourced_bytes: counter(1),
        departed_packets: counter(2),
        departed_bytes: counter(3),
        admitted_packets: counter(4),
        admitted_bytes: counter(5),
        received_packets: counter(6),
        received_bytes: counter(7),
        dropped_packets: counter(8),
        dropped_bytes: counter(9),
        feedback_packets: counter(10),
        feedback_bytes: counter(11),
    }
}

/// Immutable post-initialization wrapper around an `MTLVisibleFunctionTable`.
///
/// The table is populated once during [`DirectMetal::new`] before being published in the cache
/// and is only read by Metal command encoders thereafter.
#[derive(Clone)]
struct SyncVisibleFunctionTable(Retained<ProtocolObject<dyn MTLVisibleFunctionTable>>);

// SAFETY: the underlying `MTLVisibleFunctionTable` is immutable after construction and Metal
// allows binding immutable visible function tables from any thread.
unsafe impl Send for SyncVisibleFunctionTable {}
// SAFETY: same as `Send`: read-only after construction.
unsafe impl Sync for SyncVisibleFunctionTable {}

struct DirectMetal {
    device: Retained<ProtocolObject<dyn MTLDevice>>,
    queue: Retained<ProtocolObject<dyn MTLCommandQueue>>,
    initialization_timings: MetalInitializationTimings,
    /// One pipeline per [`MetalKernel`], at `kernel as usize`.
    pipelines: [MetalPipeline; MetalKernel::ALL.len()],
    /// Visible function table bound at buffer index 29 when `DAYS_HPCC` is enabled.
    hpcc_table: Option<SyncVisibleFunctionTable>,
}

impl DirectMetal {
    /// Apply both the configured limit and the device's recommended working set.
    fn device_memory_limit(&self, configured: Option<usize>) -> usize {
        let working_set =
            usize::try_from(self.device.recommendedMaxWorkingSetSize()).unwrap_or(usize::MAX);
        configured.map_or(working_set, |configured| configured.min(working_set))
    }

    fn new(
        credit: bool,
        selective: bool,
        spray: bool,
        swift: bool,
        hpcc: bool,
        #[cfg(feature = "viz")] observed: bool,
    ) -> Result<Self, MetalError> {
        let initialization_started = Instant::now();
        let device = MTLCreateSystemDefaultDevice().ok_or_else(|| {
            MetalError::Unavailable("system default device is unavailable".into())
        })?;
        // Before any compilation: on a refused GPU, `days_round` alone takes about ten minutes.
        check_gpu_family(&device)?;
        let queue = device
            .newCommandQueue()
            .ok_or_else(|| MetalError::Unavailable("command queue creation failed".into()))?;
        let pipeline_started = Instant::now();
        #[cfg(feature = "viz")]
        let library = viz::compile(&device, observed, credit, selective, spray, swift, hpcc)?;
        #[cfg(not(feature = "viz"))]
        let library = compile_library(&device, false, credit, selective, spray, swift, hpcc)?;
        let (hpcc_plain_arms, hpcc_mech_arms) = if hpcc {
            let (plain, mech) = std::thread::scope(|scope| {
                let p = scope.spawn(|| compile_hpcc_arm_functions(&library, false));
                let m = scope.spawn(|| compile_hpcc_arm_functions(&library, true));
                (
                    p.join()
                        .unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
                    m.join()
                        .unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
                )
            });
            (Some(plain?), Some(mech?))
        } else {
            (None, None)
        };
        // Compile in parallel and collect results in MetalKernel::ALL order.
        // Spray libraries always dispatch `RoundMechanisms` (`refuse_plain_round_kernel` rejects
        // `Round`), so skip compiling the unused `Round` specialization when `spray` is set.
        let pipelines = std::thread::scope(|scope| {
            let compiling = MetalKernel::ALL.map(|kernel| {
                let (device, library) = (&device, &library);
                let arms = match kernel.mechanisms_constant() {
                    Some(false) => hpcc_plain_arms.as_deref(),
                    Some(true) => hpcc_mech_arms.as_deref(),
                    None => None,
                };
                scope.spawn(move || {
                    if spray && kernel == MetalKernel::Round {
                        Ok(None)
                    } else {
                        create_pipeline(device, library, kernel, arms).map(Some)
                    }
                })
            });
            compiling.map(|thread| {
                thread
                    .join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
            })
        })
        .into_iter()
        .collect::<Result<Vec<_>, _>>()?;
        let mechanisms_fallback = pipelines[MetalKernel::RoundMechanisms as usize]
            .as_ref()
            .expect("RoundMechanisms pipeline is always compiled")
            .clone();
        let pipelines: Vec<MetalPipeline> = pipelines
            .into_iter()
            .map(|p| p.unwrap_or_else(|| mechanisms_fallback.clone()))
            .collect();
        let Ok(pipelines) = <[MetalPipeline; MetalKernel::ALL.len()]>::try_from(pipelines) else {
            unreachable!("one pipeline is created per kernel");
        };
        let hpcc_table = if let Some(arms) = hpcc_mech_arms.as_deref() {
            let round_pipeline = &pipelines[MetalKernel::RoundMechanisms as usize];
            let desc = MTLVisibleFunctionTableDescriptor::new();
            // SAFETY: table length matches `HPCC_ARM_NAMES.len()`.
            unsafe {
                desc.setFunctionCount(arms.len());
            }
            let table = round_pipeline
                .newVisibleFunctionTableWithDescriptor(&desc)
                .ok_or_else(|| {
                    MetalError::Unavailable("failed to allocate HPCC visible function table".into())
                })?;
            for (slot, arm_fn) in arms.iter().enumerate() {
                let handle = round_pipeline
                    .functionHandleWithFunction(arm_fn)
                    .ok_or_else(|| {
                        MetalError::Unavailable(format!(
                            "missing function handle for {}",
                            HPCC_ARM_NAMES[slot]
                        ))
                    })?;
                // SAFETY: `slot < arms.len() == functionCount` and `handle` matches `HpccArmFn`.
                unsafe {
                    table.setFunction_atIndex(Some(&handle), slot);
                }
            }
            Some(SyncVisibleFunctionTable(table))
        } else {
            None
        };
        let pipeline_creation_ns = duration_ns(pipeline_started.elapsed());
        let initialization_ns = duration_ns(initialization_started.elapsed());
        let direct = Self {
            device,
            queue,
            initialization_timings: MetalInitializationTimings {
                device_queue_setup_ns: initialization_ns.saturating_sub(pipeline_creation_ns),
                pipeline_creation_ns,
                reused_cached_executor: false,
            },
            pipelines,
            hpcc_table,
        };
        direct.check_limits(None, None)?;
        Ok(direct)
    }

    /// Checks pipelines with [`MetalKernel::check_limits`]: every pipeline at creation
    /// (`round_kernel` `None`), and at a run's start every pipeline that run can dispatch, which is
    /// all of them except the other `days_round` build.
    fn check_limits(
        &self,
        round_threads: Option<usize>,
        round_kernel: Option<RoundKernel>,
    ) -> Result<(), MetalError> {
        let device_threadgroup_memory = self.device.maxThreadgroupMemoryLength();
        for kernel in MetalKernel::ALL {
            if round_kernel.is_some_and(|round_kernel| !kernel.dispatched_by(round_kernel)) {
                continue;
            }
            let pipeline = self.pipeline(kernel);
            let limits = PipelineLimits {
                max_total_threads: pipeline.maxTotalThreadsPerThreadgroup(),
                static_threadgroup_memory: pipeline.staticThreadgroupMemoryLength(),
                device_threadgroup_memory,
            };
            kernel.check_limits(limits, round_threads)?;
        }
        Ok(())
    }

    /// Gathers live records into dense buffers in request order. Each nonempty
    /// [`CompactionPlan`] contributes one dispatch to a shared command buffer with one
    /// completion wait. Empty plans yield empty vectors without a dispatch or read.
    fn compact(
        &self,
        requests: &[(&SharedBuffer, &CompactionPlan)],
    ) -> Result<Vec<Vec<u64>>, MetalError> {
        let mut resources = Vec::with_capacity(requests.len());
        for (source, plan) in requests {
            if plan.total_records() == 0 || plan.entity_count() == 0 {
                resources.push(None);
                continue;
            }
            debug_assert!(plan.total_words() <= source.words);
            // The kernel writes every destination word before the host reads it.
            let destination = SharedBuffer::uninitialized(&self.device, plan.total_words())?;
            let plan_buffer = SharedBuffer::new(&self.device, plan.plan_words())?;
            let argument_buffer = SharedBuffer::new(&self.device, plan.argument_words())?;
            resources.push(Some((destination, plan_buffer, argument_buffer)));
        }
        if resources.iter().all(Option::is_none) {
            return Ok(requests.iter().map(|_| Vec::new()).collect());
        }

        let command_buffer = self
            .queue
            .commandBuffer()
            .ok_or_else(|| MetalError::Unavailable("compaction command buffer failed".into()))?;
        let encoder = command_buffer
            .computeCommandEncoderWithDispatchType(MTLDispatchType::Serial)
            .ok_or_else(|| MetalError::Unavailable("compaction encoder creation failed".into()))?;
        for ((source, plan), resource) in requests.iter().zip(&resources) {
            let Some((destination, plan_buffer, argument_buffer)) = resource else {
                continue;
            };
            encoder.setComputePipelineState(self.pipeline(MetalKernel::CompactGather));
            unsafe {
                encoder.setBuffer_offset_atIndex(Some(&destination.raw), 0, 0);
                encoder.setBuffer_offset_atIndex(Some(&source.raw), 0, 1);
                encoder.setBuffer_offset_atIndex(Some(&plan_buffer.raw), 0, 2);
                encoder.setBuffer_offset_atIndex(Some(&argument_buffer.raw), 0, 3);
            }
            let groups = plan
                .entity_count()
                .div_ceil(COMPACT_THREADS_PER_THREADGROUP)
                .max(1);
            encoder.dispatchThreadgroups_threadsPerThreadgroup(
                MTLSize {
                    width: groups,
                    height: 1,
                    depth: 1,
                },
                MTLSize {
                    width: COMPACT_THREADS_PER_THREADGROUP,
                    height: 1,
                    depth: 1,
                },
            );
        }
        encoder.endEncoding();
        command_buffer.commit();
        command_buffer.waitUntilCompleted();
        if command_buffer.status() != MTLCommandBufferStatus::Completed {
            let detail = command_buffer
                .error()
                .map(|error| error.localizedDescription().to_string())
                .unwrap_or_else(|| "no NSError detail".into());
            return Err(MetalError::Unavailable(format!(
                "compaction command buffer status {:?}: {detail}",
                command_buffer.status()
            )));
        }
        Ok(requests
            .iter()
            .zip(&resources)
            .map(|((_, plan), resource)| match resource {
                Some((destination, _, _)) => destination.read_range(0, plan.total_words()),
                None => Vec::new(),
            })
            .collect())
    }

    fn run(
        &self,
        buffers: &MetalBuffers,
        config: MetalConfig,
        round_kernel: RoundKernel,
        high_water_pipeline: &mut Option<MetalPipeline>,
        progress: &mut Option<&mut dyn crate::Progress>,
        #[cfg(feature = "viz")] mut wave: impl viz::Wave,
    ) -> Result<MetalTiming, MetalError> {
        let round_threads = config.round_threads_per_threadgroup;
        let execution_width = self
            .pipeline(AttemptKernel::DrainExecute.metal_kernel_for(round_kernel))
            .threadExecutionWidth();
        if !round_threads.is_multiple_of(execution_width) {
            return Err(MetalError::Validation(format!(
                "round_threads_per_threadgroup must be a multiple of the device execution width \
                 {execution_width}"
            )));
        }
        self.check_limits(Some(round_threads), Some(round_kernel))?;
        // Only capped runs specialize the merge for channel high-water collection.
        let merge = if buffers.stream_layout.channel_high_water_offset != 0 {
            let active = match high_water_pipeline {
                Some(pipeline) => pipeline,
                None => {
                    let library = compile_library(
                        &self.device,
                        true,
                        false,
                        false,
                        false,
                        false,
                        buffers.hpcc_offset.is_some(),
                    )?;
                    high_water_pipeline.insert(create_pipeline(
                        &self.device,
                        &library,
                        MetalKernel::ExchangeMerge,
                        None,
                    )?)
                }
            };
            MetalKernel::ExchangeMerge.check_limits(
                PipelineLimits {
                    max_total_threads: active.maxTotalThreadsPerThreadgroup(),
                    static_threadgroup_memory: active.staticThreadgroupMemoryLength(),
                    device_threadgroup_memory: self.device.maxThreadgroupMemoryLength(),
                },
                Some(round_threads),
            )?;
            &**active
        } else {
            self.pipeline(MetalKernel::ExchangeMerge)
        };
        let pipelines = ATTEMPT_DISPATCHES.map(|(kernel, _)| {
            if kernel == AttemptKernel::TargetMerge {
                merge
            } else {
                self.pipeline(kernel.metal_kernel_for(round_kernel))
            }
        });
        let wall_started = Instant::now();
        let mut host_encode_submit_ns = 0_u64;
        let mut device_ns = 0_u64;
        let mut wave_boundary_syncs = 0_u64;
        let mut mid_round_wave_boundary_syncs = 0_u64;
        let mut encoded_attempts = 0_u64;
        let (pairs_per_command_buffer, pairs_per_wave) =
            encoding_limits(config.rounds_per_command_buffer);
        let parallel_groups = buffers.node_count.div_ceil(round_threads).max(1);
        let parallel_grid = MTLSize {
            width: parallel_groups,
            height: 1,
            depth: 1,
        };
        let parallel_group = MTLSize {
            width: round_threads,
            height: 1,
            depth: 1,
        };
        let control_grid = MTLSize {
            width: 1,
            height: 1,
            depth: 1,
        };
        // Use a fixed grid so each partial the combine dispatch reads was written by its
        // own threadgroup in the preceding sweep.
        let sweep_grid = MTLSize {
            width: crate::device_sizing::CONTROL_SWEEP_BLOCKS,
            height: 1,
            depth: 1,
        };
        let control_group = MTLSize {
            width: DispatchGeometry::FixedControl.threads_per_threadgroup(round_threads),
            height: 1,
            depth: 1,
        };
        let mut remaining = buffers.dispatch_capacity;
        while remaining != 0 {
            let wave_started = Instant::now();
            let wave_rounds = remaining.min(pairs_per_wave);
            let mut wave_remaining = wave_rounds;
            let mut command_buffers = Vec::new();
            while wave_remaining != 0 {
                let encoded = wave_remaining.min(pairs_per_command_buffer);
                let command_buffer = self.queue.commandBuffer().ok_or_else(|| {
                    MetalError::Unavailable("command buffer creation failed".into())
                })?;
                let encoder = command_buffer
                    .computeCommandEncoderWithDispatchType(MTLDispatchType::Serial)
                    .ok_or_else(|| {
                        MetalError::Unavailable("serial compute encoder creation failed".into())
                    })?;
                buffers.bind(&encoder);
                if let Some(table) = self.hpcc_table.as_ref() {
                    // SAFETY: slot 29 matches `hpcc_fns [[buffer(29)]]` on `days_round` when
                    // `DAYS_HPCC` is enabled, and `table` lives on `self` across the command buffer.
                    unsafe {
                        encoder.setVisibleFunctionTable_atBufferIndex(Some(&table.0), 29);
                    }
                }
                for _ in 0..encoded {
                    self.encode_attempt(
                        &encoder,
                        buffers,
                        &pipelines,
                        control_grid,
                        sweep_grid,
                        control_group,
                        parallel_grid,
                        parallel_group,
                    );
                }
                encoder.endEncoding();
                command_buffers.push(command_buffer);
                encoded_attempts = encoded_attempts.saturating_add(encoded as u64);
                wave_remaining -= encoded;
            }
            for command_buffer in &command_buffers {
                command_buffer.commit();
            }
            host_encode_submit_ns =
                host_encode_submit_ns.saturating_add(duration_ns(wave_started.elapsed()));
            command_buffers
                .last()
                .expect("nonzero wave produces a command buffer")
                .waitUntilCompleted();
            for command_buffer in &command_buffers {
                if command_buffer.status() != MTLCommandBufferStatus::Completed {
                    let detail = command_buffer
                        .error()
                        .map(|error| error.localizedDescription().to_string())
                        .unwrap_or_else(|| "no NSError detail".into());
                    return Err(MetalError::Unavailable(format!(
                        "command buffer status {:?}: {detail}",
                        command_buffer.status()
                    )));
                }
                let start = command_buffer.GPUStartTime();
                let end = command_buffer.GPUEndTime();
                if !start.is_finite() || !end.is_finite() || end < start {
                    return Err(MetalError::Unavailable(format!(
                        "invalid GPU timestamp range {start}..{end}"
                    )));
                }
                device_ns = device_ns.saturating_add(seconds_ns(end - start));
            }
            wave_boundary_syncs = wave_boundary_syncs.saturating_add(1);
            remaining -= wave_rounds;
            let control = &buffers.planes[0];
            let done = control.word(CONTROL_DONE) != 0;
            let error = control.word(CONTROL_ERROR) != 0;
            let continuation = control.word(CONTROL_CONTINUATION) != 0;
            // The existing command-buffer wait makes the shared LP counters safe to sample.
            if let Some(sink) = progress
                .as_deref_mut()
                .filter(|sink| !error && sink.ready())
            {
                let events = buffers.planes[18]
                    .as_slice()
                    .as_chunks::<LP_STATE_WORDS>()
                    .0
                    .iter()
                    .take(buffers.node_count)
                    .map(|lp| u128::from(lp[1]))
                    .sum();
                sink.update(control.word(CONTROL_FRONTIER), events);
            }
            #[cfg(feature = "viz")]
            wave.completed(buffers, wave_started);
            // At capacity days_horizon no longer sets DONE. Finish continuations first.
            // As in partitioned CUDA, finish() reports ERROR before checking DONE,
            // preserving fault precedence even at the round limit.
            let round_limit_reached =
                !continuation && control.word(CONTROL_ROUNDS) >= buffers.round_capacity as u64;
            if !done && !error && continuation {
                mid_round_wave_boundary_syncs = mid_round_wave_boundary_syncs.saturating_add(1);
            }
            if done || error || round_limit_reached {
                break;
            }
        }
        let wall_ns = duration_ns(wall_started.elapsed());
        Ok(MetalTiming {
            host_encode_submit_ns,
            device_ns,
            wall_ns,
            wave_boundary_syncs,
            mid_round_wave_boundary_syncs,
            encoded_attempts,
            round_kernel,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn encode_attempt(
        &self,
        encoder: &ProtocolObject<dyn MTLComputeCommandEncoder>,
        buffers: &MetalBuffers,
        pipelines: &[&ProtocolObject<dyn MTLComputePipelineState>; ATTEMPT_DISPATCHES.len()],
        control_grid: MTLSize,
        sweep_grid: MTLSize,
        control_group: MTLSize,
        parallel_grid: MTLSize,
        parallel_group: MTLSize,
    ) {
        let staged_exchange_required =
            crate::device_sizing::staged_exchange_required(buffers.memory_layout.streams_enabled);
        for ((kernel, geometry), &pipeline) in ATTEMPT_DISPATCHES.iter().zip(pipelines) {
            if !kernel.encoded(buffers.finalize_sweep_required, staged_exchange_required) {
                continue;
            }
            encoder.setComputePipelineState(pipeline);
            match geometry {
                DispatchGeometry::FixedControl => {
                    encoder.dispatchThreadgroups_threadsPerThreadgroup(control_grid, control_group);
                }
                DispatchGeometry::ControlSweep => {
                    encoder.dispatchThreadgroups_threadsPerThreadgroup(sweep_grid, control_group);
                }
                DispatchGeometry::ActiveWorklist => unsafe {
                    encoder
                        .dispatchThreadgroupsWithIndirectBuffer_indirectBufferOffset_threadsPerThreadgroup(
                            &buffers.planes[0].raw,
                            CONTROL_INDIRECT_OFFSET_WORDS * std::mem::size_of::<u64>(),
                            parallel_group,
                        );
                },
                DispatchGeometry::Parallel => {
                    encoder
                        .dispatchThreadgroups_threadsPerThreadgroup(parallel_grid, parallel_group);
                }
            }
        }
    }

    fn pipeline(&self, kernel: MetalKernel) -> &ProtocolObject<dyn MTLComputePipelineState> {
        &self.pipelines[kernel as usize]
    }
}

/// Environment variable that lets the backend run on an Apple7-family GPU anyway, when set to
/// `1`. It exists only to investigate the incorrect code [`GpuFamilyVerdict::of`] describes:
/// results on such a GPU are known to be wrong, and a warning says so on standard error.
const ALLOW_APPLE7_ENV: &str = "DAYS_METAL_ALLOW_APPLE7";

/// What the backend does on a GPU, decided from its Apple GPU family.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum GpuFamilyVerdict {
    /// A GPU the backend runs on.
    Run,
    /// A refused GPU, run anyway because [`ALLOW_APPLE7_ENV`] is set; results are known wrong.
    RunKnownWrong,
    /// A refused GPU: construction fails before any compilation.
    Refuse,
}

impl GpuFamilyVerdict {
    /// Decides from `supportsFamily` answers, which are cumulative: a device of family N also
    /// supports every older Apple family.
    ///
    /// Apple7-only GPUs (AGX G13, the Apple M1 family) are refused. On them the Metal compiler
    /// takes about ten minutes on macOS 27.0, and more than fifteen on macOS 15.8, to build the
    /// `days_round` pipeline, and the code it produces is incorrect: an LP's second transition in
    /// round 0 reads a stale value from its first and faults with semantic error 25, and with
    /// streams disabled the run completes with bytes that differ from the Scalar oracle. The same
    /// kernel source run on the CPU matches Scalar, and removing never-executed handlers from
    /// `dispatch_event` makes the GPU result correct, which points to the compiler. Measured on an
    /// Apple M1 Max under macOS 15.8 and 27.0; an Apple M3 (Apple9) and the Apple M5 Max are
    /// correct. Apple8 (the M2 family) is untested and currently runs.
    fn of(supports_apple7: bool, supports_apple8: bool, allow_apple7: bool) -> Self {
        let refused = supports_apple7 && !supports_apple8;
        match (refused, allow_apple7) {
            (false, _) => Self::Run,
            (true, true) => Self::RunKnownWrong,
            (true, false) => Self::Refuse,
        }
    }
}

/// Refuses an Apple7-family GPU per [`GpuFamilyVerdict::of`], unless [`ALLOW_APPLE7_ENV`] is `1`.
fn check_gpu_family(device: &ProtocolObject<dyn MTLDevice>) -> Result<(), MetalError> {
    let allow_apple7 = std::env::var_os(ALLOW_APPLE7_ENV).is_some_and(|value| value == "1");
    let verdict = GpuFamilyVerdict::of(
        device.supportsFamily(MTLGPUFamily::Apple7),
        device.supportsFamily(MTLGPUFamily::Apple8),
        allow_apple7,
    );
    gpu_family_outcome(verdict, &device.name().to_string())
}

/// Turns a verdict into the construction result, printing the override warning.
fn gpu_family_outcome(verdict: GpuFamilyVerdict, device_name: &str) -> Result<(), MetalError> {
    match verdict {
        GpuFamilyVerdict::Run => Ok(()),
        GpuFamilyVerdict::RunKnownWrong => {
            eprintln!(
                "warning: {ALLOW_APPLE7_ENV}=1: running Metal on {device_name}, an Apple7-family \
                 GPU whose Metal compiler produces incorrect code for the Days kernels; results \
                 are known to be wrong"
            );
            Ok(())
        }
        GpuFamilyVerdict::Refuse => Err(MetalError::Unavailable(format!(
            "{device_name} is an Apple7-family GPU (the Apple M1 family); the Metal compiler for \
             this GPU family produces incorrect code for the Days kernels, so the Metal backend \
             refuses it; use --engine scalar or --engine cpu"
        ))),
    }
}

/// Compiles the MSL source for the shared pipelines or a capped run's merge specialization.
fn compile_library(
    device: &ProtocolObject<dyn MTLDevice>,
    channel_high_water: bool,
    credit: bool,
    selective: bool,
    spray: bool,
    swift: bool,
    hpcc: bool,
) -> Result<Retained<ProtocolObject<dyn MTLLibrary>>, MetalError> {
    #[cfg(feature = "metal-test-hooks")]
    let instrumented_source = format!(
        "#define DAYS_DOMINANT_ARENA_HIGH_WATER 1\n#define DAYS_MERGE_AUDIT 1\n{}",
        include_str!("metal_kernels.metal")
    );
    #[cfg(feature = "metal-test-hooks")]
    let source = instrumented_source.as_str();
    #[cfg(not(feature = "metal-test-hooks"))]
    let source = include_str!("metal_kernels.metal");
    let mut prefix = String::new();
    if channel_high_water {
        prefix.push_str("#define DAYS_CHANNEL_HIGH_WATER 1\n");
    }
    if credit {
        prefix.push_str("#define DAYS_CREDIT 1\n");
    }
    if selective {
        prefix.push_str("#define DAYS_SELECTIVE 1\n");
    }
    if spray {
        prefix.push_str("#define DAYS_SPRAY 1\n");
    }
    if swift {
        prefix.push_str("#define DAYS_SWIFT 1\n");
    }
    if hpcc {
        prefix.push_str("#define DAYS_HPCC 1\n");
    }
    let active_source;
    let source = if prefix.is_empty() {
        source
    } else {
        active_source = format!("{prefix}{source}");
        &active_source
    };
    let source = NSString::from_str(source);
    device
        .newLibraryWithSource_options_error(&source, None)
        .map_err(|error| {
            MetalError::Unavailable(format!(
                "MSL compilation failed: {}",
                error.localizedDescription()
            ))
        })
}

const HPCC_ARM_NAMES: [&str; 8] = [
    "hpcc_arm_0",
    "hpcc_arm_1",
    "hpcc_arm_2",
    "hpcc_arm_3",
    "hpcc_arm_4",
    "hpcc_arm_5",
    "hpcc_arm_6",
    "hpcc_arm_7",
];

/// Compiles the eight event-dispatch arms to standalone binary visible functions specialized for
/// `DAYS_MECHANISMS = mechanisms` so `days_round` calls them via `visible_function_table`.
fn compile_hpcc_arm_functions(
    library: &ProtocolObject<dyn MTLLibrary>,
    mechanisms: bool,
) -> Result<Vec<Retained<ProtocolObject<dyn MTLFunction>>>, MetalError> {
    std::thread::scope(|scope| {
        let handles = HPCC_ARM_NAMES.map(|entry_name| {
            scope.spawn(move || {
                let values = MTLFunctionConstantValues::new();
                let value = mechanisms;
                // SAFETY: `value` is a live `bool` matching `DAYS_MECHANISMS [[function_constant(0)]]`.
                unsafe {
                    values.setConstantValue_type_atIndex(
                        std::ptr::NonNull::from(&value).cast(),
                        MTLDataType::Bool,
                        DAYS_MECHANISMS_CONSTANT_INDEX,
                    );
                }
                let descriptor = MTLFunctionDescriptor::functionDescriptor();
                let name = NSString::from_str(entry_name);
                descriptor.setName(Some(&name));
                descriptor.setConstantValues(Some(&values));
                descriptor.setOptions(MTLFunctionOptions::CompileToBinary);
                library
                    .newFunctionWithDescriptor_error(&descriptor)
                    .map_err(|error| {
                        MetalError::Unavailable(format!(
                            "MSL binary visible function `{entry_name}` failed: {}",
                            error.localizedDescription()
                        ))
                    })
            })
        });
        handles
            .into_iter()
            .map(|handle| {
                handle
                    .join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
            })
            .collect::<Result<Vec<_>, _>>()
    })
}

/// Creates `kernel`'s pipeline. The `days_round` builds are specialized with their
/// `DAYS_MECHANISMS` function-constant value; every other entry point reads no constant.
fn create_pipeline(
    device: &ProtocolObject<dyn MTLDevice>,
    library: &ProtocolObject<dyn MTLLibrary>,
    kernel: MetalKernel,
    hpcc_arms: Option<&[Retained<ProtocolObject<dyn MTLFunction>>]>,
) -> Result<MetalPipeline, MetalError> {
    let entrypoint = kernel.entry_point();
    let label = kernel.label();
    let name = NSString::from_str(entrypoint);
    let function = match kernel.mechanisms_constant() {
        None => library.newFunctionWithName(&name).ok_or_else(|| {
            MetalError::Unavailable(format!("MSL entry point `{entrypoint}` was not found"))
        })?,
        Some(mechanisms) => {
            let values = MTLFunctionConstantValues::new();
            let value = mechanisms;
            // SAFETY: `value` is a live `bool`, which is Metal's `MTLDataTypeBool` layout, and
            // index 0 is `DAYS_MECHANISMS [[function_constant(0)]]` in the MSL source.
            unsafe {
                values.setConstantValue_type_atIndex(
                    std::ptr::NonNull::from(&value).cast(),
                    MTLDataType::Bool,
                    DAYS_MECHANISMS_CONSTANT_INDEX,
                );
            }
            library
                .newFunctionWithName_constantValues_error(&name, &values)
                .map_err(|error| {
                    MetalError::Unavailable(format!(
                        "MSL entry point `{label}` specialization failed: {}",
                        error.localizedDescription()
                    ))
                })?
        }
    };
    if let (Some(arms), Some(_)) = (hpcc_arms, kernel.mechanisms_constant()) {
        let descriptor = MTLComputePipelineDescriptor::new();
        descriptor.setComputeFunction(Some(&function));
        let linked = MTLLinkedFunctions::linkedFunctions();
        let refs: Vec<&ProtocolObject<dyn MTLFunction>> =
            arms.iter().map(|arm| arm.as_ref()).collect();
        let binary_functions = NSArray::from_slice(&refs);
        linked.setBinaryFunctions(Some(&binary_functions));
        descriptor.setLinkedFunctions(Some(&linked));
        return device
            .newComputePipelineStateWithDescriptor_options_reflection_error(
                &descriptor,
                MTLPipelineOption::None,
                None,
            )
            .map_err(|error| {
                MetalError::Unavailable(format!(
                    "pipeline creation failed for {label}: {}",
                    error.localizedDescription()
                ))
            });
    }
    device
        .newComputePipelineStateWithFunction_error(&function)
        .map_err(|error| {
            MetalError::Unavailable(format!(
                "pipeline creation failed for {label}: {}",
                error.localizedDescription()
            ))
        })
}

/// The index of `constant bool DAYS_MECHANISMS [[function_constant(0)]]` in `metal_kernels.metal`.
const DAYS_MECHANISMS_CONSTANT_INDEX: usize = 0;

struct MetalTiming {
    /// The round kernel build every attempt of this run dispatched.
    round_kernel: RoundKernel,
    host_encode_submit_ns: u64,
    device_ns: u64,
    wall_ns: u64,
    wave_boundary_syncs: u64,
    mid_round_wave_boundary_syncs: u64,
    encoded_attempts: u64,
}

fn duration_ns(duration: Duration) -> u64 {
    duration.as_nanos().min(u128::from(u64::MAX)) as u64
}

fn seconds_ns(seconds: f64) -> u64 {
    Duration::from_secs_f64(seconds)
        .as_nanos()
        .min(u128::from(u64::MAX)) as u64
}

#[cfg(test)]
mod tests {
    use super::{
        ATTEMPT_DISPATCHES, AttemptKernel, DEFAULT_ROUND_THREADS_PER_THREADGROUP, DispatchGeometry,
        GpuFamilyVerdict, LANES, MAX_ENCODED_PAIRS_PER_COMMAND_BUFFER, MAX_ENCODED_PAIRS_PER_WAVE,
        MetalConfig, MetalError, MetalKernel, PipelineLimits, decode_device_error, encoding_limits,
        gpu_family_outcome,
    };
    use crate::CapacityRetryRecord;
    use crate::device_mechanism::RoundKernel;
    use std::collections::BTreeSet;

    /// Only the host's plan check can return `MechanismsKernelRequired`. A device error
    /// word must never decode to that refusal.
    #[test]
    fn no_device_word_decodes_as_a_plain_kernel_refusal() {
        let mut control = vec![0_u64; 20];
        control[2] = 7;
        for code in 3..=200 {
            control[0] = code;
            assert!(
                !matches!(
                    decode_device_error(&control),
                    MetalError::MechanismsKernelRequired { .. }
                ),
                "raw code {code}"
            );
        }
    }

    #[test]
    fn tcp_capacity_fault_identity_decodes_as_a_flow() {
        let mut control = vec![0_u64; 20];
        control[0] = 1;
        control[1] = 11;
        control[2] = 9;
        control[3] = 64;
        control[19] = 65;

        assert_eq!(
            decode_device_error(&control),
            MetalError::CapacityExceeded {
                arena: super::MetalArena::TcpReceiverRanges,
                node: None,
                flow: Some(crate::FlowId(9)),
                stream: None,
                capacity: 64,
                demand: 65,
            }
        );
    }

    #[test]
    fn channel_capacity_fault_identity_decodes_as_a_stream() {
        let mut control = vec![0_u64; 20];
        control[0] = 1;
        control[1] = 8;
        control[2] = 73;
        control[3] = 8;
        control[19] = 9;

        assert_eq!(
            decode_device_error(&control),
            MetalError::CapacityExceeded {
                arena: super::MetalArena::ChannelInbox,
                node: None,
                flow: None,
                stream: Some(73),
                capacity: 8,
                demand: 9,
            }
        );

        // The kernels write `ERROR_SEMANTIC + 42` = 45 for the order diagnostic.
        control[0] = 45;
        assert_eq!(
            decode_device_error(&control),
            MetalError::DeviceExecution {
                code: 45,
                node: None,
            },
            "a channel index must not be displayed as an LP for the order diagnostic",
        );
    }

    #[test]
    fn semantic_fault_decodes_the_word_the_kernels_write() {
        let source = include_str!("metal_kernels.metal");
        assert!(source.contains("constant ulong ERROR_SEMANTIC = 3;"));
        // The producer reports semantic error 42 with the channel index. Continuation
        // control copies that error into the control plane.
        assert!(source.contains("set_semantic_error(error, 42, channel);"));

        let mut control = vec![0_u64; 20];
        // An LP semantic fault (here semantic 25, raw 28) keeps the LP it names.
        control[0] = 28;
        assert_eq!(
            decode_device_error(&control),
            MetalError::DeviceExecution {
                code: 28,
                node: Some(crate::NodeId(0)),
            },
        );
        // Raw 45 is semantic 42: its identity slot is never an LP.
        control[0] = 45;
        assert_eq!(
            decode_device_error(&control),
            MetalError::DeviceExecution {
                code: 45,
                node: None,
            },
        );
        control[2] = u64::MAX;
        assert_eq!(
            decode_device_error(&control),
            MetalError::DeviceExecution {
                code: 45,
                node: None,
            },
        );
    }

    #[test]
    fn terminal_failure_retains_every_capacity_retry() {
        let retry = CapacityRetryRecord {
            retry: 1,
            arena: super::MetalArena::Queue,
            node: Some(crate::NodeId(3)),
            flow: None,
            stream: None,
            capacity: 0,
            demand: 1,
            grown_capacity: 2,
        };
        let error =
            MetalError::Unavailable("injected terminal failure".into()).with_retry_trace(&[retry]);

        assert_eq!(
            error,
            MetalError::RetryFailed {
                error: Box::new(MetalError::Unavailable("injected terminal failure".into())),
                capacity_retry_trace: vec![retry],
            }
        );
    }

    #[test]
    fn stream_decomposition_is_enabled_by_default() {
        let config = MetalConfig::default();

        assert!(config.streams_enabled);
        assert_eq!(config.max_channel_events_per_stream, None);
        assert_eq!(config.max_capacity_retries, 16);
    }

    #[test]
    fn production_attempt_assigns_every_geometry_class() {
        assert_eq!(ATTEMPT_DISPATCHES.len(), 12);
        for kernel in [
            AttemptKernel::Horizon,
            AttemptKernel::ContinuationControl,
            AttemptKernel::ExchangePrefix,
            AttemptKernel::FinalControl,
        ] {
            let (_, geometry) = ATTEMPT_DISPATCHES
                .into_iter()
                .find(|(candidate, _)| *candidate == kernel)
                .expect("every control dispatch is present");
            assert_eq!(
                geometry,
                DispatchGeometry::FixedControl,
                "{kernel:?} must be dispatched at width 1"
            );
            assert_eq!(geometry.threads_per_threadgroup(256), LANES);
        }

        // Control sweeps use the full grid with a fixed number of threads per group.
        for kernel in [
            AttemptKernel::HorizonSweep,
            AttemptKernel::ContinuationControlSweep,
            AttemptKernel::FinalControlSweep,
        ] {
            let (_, geometry) = ATTEMPT_DISPATCHES
                .into_iter()
                .find(|(candidate, _)| *candidate == kernel)
                .expect("every sweep dispatch is present");
            assert_eq!(geometry, DispatchGeometry::ControlSweep);
            assert_eq!(geometry.threads_per_threadgroup(256), LANES);
        }

        for kernel in [AttemptKernel::RoundReset, AttemptKernel::Compaction] {
            let (_, geometry) = ATTEMPT_DISPATCHES
                .into_iter()
                .find(|(candidate, _)| *candidate == kernel)
                .expect("round reset and compaction must both have dispatch entries");
            assert_eq!(geometry, DispatchGeometry::Parallel);
            assert_eq!(geometry.threads_per_threadgroup(256), 256);
        }

        let (_, drain_geometry) = ATTEMPT_DISPATCHES
            .into_iter()
            .find(|(candidate, _)| *candidate == AttemptKernel::DrainExecute)
            .expect("the drain dispatch is present");
        assert_eq!(drain_geometry, DispatchGeometry::ActiveWorklist);
    }

    /// Direct channel writes leave ten dispatches under Full observation and nine under
    /// Summary. Heap plans require all twelve dispatches, including staged exchange.
    #[test]
    fn streams_attempts_encode_no_staged_exchange() {
        for (streams_enabled, full_observations, encoded) in [
            (true, true, 10),
            (true, false, 9),
            (false, true, 12),
            (false, false, 12),
        ] {
            let finalize =
                crate::device_sizing::finalize_sweep_required(full_observations, streams_enabled);
            let staged = crate::device_sizing::staged_exchange_required(streams_enabled);
            let kernels = ATTEMPT_DISPATCHES
                .into_iter()
                .map(|(kernel, _)| kernel)
                .filter(|kernel| kernel.encoded(finalize, staged))
                .collect::<Vec<_>>();
            assert_eq!(kernels.len(), encoded, "{kernels:?}");
            for kernel in [
                AttemptKernel::ExchangePrefix,
                AttemptKernel::ExchangeScatter,
            ] {
                assert_eq!(kernels.contains(&kernel), !streams_enabled, "{kernels:?}");
            }
        }
    }

    #[test]
    fn encoding_limits_clamp_each_buffer_and_the_total_wave() {
        assert_eq!(
            encoding_limits(usize::MAX),
            (
                MAX_ENCODED_PAIRS_PER_COMMAND_BUFFER,
                MAX_ENCODED_PAIRS_PER_WAVE
            )
        );
        assert_eq!(encoding_limits(1), (1, 64));
    }

    #[test]
    fn default_encoding_wave_limits_speculative_tail_attempts() {
        assert_eq!(
            encoding_limits(MAX_ENCODED_PAIRS_PER_COMMAND_BUFFER),
            (MAX_ENCODED_PAIRS_PER_COMMAND_BUFFER, 64)
        );
    }

    #[test]
    fn every_source_kernel_has_exactly_one_pipeline() {
        for (index, kernel) in MetalKernel::ALL.into_iter().enumerate() {
            assert_eq!(
                kernel as usize, index,
                "{kernel:?} is out of discriminant order"
            );
        }
        let mut source_kernels = include_str!("metal_kernels.metal")
            .lines()
            .filter_map(|line| line.strip_prefix("kernel void "))
            .map(|rest| {
                rest.split('(')
                    .next()
                    .expect("split yields a first piece")
                    .trim()
            })
            .collect::<Vec<_>>();
        source_kernels.sort_unstable();
        let mut pipeline_kernels = MetalKernel::ALL.map(MetalKernel::entry_point).to_vec();
        pipeline_kernels.sort_unstable();
        pipeline_kernels.dedup();
        // Among the eagerly created pipelines only `days_round` has two builds.
        assert_eq!(pipeline_kernels.len() + 1, MetalKernel::ALL.len());
        assert_eq!(source_kernels, pipeline_kernels);
        let specialized = MetalKernel::ALL
            .into_iter()
            .filter_map(|kernel| {
                kernel
                    .mechanisms_constant()
                    .map(|constant| (kernel.entry_point(), constant))
            })
            .collect::<Vec<_>>();
        assert_eq!(specialized, [("days_round", false), ("days_round", true)]);
        let labels = MetalKernel::ALL
            .map(MetalKernel::label)
            .into_iter()
            .collect::<BTreeSet<_>>();
        assert_eq!(labels.len(), MetalKernel::ALL.len());
    }

    #[test]
    fn every_pipeline_is_checked_against_its_dispatch_width() {
        let round_threads = 96;
        for (attempt, geometry) in ATTEMPT_DISPATCHES {
            assert_eq!(
                attempt
                    .metal_kernel()
                    .threadgroup_width()
                    .threads(Some(round_threads)),
                Some(geometry.threads_per_threadgroup(round_threads)),
                "{attempt:?} is dispatched with a width its limit check does not use",
            );
        }
        let dispatched = [RoundKernel::Plain, RoundKernel::Mechanisms]
            .into_iter()
            .flat_map(|round_kernel| {
                ATTEMPT_DISPATCHES
                    .iter()
                    .map(move |(attempt, _)| attempt.metal_kernel_for(round_kernel).label())
            })
            .chain([MetalKernel::CompactGather.label()])
            .collect::<BTreeSet<_>>();
        let created = MetalKernel::ALL
            .map(MetalKernel::label)
            .into_iter()
            .collect::<BTreeSet<_>>();
        assert_eq!(dispatched, created);
        // A run dispatches exactly one `days_round` build, and its limits are the ones checked.
        for round_kernel in [RoundKernel::Plain, RoundKernel::Mechanisms] {
            let rounds = ATTEMPT_DISPATCHES
                .iter()
                .map(|(attempt, _)| attempt.metal_kernel_for(round_kernel))
                .filter(|kernel| kernel.mechanisms_constant().is_some())
                .collect::<Vec<_>>();
            assert_eq!(rounds.len(), 1, "{round_kernel:?}");
            assert!(rounds[0].dispatched_by(round_kernel));
            assert_eq!(
                rounds[0].mechanisms_constant(),
                Some(round_kernel == RoundKernel::Mechanisms)
            );
        }

        for kernel in MetalKernel::ALL {
            let name = kernel.entry_point();
            let width = kernel.threadgroup_width();
            let threads = width
                .threads(Some(round_threads))
                .expect("a run knows every width");
            let fits = PipelineLimits {
                max_total_threads: threads,
                static_threadgroup_memory: 32_768,
                device_threadgroup_memory: 32_768,
            };
            assert_eq!(kernel.check_limits(fits, None), Ok(()));
            assert_eq!(kernel.check_limits(fits, Some(round_threads)), Ok(()));

            let narrow = PipelineLimits {
                max_total_threads: threads - 1,
                ..fits
            };
            let error = kernel
                .check_limits(narrow, Some(round_threads))
                .expect_err("a pipeline narrower than its dispatch must be rejected");
            assert!(error.to_string().contains(name), "{error}");
            // Fixed widths are rejected when the pipeline is created.
            assert_eq!(
                kernel.check_limits(narrow, None).is_err(),
                width.threads(None).is_some(),
                "{name}",
            );

            let small_memory = PipelineLimits {
                device_threadgroup_memory: 32_767,
                ..fits
            };
            let error = kernel
                .check_limits(small_memory, None)
                .expect_err("threadgroup memory beyond the device limit must be rejected");
            assert!(
                matches!(&error, MetalError::Unavailable(message) if message.contains(name)),
                "{error}",
            );
        }
    }

    /// Inline the packet-kind decoder to avoid one call per record, as in CUDA's
    /// `readback_event_decode_is_force_inlined` check in `cuda.rs`.
    #[test]
    fn readback_packet_kind_decode_is_force_inlined() {
        assert!(
            include_str!("metal.rs")
                .contains("#[inline(always)]\nfn decode_packet_kind(value: u64, metadata: &[u64])"),
            "`decode_packet_kind` must be #[inline(always)]"
        );
    }

    #[test]
    fn apple_m1_limits_accept_the_default_round_width() {
        // maxTotalThreadsPerThreadgroup and staticThreadgroupMemoryLength per pipeline, measured on
        // an Apple M1 Max (32 KiB of threadgroup memory).
        let measured = [
            (MetalKernel::HorizonSweep, 1_024, 12_288),
            (MetalKernel::Horizon, 1_024, 12_288),
            (MetalKernel::RoundReset, 1_024, 8_192),
            (MetalKernel::RoundPrepare, 1_024, 8_208),
            (MetalKernel::Round, 384, 0),
            (MetalKernel::ControlSweep, 1_024, 12_288),
            (MetalKernel::Control, 1_024, 12_288),
            // The heap exchange prefix uses 8 KiB for `sums` and 4 KiB for `exceeded`.
            (MetalKernel::ExchangePrefix, 1_024, 12_288),
            (MetalKernel::ExchangeScatter, 1_024, 0),
            (MetalKernel::ExchangeMerge, 832, 0),
            (MetalKernel::FinalizeSweep, 1_024, 12_288),
            (MetalKernel::Finalize, 1_024, 12_288),
            (MetalKernel::CompactGather, 1_024, 0),
        ];
        // These M1 Max measurements cover only the plain `days_round` variant.
        // Metal refuses Apple7-only GPUs by default, before compiling either variant.
        assert_eq!(
            measured.map(|(kernel, _, _)| kernel)[..],
            MetalKernel::ALL[..MetalKernel::ALL.len() - 1]
        );
        assert_eq!(MetalKernel::ALL.last(), Some(&MetalKernel::RoundMechanisms));
        let check_all = |device_threadgroup_memory, round_threads| {
            measured.into_iter().try_for_each(
                |(kernel, max_total_threads, static_threadgroup_memory)| {
                    kernel.check_limits(
                        PipelineLimits {
                            max_total_threads,
                            static_threadgroup_memory,
                            device_threadgroup_memory,
                        },
                        round_threads,
                    )
                },
            )
        };

        assert_eq!(check_all(32_768, None), Ok(()));
        assert_eq!(
            check_all(32_768, Some(DEFAULT_ROUND_THREADS_PER_THREADGROUP)),
            Ok(())
        );
        assert_eq!(check_all(32_768, Some(384)), Ok(()));
        let error = check_all(32_768, Some(512)).expect_err("days_round supports only 384");
        assert!(
            matches!(&error, MetalError::Validation(message) if message.contains("days_round pipeline")),
            "{error}",
        );
        // All listed pipelines fit in 16 KiB. The reset fits in 8 KiB, but the control
        // scans require 12 KiB.
        assert_eq!(check_all(16_384, None), Ok(()));
        let error = check_all(8_192, None).expect_err("the control scans need 12 KiB");
        assert!(
            matches!(
                &error,
                MetalError::Unavailable(message) if message.contains("days_horizon_sweep")
            ),
            "{error}",
        );
    }

    #[test]
    fn apple7_only_gpus_are_refused_before_compilation() {
        use GpuFamilyVerdict::{Refuse, Run, RunKnownWrong};

        // (supports Apple7, supports Apple8) for: a non-Apple GPU, Apple7 (M1), Apple8 (M2), and
        // Apple9 or Apple10 (M3 and later), which also answer yes for every older family.
        let non_apple = (false, false);
        let apple7 = (true, false);
        let apple8_or_newer = (true, true);
        for allow in [false, true] {
            assert_eq!(GpuFamilyVerdict::of(non_apple.0, non_apple.1, allow), Run);
            assert_eq!(
                GpuFamilyVerdict::of(apple8_or_newer.0, apple8_or_newer.1, allow),
                Run
            );
        }
        assert_eq!(GpuFamilyVerdict::of(apple7.0, apple7.1, false), Refuse);
        assert_eq!(
            GpuFamilyVerdict::of(apple7.0, apple7.1, true),
            RunKnownWrong
        );

        assert_eq!(gpu_family_outcome(Run, "Apple M5 Max"), Ok(()));
        assert_eq!(gpu_family_outcome(RunKnownWrong, "Apple M1 Max"), Ok(()));
        let error = gpu_family_outcome(Refuse, "Apple M1 Max")
            .expect_err("an Apple7-family GPU must be refused");
        let MetalError::Unavailable(message) = &error else {
            panic!("expected Unavailable, got {error:?}");
        };
        for expected in [
            "Apple M1 Max",
            "Apple7",
            "produces incorrect code for the Days kernels",
            "--engine scalar",
            "--engine cpu",
        ] {
            assert!(message.contains(expected), "{message}");
        }
    }

    /// The host partition codec and the device channel ring must encode identical words
    /// for the same event. Device readback must recover the original event and packet.
    #[test]
    fn the_host_channel_codec_is_the_device_channel_record() {
        use crate::device_event_record::{
            StoredEventClass, decode_event_record, encode_event_record,
        };
        use crate::partition::codec::tests::{arrival, every_packet_kind};
        use crate::partition::codec::{CHANNEL_RECORD_WORDS, encode_channel_record};
        for (seq, packet) in every_packet_kind().into_iter().enumerate() {
            let event = arrival(packet, 9, seq as u64);
            let device = encode_event_record(
                super::event_record(event, Some(packet)),
                StoredEventClass::Channel,
            );
            let host = encode_channel_record(event, packet).expect("encodes");
            assert_eq!(device.words[..device.len], host[..], "{packet:?}");
            assert_eq!(device.len, CHANNEL_RECORD_WORDS);
            let decoded = super::decode_event(&decode_event_record(
                &host,
                StoredEventClass::Channel,
                event.target.0,
                None,
                None,
            ))
            .expect("the device decodes the host record");
            assert_eq!(decoded, (event, Some(packet)), "{packet:?}");
        }
    }

    #[test]
    fn stage_event_bound_updates_round_and_dispatch_limits_without_growing_planes() {
        let build = |image: &crate::SimulationImage, config, mode| {
            super::MetalPlan::new_with_entity_capacity_floors(
                image,
                None,
                config,
                mode,
                &mut Default::default(),
                &mut Default::default(),
            )
            .unwrap()
        };
        let local = crate::stage_sizing::tests::local_request_reply_image();
        crate::validate(&local, crate::Backend::Metal).expect("valid local notify image");

        // E = 2 (1 initial event + 1), D = 4 (1 scheduled notify + 1 blocked compute + 1 blocked notify).
        // R = min(time_bound, E + D + 2) = 8; dispatch = 8 + ceil(6 / 4096) = 9.
        let summary = build(
            &local,
            MetalConfig::default(),
            crate::ObservationMode::Summary,
        );
        assert_eq!(summary.round_capacity, 8);
        assert_eq!(summary.dispatch_capacity, 9);
        assert_eq!(summary.params[13], 8);

        // Explicit max_rounds override is preserved and changes zero plane words.
        let explicit = build(
            &local,
            MetalConfig {
                max_rounds: Some(2),
                ..MetalConfig::default()
            },
            crate::ObservationMode::Summary,
        );
        assert_eq!(explicit.round_capacity, 2);
        assert_eq!(explicit.dispatch_capacity, 3);
        assert_eq!(explicit.params[13], 2);
        assert_eq!(summary.plane_words(), explicit.plane_words());
        assert_eq!(summary.tcp_state.len(), explicit.tcp_state.len());

        // Full observation parameter stays on E = 2 (not E + D = 6).
        let full = build(&local, MetalConfig::default(), crate::ObservationMode::Full);
        assert_eq!(full.round_capacity, 8);
        assert_eq!(full.params[5], 2);

        // Small LP transition budget covers continuations via ceil((E + D) / budget).
        let small_budget = build(
            &local,
            MetalConfig {
                max_transitions_per_lp_per_round: 1,
                ..MetalConfig::default()
            },
            crate::ObservationMode::Summary,
        );
        assert_eq!(small_budget.round_capacity, 8);
        assert_eq!(small_budget.dispatch_capacity, 8 + 6);
        assert_eq!(summary.plane_words(), small_budget.plane_words());
        assert_eq!(summary.tcp_state.len(), small_budget.tcp_state.len());

        // No-channel compute chain preserves R = 2 and covers continuations via E + D.
        let no_channel = crate::stage_sizing::tests::no_channel_compute_chain_image(5);
        crate::validate(&no_channel, crate::Backend::Metal).expect("valid no-channel image");
        let no_channel_plan = build(
            &no_channel,
            MetalConfig {
                max_transitions_per_lp_per_round: 1,
                ..MetalConfig::default()
            },
            crate::ObservationMode::Summary,
        );
        assert_eq!(no_channel_plan.round_capacity, 2);
        assert_eq!(no_channel_plan.dispatch_capacity, 2 + 7);

        // No-event image preserves R = 1.
        let mut no_events = no_channel;
        no_events.initial_events.clear();
        no_events.initial_packets.clear();
        for generator in &mut no_events.host_states[0].generators {
            generator.next_emission.status = crate::GeneratorStatus::Finished;
        }
        let no_event_plan = build(
            &no_events,
            MetalConfig::default(),
            crate::ObservationMode::Summary,
        );
        assert_eq!(no_event_plan.round_capacity, 1);

        // Routed TCP execution allowance grows round/dispatch limits with horizon while keeping
        // Full observation_capacity (E) and device plane sizes unchanged.
        let tcp = crate::stage_sizing::tests::routed_tcp_image();
        crate::validate(&tcp, crate::Backend::Metal).expect("valid routed TCP image");
        let tcp_short = super::MetalPlan::new_with_entity_capacity_floors(
            &tcp,
            Some(10_000),
            MetalConfig::default(),
            crate::ObservationMode::Full,
            &mut Default::default(),
            &mut Default::default(),
        )
        .unwrap();
        let tcp_long = super::MetalPlan::new_with_entity_capacity_floors(
            &tcp,
            None,
            MetalConfig::default(),
            crate::ObservationMode::Full,
            &mut Default::default(),
            &mut Default::default(),
        )
        .unwrap();
        // Finite E = 1 initial + 1 + 18 packets * (1 + 3*1) = 74; Full observation stays on E.
        assert_eq!(tcp_short.params[5], 74);
        assert_eq!(tcp_long.params[5], 74);
        assert!(tcp_long.round_capacity > 1_000_000);
        assert!(tcp_long.dispatch_capacity > tcp_short.dispatch_capacity);
        assert_eq!(tcp_short.plane_words(), tcp_long.plane_words());
        assert_eq!(tcp_short.tcp_state.len(), tcp_long.tcp_state.len());

        // One event at the inclusive endpoint still yields three rounds
        // of capacity, including a terminal reply at the largest stop time.
        for endpoint in [
            crate::partition::frame::tests::late_request_reply(crate::Backend::Metal, 0),
            crate::partition::frame::tests::terminal_reply_at_max(),
        ] {
            crate::validate(&endpoint, crate::Backend::Metal).unwrap();
            let plan = build(
                &endpoint,
                MetalConfig::default(),
                crate::ObservationMode::Summary,
            );
            assert_eq!(plan.round_capacity, 3);
        }

        // Finished TCP sender with an explicit round cap contributes zero TCP allowance.
        let mut finished_tcp = tcp;
        finished_tcp.host_states[0].generators[0]
            .next_emission
            .status = crate::GeneratorStatus::Finished;
        finished_tcp.initial_events.clear();
        finished_tcp.initial_packets.clear();
        let finished_plan = build(
            &finished_tcp,
            MetalConfig {
                max_rounds: Some(2),
                ..MetalConfig::default()
            },
            crate::ObservationMode::Summary,
        );
        assert_eq!(finished_plan.round_capacity, 2);
        assert_eq!(finished_plan.dispatch_capacity, 3);
    }

    #[test]
    fn unused_ring_words_do_not_affect_heap_or_stream_results() {
        use objc2_metal::MTLBuffer;
        use std::num::NonZeroUsize;

        let image = crate::stage_sizing::tests::routed_tcp_image();
        let executor = super::MetalExecutor::new().unwrap();
        let direct = &executor.direct;
        let mode = crate::ObservationMode::Full;
        let cut = Some(100_000);
        let mut scalar = crate::run_scalar_with_observations(&image, cut, mode).unwrap();
        scalar.diagnostics = None;
        let expected = crate::state_digest(&scalar, NonZeroUsize::MIN);
        assert!(scalar.summary.received_packets > 0);
        for streams_enabled in [false, true] {
            let config = MetalConfig {
                streams_enabled,
                ..MetalConfig::default()
            };
            let [zero, poisoned] = [0, 0xa5].map(|byte| {
                let mut floors = Default::default();
                let plan = super::MetalPlan::new_with_entity_capacity_floors(
                    &image,
                    cut,
                    config,
                    mode,
                    &mut floors,
                    &mut Default::default(),
                )
                .unwrap();
                // Every slot in both rings is spare in this starting image.
                assert!(plan.queue_records.len() > 1);
                assert!(!streams_enabled || plan.stream_records.len() > 1);
                assert!(
                    plan.queue_meta
                        .chunks_exact(super::QUEUE_META_WORDS)
                        .all(|q| q[3] == 0)
                );
                let meta =
                    &plan.stream_state[..plan.stream_layout.stream_count * super::ARENA_META_WORDS];
                assert!(
                    meta.chunks_exact(super::ARENA_META_WORDS)
                        .all(|s| s[3] == 0)
                );
                let buffers = super::MetalBuffers::new(&direct.device, plan).unwrap();
                let _guard = super::metal_device_execution_guard();
                for plane in [10, 26] {
                    let ring = &buffers.planes[plane];
                    // No GPU work has been submitted for these fresh shared buffers.
                    unsafe {
                        std::ptr::write_bytes(
                            ring.raw.contents().cast::<u64>().as_ptr(),
                            byte,
                            ring.words,
                        );
                    }
                }
                let timing = direct
                    .run(
                        &buffers,
                        config,
                        super::selected_round_kernel(&image, config),
                        &mut None,
                        &mut None,
                        #[cfg(feature = "viz")]
                        (),
                    )
                    .unwrap();
                buffers
                    .finish(
                        direct,
                        &mut crate::RunImage::from(&image),
                        mode,
                        timing,
                        &floors,
                    )
                    .map_err(|failure| failure.error)
                    .unwrap()
                    .result
            });
            assert_eq!(crate::state_digest(&zero, NonZeroUsize::MIN), expected);
            assert_eq!(crate::state_digest(&poisoned, NonZeroUsize::MIN), expected);
            assert_eq!(zero, scalar);
            assert_eq!(zero, poisoned);
        }
    }

    #[test]
    fn direct_metal_stops_submitting_waves_at_explicit_round_limit() {
        let executor = super::MetalExecutor::new().expect("Metal executor");
        let run_direct = |image: &crate::SimulationImage,
                          horizon_ns: Option<u64>,
                          max_rounds: usize,
                          lp_budget: usize| {
            let config = MetalConfig {
                max_rounds: Some(max_rounds),
                max_transitions_per_lp_per_round: lp_budget,
                ..MetalConfig::default()
            };
            let round_kernel = super::selected_round_kernel(image, config);
            let mut channel_floors = Default::default();
            let mut tcp_floors = Default::default();
            let plan = super::MetalPlan::new_with_entity_capacity_floors(
                image,
                horizon_ns,
                config,
                crate::ObservationMode::Summary,
                &mut channel_floors,
                &mut tcp_floors,
            )
            .unwrap();
            let buffers = super::MetalBuffers::new(&executor.direct.device, plan).unwrap();
            let _guard = super::metal_device_execution_guard();
            let timing = executor
                .direct
                .run(
                    &buffers,
                    config,
                    round_kernel,
                    &mut None,
                    &mut None,
                    #[cfg(feature = "viz")]
                    (),
                )
                .unwrap();
            let counts = (
                timing.wave_boundary_syncs,
                timing.mid_round_wave_boundary_syncs,
                timing.encoded_attempts,
            );
            let mut run_image = crate::RunImage::from(image);
            let failure = buffers
                .finish(
                    &executor.direct,
                    &mut run_image,
                    crate::ObservationMode::Summary,
                    timing,
                    &channel_floors,
                )
                .expect_err("explicit max_rounds must fail");
            (counts, failure.error)
        };

        let tcp = crate::stage_sizing::tests::routed_tcp_image();
        crate::validate(&tcp, crate::Backend::Metal).expect("valid routed TCP image");
        // Assert bounded wave counts on the short horizons before running the full 10,000 s
        // horizon so any regression fails promptly instead of launching hundreds of millions of
        // idle waves.
        for horizon_ns in [100_000_u64, 1_000_000, 10_000_000] {
            let ((waves, _, attempts), error) = run_direct(&tcp, Some(horizon_ns), 2, 4_096);
            assert_eq!(
                error,
                MetalError::RoundLimitExceeded { capacity: 2 },
                "horizon={horizon_ns}"
            );
            assert_eq!(
                waves, 1,
                "explicit max_rounds=2 at horizon {horizon_ns} ns submitted {waves} waves ({attempts} attempts)"
            );
            assert!(attempts <= 64);
        }
        let ((waves, _, attempts), error) = run_direct(&tcp, None, 2, 4_096);
        assert_eq!(error, MetalError::RoundLimitExceeded { capacity: 2 });
        assert_eq!(
            waves, 1,
            "full-horizon max_rounds=2 submitted {waves} waves ({attempts} attempts)"
        );
        assert!(attempts <= 64);

        let cont = crate::stage_sizing::tests::no_channel_compute_chain_image(70);
        crate::validate(&cont, crate::Backend::Metal).expect("valid continuation chain");
        let ((waves, mid_round_syncs, attempts), error) = run_direct(&cont, None, 1, 1);
        assert_eq!(error, MetalError::RoundLimitExceeded { capacity: 1 });
        assert_eq!(waves, 2);
        assert_eq!(mid_round_syncs, 1);
        assert!(attempts <= 128);
    }

    #[test]
    fn decode_packet_kind_round_trips_credit_return() {
        let header = crate::CreditReturnHeader {
            controlled_link: crate::LinkId(17),
            credits: 4,
        };
        let kind = crate::PacketKind::CreditReturn(header);
        let packet = crate::PacketDescriptor {
            id: crate::PayloadId(0),
            flow: crate::FlowId(0),
            size_bytes: crate::CREDIT_RETURN_FRAME_BYTES,
            ecn_marked: false,
            kind,
        };
        let word = super::encode_packet_kind_word(packet);
        let mut meta = [0_u64; 3];
        super::encode_packet_metadata(kind, &mut meta);
        assert_eq!(meta, [17, 4, 0]);
        assert_eq!(super::decode_packet_kind(word, &meta).unwrap(), kind);
        assert!(super::decode_packet_kind(word, &[17, 0, 0]).is_err());
        assert!(super::decode_packet_kind(word, &[17, 4, 1]).is_err());
    }

    #[test]
    fn metal_plan_packs_credit_region_and_refuses_plain_kernel() {
        let image = crate::device_credit::tests::sample_credit_image();
        let mut channel_floors = crate::device_capacity::ChannelCapacityFloors::default();
        let mut tcp_floors = crate::device_capacity::TcpCapacityFloors::default();
        let plan = super::MetalPlan::new_with_entity_capacity_floors(
            &image,
            None,
            MetalConfig::default(),
            crate::ObservationMode::Summary,
            &mut channel_floors,
            &mut tcp_floors,
        )
        .expect("MetalPlan builds for credited image");
        let raw_param = plan.params[super::PARAM_PFC_OFFSET];
        assert_eq!(crate::device_credit::pfc_region_offset(raw_param), None);
        let region = crate::device_credit::credit_region_offset(raw_param)
            .expect("credit region tagged on PARAM_PFC_OFFSET");
        assert!(matches!(
            plan.refuse_plain_round_kernel(),
            Err(MetalError::MechanismsKernelRequired { .. })
        ));
        assert_eq!(
            crate::device_mechanism::RoundKernel::for_image(&image),
            crate::device_mechanism::RoundKernel::Mechanisms
        );

        let mut restored_host = image.host_states[0].clone();
        restored_host.credit_state_mut().unwrap().available_credits = 0;
        crate::device_credit::restore_host_credit(
            &plan.scheduler_state,
            region,
            0,
            &mut restored_host,
        )
        .expect("restore host credit from plan");
        assert_eq!(restored_host.credit_state().unwrap().available_credits, 5);

        let mut restored_sw = image.switch_states[0].queues[0].clone();
        restored_sw.credit_state_mut().unwrap().ingresses[0].occupancy_units = 0;
        crate::device_credit::restore_credit_queue(
            &plan.scheduler_state,
            region,
            1,
            &mut restored_sw,
        )
        .expect("restore switch credit from plan");
        assert_eq!(
            restored_sw.credit_state().unwrap().ingresses[0].occupancy_units,
            2
        );
    }
}

#[cfg(feature = "viz")]
pub(crate) mod viz;
