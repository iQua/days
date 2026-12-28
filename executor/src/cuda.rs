//! Correctness-first production CUDA executor.
//!
//! The backend keeps the safe-horizon round loop resident in explicit CUDA device buffers. One
//! fixed attempt DAG (at most ten kernels) is captured as a CUDA Graph and replayed in bounded
//! waves. Deterministic reductions publish each exact exclusive horizon and compact active LPs; one
//! CUDA lane owns each active LP transition drain; on the streams path that lane writes each remote
//! event straight into its consumer's channel ring at a slot fixed by a round-start snapshot, and
//! the merge publishes the round's records. The host reads the control plane at graph-wave
//! boundaries and gathers live records after screening the attempt for errors. Integrated devices
//! that support both managed memory and concurrent managed access use managed allocations.
//! Other devices use explicit allocations and uploads. No atomics affect simulation results.

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::error::Error;
use std::fmt;
use std::ops::{Bound, RangeBounds};
use std::sync::{Arc, Mutex, MutexGuard, OnceLock};
use std::time::{Duration, Instant};
#[cfg(feature = "cuda-test-hooks")]
use std::{
    cell::Cell,
    sync::atomic::{AtomicUsize, Ordering},
};

use cudarc::driver::{
    CudaContext, CudaFunction, CudaGraph, CudaModule, CudaSlice, CudaStream, DevicePtr,
    DeviceSlice, LaunchArgs, LaunchConfig, PushKernelArg, SyncOnDrop, UnifiedSlice, sys,
};
use cudarc::nvrtc::Ptx;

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

/// CUDA execution and exchange for partitioned runs.
pub(crate) mod partitioned;
#[cfg(feature = "cuda-test-hooks")]
pub use partitioned::hooks::{
    imported_channels_on_device_for_testing, pack_frame_on_device_for_testing,
};
pub use partitioned::{CudaDevicePlan, cuda_device_plans};

const LANES: usize = 1_024;
// On a successful attempt LP error-arena storage is unused and carries this cumulative metric.
const LP_SAME_TIME_CONTINUATIONS: usize = 3;
use crate::tcp_ledger_ring::{
    LEDGER_META_HEAD, LEDGER_META_HIGH_WATER, TCP_LEDGER_META_WORDS, TCP_LEDGER_RECORD_WORDS,
    ledger_high_water_vector,
};

/// One failed device attempt, carrying the retry-sizing evidence the failure produced.
///
/// A TCP segment-ledger capacity fault attaches the per-flow occupancy high-water vector read back
/// from the same plane the fault aborted on. Channel faults observed by other LPs can share the retry.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct AttemptFailure {
    error: CudaError,
    ledger_high_water: Option<Vec<u32>>,
    pub(crate) channel_faults: crate::device_capacity::ChannelFaults,
}

impl From<CudaError> for AttemptFailure {
    fn from(error: CudaError) -> Self {
        Self {
            error,
            ledger_high_water: None,
            channel_faults: Default::default(),
        }
    }
}
const DEFAULT_TRANSITIONS_PER_DISPATCH: usize = 4_096;
const ROUND_LPS_PER_WARP: usize = include!("cuda_round_lps_per_warp.inc");
/// A round puts more LPs into a warp only when it would need more warps, as in `cuda_kernels.cu`.
const ROUND_WARPS: usize = 512;
const DEFAULT_ATTEMPTS_PER_GRAPH_WAVE: usize = 64;
const MAX_ATTEMPTS_PER_GRAPH_WAVE: usize = 16_384;
const NONE: u64 = u64::MAX;
/// Absolute word offsets for per-flow receiver rows and ledger metadata in `tcp_state`.
const PARAM_RECEIVER_OFFSET: usize = 28;
const PARAM_LEDGER_META_OFFSET: usize = 29;
/// Offset in `scheduler_state` for PFC or credit flow control. A credit offset has bit 63 set.
/// `NONE` means neither region is present.
const PARAM_PFC_OFFSET: usize = 31;
/// RoCE receiver offset in `tcp_state`, or `NONE` without queue-pair receivers.
const PARAM_ROCE_OFFSET: usize = 32;
/// Stage offset in `tcp_state`, or `NONE` without stages.
const PARAM_STAGE_OFFSET: usize = 33;
/// Test-only offset of the merge audit in `stream_state`.
#[cfg(feature = "cuda-test-hooks")]
const PARAM_MERGE_AUDIT_OFFSET: usize = 35;
/// Per-packet spraying offset in `tcp_state`, or `NONE` on static images (follows hook slots).
const PARAM_SPRAY_OFFSET: usize = 36;
/// HPCC region offset in `tcp_state`. It shares the spray word, because no image has both; a
/// partition's flow directory starts at the next word.
const PARAM_HPCC_OFFSET: usize = PARAM_SPRAY_OFFSET;
const PACKET_ECN_FLAG: u64 = 1_u64 << 63;
const PACKET_KIND_MASK: u64 =
    !(PACKET_ECN_FLAG | crate::device_spray::PK_SPRAY_VALID | crate::device_spray::PK_SPRAY_MASK);

const CONTROL_ERROR: usize = 0;
const CONTROL_ERROR_ARENA: usize = 1;
const CONTROL_ERROR_NODE: usize = 2;
const CONTROL_ERROR_CAPACITY: usize = 3;
const CONTROL_ERROR_DEMAND: usize = 19;
/// The kernels store a semantic fault as `ERROR_SEMANTIC + code` in the error word.
const ERROR_SEMANTIC: u64 = 3;
/// Semantic code 42 (raw word 45): the exchange-prefix channel-order diagnostic, whose identity
/// slot carries a channel stream index, and the TCP ledger sequence overflow, which records no
/// identity. Neither names an LP.
const ERROR_CHANNEL_ORDER: u64 = ERROR_SEMANTIC + 42;
const CONTROL_DONE: usize = 4;
const CONTROL_RUN_END_LO: usize = 7;
const CONTROL_RUN_END_HI: usize = 8;
const CONTROL_ROUNDS: usize = 9;
const CONTROL_FRONTIER: usize = 16;
const CONTROL_CONTINUATION: usize = 17;
const CONTROL_RELAUNCHES: usize = 18;
const CONTROL_WORDS: usize = 20;

/// The compute capabilities `build.rs` compiles every module for. A fat binary holds machine code
/// only, so a device of another capability cannot run it.
const KERNEL_TARGETS: [(i32, i32); 4] = [(8, 6), (8, 9), (9, 0), (12, 1)];

/// [`KERNEL_TARGETS`] as `nvcc` names them, for messages.
fn kernel_target_names() -> String {
    KERNEL_TARGETS
        .map(|(major, minor)| format!("sm_{major}{minor}"))
        .join(", ")
}

/// One lazily initialized context and stream per device ordinal. Each run owns its module.
///
/// The map lock only fetches or inserts a device's slot; initialization runs outside it, once per
/// device, so a slow or failing device never blocks another device's first use. A failed
/// initialization is cached like a successful one: the ordinal stays unavailable for the process.
type CudaDeviceSlot = Arc<OnceLock<Result<Arc<DirectCuda>, String>>>;
static CUDA_DEVICES: Mutex<BTreeMap<usize, CudaDeviceSlot>> = Mutex::new(BTreeMap::new());

/// Returns the shared handle for one device ordinal, initializing it on first use.
fn direct_cuda(device_index: usize) -> Result<Arc<DirectCuda>, CudaError> {
    // The host-only `cuda-planner-test` build embeds empty files instead of kernels, and the
    // driver crashes when it loads one.
    if RoundModule::fatbin(RoundKernel::Plain, false, false, false, false, false).is_empty() {
        return Err(CudaError::Unavailable(
            "this build has no CUDA kernels; build without `cuda-planner-test`".to_owned(),
        ));
    }
    let slot = {
        let mut devices = CUDA_DEVICES
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        Arc::clone(devices.entry(device_index).or_default())
    };
    slot.get_or_init(|| {
        DirectCuda::new(device_index)
            .map(Arc::new)
            .map_err(|error| error.to_string())
    })
    .as_ref()
    .map(Arc::clone)
    .map_err(|error| CudaError::Unavailable(error.clone()))
}

/// Number of CUDA devices the driver reports.
pub fn cuda_device_count() -> Result<usize, CudaError> {
    let count =
        CudaContext::device_count().map_err(|error| driver_error("CUDA device count", error))?;
    usize::try_from(count)
        .map_err(|_| CudaError::Unavailable(format!("driver reported {count} CUDA devices")))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum CudaProvisioning {
    Device,
    Managed,
}

fn select_cuda_provisioning(
    integrated: bool,
    managed_memory: bool,
    concurrent_managed_access: bool,
) -> CudaProvisioning {
    if integrated && managed_memory && concurrent_managed_access {
        CudaProvisioning::Managed
    } else {
        CudaProvisioning::Device
    }
}

/// Minimum space reserved for system use on a managed device.
const MANAGED_MEMORY_RESERVE_FLOOR_BYTES: usize = 8 << 30;

/// Reserve the larger of 8 GiB and a sixteenth of total memory for the operating system
/// and driver. The run's own host allocations are accounted for separately.
fn managed_memory_reserve(total: usize) -> usize {
    MANAGED_MEMORY_RESERVE_FLOOR_BYTES.max(total / 16)
}

/// Limits the bytes a plan may allocate on the device. [`CudaConfig::max_device_bytes`] can
/// only lower the limit.
///
/// Explicit allocations use the free memory reported by `cuMemGetInfo`. With managed memory,
/// that figure can exclude reclaimable host page cache. Use total memory less the system
/// reserve and `host_bytes` because the host and device share physical memory. A caller
/// that queries the limit before sizing the host planes can subtract the host estimate
/// during planning.
///
/// Admission cannot guarantee that memory will still be available when allocation starts.
fn plan_memory_limit(
    provisioning: CudaProvisioning,
    free: usize,
    total: usize,
    configured: Option<usize>,
    host_bytes: usize,
) -> usize {
    let device = match provisioning {
        CudaProvisioning::Device => free,
        CudaProvisioning::Managed => total
            .saturating_sub(managed_memory_reserve(total))
            .saturating_sub(host_bytes),
    };
    configured.map_or(device, |configured| configured.min(device))
}

/// The host and switch states of `image` for a readback that decodes the owned LPs only. Every
/// host keeps its state slot, but a host the plan does not own has empty tables: they hold one
/// entry per flow, so each card of a run would otherwise clone the whole workload.
fn clone_owned_states(
    image: &SimulationImage,
    owned: &impl Fn(usize) -> bool,
) -> (Vec<crate::HostState>, Vec<crate::SwitchState>) {
    let mut owned_hosts = vec![false; image.host_states.len()];
    for node in image.nodes.iter().filter(|n| n.kind == NodeKind::Host) {
        owned_hosts[node.state_slot as usize] = owned(node.id.0 as usize);
    }
    let hosts = image
        .host_states
        .iter()
        .zip(owned_hosts)
        .map(|(state, owned)| match owned {
            true => state.clone(),
            false => crate::HostState {
                egress_link: state.egress_link,
                queue: Default::default(),
                in_service: None,
                tx_ready_pending: false,
                generators: Vec::new(),
                stages: Vec::new(),
                tcp_receivers: Default::default(),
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
        })
        .collect();
    (hosts, image.switch_states.clone())
}

/// Estimates the host memory that shares the managed device's budget. Count the image plus
/// the larger of the host planes needed for upload and any copy of the host and switch states
/// needed for readback. Readback clones borrowed states and moves owned states. Table lengths
/// and element sizes make the estimate independent of allocator state. It is not a strict lower
/// bound, because the host planes include the queue plane even when that plane has no host copy.
fn run_host_bytes(image: &SimulationImage, plan_host_bytes: usize, readback_clones: bool) -> usize {
    use std::mem::size_of;
    let states = image
        .host_states
        .iter()
        .map(|state| {
            size_of::<crate::HostState>()
                + state.queue.len() * size_of::<PayloadId>()
                + state.generators.len() * size_of::<crate::FlowGeneratorState>()
                + state.stages.len() * size_of::<Option<crate::CollectiveStage>>()
                + state.tcp_receivers.len() * size_of::<crate::TcpReceiverState>()
                + std::mem::size_of_val(state.dcqcn_receivers_slice())
                + state
                    .roce_receivers
                    .as_ref()
                    .map_or(0, |receivers| receivers.len())
                    * size_of::<crate::RoceReceiverState>()
                + state.swift_receivers.as_deref().map_or(0, |swift| {
                    swift.receivers.len() * size_of::<crate::SwiftReceiverState>()
                        + swift
                            .receivers
                            .iter()
                            .map(|r| r.ring.len() * size_of::<crate::SwiftRxReservation>())
                            .sum::<usize>()
                })
        })
        .chain(image.switch_states.iter().map(|state| {
            size_of::<crate::SwitchState>()
                + state
                    .queues
                    .iter()
                    .map(|queue| {
                        size_of::<crate::SwitchQueueState>()
                            + queue.queue.len() * size_of::<PayloadId>()
                    })
                    .sum::<usize>()
        }))
        .fold(0_usize, usize::saturating_add);
    let rest = image.nodes.len() * size_of::<crate::NodeDescriptor>()
        + image
            .flows
            .iter()
            .map(|flow| {
                size_of::<crate::FlowDescriptor>()
                    + (flow.route.len() + flow.reverse_route.len()) * size_of::<crate::LinkId>()
            })
            .fold(0_usize, usize::saturating_add)
        + image.initial_packets.len() * size_of::<PacketDescriptor>()
        + image.links.len() * size_of::<crate::LinkDescriptor>()
        + image.channels.len() * size_of::<crate::RemoteChannel>()
        + image.initial_events.len() * size_of::<Event>()
        + image.stage_joins.len() * size_of::<crate::FlowId>();
    let readback_copy = if readback_clones { states } else { 0 };
    states
        .saturating_add(rest)
        .saturating_add(plan_host_bytes.max(readback_copy))
}

#[cfg(feature = "cuda-test-hooks")]
std::thread_local! {
    static PANIC_AFTER_NEXT_EXECUTION: Cell<bool> = const { Cell::new(false) };
    /// Test-only: the steps of the CUDA runs on this thread, in order
    /// ([`take_cuda_run_steps_for_testing`]). Per thread, so parallel tests never share it.
    static RUN_STEPS: std::cell::RefCell<Vec<&'static str>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// Test-only: records one step of a CUDA run on this thread: `module_loaded`, `planned`,
/// `buffers_allocated`, `graph_captured`, `graph_launched` (once per attempt) or
/// `module_unloaded`. Empty in production builds.
fn record_run_step(step: &'static str) {
    #[cfg(feature = "cuda-test-hooks")]
    RUN_STEPS.with_borrow_mut(|steps| steps.push(step));
    let _ = step;
}

/// Test-only: the steps this thread's CUDA runs took since the last call, in order; clears them.
/// A run that loads its module, plans, uploads, captures and launches once, then ends, records
/// `module_loaded`, `planned`, `buffers_allocated`, `graph_captured`, `graph_launched`,
/// `module_unloaded`.
#[doc(hidden)]
#[cfg(feature = "cuda-test-hooks")]
pub fn take_cuda_run_steps_for_testing() -> Vec<&'static str> {
    RUN_STEPS.take()
}

/// Arms a one-shot panic after this thread's next successful CUDA graph execution.
///
/// This test hook fires while the device's execution guard is still held.
#[doc(hidden)]
#[cfg(feature = "cuda-test-hooks")]
pub fn panic_after_next_execution_for_testing() {
    PANIC_AFTER_NEXT_EXECUTION.set(true);
}

#[cfg(feature = "cuda-test-hooks")]
fn panic_after_execution_if_requested() {
    if PANIC_AFTER_NEXT_EXECUTION.replace(false) {
        panic!("injected panic after CUDA execution");
    }
}

/// Bounded device arena reported by a production CUDA capacity fault.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CudaArena {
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

impl fmt::Display for CudaArena {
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
/// Rejects an invalid compaction plan. Truncating a region to fit its source plane would
/// silently lose part of the simulation state during readback.
fn compaction_error(error: crate::device_compaction::CompactionError) -> AttemptFailure {
    CudaError::Validation(format!("device readback compaction refused: {error}")).into()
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

/// Builds a compaction plan for a class-homogeneous range of streams.
///
/// Stream metadata stores word offsets because the three stream classes have different physical
/// record widths. Entity indices in the returned plan are local to the supplied stream range.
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

/// Reads `N` bounded ranges from result planes with one synchronization.
///
/// Readback needs the contiguous TCP metadata regions and the ring metadata prefix of
/// `stream_state`. Validate each range with `device_compaction::metadata_region` first so
/// corrupt bounds yield an error before slicing either kind of storage.
fn bounded_plane_words<const N: usize>(
    stream: &std::sync::Arc<CudaStream>,
    ranges: [(&CudaBuffer, usize, usize, &'static str); N],
) -> Result<[Vec<u64>; N], AttemptFailure> {
    let mut regions = Vec::with_capacity(N);
    let mut readback_error = None;
    for (plane, start, len, region) in ranges {
        // Use the same bounds check as Metal so both backends refuse malformed extents alike.
        let range = metadata_region(plane.len(), start, len, region).map_err(compaction_error)?;
        match plane.result_words(range) {
            Ok(words) => regions.push(words),
            Err(error) => {
                readback_error = Some(driver_error(format!("{region} readback copy"), error));
                break;
            }
        }
    }
    stream
        .synchronize()
        .map_err(|error| driver_error("bounded metadata region readback synchronization", error))?;
    if let Some(error) = readback_error {
        return Err(error.into());
    }
    Ok(regions
        .try_into()
        .expect("one readback per requested bounded range"))
}

fn decode_device_error(control: &[u64]) -> CudaError {
    let identity = (control[CONTROL_ERROR_NODE] != NONE).then_some(control[CONTROL_ERROR_NODE]);
    let capacity = control[CONTROL_ERROR_CAPACITY] as usize;
    let demand = control[CONTROL_ERROR_DEMAND] as usize;
    match control[CONTROL_ERROR] {
        1 => {
            let arena = decode_arena(control[CONTROL_ERROR_ARENA]);
            let tcp = matches!(
                arena,
                CudaArena::TcpReceiverRanges | CudaArena::TcpSegmentLedger
            );
            let channel = arena == CudaArena::ChannelInbox;
            CudaError::CapacityExceeded {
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
        2 => CudaError::TransitionLimitExceeded {
            node: identity.map(NodeId).unwrap_or(NodeId(0)),
            capacity,
        },
        // The channel-order diagnostic shares the channel capacity identity slot, which carries
        // an immutable stream index rather than an LP after targeted retry plumbing.
        ERROR_CHANNEL_ORDER => CudaError::DeviceExecution {
            code: ERROR_CHANNEL_ORDER,
            node: None,
        },
        code => CudaError::DeviceExecution {
            code,
            node: identity.map(NodeId),
        },
    }
}

fn decode_arena(value: u64) -> CudaArena {
    match value {
        1 => CudaArena::Fel,
        2 => CudaArena::Queue,
        3 => CudaArena::Outbox,
        4 => CudaArena::Worklist,
        5 => CudaArena::ObservedPackets,
        6 => CudaArena::Departures,
        7 => CudaArena::Arrivals,
        8 => CudaArena::ChannelInbox,
        9 => CudaArena::ServiceStream,
        10 => CudaArena::GeneratorStream,
        11 => CudaArena::TcpReceiverRanges,
        12 => CudaArena::TcpSegmentLedger,
        13 => CudaArena::RemoteStaging,
        _ => CudaArena::Fel,
    }
}

fn read_record(storage: &[u64], slot: usize) -> &[u64] {
    let offset = slot * EVENT_WORDS;
    &storage[offset..offset + EVENT_WORDS]
}

fn read_packet(storage: &[u64], slot: usize) -> PacketDescriptor {
    let record = read_record(storage, slot);
    decode_packet_fields(&record[7..14]).expect("device packet records have validated kind codes")
}

/// Decodes one LP's queue out of the gathered queue records.
///
/// The gather resolves the ring rotation. Logical index `i` is at `destination(lp) + i`.
fn read_queue(plan: &CompactionPlan, lp: usize, records: &[u64]) -> Vec<PacketDescriptor> {
    let base = plan.destination(lp);
    (0..plan.count(lp))
        .map(|index| read_packet(records, base + index))
        .collect()
}

/// Decodes one 14-word event record read back from the device.
///
/// `CudaBuffers::finish` decodes each live record during readback. Force `decode_event`,
/// [`decode_packet_fields`] and [`decode_packet_kind`] inline to avoid repeated calls in
/// that loop even when the compiler's size heuristic would keep them separate.
#[inline(always)]
fn decode_event(record: &[u64]) -> Result<(Event, PacketDescriptor), CudaError> {
    let kind = decode_event_kind(record[5])?;
    let packet = decode_packet_fields(&record[7..14])?;
    Ok((decode_event_header(record, kind)?, packet))
}

fn decode_event_header(record: &[u64], kind: EventKind) -> Result<Event, CudaError> {
    Ok(Event {
        key: EventKey {
            time_ns: record[0],
            phase: u16::try_from(record[1]).map_err(|_| CudaError::DeviceExecution {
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

fn decode_key(words: &[u64]) -> Result<EventKey, CudaError> {
    Ok(EventKey {
        time_ns: words[0],
        phase: u16::try_from(words[1]).map_err(|_| CudaError::DeviceExecution {
            code: 91,
            node: None,
        })?,
        origin_node: NodeId(words[2]),
        origin_seq: words[3],
    })
}

fn decode_event_kind(value: u64) -> Result<EventKind, CudaError> {
    match value {
        0 => Ok(EventKind::PacketArrival),
        1 => Ok(EventKind::TxReady),
        2 => Ok(EventKind::TxComplete),
        3 => Ok(EventKind::RemoteArrival),
        4 => Ok(EventKind::RetransmissionTimeout),
        5 => Ok(EventKind::PacingTimer),
        _ => Err(CudaError::DeviceExecution {
            code: 92,
            node: None,
        }),
    }
}

/// Forced inline for the readback decode; see [`decode_event`].
#[inline(always)]
fn decode_packet_kind(value: u64, metadata: &[u64]) -> Result<PacketKind, CudaError> {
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
            .ok_or(CudaError::DeviceExecution {
                code: 93,
                node: None,
            }),
        9 => crate::device_mechanism::roce_ack_header_of_words(metadata)
            .map(PacketKind::RoceNack)
            .ok_or(CudaError::DeviceExecution {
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
            .ok_or(CudaError::DeviceExecution {
                code: 93,
                node: None,
            }),
        14 => crate::device_mechanism::roce_ack_header_of_words(metadata)
            .map(PacketKind::RoceSelectiveNack)
            .ok_or(CudaError::DeviceExecution {
                code: 93,
                node: None,
            }),
        15 => crate::device_mechanism::swift_data_header_of_words(metadata)
            .map(PacketKind::SwiftData)
            .ok_or(CudaError::DeviceExecution {
                code: 93,
                node: None,
            }),
        16 => crate::device_mechanism::swift_ack_header_of_words(metadata)
            .map(PacketKind::SwiftAck)
            .ok_or(CudaError::DeviceExecution {
                code: 93,
                node: None,
            }),
        17 => crate::device_mechanism::swift_ack_header_of_words(metadata)
            .map(PacketKind::SwiftNack)
            .ok_or(CudaError::DeviceExecution {
                code: 93,
                node: None,
            }),
        18 => crate::device_mechanism::swift_ack_header_of_words(metadata)
            .map(PacketKind::SwiftResourceNack)
            .ok_or(CudaError::DeviceExecution {
                code: 93,
                node: None,
            }),
        19 if metadata == [0, 0, 0] => Ok(PacketKind::SwiftPacingTimer),
        20 if metadata == [0, 0, 0] => Ok(PacketKind::SwiftDrainTimer),
        21 => crate::device_hpcc::hpcc_data_header_of_words(metadata)
            .map(PacketKind::HpccData)
            .ok_or(CudaError::DeviceExecution {
                code: 93,
                node: None,
            }),
        22 => crate::device_mechanism::roce_ack_header_of_words(metadata)
            .map(PacketKind::HpccAck)
            .ok_or(CudaError::DeviceExecution {
                code: 93,
                node: None,
            }),
        23 => crate::device_mechanism::roce_ack_header_of_words(metadata)
            .map(PacketKind::HpccNack)
            .ok_or(CudaError::DeviceExecution {
                code: 93,
                node: None,
            }),
        24 if metadata == [0, 0, 0] => Ok(PacketKind::HpccPacingTimer),
        _ => Err(CudaError::DeviceExecution {
            code: 93,
            node: None,
        }),
    }
}

fn decode_generator_status(value: u64) -> Result<GeneratorStatus, CudaError> {
    match value {
        0 => Ok(GeneratorStatus::Scheduled),
        1 => Ok(GeneratorStatus::Blocked),
        2 => Ok(GeneratorStatus::Finished),
        3 => Ok(GeneratorStatus::Stopped),
        _ => Err(CudaError::DeviceExecution {
            code: 94,
            node: None,
        }),
    }
}

fn decode_tcp_phase(value: u64) -> Result<TcpPhase, CudaError> {
    match value {
        0 => Ok(TcpPhase::SlowStart),
        1 => Ok(TcpPhase::CongestionAvoidance),
        2 => Ok(TcpPhase::FastRecovery),
        _ => Err(CudaError::DeviceExecution {
            code: 96,
            node: None,
        }),
    }
}

fn decode_control(words: &[u64]) -> Result<TcpCongestionControl, CudaError> {
    crate::device_mechanism::decode_tcp_control(words, decode_tcp_phase(words[4])?).ok_or(
        CudaError::DeviceExecution {
            code: 97,
            node: None,
        },
    )
}

fn decode_disposition(value: u64) -> Result<ArrivalDisposition, CudaError> {
    match value {
        0 => Ok(ArrivalDisposition::Admitted),
        1 => Ok(ArrivalDisposition::Dropped),
        2 => Ok(ArrivalDisposition::Delivered),
        3 => Ok(ArrivalDisposition::Feedback),
        _ => Err(CudaError::DeviceExecution {
            code: 95,
            node: None,
        }),
    }
}

fn decode_packet_words(words: &[u64]) -> Result<PacketDescriptor, CudaError> {
    decode_packet_fields(words)
}

/// Forced inline for the readback decode; see [`decode_event`].
#[inline(always)]
fn decode_packet_fields(words: &[u64]) -> Result<PacketDescriptor, CudaError> {
    Ok(PacketDescriptor {
        id: PayloadId(words[0]),
        flow: crate::FlowId(words[1]),
        size_bytes: words[2],
        ecn_marked: words[3] & PACKET_ECN_FLAG != 0,
        kind: decode_packet_kind(words[3], &words[4..7])?,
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

/// Production CUDA execution failure. No partial [`RunResult`] is returned.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CudaError {
    Validation(String),
    Unavailable(String),
    CapacityExceeded {
        arena: CudaArena,
        node: Option<NodeId>,
        flow: Option<FlowId>,
        stream: Option<usize>,
        capacity: usize,
        demand: usize,
    },
    RetryFailed {
        error: Box<CudaError>,
        capacity_retry_trace: Vec<CapacityRetryRecord<CudaArena>>,
    },
    TransitionLimitExceeded {
        node: NodeId,
        capacity: usize,
    },
    RoundLimitExceeded {
        capacity: usize,
    },
    /// The host rejected the plain kernel before uploading any buffers. The encoded plan
    /// requires a mechanism transition or could not be checked safely. This includes plans
    /// with a tagged credit region as well as those with PFC state.
    MechanismsKernelRequired {
        node: Option<NodeId>,
    },
    DeviceExecution {
        code: u64,
        node: Option<NodeId>,
    },
    /// The planner rejected the attempt before allocating device buffers. Its planes exceed
    /// the available budget or the caller's [`CudaConfig::max_device_bytes`] cap.
    DeviceMemoryExceeded {
        planned_bytes: usize,
        limit_bytes: usize,
    },
}

impl fmt::Display for CudaError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Validation(message) => write!(formatter, "invalid CUDA image: {message}"),
            Self::Unavailable(message) => write!(formatter, "CUDA backend unavailable: {message}"),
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
                        "CUDA {arena} capacity of {capacity} records exceeded at stream {stream}; observed demand {demand}"
                    )
                } else if let Some(flow) = flow {
                    write!(
                        formatter,
                        "CUDA {arena} capacity of {capacity} records exceeded at flow {flow:?}; observed demand {demand}"
                    )
                } else if let Some(node) = node {
                    write!(
                        formatter,
                        "CUDA {arena} capacity of {capacity} records exceeded at LP {node:?}; observed demand {demand}"
                    )
                } else {
                    write!(
                        formatter,
                        "CUDA {arena} capacity of {capacity} records exceeded; observed demand {demand}"
                    )
                }
            }
            Self::RetryFailed {
                error,
                capacity_retry_trace,
            } => write!(
                formatter,
                "CUDA execution failed after {} capacity retries: {error}",
                capacity_retry_trace.len()
            ),
            Self::TransitionLimitExceeded { node, capacity } => write!(
                formatter,
                "CUDA LP {node:?} exceeded the per-round transition continuation capacity of \
                 {capacity}"
            ),
            Self::RoundLimitExceeded { capacity } => write!(
                formatter,
                "CUDA bounded graph waves exhausted their capacity of {capacity} rounds before \
                 termination"
            ),
            Self::MechanismsKernelRequired { node } => {
                write!(
                    formatter,
                    "CUDA plain round kernel refused: the plan holds DCQCN or PFC state"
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
                "CUDA plan needs {planned_bytes} bytes of device memory, over its limit of \
                 {limit_bytes} bytes; cut the run earlier, use Summary observation, or cap the \
                 arenas"
            ),
            Self::DeviceExecution { code, node } => {
                write!(
                    formatter,
                    "CUDA transition kernel reported semantic error {code}"
                )?;
                if let Some(node) = node {
                    write!(formatter, " at LP {node:?}")?;
                }
                Ok(())
            }
        }
    }
}

impl Error for CudaError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::RetryFailed { error, .. } => Some(error.as_ref()),
            _ => None,
        }
    }
}

impl CudaError {
    pub(crate) fn with_retry_trace(
        self,
        capacity_retry_trace: &[CapacityRetryRecord<CudaArena>],
    ) -> Self {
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

/// Physical capacity and bounded CUDA Graph wave policy for one run.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CudaConfig {
    /// CUDA device ordinal the run executes on. Runs on different devices hold different
    /// execution guards; runs on one device are serialized.
    pub device_index: usize,
    /// Enables the stream-decomposed FEL. `false` retains the exact fallback heap path.
    pub streams_enabled: bool,
    /// Optional caps for large capacities derived from the complete image. Exact legacy
    /// `max_*` overrides below retain precedence when both forms are specified.
    pub capacity_caps: DeviceCapacityCaps,
    /// Internal lower bounds raised by deterministic capacity retries. Callers normally leave
    /// these zeroed.
    #[doc(hidden)]
    pub capacity_floors: DeviceCapacityFloors,
    /// Maximum number of all-or-nothing replacement attempts after capacity faults. Zero selects
    /// strict single-shot execution. Each retry grows the selected arena and the channel
    /// overflows observed by that attempt, subject to the bounded fault list.
    pub max_capacity_retries: usize,
    pub max_fel_events_per_lp: Option<usize>,
    /// Optional exact starting capacity for every incoming-channel stream. Retries raise the
    /// floors of the streams that overflow.
    pub max_channel_events_per_stream: Option<usize>,
    pub max_queue_packets_per_lp: Option<usize>,
    pub max_outbox_events: Option<usize>,
    pub max_observations: Option<usize>,
    /// Physical transitions performed by one active LP in one round-kernel launch.
    pub max_transitions_per_lp_per_round: usize,
    /// CUDA threads in each parallel transition/exchange block.
    pub round_threads_per_block: usize,
    /// Complete attempts captured in the reusable graph.
    pub attempts_per_graph_wave: usize,
    /// Optional hard cap overriding the conservative semantic round bound.
    pub max_rounds: Option<usize>,
    /// Optional cap on device bytes per plan. Explicit allocations are also limited by free
    /// memory. Managed allocations must leave room for the system reserve and host heap.
    /// An oversized plan returns [`CudaError::DeviceMemoryExceeded`] before device allocation.
    pub max_device_bytes: Option<usize>,
    /// Test-only zero-capacity injection for device arenas without a public sizing override.
    #[doc(hidden)]
    #[cfg(feature = "cuda-test-hooks")]
    pub fault_injection: Option<CudaArena>,
    /// Test-only: launch this round kernel build instead of the one the image selects. Forcing
    /// [`RoundKernel::Plain`] onto an image with DCQCN, PFC or credit state must fail closed.
    #[doc(hidden)]
    #[cfg(feature = "cuda-test-hooks")]
    pub round_kernel_override: Option<RoundKernel>,
}

impl Default for CudaConfig {
    fn default() -> Self {
        Self {
            device_index: 0,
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
            round_threads_per_block: crate::device_sizing::DEFAULT_CUDA_ROUND_THREADS_PER_BLOCK,
            attempts_per_graph_wave: DEFAULT_ATTEMPTS_PER_GRAPH_WAVE,
            max_rounds: None,
            max_device_bytes: None,
            #[cfg(feature = "cuda-test-hooks")]
            fault_injection: None,
            #[cfg(feature = "cuda-test-hooks")]
            round_kernel_override: None,
        }
    }
}

impl CudaConfig {
    fn raise_capacity(&mut self, arena: CudaArena, capacity: usize, grown: usize) {
        match arena {
            CudaArena::Fel => {
                crate::device_capacity::raise_override_cap_or_floor(
                    &mut self.max_fel_events_per_lp,
                    &mut self.capacity_caps.fallback_fel_events_per_lp,
                    &mut self.capacity_floors.fallback_fel_events_per_lp,
                    capacity,
                    grown,
                );
            }
            CudaArena::ChannelInbox => {
                unreachable!("channel capacity retries use per-stream floors")
            }
            CudaArena::ServiceStream => {
                self.capacity_floors.service_events_per_stream =
                    self.capacity_floors.service_events_per_stream.max(grown);
            }
            CudaArena::GeneratorStream => {
                self.capacity_floors.generator_events_per_stream =
                    self.capacity_floors.generator_events_per_stream.max(grown);
            }
            CudaArena::Queue => {
                crate::device_capacity::raise_override_cap_or_floor(
                    &mut self.max_queue_packets_per_lp,
                    &mut self.capacity_caps.queue_packets_per_lp,
                    &mut self.capacity_floors.queue_packets_per_lp,
                    capacity,
                    grown,
                );
            }
            CudaArena::Outbox => {
                crate::device_capacity::raise_override_cap_or_floor(
                    &mut self.max_outbox_events,
                    &mut self.capacity_caps.outbox_events_total,
                    &mut self.capacity_floors.outbox_events_total,
                    capacity,
                    grown,
                );
            }
            CudaArena::Worklist => {
                self.capacity_floors.worklist_entries_total =
                    self.capacity_floors.worklist_entries_total.max(grown);
            }
            CudaArena::ObservedPackets | CudaArena::Departures | CudaArena::Arrivals => {
                crate::device_capacity::raise_override_cap_or_floor(
                    &mut self.max_observations,
                    &mut self.capacity_caps.observation_events_per_lp,
                    &mut self.capacity_floors.observation_events,
                    capacity,
                    grown,
                );
            }
            CudaArena::TcpReceiverRanges | CudaArena::TcpSegmentLedger => {
                unreachable!("TCP capacity retries use per-flow floors")
            }
            CudaArena::RemoteStaging => {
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

/// The effective plane-wide capacity the converged attempt planned, expressed as floor lanes.
///
/// [`CudaConfig::raise_capacity`] may satisfy a fault by raising an explicit `max_*` override
/// rather than the matching floor, and one override — `max_outbox_events` — serves **two** arenas,
/// so `capacity_floors` alone does not describe what the successful attempt planned. Every planner
/// site for these arenas reads `override.max(floor)` when an override is present and
/// `bound_derived_capacity(..., floor, ...)` when it is not, so `max(floor, override)` is exactly
/// the capacity that attempt used and never more. The entity-keyed arenas are absent here: their
/// converged capacity lives in the per-stream and per-flow vectors instead.
fn converged_capacity_floors(config: &CudaConfig) -> DeviceCapacityFloors {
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

/// Exact planned CUDA event-arena footprint for one run.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct CudaMemoryLayout {
    pub streams_enabled: bool,
    pub legacy_heap_event_slots: usize,
    pub fallback_heap_event_slots: usize,
    pub checkpoint_fallback_events: usize,
    pub channel_stream_event_slots: usize,
    pub service_stream_event_slots: usize,
    pub generator_stream_event_slots: usize,
    pub heap_arena_bytes: usize,
    pub stream_arena_bytes: usize,
    pub legacy_heap_arena_bytes: usize,
}

impl CudaMemoryLayout {
    pub fn total_event_arena_bytes(self) -> usize {
        self.heap_arena_bytes
            .saturating_add(self.stream_arena_bytes)
    }

    pub fn delta_from_legacy_heap_bytes(self) -> i128 {
        self.total_event_arena_bytes() as i128 - self.legacy_heap_arena_bytes as i128
    }
}

/// Complete production CUDA result and graph-wave diagnostics.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CudaRun {
    pub result: RunResult,
    /// The selected capacity fault from each discarded attempt, in deterministic retry order.
    pub capacity_retry_trace: Vec<CapacityRetryRecord<CudaArena>>,
    /// The capacity this run converged on, replayable as a later run's starting capacity.
    ///
    /// Pass this hint to [`CudaExecutor::run_with_observations_warm_started`] to reuse
    /// the capacity floors and observed channel demand on the next run of this image.
    pub capacity_warm_start: CapacityWarmStart,
    /// Ascending final-plan channel capacity levels after all targeted retries.
    pub channel_stream_capacity_distribution: Vec<crate::ChannelStreamCapacityLevel>,
    pub rounds: u64,
    /// Model events processed, including completions folded into service starts.
    pub transitions: u64,
    /// Same-time `TxComplete` to `TxReady` continuations, zero on ports without an end event.
    pub same_time_continuations: u64,
    /// Physical attempts present in launched graph replays, including deterministic no-op tails.
    pub encoded_attempts: u64,
    pub continuation_relaunches: u64,
    /// Replays of the pre-recorded graph DAG.
    pub graph_replays: u64,
    /// Explicit stream synchronizations completing device-to-host control readback,
    /// one per graph replay.
    pub wave_boundary_syncs: u64,
    pub mid_round_wave_boundary_syncs: u64,
    /// One-time graph capture and instantiation for this run.
    pub graph_capture_ns: u64,
    /// Host time spent submitting graph replays.
    pub host_submit_ns: u64,
    /// CUDA-event time covering graph execution.
    pub device_ns: u64,
    /// Wall time from graph capture through final wave completion.
    pub wall_ns: u64,
    pub memory_layout: CudaMemoryLayout,
    /// The round kernel build this run launched.
    pub round_kernel: RoundKernel,
    /// Host time to load the round module, resolve its initial functions and check control
    /// kernel thread limits. This cost occurs once before planning and is excluded from
    /// `wall_ns` and `device_ns`.
    pub module_load_ns: u64,
    /// Test-only: `(module, kernel)` for every function this run launched: the captured attempt
    /// kernels, then the readback gather. Each entry names the round module the function was
    /// loaded from.
    #[doc(hidden)]
    #[cfg(feature = "cuda-test-hooks")]
    pub launched_kernels: Vec<(RoundKernel, &'static str)>,
    /// Test-only: how many round modules were loaded in the device's context when this run's
    /// final attempt captured its graph.
    #[doc(hidden)]
    #[cfg(feature = "cuda-test-hooks")]
    pub round_modules_at_capture: usize,
}

/// One-time CUDA context and stream initialization costs.
///
/// Each run loads its own module and reports the cost in [`CudaRun::module_load_ns`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CudaInitializationTimings {
    pub context_stream_setup_ns: u64,
}

/// Runs the production CUDA executor through the inclusive scenario stop.
///
/// CUDA execution is serialized per device: one run executes on a device at a time, and
/// concurrent callers of that device queue until execution and explicit readback complete. Runs on
/// different devices proceed independently. Executor construction may proceed concurrently.
pub fn run_cuda<'image>(
    image: impl Into<RunImage<'image>>,
    exclusive_horizon_ns: Option<u64>,
    config: CudaConfig,
) -> Result<CudaRun, CudaError> {
    run_cuda_with_observations(
        image,
        exclusive_horizon_ns,
        config,
        ObservationMode::Summary,
    )
}

/// Runs the production CUDA executor with explicit observation retention.
pub fn run_cuda_with_observations<'image>(
    image: impl Into<RunImage<'image>>,
    exclusive_horizon_ns: Option<u64>,
    config: CudaConfig,
    observation_mode: ObservationMode,
) -> Result<CudaRun, CudaError> {
    CudaExecutor::on_device(config.device_index)?.run_with_observations(
        image,
        exclusive_horizon_ns,
        config,
        observation_mode,
    )
}

/// Reusable CUDA context, stream, and graph-capture substrate.
///
/// The executor retains no kernels. Each run holds the selected module under the device's
/// execution guard through every attempt and unloads it before releasing the guard.
///
/// Each run allocates fresh explicit device buffers, so a device fault cannot contaminate a later
/// run. A run executes on [`CudaConfig::device_index`]; contexts are shared per device ordinal
/// across the process, and execution is serialized per device. Executor construction may proceed
/// concurrently.
pub struct CudaExecutor {
    device_index: usize,
    direct: Arc<DirectCuda>,
}

impl CudaExecutor {
    /// Constructs an executor on device 0 without acquiring its execution guard.
    pub fn new() -> Result<Self, CudaError> {
        Self::on_device(0)
    }

    /// Constructs an executor whose initialization targets `device_index`.
    ///
    /// A run still executes on its own [`CudaConfig::device_index`]; a different ordinal resolves
    /// that device's shared context on first use.
    pub fn on_device(device_index: usize) -> Result<Self, CudaError> {
        Ok(Self {
            device_index,
            direct: direct_cuda(device_index)?,
        })
    }

    /// The shared handle for a run's device.
    fn direct_for(&self, device_index: usize) -> Result<Arc<DirectCuda>, CudaError> {
        if device_index == self.device_index {
            Ok(Arc::clone(&self.direct))
        } else {
            direct_cuda(device_index)
        }
    }

    pub fn initialization_timings(&self) -> CudaInitializationTimings {
        self.direct.initialization_timings
    }

    /// Returns `(integrated, managed_memory, concurrent_managed_access, managed_selected)` for
    /// actual-device tests.
    #[cfg(feature = "cuda-test-hooks")]
    #[doc(hidden)]
    pub fn managed_memory_selection_for_testing(
        &self,
    ) -> Result<(bool, bool, bool, bool), CudaError> {
        let context = self.direct.stream.context();
        let integrated = context
            .attribute(sys::CUdevice_attribute::CU_DEVICE_ATTRIBUTE_INTEGRATED)
            .map_err(|error| driver_error("integrated-memory capability query", error))?
            != 0;
        let managed_memory = context
            .attribute(sys::CUdevice_attribute::CU_DEVICE_ATTRIBUTE_MANAGED_MEMORY)
            .map_err(|error| driver_error("managed-memory capability query", error))?
            != 0;
        let concurrent_managed_access = context
            .attribute(sys::CUdevice_attribute::CU_DEVICE_ATTRIBUTE_CONCURRENT_MANAGED_ACCESS)
            .map_err(|error| driver_error("concurrent-managed-access capability query", error))?
            != 0;
        Ok((
            integrated,
            managed_memory,
            concurrent_managed_access,
            self.direct.provisioning == CudaProvisioning::Managed,
        ))
    }

    /// Probes the plain or non-credit mechanisms module under the execution guard. The result
    /// includes every name the module resolves among the attempt kernels, tracked merge and
    /// readback gather. The probe unloads its module before releasing the guard.
    #[cfg(feature = "cuda-test-hooks")]
    #[doc(hidden)]
    pub fn round_module_kernels_for_testing(&self, build: RoundKernel) -> Vec<&'static str> {
        let held = self
            .direct
            .hold_round_module(build, false, false, false, false, false)
            .unwrap_or_else(|error| panic!("{build:?} round module: {error}"));
        let module = &held.module.handle;
        KERNEL_NAMES
            .iter()
            .copied()
            .chain([
                MECHANISMS_ROUND_KERNEL_NAME,
                COMPACT_KERNEL_NAME,
                TRACKED_MERGE_KERNEL_NAME,
            ])
            .filter(|name| module.load_function(name).is_ok())
            .collect()
    }

    /// The launch record for `build`'s attempt array with the DAG slots in `borrowed` taken from
    /// the other build's module: a deliberately mixed run, as a regression would launch. The
    /// record must name the other module at exactly those slots.
    ///
    /// No run ever has two round modules loaded, so this hook loads the second one itself: `build`'s
    /// module as a run would hold it, under the execution guard, then the other build's. Both are
    /// unloaded before the guard is released, so no run on this device sees them.
    #[cfg(feature = "cuda-test-hooks")]
    #[doc(hidden)]
    pub fn launch_record_for_testing(
        &self,
        build: RoundKernel,
        borrowed: &[usize],
    ) -> Vec<(RoundKernel, &'static str)> {
        let other_build = match build {
            RoundKernel::Plain => RoundKernel::Mechanisms,
            RoundKernel::Mechanisms => RoundKernel::Plain,
        };
        let held = self
            .direct
            .hold_round_module(build, false, false, false, false, false)
            .unwrap_or_else(|error| panic!("{build:?} round module: {error}"));
        let own = &held.module;
        // Declared after `held`, so it is dropped (unloaded) first, while the guard is held.
        let other = RoundModule::load(&self.direct, other_build, false, false, false, false, false)
            .unwrap_or_else(|error| panic!("{other_build:?} round module: {error}"));
        let functions: [&CudaFunction; KERNEL_NAMES.len()] = std::array::from_fn(|index| {
            if borrowed.contains(&index) {
                &other.functions[index]
            } else {
                &own.functions[index]
            }
        });
        launch_record(&[own, &other], &functions, true, true)
    }

    /// Runs the production horizon and worklist kernel on a synthetic FEL-root cache.
    ///
    /// `eligible[node]` supplies whether that node has a root before the horizon.
    /// Returns the active count and the corresponding prefix of the device worklist.
    #[cfg(feature = "cuda-test-hooks")]
    #[doc(hidden)]
    pub fn worklist_compaction_for_testing(
        &self,
        eligible: &[bool],
        threads_per_block: usize,
    ) -> Result<(u64, Vec<u64>), CudaError> {
        if !(1..=LANES).contains(&threads_per_block) {
            return Err(CudaError::Validation(format!(
                "worklist test threads per block must be in 1..={LANES}"
            )));
        }
        // The plain round module, held with the execution guard for the whole hook, as a run holds
        // its module.
        let held =
            self.direct
                .hold_round_module(RoundKernel::Plain, false, false, false, false, false)?;
        let node_count = eligible.len();
        let horizon = 1;
        let config = attempt_launch_configs(node_count, threads_per_block)?[horizon];
        let mut control = vec![0_u64; CONTROL_WORDS];
        control[CONTROL_RUN_END_LO] = 1;
        let mut params = vec![0_u64; 32];
        params[PARAM_PFC_OFFSET] = NONE;
        params[0] = node_count as u64;
        params[4] = node_count.max(1) as u64;
        params[13] = 1;
        params[30] = 0;
        let scratch_words = crate::device_sizing::round_scratch_words(node_count)
            .ok_or_else(|| CudaError::Validation("worklist test scratch overflows usize".into()))?;
        let mut stream_state = vec![0_u64; scratch_words];
        for (node, present) in eligible.iter().copied().enumerate() {
            stream_state[node] = if present { 0 } else { NONE };
            stream_state[node_count + node] = u64::from(!present);
        }

        // Force the scan to run even for an empty list.
        let partials = node_count * crate::device_sizing::ROUND_SCRATCH_CACHE_WORDS;
        stream_state[partials + 1] = 1;

        let mut host_planes = (0..29).map(|_| vec![0_u64]).collect::<Vec<_>>();
        host_planes[0] = control;
        host_planes[1] = params;
        host_planes[13] = vec![NONE; node_count.max(1)];
        host_planes[25] = stream_state;

        let planes = host_planes
            .into_iter()
            .enumerate()
            .map(|(index, words)| {
                CudaBuffer::from_host(&self.direct.stream, words, self.direct.provisioning)
                    .map_err(|error| driver_error(format!("worklist test plane {index}"), error))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut arguments = self
            .direct
            .stream
            .launch_builder(&held.module.functions[horizon]);
        for plane in &planes {
            arguments.arg(plane);
        }
        unsafe { arguments.launch(config) }
            .map_err(|error| driver_error("worklist test horizon launch", error))?;
        let control = self
            .direct
            .stream
            .clone_dtoh(&planes[0])
            .map_err(|error| driver_error("worklist test control readback", error))?;
        let worklist = self
            .direct
            .stream
            .clone_dtoh(&planes[13])
            .map_err(|error| driver_error("worklist test output readback", error))?;
        self.direct
            .stream
            .synchronize()
            .map_err(|error| driver_error("worklist test synchronization", error))?;
        if control[CONTROL_ERROR] != 0 {
            return Err(decode_device_error(&control));
        }
        let active = usize::try_from(control[15]).map_err(|_| {
            CudaError::Validation("worklist test active count exceeds usize".into())
        })?;
        if active > worklist.len() {
            return Err(CudaError::Validation(format!(
                "worklist test active count {active} exceeds capacity {}",
                worklist.len()
            )));
        }
        Ok((active as u64, worklist[..active].to_vec()))
    }

    pub fn run<'image>(
        &self,
        image: impl Into<RunImage<'image>>,
        exclusive_horizon_ns: Option<u64>,
        config: CudaConfig,
    ) -> Result<CudaRun, CudaError> {
        self.run_with_observations(
            image,
            exclusive_horizon_ns,
            config,
            ObservationMode::Summary,
        )
    }

    /// Executes and reads back under the run device's execution guard, which the run takes with
    /// its round module when it starts, before its first plan, and holds until it ends.
    pub fn run_with_observations<'image>(
        &self,
        image: impl Into<RunImage<'image>>,
        exclusive_horizon_ns: Option<u64>,
        config: CudaConfig,
        observation_mode: ObservationMode,
    ) -> Result<CudaRun, CudaError> {
        self.run_with_observations_warm_started(
            image,
            exclusive_horizon_ns,
            config,
            observation_mode,
            &CapacityWarmStart::default(),
        )
    }

    /// Starts planning with capacity hints from a previous run.
    ///
    /// Reusing [`CudaRun::capacity_warm_start`] for the same image can avoid capacity retries
    /// and repeated uploads. The hint supplies lower bounds. Insufficient capacity
    /// still causes a retry or a refusal, and every successful attempt must produce the
    /// same simulation result. [`CapacityWarmStart::default()`] gives the same behavior as
    /// [`Self::run_with_observations`].
    pub fn run_with_observations_warm_started<'image>(
        &self,
        image: impl Into<RunImage<'image>>,
        exclusive_horizon_ns: Option<u64>,
        config: CudaConfig,
        observation_mode: ObservationMode,
        warm_start: &CapacityWarmStart,
    ) -> Result<CudaRun, CudaError> {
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
        config: CudaConfig,
        observation_mode: ObservationMode,
        warm_start: &CapacityWarmStart,
        mut progress: Option<&mut dyn crate::Progress>,
    ) -> Result<CudaRun, CudaError> {
        #[cfg(feature = "cuda-test-hooks")]
        {
            crate::merge_audit::reset();
        }
        // Reuse CUDA validation only while the validated image still owns its state tables.
        let mut run_image = image.into();
        run_image
            .validate_for(Backend::Cuda)
            .map_err(|error| CudaError::Validation(error.to_string()))?;
        crate::phase_marks::mark("validated", 0);
        let image = run_image.image();
        validate_config(config)?;
        let direct = self.direct_for(config.device_index)?;
        let (round_kernel, credit, selective, spray, swift, hpcc) =
            selected_round_kernel(image, config);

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
        // Load the module under the execution guard before planning so the temporary fatbin
        // copy is gone when the planner allocates its planes. Hold the module and guard
        // across retries. On return or unwinding, unload the module before releasing the guard.
        let held = direct.hold_round_module(round_kernel, credit, selective, spray, swift, hpcc)?;
        loop {
            let attempt = (|| {
                let image = run_image.image();
                let device_limit = direct.device_memory_limit(None, 0)?;
                let managed = direct.provisioning == CudaProvisioning::Managed;
                let mut planning = attempt_config;
                planning.max_device_bytes =
                    Some(device_limit.min(attempt_config.max_device_bytes.unwrap_or(usize::MAX)));
                let plan = CudaPlan::new_with_entity_capacity_floors(
                    image,
                    exclusive_horizon_ns,
                    planning,
                    observation_mode,
                    &mut channel_capacity_floors,
                    &mut tcp_capacity_floors,
                    managed.then_some((device_limit, matches!(run_image, RunImage::Borrowed(_)))),
                )?;
                record_run_step("planned");
                crate::phase_marks::mark("planned", 0);
                // Check the encoded plan independently of kernel selection before uploading it.
                // The plain kernel omits mechanism transitions. A mechanisms module must match
                // the plan's credit tag, since only the credit build handles credit returns.
                if round_kernel == RoundKernel::Plain {
                    plan.refuse_plain_round_kernel()?;
                } else if crate::device_credit::credit_region_offset(plan.params[PARAM_PFC_OFFSET])
                    .is_some()
                    != credit
                    || plan.hpcc_offset.is_some() != hpcc
                {
                    return Err(CudaError::Validation(
                        "CUDA round module and planned mechanism regions disagree".into(),
                    )
                    .into());
                }
                let planned_bytes = plan.device_bytes();
                // The module was loaded under the guard before this run planned, so it is loaded
                // before any buffer or graph, and no other run's module is in the context.
                let buffers = CudaBuffers::new(&direct.stream, plan, direct.provisioning)?;
                record_run_step("buffers_allocated");
                crate::phase_marks::mark("uploaded", planned_bytes);
                let timing = direct.run(&buffers, attempt_config, &held.module, &mut progress)?;
                crate::phase_marks::mark("executed", planned_bytes);
                #[cfg(feature = "cuda-test-hooks")]
                panic_after_execution_if_requested();
                let mut run = buffers.finish(
                    &direct,
                    &held.module,
                    &mut run_image,
                    observation_mode,
                    timing,
                    &channel_capacity_floors,
                )?;
                crate::phase_marks::mark("read_back", planned_bytes);
                run.module_load_ns = held.load_ns;
                Ok(run)
            })();
            match attempt {
                Ok(mut run) => {
                    run.capacity_retry_trace = retry_trace;
                    run.capacity_warm_start = CapacityWarmStart {
                        floors: converged_capacity_floors(&attempt_config),
                        tcp_receiver_ranges_by_base: tcp_capacity_floors
                            .converged_receiver_ranges(),
                        tcp_ledger_segments_by_flow: tcp_capacity_floors
                            .converged_ledger_segments(),
                        ..run.capacity_warm_start
                    };
                    return Ok(run);
                }
                Err(failure) => {
                    let mut state = RetryState {
                        config: &mut attempt_config,
                        channel_floors: &mut channel_capacity_floors,
                        tcp_floors: &mut tcp_capacity_floors,
                        trace: &mut retry_trace,
                        budget: retry_budget,
                    };
                    state.apply(failure)?;
                }
            }
        }
    }
}

/// Capacity floors for the next attempt and the trace of discarded attempts. Direct runs
/// and partitioned runs use the same retry policy. Partitions share floors keyed by global IDs.
pub(crate) struct RetryState<'state> {
    pub(crate) config: &'state mut CudaConfig,
    pub(crate) channel_floors: &'state mut crate::device_capacity::ChannelCapacityFloors,
    pub(crate) tcp_floors: &'state mut crate::device_capacity::TcpCapacityFloors,
    pub(crate) trace: &'state mut Vec<CapacityRetryRecord<CudaArena>>,
    pub(crate) budget: usize,
}

impl RetryState<'_> {
    /// Raises the selected floor and the other observed channel floors for one replacement attempt.
    pub(crate) fn apply(&mut self, failure: AttemptFailure) -> Result<(), CudaError> {
        let AttemptFailure {
            error,
            ledger_high_water,
            channel_faults,
        } = failure;
        let retry_trace = &mut *self.trace;
        let retry_budget = self.budget;
        let (arena, node, flow, stream, capacity, demand) = match error {
            CudaError::CapacityExceeded {
                arena,
                node,
                flow,
                stream,
                capacity,
                demand,
            } => (arena, node, flow, stream, capacity, demand),
            error => return Err(error.with_retry_trace(retry_trace)),
        };
        if retry_trace.len() == retry_budget {
            return Err(CudaError::CapacityExceeded {
                arena,
                node,
                flow,
                stream,
                capacity,
                demand,
            }
            .with_retry_trace(retry_trace));
        }
        let grown_capacity = match arena {
            CudaArena::TcpReceiverRanges => crate::device_capacity::grown_capacity_with_slack(
                capacity,
                demand,
                crate::device_capacity::TCP_RECEIVER_RETRY_SLACK,
            ),
            CudaArena::TcpSegmentLedger => crate::device_capacity::grown_ledger_capacity(
                capacity,
                demand,
                crate::device_capacity::observed_ledger_high_water(
                    ledger_high_water.as_deref(),
                    flow,
                ),
            ),
            CudaArena::ChannelInbox => crate::device_capacity::grown_capacity(
                capacity,
                stream.map_or(demand, |stream| channel_faults.demand(stream, demand)),
            ),
            _ => crate::device_capacity::grown_capacity(capacity, demand),
        };
        if grown_capacity <= capacity {
            return Err(CudaError::CapacityExceeded {
                arena,
                node,
                flow,
                stream,
                capacity,
                demand,
            }
            .with_retry_trace(retry_trace));
        }
        let entity_floor_raised = match (arena, flow, stream) {
            (CudaArena::ChannelInbox, None, Some(stream)) => {
                self.channel_floors.raise(stream, capacity, grown_capacity)
            }
            (CudaArena::ChannelInbox, _, None) => {
                return Err(CudaError::Validation(
                    "channel capacity fault omitted its stream identity".into(),
                )
                .with_retry_trace(retry_trace));
            }
            (CudaArena::TcpReceiverRanges, Some(flow), None) => {
                self.tcp_floors
                    .raise_receiver(flow, capacity, grown_capacity)
            }
            (CudaArena::TcpSegmentLedger, Some(flow), None) => {
                // The faulting flow's own floor first, so its base/floor equality check still
                // sees the capacity the attempt actually planned; then the vector, which sizes
                // every other flow in the same replan.
                let raised = self.tcp_floors.raise_ledger(flow, capacity, grown_capacity);
                if let (true, Some(high_water)) = (raised, ledger_high_water.as_deref()) {
                    self.tcp_floors.raise_ledger_from_occupancy(high_water);
                }
                raised
            }
            (CudaArena::TcpReceiverRanges | CudaArena::TcpSegmentLedger, None, _) => {
                return Err(CudaError::Validation(
                    "TCP capacity fault omitted its flow identity".into(),
                )
                .with_retry_trace(retry_trace));
            }
            _ => {
                self.config.raise_capacity(arena, capacity, grown_capacity);
                true
            }
        };
        if !entity_floor_raised || !channel_faults.raise_others(self.channel_floors, stream) {
            return Err(CudaError::Validation(
                "capacity fault did not match its immutable planned entity".into(),
            )
            .with_retry_trace(retry_trace));
        }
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
        Ok(())
    }
}

/// Asserts that the linear-table planner produces the complete legacy host plan bit-for-bit.
#[cfg(feature = "planner-test-hooks")]
#[doc(hidden)]
pub fn assert_cuda_planner_bit_equal_for_testing(
    image: &SimulationImage,
    exclusive_horizon_ns: Option<u64>,
    config: CudaConfig,
    observation_mode: ObservationMode,
) -> Result<(), CudaError> {
    crate::validate(image, Backend::Cuda)
        .map_err(|error| CudaError::Validation(error.to_string()))?;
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
        return Err(CudaError::Validation(
            "linear lookup tables differ from the legacy helpers".into(),
        ));
    }
    let precomputed = CudaPlan::new_with_capacity_mode(
        image,
        exclusive_horizon_ns,
        config,
        observation_mode,
        PlannerCapacityMode::Precomputed,
    )?;
    let legacy = CudaPlan::new_with_capacity_mode(
        image,
        exclusive_horizon_ns,
        config,
        observation_mode,
        PlannerCapacityMode::Legacy,
    )?;
    if precomputed != legacy {
        return Err(CudaError::Validation(
            "linear-table planner differs from the legacy planner".into(),
        ));
    }
    Ok(())
}

#[cfg(feature = "planner-test-hooks")]
#[doc(hidden)]
/// Reports DCQCN and RoCE receiver rows, RoCE storage and PFC layout. Credit images use
/// the same parameter slot but contribute no PFC region or PFC class words.
pub fn mechanism_plane_words_cuda_for_testing(
    image: &SimulationImage,
    config: CudaConfig,
) -> Result<crate::MechanismPlaneWords, CudaError> {
    crate::validate(image, Backend::Cuda)
        .map_err(|error| CudaError::Validation(error.to_string()))?;
    validate_config(config)?;
    let plan = CudaPlan::new(image, None, config, ObservationMode::Summary)?;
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

/// Whole-fabric PFC scans from kernel selection through planning. Only planning
/// needs a dedicated pass on an image without PFC state.
#[cfg(feature = "planner-test-hooks")]
#[doc(hidden)]
pub fn pfc_state_scans_cuda_plan_for_testing(
    image: &SimulationImage,
    config: CudaConfig,
) -> Result<usize, CudaError> {
    crate::validate(image, Backend::Cuda)
        .map_err(|error| CudaError::Validation(error.to_string()))?;
    validate_config(config)?;
    crate::device_pfc::take_pfc_state_scans_for_testing();
    let _ = selected_round_kernel(image, config);
    CudaPlan::new(image, None, config, ObservationMode::Summary)?;
    Ok(crate::device_pfc::take_pfc_state_scans_for_testing())
}

/// Returns the exact production-plan plane lengths without creating a CUDA device.
#[cfg(feature = "planner-test-hooks")]
#[doc(hidden)]
pub fn size_cuda_plan_for_testing(
    image: &SimulationImage,
    exclusive_horizon_ns: Option<u64>,
    config: CudaConfig,
    observation_mode: ObservationMode,
) -> Result<crate::DeviceSizingReport, CudaError> {
    crate::validate(image, Backend::Cuda)
        .map_err(|error| CudaError::Validation(error.to_string()))?;
    validate_config(config)?;
    let plan = CudaPlan::new(image, exclusive_horizon_ns, config, observation_mode)?;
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
    .map_err(|error| CudaError::Validation(error.to_string()))
}

/// Test-only arena capacities and seeded records by LP and stream. The report covers
/// the requested partition or the whole image when no partition is specified.
#[cfg(feature = "planner-test-hooks")]
#[doc(hidden)]
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CudaPartitionPlanReport {
    pub fel_capacity: Vec<u64>,
    /// Records seeded into each LP's FEL (the image's initial events).
    pub fel_seeded: Vec<u64>,
    pub queue_capacity: Vec<u64>,
    /// Packets seeded into each LP's queue, and whether its in-service record was seeded.
    pub queue_seeded: Vec<u64>,
    pub in_service_seeded: Vec<bool>,
    pub observation_capacity: Vec<u64>,
    /// Per stream id: the channels, then one service stream per LP, then one generator stream per
    /// flow.
    pub stream_capacity: Vec<u64>,
    pub service_stream_base: usize,
    pub generator_stream_base: usize,
    /// The streams each LP owns (its stream list's length).
    pub lp_streams: Vec<u64>,
    /// The outbound channel entries of each LP.
    pub outbound_channels: Vec<u64>,
    /// Rows in the physical stream metadata prefix.
    pub physical_stream_count: usize,
    /// Admission including the partition's exchange storage and control words.
    pub planned_bytes: usize,
    /// Plane bytes before adding the partition exchange.
    pub device_bytes: usize,
    /// Physical plane contents in ABI order: node state, generators, flows, routes and links.
    pub replicated: [Vec<u64>; 5],
    pub tcp_state: Vec<u64>,
    /// Where the per-flow TCP ledger metadata starts in `tcp_state`, and its words per flow.
    pub ledger_meta_offset: usize,
    pub ledger_meta_words: usize,
}

#[cfg(feature = "planner-test-hooks")]
#[doc(hidden)]
pub fn cuda_partition_plan_report_for_testing(
    image: &SimulationImage,
    exclusive_horizon_ns: Option<u64>,
    config: CudaConfig,
    observation_mode: ObservationMode,
    partition: Option<(&crate::partition::PartitionMap, usize)>,
) -> Result<CudaPartitionPlanReport, CudaError> {
    crate::validate(image, Backend::Cuda)
        .map_err(|error| CudaError::Validation(error.to_string()))?;
    validate_config(config)?;
    let mut channel_floors = crate::device_capacity::ChannelCapacityFloors::default();
    let mut tcp_floors = crate::device_capacity::TcpCapacityFloors::default();
    let mut plan = match partition {
        None => CudaPlan::new(image, exclusive_horizon_ns, config, observation_mode)?,
        Some((map, partition)) => CudaPlan::new_partitioned(
            image,
            exclusive_horizon_ns,
            config,
            observation_mode,
            &mut channel_floors,
            &mut tcp_floors,
            PlanOwnership::new(map, partition),
        )?,
    };
    let device_bytes = plan.device_bytes();
    let planned_bytes = match partition {
        Some((map, me)) if map.partitions() > 1 => {
            partitioned::prepare_exchange(image, map, me, &mut plan)?.2
        }
        _ => device_bytes,
    };
    let nodes = image.nodes.len();
    let layout = plan.stream_layout;
    let flow_rows = FlowRows::from_params(&plan.params);
    // This hook reports capacities by logical stream ID, including zero for an absent flow.
    let stream_capacity = (0..layout.generator_stream_base)
        .map(|stream| plan.stream_state[stream * ARENA_META_WORDS + 1])
        .chain(
            (0..if config.streams_enabled {
                image.flows.len()
            } else {
                0
            })
                .map(|flow| {
                    flow_rows.source(flow).map_or(0, |row| {
                        plan.stream_state
                            [(layout.generator_stream_base + row) * ARENA_META_WORDS + 1]
                    })
                }),
        )
        .collect();
    let in_service_seeded = (0..nodes)
        .map(|lp| {
            plan.in_service[lp * EVENT_WORDS..(lp + 1) * EVENT_WORDS]
                .iter()
                .any(|word| *word != 0)
        })
        .collect();
    Ok(CudaPartitionPlanReport {
        fel_capacity: (0..nodes)
            .map(|lp| plan.fel_meta[lp * ARENA_META_WORDS + 1])
            .collect(),
        fel_seeded: (0..nodes)
            .map(|lp| plan.fel_meta[lp * ARENA_META_WORDS + 3])
            .collect(),
        queue_capacity: (0..nodes)
            .map(|lp| plan.queue_meta[lp * QUEUE_META_WORDS + 1])
            .collect(),
        queue_seeded: (0..nodes)
            .map(|lp| plan.queue_meta[lp * QUEUE_META_WORDS + 3])
            .collect(),
        in_service_seeded,
        observation_capacity: (0..nodes)
            .map(|lp| plan.observation_meta[lp * OBSERVATION_META_WORDS + 1])
            .collect(),
        stream_capacity,
        service_stream_base: layout.service_stream_base,
        generator_stream_base: layout.generator_stream_base,
        lp_streams: (0..nodes)
            .map(|lp| {
                plan.stream_state[layout.lp_stream_meta_offset + lp * LP_STREAM_META_WORDS + 1]
            })
            .collect(),
        outbound_channels: (0..nodes)
            .map(|lp| plan.stream_state[layout.outbound_meta_offset + lp * OUTBOUND_META_WORDS + 1])
            .collect(),
        physical_stream_count: layout.stream_count,
        planned_bytes,
        device_bytes,
        replicated: [
            plan.node_state,
            plan.generators,
            plan.flows,
            plan.routes,
            plan.links,
        ],
        tcp_state: plan.tcp_state,
        ledger_meta_offset: plan.params[PARAM_LEDGER_META_OFFSET] as usize,
        ledger_meta_words: TCP_LEDGER_META_WORDS,
    })
}

/// Checks that assigning every LP to a single partition leaves the whole-image plan
/// unchanged, word for word.
#[cfg(feature = "planner-test-hooks")]
#[doc(hidden)]
pub fn cuda_single_partition_plan_is_whole_for_testing(
    image: &SimulationImage,
    exclusive_horizon_ns: Option<u64>,
    config: CudaConfig,
    observation_mode: ObservationMode,
) -> Result<bool, CudaError> {
    crate::validate(image, Backend::Cuda)
        .map_err(|error| CudaError::Validation(error.to_string()))?;
    validate_config(config)?;
    let whole = CudaPlan::new(image, exclusive_horizon_ns, config, observation_mode)?;
    let map = crate::partition::PartitionMap::single(image.nodes.len());
    let mut channel_floors = crate::device_capacity::ChannelCapacityFloors::default();
    let mut tcp_floors = crate::device_capacity::TcpCapacityFloors::default();
    let single = CudaPlan::new_partitioned(
        image,
        exclusive_horizon_ns,
        config,
        observation_mode,
        &mut channel_floors,
        &mut tcp_floors,
        PlanOwnership::new(&map, 0),
    )?;
    Ok(single == whole)
}

fn validate_config(config: CudaConfig) -> Result<(), CudaError> {
    if config.attempts_per_graph_wave == 0 {
        return Err(CudaError::Validation(
            "attempts_per_graph_wave must be nonzero".into(),
        ));
    }
    if config.attempts_per_graph_wave > MAX_ATTEMPTS_PER_GRAPH_WAVE {
        return Err(CudaError::Validation(format!(
            "attempts_per_graph_wave {} exceeds the supported maximum {}",
            config.attempts_per_graph_wave, MAX_ATTEMPTS_PER_GRAPH_WAVE
        )));
    }
    if config.max_transitions_per_lp_per_round == 0 {
        return Err(CudaError::Validation(
            "max_transitions_per_lp_per_round must be nonzero".into(),
        ));
    }
    if config.round_threads_per_block == 0 {
        return Err(CudaError::Validation(
            "round_threads_per_block must be nonzero".into(),
        ));
    }
    #[cfg(feature = "cuda-test-hooks")]
    if config.fault_injection.is_some_and(|arena| {
        !matches!(
            arena,
            CudaArena::ServiceStream
                | CudaArena::GeneratorStream
                | CudaArena::Departures
                | CudaArena::Arrivals
        )
    }) {
        return Err(CudaError::Validation(
            "fault_injection supports only service/generator streams and departure/arrival logs"
                .into(),
        ));
    }
    Ok(())
}

/// Select the kernel and its credit, selective, spray, Swift and HPCC specializations in a single
/// pass, before planning.
fn selected_round_kernel(
    image: &SimulationImage,
    config: CudaConfig,
) -> (RoundKernel, bool, bool, bool, bool, bool) {
    let flags = crate::device_mechanism::mechanism_flags(image);
    let kernel = RoundKernel::from_flags(flags);
    #[cfg(feature = "cuda-test-hooks")]
    let kernel = config.round_kernel_override.unwrap_or(kernel);
    let _ = config;
    (
        kernel,
        flags & crate::device_mechanism::MECHANISM_CREDIT != 0,
        flags & crate::device_mechanism::MECHANISM_ROCE_SELECTIVE != 0,
        flags & crate::device_mechanism::MECHANISM_SPRAY != 0,
        flags & crate::device_mechanism::MECHANISM_SWIFT != 0,
        flags & crate::device_mechanism::MECHANISM_HPCC != 0,
    )
}

fn injected_capacity(config: CudaConfig, arena: CudaArena, default: usize) -> usize {
    #[cfg(feature = "cuda-test-hooks")]
    if config.fault_injection == Some(arena) {
        return 0;
    }
    let _ = (config, arena);
    default
}

impl CudaPlan {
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
            self.queue_plane.len(),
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

    /// Device bytes across all 28 planes and `tcp_state`, as reported by
    /// `size_cuda_plan_for_testing`.
    fn device_bytes(&self) -> usize {
        crate::device_sizing::device_bytes(&self.plane_words(), self.tcp_state.len())
            .expect("the planner checked every device plane before packing")
    }

    /// Shared admission budget. It conservatively counts the queue plane even when empty.
    fn host_bytes(&self) -> usize {
        crate::planner_capacity::host_plane_bytes(&self.plane_words(), self.device_bytes())
    }

    /// Before upload, check region offsets, generator and receiver rows, and live packets
    /// for state the plain kernel cannot handle. The shared offset covers PFC and credit.
    /// Image selection checks ECN policy separately. See
    /// [`crate::device_mechanism::plain_round_kernel_refusal`].
    fn refuse_plain_round_kernel(&self) -> Result<(), CudaError> {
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
                Err(CudaError::Validation(
                    "plain round kernel plan check: a plan meta or row points outside its plane"
                        .into(),
                ))
            }
            Some(refusal) => Err(CudaError::MechanismsKernelRequired {
                node: refusal.node(),
            }),
        }
    }
}

#[derive(Eq, PartialEq)]
struct CudaPlan {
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
    queue_plane: ZeroPlane,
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
    memory_layout: CudaMemoryLayout,
    channel_stream_capacity_distribution: Vec<crate::ChannelStreamCapacityLevel>,
    orphan_packets: Vec<PacketDescriptor>,
    swift_region: Option<crate::device_mechanism::SwiftRegionLayout>,
    round_capacity: usize,
    dispatch_capacity: usize,
}

/// LPs owned by one partition.
///
/// LP, packet and stream IDs stay global. Source and destination tables use compact rows.
/// Routing descriptors, stage dependencies and PFC class words stay replicated. A channel
/// crossing partitions has a ring at the consumer and a shadow ring at the producer.
#[derive(Clone, Copy)]
pub(crate) struct PlanOwnership<'map> {
    map: &'map crate::partition::PartitionMap,
    partition: usize,
}

impl<'map> PlanOwnership<'map> {
    pub(crate) fn new(map: &'map crate::partition::PartitionMap, partition: usize) -> Self {
        Self { map, partition }
    }

    /// The dimensions that partitioned::prepare_exchange will materialize.
    /// Account for every peer's directory and frame even if it has no exports.
    fn exchange_layout(
        self,
        image: &SimulationImage,
        channel_caps: &[usize],
    ) -> Result<crate::planner_capacity::ExchangeLayout, CudaError> {
        use crate::partition::{CHANNEL_RECORD_WORDS, FRAME_HEADER_WORDS, SEGMENT_HEADER_WORDS};
        // Mirror partitioned::partition_plane and C_PART_EXPORT_WORDS.
        const HEADER_WORDS: usize = 6;
        const IMPORT_ROW_WORDS: usize = 3;
        const DESTINATION_WORDS: usize = 5;
        let control_prefix = 26;
        #[cfg(feature = "cuda-test-hooks")]
        let control_prefix = control_prefix + 3; // partitioned::hooks::CONTROL_WORDS
        let overflow = || CudaError::Validation("partition plane size overflows usize".into());
        let peers = self.map.partitions() - 1;
        let owned = self.map.owned_count(self.partition);
        let mut importing = BTreeSet::new();
        let mut exports = vec![0_usize; self.map.partitions()];
        let mut exchange = HEADER_WORDS + 2; // group count and terminal row
        for (channel, &capacity) in image.channels.iter().zip(channel_caps) {
            let source = self.map.owner(channel.source.0 as usize);
            let target = self.map.owner(channel.target.0 as usize);
            let metadata = if target == self.partition && source != self.partition {
                importing.insert(channel.target);
                IMPORT_ROW_WORDS
            } else if source == self.partition && target != self.partition {
                exports[target] += 1;
                1 + SEGMENT_HEADER_WORDS // channel list entry and segment header
            } else {
                continue;
            };
            exchange = capacity
                .checked_mul(CHANNEL_RECORD_WORDS)
                .and_then(|words| words.checked_add(metadata))
                .and_then(|words| exchange.checked_add(words))
                .ok_or_else(overflow)?;
        }
        let exchange_words = checked_sum_usize(
            &[
                exchange,
                owned,
                importing.len().checked_mul(2).ok_or_else(overflow)?,
                peers
                    .checked_mul(DESTINATION_WORDS + FRAME_HEADER_WORDS)
                    .ok_or_else(overflow)?,
            ],
            "partition exchange words",
        )?;
        let bitmaps = exports.into_iter().map(|n| n.div_ceil(64)).sum::<usize>();
        let remote_meta_words = checked_sum_usize(
            &[
                image
                    .nodes
                    .len()
                    .checked_mul(ARENA_META_WORDS)
                    .ok_or_else(overflow)?,
                image.channels.len(),
                bitmaps,
            ],
            "partition remote metadata words",
        )?;
        Ok(crate::planner_capacity::ExchangeLayout {
            control_words: peers.checked_add(control_prefix).ok_or_else(overflow)?,
            remote_meta_words,
            exchange_words,
        })
    }

    fn owns(self, slot: usize) -> bool {
        self.map.owner(slot) == self.partition
    }
}

/// Whether a plan built with `ownership` owns LP `slot`: every LP without one.
fn plan_owns(ownership: Option<PlanOwnership<'_>>, slot: usize) -> bool {
    ownership.is_none_or(|ownership| ownership.owns(slot))
}

/// The first 34 words are the original parameters. Test hooks use words 34 and 35.
const PARAM_FLOW_COUNTS: usize = 36;
const PARAM_FLOW_BLOCKS: usize = PARAM_FLOW_COUNTS + 2;

/// In a partition each group of 64 flows has a source mask and prefix count, followed by
/// a target mask and prefix count. Present rows keep global flow order within each table.
#[derive(Clone, Copy)]
struct FlowRows<'a> {
    flow_count: usize,
    directory: &'a [u64],
}

impl<'a> FlowRows<'a> {
    fn from_params(params: &'a [u64]) -> Self {
        // A sprayed plan is not partitioned and ends at `PARAM_SPRAY_OFFSET`, which is the same
        // word as `PARAM_FLOW_COUNTS`. Only a partition also has the second count.
        let partitioned = params.len() >= PARAM_FLOW_BLOCKS;
        Self {
            flow_count: params[1] as usize,
            directory: if partitioned {
                &params[PARAM_FLOW_COUNTS..]
            } else {
                &[]
            },
        }
    }

    fn is_partitioned(self) -> bool {
        !self.directory.is_empty()
    }

    fn source_count(self) -> usize {
        self.directory
            .first()
            .map_or(self.flow_count, |&n| n as usize)
    }

    fn target_count(self) -> usize {
        self.directory
            .get(1)
            .map_or(self.flow_count, |&n| n as usize)
    }

    fn source(self, flow: usize) -> Option<usize> {
        self.rank(flow, 0)
    }

    fn target(self, flow: usize) -> Option<usize> {
        self.rank(flow, 2)
    }

    fn rank(self, flow: usize, side: usize) -> Option<usize> {
        if !self.is_partitioned() {
            return Some(flow);
        }
        let block = 2 + (flow / 64) * 4 + side;
        let mask = self.directory[block];
        let bit = 1_u64 << (flow % 64);
        (mask & bit != 0)
            .then(|| self.directory[block + 1] as usize + (mask & (bit - 1)).count_ones() as usize)
    }
}

fn partition_param_words(image: &SimulationImage) -> usize {
    PARAM_FLOW_BLOCKS + image.flows.len().div_ceil(64) * 4
}

fn partition_params(image: &SimulationImage, owner: PlanOwnership<'_>) -> Vec<u64> {
    let mut params = vec![0; partition_param_words(image)];
    params[1] = image.flows.len() as u64;
    let (mut sources, mut targets) = (0, 0);
    for (flows, words) in image
        .flows
        .chunks(64)
        .zip(params[PARAM_FLOW_BLOCKS..].as_chunks_mut::<4>().0)
    {
        words[1] = sources;
        words[3] = targets;
        for (bit, flow) in flows.iter().enumerate() {
            words[0] |= u64::from(owner.owns(flow.source.0 as usize)) << bit;
            words[2] |= u64::from(owner.owns(flow.target.0 as usize)) << bit;
        }
        sources += u64::from(words[0].count_ones());
        targets += u64::from(words[2].count_ones());
    }
    params[PARAM_FLOW_COUNTS] = sources;
    params[PARAM_FLOW_COUNTS + 1] = targets;
    params
}

struct PreparedStreams {
    state: StreamState,
    records: ZeroPlane,
    layout: StreamLayout,
    memory_layout: CudaMemoryLayout,
    channel_stream_capacity_distribution: Vec<crate::ChannelStreamCapacityLevel>,
}

#[derive(Clone, Copy, Debug, Default)]
struct TcpLayout {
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

fn seed_tcp_ledger(
    image: &SimulationImage,
) -> Result<crate::tcp_ledger::TcpSegmentLedger, CudaError> {
    crate::tcp_ledger::seed_image(image).map_err(|conflict| {
        CudaError::Validation(format!(
            "TCP flow {:?} sequence {} changed segment size from {} to {} bytes",
            conflict.flow,
            conflict.sequence,
            conflict.original_size_bytes,
            conflict.replacement_size_bytes
        ))
    })
}

type PreparedTcpState = (Vec<u64>, TcpLayout, BTreeMap<usize, u64>);

fn prepare_tcp_state(
    image: &SimulationImage,
    flow_rows: FlowRows<'_>,
    has_stages: bool,
    hpcc_region_plan: Option<&crate::device_hpcc::HpccRegionPlan>,
    capacity_context: &PlannerCapacityContext,
    storage: crate::planner_capacity::TcpStorage,
    tcp_capacity_floors: &crate::device_capacity::TcpCapacityFloors,
) -> Result<PreparedTcpState, CudaError> {
    let minimum_rows = usize::from(!flow_rows.is_partitioned());
    let receiver_offset = 0;
    let ledger_meta_offset = flow_rows.target_count().max(minimum_rows) * TCP_RECEIVER_WORDS;
    let mut next =
        ledger_meta_offset + flow_rows.source_count().max(minimum_rows) * TCP_LEDGER_META_WORDS;
    let mut state = vec![0_u64; storage.total_words];
    state.truncate(storage.packed_words);

    for receiver in image
        .host_states
        .iter()
        .flat_map(|host| host.dcqcn_receivers_slice())
    {
        let Some(local) = flow_rows.target(receiver.flow.0 as usize) else {
            continue;
        };
        let row = receiver_offset + local * TCP_RECEIVER_WORDS;
        crate::device_mechanism::encode_dcqcn_receiver(
            receiver,
            &mut state[row..row + TCP_RECEIVER_WORDS],
        );
    }
    for (owner_slot, host) in image.host_states.iter().enumerate() {
        if host.tcp_receivers.is_empty() {
            continue;
        }
        let owner = capacity_context
            .host_lp(image, owner_slot)
            .map_or(NONE, |node| node.0);
        for receiver in &host.tcp_receivers {
            let flow = receiver.flow.0 as usize;
            let Some(local) = flow_rows.target(flow) else {
                continue;
            };
            let capacity = tcp_capacity_floors.planned_receiver(receiver.flow);
            let row = receiver_offset + local * TCP_RECEIVER_WORDS;
            let range_offset = next;
            next += capacity * TCP_RANGE_WORDS;
            state[row] = if image.flows[flow].dctcp {
                crate::device_mechanism::DCTCP_RECEIVER_MARKER
            } else {
                1
            };
            state[row + 1] = owner;
            state[row + 2] = receiver.ack_size_bytes;
            state[row + 3] = receiver.next_expected_sequence;
            state[row + 4] = range_offset as u64;
            state[row + 5] = capacity as u64;
            state[row + 6] = receiver.out_of_order.len() as u64;
            for (index, range) in receiver.out_of_order.iter().enumerate() {
                state[range_offset + index * 2] = range.start;
                state[range_offset + index * 2 + 1] = range.end;
            }
        }
    }

    debug_assert_eq!(
        next,
        ledger_meta_offset
            + flow_rows.source_count().max(minimum_rows) * TCP_LEDGER_META_WORDS
            + storage.range_words
    );
    for flow in 0..image.flows.len() {
        let Some(local) = flow_rows.source(flow) else {
            continue;
        };
        let capacity = tcp_capacity_floors.planned_ledger(FlowId(flow as u64));
        let row = ledger_meta_offset + local * TCP_LEDGER_META_WORDS;
        let record_offset = next;
        next += capacity * TCP_LEDGER_RECORD_WORDS;
        let segments = storage.ledger.get(&FlowId(flow as u64));
        let resident = segments.map_or(0, BTreeMap::len) as u64;
        state[row] = record_offset as u64;
        state[row + 1] = capacity as u64;
        state[row + 2] = resident;
        state[row + 3] = 0;
        // The seeded ledger starts at head zero. Count its resident records toward the
        // peak even if the flow never appends another segment.
        state[row + LEDGER_META_HEAD] = 0;
        state[row + LEDGER_META_HIGH_WATER] = resident;
        if let Some(segments) = segments {
            for (index, packet) in segments.values().enumerate() {
                let PacketKind::TcpData(header) = packet.kind else {
                    unreachable!("TCP ledgers contain only TCP data")
                };
                let record = record_offset + index * TCP_LEDGER_RECORD_WORDS;
                state[record] = packet.id.0;
                state[record + 1] = packet.size_bytes;
                state[record + 2] = header.sequence;
                state[record + 3] = header.sent_time_ns;
                state[record + 4] = u64::from(header.retransmission);
            }
        }
    }
    debug_assert_eq!(next.max(1), storage.packed_words);
    // Append stages first so the RoCE region remains at the end of `tcp_state`.
    let stage_offset = crate::device_stage::append_stage_region(image, has_stages, &mut state)
        .map_err(|error| CudaError::Validation(error.into()))?;
    let roce_offset = if flow_rows.is_partitioned() {
        let receivers = image
            .host_states
            .iter()
            .filter_map(|host| host.roce_receivers.as_deref())
            .flatten()
            .filter_map(|receiver| {
                flow_rows
                    .target(receiver.flow.0 as usize)
                    .map(|row| (receiver, row))
            });
        let words = receivers.clone().count() * crate::device_mechanism::ROCE_RECEIVER_WORDS;
        crate::device_mechanism::append_roce_receiver_rows(
            receivers,
            words,
            receiver_offset,
            &mut state,
        )
    } else {
        crate::device_mechanism::append_roce_region(image, receiver_offset, &mut state)
    };
    let mut swift_scale_offsets = BTreeMap::new();
    let swift_region = if flow_rows.is_partitioned() {
        let receivers = image
            .host_states
            .iter()
            .filter_map(|host| host.swift_receivers.as_deref())
            .flat_map(|swift| swift.receivers.iter())
            .filter_map(|receiver| {
                flow_rows
                    .target(receiver.flow.0 as usize)
                    .map(|row| (receiver, row))
            });
        let generators = image
            .host_states
            .iter()
            .flat_map(|host| &host.generators)
            .filter_map(|generator| match &generator.kind {
                FlowGeneratorKind::Swift(swift) => flow_rows
                    .source(generator.flow.0 as usize)
                    .map(|_| (generator.flow.0 as usize, swift)),
                _ => None,
            });
        crate::device_mechanism::append_swift_region_filtered(
            receivers,
            generators,
            receiver_offset,
            &mut state,
            &mut swift_scale_offsets,
        )
    } else {
        crate::device_mechanism::append_swift_region(
            image,
            receiver_offset,
            &mut state,
            &mut swift_scale_offsets,
        )
    };
    let spray_offset = if flow_rows.is_partitioned() {
        None
    } else {
        crate::device_spray::append_spray_region(image, &mut state)
    };
    let hpcc_offset = match hpcc_region_plan {
        Some(plan) => Some(
            crate::device_hpcc::append_hpcc_region(plan, image, &mut state)
                .map_err(|error| CudaError::Validation(error.into()))?,
        ),
        None => None,
    };
    Ok((
        state,
        TcpLayout {
            receiver_offset,
            ledger_meta_offset,
            roce_offset,
            stage_offset,
            swift_region,
            spray_offset,
            hpcc_offset,
        },
        swift_scale_offsets,
    ))
}

impl CudaPlan {
    #[cfg(feature = "planner-test-hooks")]
    fn new(
        image: &SimulationImage,
        exclusive_horizon_ns: Option<u64>,
        config: CudaConfig,
        observation_mode: ObservationMode,
    ) -> Result<Self, CudaError> {
        let mut channel_capacity_floors = crate::device_capacity::ChannelCapacityFloors::default();
        let mut tcp_capacity_floors = crate::device_capacity::TcpCapacityFloors::default();
        Self::new_with_entity_capacity_floors(
            image,
            exclusive_horizon_ns,
            config,
            observation_mode,
            &mut channel_capacity_floors,
            &mut tcp_capacity_floors,
            None,
        )
    }

    fn new_with_entity_capacity_floors(
        image: &SimulationImage,
        exclusive_horizon_ns: Option<u64>,
        config: CudaConfig,
        observation_mode: ObservationMode,
        channel_capacity_floors: &mut crate::device_capacity::ChannelCapacityFloors,
        tcp_capacity_floors: &mut crate::device_capacity::TcpCapacityFloors,
        managed: Option<(usize, bool)>,
    ) -> Result<Self, CudaError> {
        Self::new_with_capacity_mode_and_tcp_floors(
            image,
            exclusive_horizon_ns,
            config,
            observation_mode,
            PlannerCapacityMode::Precomputed,
            channel_capacity_floors,
            tcp_capacity_floors,
            None,
            managed,
        )
    }

    /// Build a plan restricted to the LPs in `ownership`.
    pub(crate) fn new_partitioned(
        image: &SimulationImage,
        exclusive_horizon_ns: Option<u64>,
        config: CudaConfig,
        observation_mode: ObservationMode,
        channel_capacity_floors: &mut crate::device_capacity::ChannelCapacityFloors,
        tcp_capacity_floors: &mut crate::device_capacity::TcpCapacityFloors,
        ownership: PlanOwnership<'_>,
    ) -> Result<Self, CudaError> {
        // Exchange sizing excludes exactly one local partition from the peer set.
        if ownership.partition >= ownership.map.partitions()
            || ownership.map.lp_count() != image.nodes.len()
        {
            return Err(CudaError::Validation(
                "partition map must cover every LP and contain the local partition".into(),
            ));
        }
        // The legacy heap path stages remote events in a plane-wide outbox and merges them by
        // producer; it has no channel rings, so no shadow ring to export.
        if !config.streams_enabled {
            return Err(CudaError::Validation(
                "a partitioned plan needs the stream-decomposed FEL (streams_enabled)".into(),
            ));
        }
        Self::new_with_capacity_mode_and_tcp_floors(
            image,
            exclusive_horizon_ns,
            config,
            observation_mode,
            PlannerCapacityMode::Precomputed,
            channel_capacity_floors,
            tcp_capacity_floors,
            Some(ownership),
            None,
        )
    }

    #[cfg(feature = "planner-test-hooks")]
    fn new_with_capacity_mode(
        image: &SimulationImage,
        exclusive_horizon_ns: Option<u64>,
        config: CudaConfig,
        observation_mode: ObservationMode,
        capacity_mode: PlannerCapacityMode,
    ) -> Result<Self, CudaError> {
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
            None,
            None,
        )
    }

    #[allow(clippy::too_many_arguments)] // The one planner, with every capacity input.
    fn new_with_capacity_mode_and_tcp_floors(
        image: &SimulationImage,
        exclusive_horizon_ns: Option<u64>,
        config: CudaConfig,
        observation_mode: ObservationMode,
        capacity_mode: PlannerCapacityMode,
        channel_capacity_floors: &mut crate::device_capacity::ChannelCapacityFloors,
        tcp_capacity_floors: &mut crate::device_capacity::TcpCapacityFloors,
        ownership: Option<PlanOwnership<'_>>,
        managed: Option<(usize, bool)>,
    ) -> Result<Self, CudaError> {
        let partition = ownership.filter(|owner| owner.map.partitions() > 1);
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
        // The partition that owns the flow's source retains its orphans so each appears
        // in exactly one result slice.
        if let Some(ownership) = ownership {
            orphan_packets.retain(|packet| {
                image
                    .flows
                    .get(packet.flow.0 as usize)
                    .is_none_or(|flow| ownership.owns(flow.source.0 as usize))
            });
        }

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
        let mut sources = 0;
        let mut targets = 0;
        for (flow_index, flow) in image.flows.iter().enumerate() {
            if let Some(owner) = partition {
                sources += usize::from(owner.owns(flow.source.0 as usize));
                targets += usize::from(owner.owns(flow.target.0 as usize));
            }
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
                    let feedback = flow_feedback_counts[flow];
                    let attempts = capacity_context.tcp_fallback_timer_bound(
                        image,
                        flow,
                        flow_packet_counts[flow].saturating_sub(feedback),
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

        // Foreign LPs reserve no event or queue slots in this partition.
        if let Some(ownership) = ownership {
            for (slot, ((fel, legacy), queue)) in fel_caps
                .iter_mut()
                .zip(&mut legacy_fel_caps)
                .zip(&mut queue_caps)
                .enumerate()
            {
                if !ownership.owns(slot) {
                    (*fel, *legacy, *queue) = (0, 0, 0);
                }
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
        if partition.is_none() {
            sources = image.flows.len();
            targets = image.flows.len();
        }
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
            ownership,
            sources,
        )?;
        let (event_bound, tcp_execution_bound) = derived_transition_bound(
            image,
            &flow_packet_counts,
            has_pfc,
            has_credit,
            exclusive_horizon_ns,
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
        let departure_capacity =
            injected_capacity(config, CudaArena::Departures, observation_capacity);
        let arrival_capacity = injected_capacity(config, CudaArena::Arrivals, observation_capacity);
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
        if let Some(ownership) = ownership {
            for (slot, capacity) in observation_capacities.iter_mut().enumerate() {
                if !ownership.owns(slot) {
                    *capacity = 0;
                }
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
        let minimum = usize::from(partition.is_none());
        let source_rows = sources.max(minimum);
        let target_rows = targets.max(minimum);
        let metadata_words = source_rows
            .checked_mul(TCP_LEDGER_META_WORDS)
            .and_then(|n| n.checked_add(target_rows.checked_mul(TCP_RECEIVER_WORDS)?))
            .ok_or_else(|| CudaError::Validation("TCP metadata size overflows usize".into()))?;
        let mut storage = capacity_context
            .tcp_storage(
                image,
                &flow_data_counts,
                config.capacity_caps,
                config.capacity_floors,
                tcp_capacity_floors,
                metadata_words,
                has_stages,
                |flow| plan_owns(partition, image.flows[flow].source.0 as usize),
                |flow| plan_owns(partition, image.flows[flow].target.0 as usize),
            )
            .map_err(CudaError::Validation)?;
        let hpcc_region_plan = if partition.is_none() {
            crate::device_hpcc::plan_hpcc_region(
                image,
                &queue_caps,
                &fel_caps,
                &streams.state.channel_caps,
                &remote_capacities,
                config.streams_enabled,
            )
            .map_err(|error| CudaError::Validation(error.to_owned()))?
        } else {
            None
        };
        let hpcc_words = hpcc_region_plan.as_ref().map_or(0, |plan| plan.total_words);
        storage.total_words = storage
            .total_words
            .checked_add(hpcc_words)
            .ok_or_else(|| CudaError::Validation("TCP state plane overflows usize".into()))?;

        // Admit the entire upload before allocating any capacity-sized plane.
        let dimensions = crate::device_sizing::PlanDimensions {
            control: CONTROL_WORDS,
            params: partition.map_or(
                if image.has_spray() || hpcc_region_plan.is_some() {
                    PARAM_SPRAY_OFFSET + 1
                } else {
                    PARAM_STAGE_OFFSET + 1
                },
                |_| partition_param_words(image),
            ),
            generator_rows: source_rows,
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
                .map_err(CudaError::Validation)?,
        };
        let exchange = partition
            .map(|owner| owner.exchange_layout(image, &streams.state.channel_caps))
            .transpose()?;
        let (planned_bytes, limit_bytes) = crate::planner_capacity::plan_budget(
            image,
            &dimensions,
            storage.total_words,
            exchange,
            |host| {
                let cap = config.max_device_bytes.unwrap_or(usize::MAX);
                managed.map_or(cap, |(available, borrowed)| {
                    cap.min(available.saturating_sub(run_host_bytes(image, host, borrowed)))
                })
            },
        )
        .map_err(|error| CudaError::Validation(error.to_string()))?;
        if planned_bytes > limit_bytes {
            return Err(CudaError::DeviceMemoryExceeded {
                planned_bytes,
                limit_bytes,
            });
        }

        let mut params = partition.map_or_else(Vec::new, |owner| partition_params(image, owner));
        let flow_rows = if params.is_empty() {
            FlowRows {
                flow_count: image.flows.len(),
                directory: &[],
            }
        } else {
            FlowRows::from_params(&params)
        };
        debug_assert_eq!(flow_rows.source_count(), sources);
        debug_assert_eq!(flow_rows.target_count(), targets);
        let mut fel_meta = vec![0_u64; node_count * ARENA_META_WORDS];
        let mut queue_meta = vec![0_u64; node_count * QUEUE_META_WORDS];
        let fel_slots = assign_arena_offsets(&mut fel_meta, &fel_caps)?;
        assign_queue_offsets(&mut queue_meta, &queue_caps)?;
        let mut fel_records = zero_words(fel_slots, EVENT_WORDS)?;
        // Only a queued packet owned by this plan needs a host copy of the queue plane.
        let queue_plane = zero_plane(queue_slots, EVENT_WORDS)?;
        let mut queue_records = Vec::new();
        let mut push_queue = |slot, record, track_bytes| {
            if queue_records.is_empty() {
                queue_records = vec![0; queue_plane.len()];
            }
            queue_push_host(
                slot,
                record,
                track_bytes,
                &mut queue_meta,
                &mut queue_records,
            )
        };
        let mut in_service = zero_words(node_count, EVENT_WORDS)?;
        let mut node_state = vec![0_u64; node_count * NODE_WORDS];
        let generator_words = (source_rows * GENERATOR_WORDS).max(1);
        let mut generators = vec![0_u64; generator_words];

        let mut scheduler_state =
            prepare_device_schedulers(image).map_err(CudaError::Validation)?;
        let pfc_param = if (has_pfc || has_card) && !has_credit {
            scheduler_state.reserve_exact(dimensions.scheduler - scheduler_state.len());
            let offset = crate::device_pfc::append_pfc_region(image, &mut scheduler_state)
                .map_err(CudaError::Validation)?;
            debug_assert_eq!(scheduler_state.len(), dimensions.scheduler);
            offset.map_or(NONE, |offset| offset as u64)
        } else if has_credit {
            scheduler_state.reserve_exact(dimensions.scheduler - scheduler_state.len());
            let offset = crate::device_credit::append_credit_region(image, &mut scheduler_state)
                .map_err(CudaError::Validation)?;
            debug_assert_eq!(scheduler_state.len(), dimensions.scheduler);
            match offset {
                Some(offset) => crate::device_credit::encode_credit_region_offset(offset)
                    .map_err(CudaError::Validation)?,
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
                    for payload in state.queue.iter().filter(|_| plan_owns(ownership, slot)) {
                        let packet = packet_for(&initial_by_payload, *payload)?;
                        let mut record = packet_record(packet);
                        record[10] |= crate::device_spray::encode_spray_bits(image, packet.id);
                        push_queue(slot, record, false)?;
                    }
                    if let Some(payload) = state.in_service.filter(|_| plan_owns(ownership, slot)) {
                        let packet = packet_for(&initial_by_payload, payload)?;
                        let mut record = packet_record(packet);
                        record[10] |= crate::device_spray::encode_spray_bits(image, packet.id);
                        write_record(&mut in_service, slot, record);
                    }
                    for generator in &state.generators {
                        let Some(index) = flow_rows.source(generator.flow.0 as usize) else {
                            continue;
                        };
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
                                generators[offset + 12] = tcp.total_bytes;
                                generators[offset + 13] = tcp.mss_bytes;
                                generators[offset + 14] = tcp.ack_size_bytes;
                                generators[offset + 15] = tcp.next_sequence;
                                generators[offset + 16] = tcp.highest_ack;
                                generators[offset + 17] = tcp.bytes_in_flight;
                                generators[offset + 18] = tcp.duplicate_acks;
                                generators[offset + 19] = tcp.recovery_high_sequence;
                                generators[offset + 20] = tcp.last_attempt.0;
                                generators[offset + 21] = tcp.timer_generation;
                                if let Some(timer) = tcp.active_timer {
                                    generators[offset + 22] = 1;
                                    generators[offset + 23] = timer.attempt.0;
                                    generators[offset + 24] = timer.sequence;
                                    generators[offset + 25] = timer.deadline_ns;
                                    generators[offset + 26] = timer.generation;
                                    generators[offset + 27] = timer.rto_ns;
                                }
                                generators[offset + 28] = tcp.srtt_ns;
                                generators[offset + 29] = tcp.rtt_var_ns;
                                generators[offset + 30] = tcp.rto_ns;
                                crate::device_mechanism::encode_tcp_control(
                                    tcp.control,
                                    &mut generators[offset + 31..offset + 43],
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
                    if let Some(queue) = queue.filter(|_| plan_owns(ownership, slot)) {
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
                            push_queue(slot, record, true)?;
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

        for event in image
            .initial_events
            .iter()
            .filter(|event| plan_owns(ownership, event.target.0 as usize))
        {
            let packet = if event.kind == EventKind::RetransmissionTimeout {
                // As in Scalar's `host_retransmission_timeout`, a RoCE or HPCC timeout carries
                // the pair's resident pacing token. The other timeouts belong to TCP.
                match initial_by_payload.get(&event.payload) {
                    Some(token)
                        if matches!(
                            token.kind,
                            PacketKind::RocePacingTimer
                                | PacketKind::SwiftPacingTimer
                                | PacketKind::HpccPacingTimer
                        ) =>
                    {
                        *token
                    }
                    _ => timer_packet_for(image, *event)?,
                }
            } else {
                packet_for(&initial_by_payload, event.payload)?
            };
            let mut record = event_record(*event, packet);
            record[10] |= crate::device_spray::encode_spray_bits(image, packet.id);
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
        if departure_capacity != observation_capacity {
            for node in 0..node_count {
                observation_meta[node * OBSERVATION_META_WORDS + ARENA_META_WORDS + 1] =
                    departure_capacity as u64;
            }
        }
        if arrival_capacity != observation_capacity {
            for node in 0..node_count {
                observation_meta[node * OBSERVATION_META_WORDS + 2 * ARENA_META_WORDS + 1] =
                    arrival_capacity as u64;
            }
        }
        let stream_state = streams.state.pack(streams.layout, &fel_meta, &fel_records);
        let (mut tcp_state, tcp_layout, swift_scale_offsets) = prepare_tcp_state(
            image,
            flow_rows,
            has_stages,
            hpcc_region_plan.as_ref(),
            &capacity_context,
            storage,
            tcp_capacity_floors,
        )?;
        for (&flow_index, &scale_offset) in &swift_scale_offsets {
            if let Some(local) = flow_rows.source(flow_index) {
                generators
                    [local * GENERATOR_WORDS + crate::device_mechanism::G_SWIFT_SCALE_OFFSET] =
                    scale_offset;
            }
        }
        publish_live_timer_slots(
            &mut fel_meta,
            &fel_records,
            node_count,
            flow_rows,
            tcp_layout.ledger_meta_offset,
            &mut tcp_state,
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
        let mut control = vec![0_u64; CONTROL_WORDS];
        control[CONTROL_RUN_END_LO] = run_end as u64;
        control[CONTROL_RUN_END_HI] = (run_end >> 64) as u64;
        let common_params = [
            node_count as u64,
            image.flows.len() as u64,
            image.links.len() as u64,
            outbox_capacity as u64,
            worklist_capacity as u64,
            observation_capacity as u64,
            departure_capacity as u64,
            arrival_capacity as u64,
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
            tcp_layout.receiver_offset as u64,
            tcp_layout.ledger_meta_offset as u64,
            streams.layout.round_scratch_offset as u64,
            pfc_param,
            tcp_layout.roce_offset.map_or(NONE, |offset| offset as u64),
            tcp_layout.stage_offset.map_or(NONE, |offset| offset as u64),
        ];
        if params.is_empty() {
            params = common_params.to_vec();
        } else {
            params[..=PARAM_STAGE_OFFSET].copy_from_slice(&common_params);
        }
        if let Some(spray_offset) = tcp_layout.spray_offset {
            if params.len() <= PARAM_SPRAY_OFFSET {
                params.resize(PARAM_SPRAY_OFFSET + 1, 0);
            }
            params[PARAM_SPRAY_OFFSET] = spray_offset as u64;
        }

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
            queue_plane,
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
            tcp_state,
            hpcc_offset: tcp_layout.hpcc_offset,
            stream_layout: streams.layout,
            memory_layout: streams.memory_layout,
            channel_stream_capacity_distribution: streams.channel_stream_capacity_distribution,
            orphan_packets,
            swift_region: tcp_layout.swift_region,
            round_capacity,
            dispatch_capacity,
        };
        debug_assert!(plan.device_bytes() <= planned_bytes);
        Ok(plan)
    }
}

fn flow_packet_counts(image: &SimulationImage) -> Result<(Vec<usize>, Vec<usize>), CudaError> {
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
                    .map_err(|error| CudaError::Validation(error.to_string()))?;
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
                            CudaError::Validation("generator duration endpoint overflows".into())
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
        .expect("CUDA validation established a positive finite serialization interval")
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
    config: CudaConfig,
    legacy_fel_caps: &[usize],
    fallback_fel_caps: &[usize],
    remote_staging_slots: usize,
    channel_capacity_floors: &mut crate::device_capacity::ChannelCapacityFloors,
    notify: Option<&crate::device_sizing::NotifyCapacities>,
    ownership: Option<PlanOwnership<'_>>,
    source_count: usize,
) -> Result<PreparedStreams, CudaError> {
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
        // Worklist construction uses that snapshot. Without stream metadata,
        // the cache starts at offset zero.
        let round_scratch_words = crate::device_sizing::round_scratch_words(image.nodes.len())
            .ok_or_else(|| CudaError::Validation("round scratch size overflows usize".into()))?;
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
            memory_layout: CudaMemoryLayout {
                streams_enabled: false,
                legacy_heap_event_slots,
                fallback_heap_event_slots,
                checkpoint_fallback_events: image.initial_events.len(),
                heap_arena_bytes,
                legacy_heap_arena_bytes,
                ..CudaMemoryLayout::default()
            },
            channel_stream_capacity_distribution: Vec::new(),
        });
    }

    let node_count = image.nodes.len();
    let channel_count = image.channels.len();
    let service_stream_base = channel_count;
    let generator_stream_base = service_stream_base
        .checked_add(node_count)
        .ok_or_else(|| CudaError::Validation("service stream count overflows usize".into()))?;
    let stream_count = generator_stream_base
        .checked_add(source_count)
        .ok_or_else(|| CudaError::Validation("generator stream count overflows usize".into()))?;
    let mut channel_caps = derived_channel_stream_capacities(
        image,
        capacity_context,
        counts,
        feedback_counts,
        lookahead,
    )?;
    let track_channel_high_water = channel_capacity_floors
        .plan_channels(
            &mut channel_caps,
            notify.map_or(&[], |notify| notify.lanes.as_slice()),
            config.max_channel_events_per_stream,
            config.capacity_caps.channel_events_per_stream,
            config.capacity_floors.channel_events_per_stream,
            |stream| {
                ownership.is_none_or(|owner| {
                    // Allocate the receiver ring or the owned producer's shadow ring.
                    let channel = &image.channels[stream];
                    owner.owns(channel.target.0 as usize) || owner.owns(channel.source.0 as usize)
                })
            },
        )
        .map_err(|stream| {
            CudaError::Validation(format!(
                "channel stream {stream} starting capacity changed between retry attempts"
            ))
        })?;
    let channel_stream_capacity_distribution =
        crate::device_capacity::channel_capacity_distribution(&channel_caps);
    let service_capacity = injected_capacity(
        config,
        CudaArena::ServiceStream,
        2_usize.max(config.capacity_floors.service_events_per_stream),
    );
    let generator_capacity = injected_capacity(
        config,
        CudaArena::GeneratorStream,
        crate::device_sizing::generator_ring_records(image)
            .max(config.capacity_floors.generator_events_per_stream),
    );
    let service_caps = (0..node_count)
        .map(|slot| {
            if plan_owns(ownership, slot) {
                service_capacity
            } else {
                0
            }
        })
        .collect::<Vec<_>>();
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
                    CudaError::Validation("generator stream identifier overflows usize".into())
                })?;
            lp_streams[image.flows[generator.flow.0 as usize].source.0 as usize]
                .push(stream as u64);
        }
    }
    for (slot, streams) in lp_streams.iter_mut().enumerate() {
        if !plan_owns(ownership, slot) {
            streams.clear();
        }
        streams.sort_unstable();
        streams.dedup();
    }

    let mut outbound = vec![Vec::<(u64, u64)>::new(); node_count];
    for (channel, descriptor) in image.channels.iter().enumerate() {
        outbound[descriptor.source.0 as usize].push((descriptor.target.0, channel as u64));
    }
    for (slot, entries) in outbound.iter_mut().enumerate() {
        if !plan_owns(ownership, slot) {
            entries.clear();
        }
        entries.sort_unstable();
        if entries.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(CudaError::Validation(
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
        .ok_or_else(|| CudaError::Validation("LP stream-list size overflows usize".into()))?;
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
        .ok_or_else(|| CudaError::Validation("active stream-list size overflows usize".into()))?;
    let outbound_entry_count = outbound
        .iter()
        .try_fold(0_usize, |total, entries| total.checked_add(entries.len()))
        .ok_or_else(|| {
            CudaError::Validation("outbound channel-list size overflows usize".into())
        })?;

    let mut next = stream_count
        .checked_mul(ARENA_META_WORDS)
        .ok_or_else(|| CudaError::Validation("stream metadata size overflows usize".into()))?;
    // A clipped plan reads its peaks and ring metadata in the same copy.
    let channel_high_water_offset = if track_channel_high_water {
        take_words(&mut next, channel_count, 1)?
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
    if !track_channel_high_water {
        // Keep the retired identity slot here to preserve every unclipped round-table address.
        take_words(&mut next, channel_count, 1)?;
    }
    // Cache the root time and validity flag for each LP for this round.
    let round_scratch_offset = take_words(
        &mut next,
        crate::device_sizing::round_scratch_words(node_count)
            .ok_or_else(|| CudaError::Validation("round scratch size overflows usize".into()))?,
        1,
    )?;

    // Direct ring writes never stage records.
    debug_assert_eq!(remote_staging_slots, 0);
    let channel_stream_event_slots = checked_sum_usize(&channel_caps, "channel stream slots")?;
    let service_stream_event_slots = checked_sum_usize(&service_caps, "service stream slots")?;
    let generator_stream_event_slots = generator_capacity
        .checked_mul(stream_count - generator_stream_base)
        .ok_or_else(|| CudaError::Validation("generator stream slots overflow usize".into()))?;
    let stream_record_words = crate::device_sizing::stream_record_words(
        channel_stream_event_slots,
        service_stream_event_slots,
        generator_stream_event_slots,
    )
    .ok_or_else(|| CudaError::Validation("stream record words overflow usize".into()))?;
    let stream_arena_bytes = stream_record_words
        .checked_mul(std::mem::size_of::<u64>())
        .and_then(|bytes| {
            next.checked_mul(std::mem::size_of::<u64>())
                .and_then(|meta| bytes.checked_add(meta))
        })
        .ok_or_else(|| CudaError::Validation("stream arena byte size overflows usize".into()))?;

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
        memory_layout: CudaMemoryLayout {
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
) -> Result<Vec<usize>, CudaError> {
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
                        CudaError::Validation(format!(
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
                        CudaError::Validation(format!(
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
                    CudaError::Validation(format!(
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

fn checked_sum_usize(values: &[usize], label: &str) -> Result<usize, CudaError> {
    values.iter().try_fold(0_usize, |total, value| {
        total
            .checked_add(*value)
            .ok_or_else(|| CudaError::Validation(format!("{label} overflow usize")))
    })
}

fn event_arena_bytes(record_slots: usize, meta_words: usize) -> Result<usize, CudaError> {
    record_slots
        .checked_mul(EVENT_WORDS)
        .and_then(|words| words.checked_add(meta_words))
        .and_then(|words| words.checked_mul(std::mem::size_of::<u64>()))
        .ok_or_else(|| CudaError::Validation("event arena byte size overflows usize".into()))
}

fn take_words(next: &mut usize, records: usize, words: usize) -> Result<usize, CudaError> {
    let start = *next;
    *next = (*next)
        .checked_add(
            records
                .checked_mul(words)
                .ok_or_else(|| CudaError::Validation("stream state size overflows usize".into()))?,
        )
        .ok_or_else(|| CudaError::Validation("stream state size overflows usize".into()))?;
    Ok(start)
}

fn derived_transition_bound(
    image: &SimulationImage,
    counts: &[usize],
    has_pfc: bool,
    has_credit: bool,
    exclusive_horizon_ns: Option<u64>,
    first_event_ns: Option<u64>,
) -> Result<(usize, usize), CudaError> {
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
                    .map_err(|error| CudaError::Validation(error.to_string()))?;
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

fn assign_arena_offsets(meta: &mut [u64], capacities: &[usize]) -> Result<usize, CudaError> {
    let mut offset = 0_usize;
    for (slot, capacity) in capacities.iter().copied().enumerate() {
        let base = slot * ARENA_META_WORDS;
        meta[base] = offset as u64;
        meta[base + 1] = capacity as u64;
        offset = offset
            .checked_add(capacity)
            .ok_or_else(|| CudaError::Validation("device arena size overflows usize".into()))?;
    }
    Ok(offset)
}

fn assign_queue_offsets(meta: &mut [u64], capacities: &[usize]) -> Result<usize, CudaError> {
    let mut offset = 0_usize;
    for (slot, capacity) in capacities.iter().copied().enumerate() {
        let base = slot * QUEUE_META_WORDS;
        meta[base] = offset as u64;
        meta[base + 1] = capacity as u64;
        offset = offset.checked_add(capacity).ok_or_else(|| {
            CudaError::Validation("device queue arena size overflows usize".into())
        })?;
    }
    Ok(offset)
}

fn assign_observation_offsets(meta: &mut [u64], capacities: &[usize]) -> Result<usize, CudaError> {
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
            .ok_or_else(|| CudaError::Validation("observation arena size overflows".into()))?;
    }
    Ok(offset)
}

fn zero_words(records: usize, words: usize) -> Result<Vec<u64>, CudaError> {
    let length = records
        .checked_mul(words)
        .ok_or_else(|| CudaError::Validation("device buffer size overflows usize".into()))?;
    Ok(vec![0; length.max(1)])
}

/// Length of a zero-filled plane with `records` records of `words` words each.
fn zero_plane(records: usize, words: usize) -> Result<ZeroPlane, CudaError> {
    ZeroPlane::records(records, words)
        .ok_or_else(|| CudaError::Validation("device buffer size overflows usize".into()))
}

fn packet_for(
    packets: &BTreeMap<PayloadId, PacketDescriptor>,
    payload: PayloadId,
) -> Result<PacketDescriptor, CudaError> {
    packets.get(&payload).copied().ok_or_else(|| {
        CudaError::Validation(format!("payload {payload:?} has no initial descriptor"))
    })
}

fn timer_packet_for(image: &SimulationImage, event: Event) -> Result<PacketDescriptor, CudaError> {
    let node = image
        .nodes
        .get(event.target.0 as usize)
        .filter(|node| node.id == event.target && node.kind == NodeKind::Host)
        .ok_or_else(|| {
            CudaError::Validation(format!("TCP timeout {:?} targets no host state", event.key))
        })?;
    let mut matches = image.host_states[node.state_slot as usize]
        .generators
        .iter()
        .filter_map(|generator| {
            let FlowGeneratorKind::Tcp(tcp) = generator.kind else {
                return None;
            };
            tcp.active_timer
                .filter(|timer| {
                    timer.attempt == event.payload && timer.deadline_ns == event.key.time_ns
                })
                .map(|timer| (generator.flow, timer))
        });
    let owner = matches.next();
    if matches.next().is_some() {
        return Err(CudaError::Validation(format!(
            "TCP timeout {:?} payload {:?} has multiple owning active timers",
            event.key, event.payload
        )));
    }
    let (flow, sequence) = owner
        .map(|(flow, timer)| (flow, timer.sequence))
        .unwrap_or((FlowId(NONE), 0));
    Ok(PacketDescriptor {
        id: event.payload,
        flow,
        size_bytes: 0,
        ecn_marked: false,
        kind: PacketKind::TcpData(TcpDataHeader {
            sequence,
            sent_time_ns: event.key.time_ns,
            retransmission: true,
        }),
    })
}

fn packet_record(packet: PacketDescriptor) -> [u64; EVENT_WORDS] {
    let mut record = [0_u64; EVENT_WORDS];
    record[6] = packet.id.0;
    record[7] = packet.id.0;
    record[8] = packet.flow.0;
    record[9] = packet.size_bytes;
    record[10] = encode_packet_kind_word(packet);
    record[11..14].copy_from_slice(&packet_metadata(packet.kind));
    record
}

fn event_record(event: Event, packet: PacketDescriptor) -> [u64; EVENT_WORDS] {
    let metadata = packet_metadata(packet.kind);
    [
        event.key.time_ns,
        u64::from(event.key.phase),
        event.key.origin_node.0,
        event.key.origin_seq,
        event.target.0,
        event.kind as u64,
        event.payload.0,
        packet.id.0,
        packet.flow.0,
        packet.size_bytes,
        encode_packet_kind_word(packet),
        metadata[0],
        metadata[1],
        metadata[2],
    ]
}

fn encode_packet_kind_word(packet: PacketDescriptor) -> u64 {
    u64::from(packet.kind.code())
        | if packet.ecn_marked {
            PACKET_ECN_FLAG
        } else {
            0
        }
}

fn packet_metadata(kind: PacketKind) -> [u64; 3] {
    match kind {
        PacketKind::Data | PacketKind::Feedback => [0; 3],
        PacketKind::TcpData(header) => [
            header.sequence,
            header.sent_time_ns,
            u64::from(header.retransmission),
        ],
        PacketKind::TcpAck(header) => [
            header.acknowledgment,
            header.acknowledged_bytes,
            header.echoed_sent_time_ns,
        ],
        PacketKind::Pfc(header) => [
            header.controlled_link.0,
            u64::from(header.priority),
            u64::from(header.pause),
        ],
        PacketKind::CreditReturn(header) => [header.controlled_link.0, header.credits, 0],
        PacketKind::DcqcnCnp(header) => [header.trigger_payload.0, 0, 0],
        PacketKind::RoceData(header) => [
            header.psn,
            header.sent_time_ns,
            u64::from(header.retransmission),
        ],
        PacketKind::HpccData(header) => [
            header.psn,
            header.sent_time_ns,
            crate::device_hpcc::hpcc_data_meta2(header),
        ],
        PacketKind::RoceAck(header)
        | PacketKind::RoceNack(header)
        | PacketKind::RoceSelectiveNack(header)
        | PacketKind::HpccAck(header)
        | PacketKind::HpccNack(header) => [
            header.acknowledgment,
            header.echoed_sent_time_ns,
            crate::device_mechanism::roce_ack_size_echo_word(header),
        ],
        PacketKind::RoceSelectiveAck(header) => [
            header.acknowledgment,
            header.sack_bitmap,
            crate::device_mechanism::roce_selective_ack_meta2(header),
        ],
        PacketKind::SwiftData(header) => [
            header.psn,
            header.t1_ns,
            crate::device_mechanism::swift_data_flags_word(header),
        ],
        PacketKind::SwiftAck(header)
        | PacketKind::SwiftNack(header)
        | PacketKind::SwiftResourceNack(header) => {
            [header.acknowledgment, header.t1_ns, header.meta]
        }
        PacketKind::RocePacingTimer
        | PacketKind::StageNotify
        | PacketKind::SwiftPacingTimer
        | PacketKind::SwiftDrainTimer
        | PacketKind::HpccPacingTimer => [0; 3],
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
    flow_rows: FlowRows<'_>,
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
        let local = flow_rows
            .source(flow as usize)
            .expect("validated timer belongs to its source");
        let base = ledger_meta_offset + local * TCP_LEDGER_META_WORDS;
        tcp_words[base + 3] = slot as u64 + 1;
    }
}

fn heap_push_host(
    lp: usize,
    record: [u64; EVENT_WORDS],
    meta: &mut [u64],
    storage: &mut [u64],
) -> Result<(), CudaError> {
    let base = lp * ARENA_META_WORDS;
    let offset = meta[base] as usize;
    let capacity = meta[base + 1] as usize;
    let mut count = meta[base + 3] as usize;
    if count == capacity {
        return Err(CudaError::CapacityExceeded {
            arena: CudaArena::Fel,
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
) -> Result<(), CudaError> {
    let base = lp * QUEUE_META_WORDS;
    let offset = meta[base] as usize;
    let capacity = meta[base + 1] as usize;
    let head = meta[base + 2] as usize;
    let count = meta[base + 3] as usize;
    if count == capacity {
        return Err(CudaError::CapacityExceeded {
            arena: CudaArena::Queue,
            node: Some(NodeId(lp as u64)),
            flow: None,
            stream: None,
            capacity,
            demand: count.saturating_add(1),
        });
    }
    if track_bytes {
        meta[base + 4] = meta[base + 4].checked_add(record[9]).ok_or_else(|| {
            CudaError::Validation(format!(
                "CUDA queue byte total overflows u64 at LP {:?}",
                NodeId(lp as u64)
            ))
        })?;
    }
    let physical = (head + count) % capacity.max(1);
    write_record(storage, offset + physical, record);
    meta[base + 3] = (count + 1) as u64;
    Ok(())
}
enum CudaBufferStorage {
    Device(CudaSlice<u64>),
    Managed(UnifiedSlice<u64>),
}

/// Owns one CUDA allocation behind the backend's single-stream synchronization contract.
///
/// Integrated devices use managed storage initialized directly by the CPU. Discrete devices keep
/// the existing device allocation and explicit upload. The raw pointer is cached so managed
/// storage does not inject cudarc's per-allocation event tracking into every captured graph node;
/// this executor already serializes all device access and synchronizes every readback boundary.
struct CudaBuffer {
    storage: CudaBufferStorage,
    raw: sys::CUdeviceptr,
    len: usize,
    stream: Arc<CudaStream>,
}

/// Source of the words in an uploaded plane.
enum PlaneSource {
    Host(Vec<u64>),
    Zero(ZeroPlane),
}

const QUEUE_RECORDS_PLANE: usize = 10;

impl CudaBuffer {
    /// Clear the allocation before the first kernel launch without staging a host copy.
    fn zeroed(
        stream: &Arc<CudaStream>,
        plane: ZeroPlane,
        provisioning: CudaProvisioning,
    ) -> Result<Self, cudarc::driver::DriverError> {
        let len = plane.len();
        let storage = match provisioning {
            CudaProvisioning::Device => CudaBufferStorage::Device(stream.alloc_zeros(len)?),
            CudaProvisioning::Managed => {
                stream.context().bind_to_thread()?;
                let mut allocation = unsafe { stream.context().alloc_unified::<u64>(len, true) }?;
                // First touch on the CPU avoids stalling the first wave on managed clears.
                allocation.as_mut_slice()?.fill(0);
                CudaBufferStorage::Managed(allocation)
            }
        };
        Ok(Self::with_storage(stream, storage, len))
    }

    fn from_host(
        stream: &Arc<CudaStream>,
        words: Vec<u64>,
        provisioning: CudaProvisioning,
    ) -> Result<Self, cudarc::driver::DriverError> {
        let words = if words.is_empty() { vec![0] } else { words };
        let len = words.len();
        let storage = match provisioning {
            CudaProvisioning::Device => CudaBufferStorage::Device(stream.clone_htod(&words)?),
            CudaProvisioning::Managed => {
                stream.context().bind_to_thread()?;
                let mut allocation = unsafe { stream.context().alloc_unified::<u64>(len, true) }?;
                allocation.as_mut_slice()?.copy_from_slice(&words);
                CudaBufferStorage::Managed(allocation)
            }
        };
        Ok(Self::with_storage(stream, storage, len))
    }

    /// Wraps an allocation, caching its raw pointer, and marks it for the phase accounting.
    fn with_storage(stream: &Arc<CudaStream>, storage: CudaBufferStorage, len: usize) -> Self {
        let raw = match &storage {
            CudaBufferStorage::Device(allocation) => {
                let (raw, record) = allocation.device_ptr(stream);
                drop(record);
                raw
            }
            CudaBufferStorage::Managed(allocation) => {
                let (raw, record) = allocation.device_ptr(stream);
                drop(record);
                raw
            }
        };
        crate::phase_marks::mark("device_alloc", len * std::mem::size_of::<u64>());
        Self {
            storage,
            raw,
            len,
            stream: Arc::clone(stream),
        }
    }

    /// The control screen has synchronized the stream, including all graph writes.
    /// Read managed memory directly to avoid a driver transfer between CPU-visible buffers.
    fn result_words(
        &self,
        range: std::ops::Range<usize>,
    ) -> Result<Vec<u64>, cudarc::driver::DriverError> {
        match &self.storage {
            CudaBufferStorage::Device(_) => self.stream.clone_dtoh(&self.slice(range)),
            CudaBufferStorage::Managed(allocation) => Ok(allocation.as_slice()?[range].to_vec()),
        }
    }

    fn slice(&self, bounds: impl RangeBounds<usize>) -> CudaBufferView<'_> {
        let start = match bounds.start_bound() {
            Bound::Included(&start) => start,
            Bound::Excluded(&start) => start.checked_add(1).expect("CUDA slice start overflows"),
            Bound::Unbounded => 0,
        };
        let end = match bounds.end_bound() {
            Bound::Included(&end) => end.checked_add(1).expect("CUDA slice end overflows"),
            Bound::Excluded(&end) => end,
            Bound::Unbounded => self.len,
        };
        assert!(
            start <= end && end <= self.len,
            "CUDA slice is out of bounds"
        );
        let byte_offset = start
            .checked_mul(std::mem::size_of::<u64>())
            .and_then(|offset| u64::try_from(offset).ok())
            .expect("CUDA slice byte offset overflows");
        CudaBufferView {
            buffer: self,
            raw: self
                .raw
                .checked_add(byte_offset)
                .expect("CUDA slice pointer overflows"),
            len: end - start,
        }
    }
}

impl Drop for CudaBuffer {
    fn drop(&mut self) {
        if matches!(&self.storage, CudaBufferStorage::Managed(_)) {
            self.stream.context().record_err(self.stream.synchronize());
        }
        crate::phase_marks::mark("device_free", self.len * std::mem::size_of::<u64>());
    }
}

impl DeviceSlice<u64> for CudaBuffer {
    fn len(&self) -> usize {
        self.len
    }

    fn stream(&self) -> &Arc<CudaStream> {
        &self.stream
    }
}

impl DevicePtr<u64> for CudaBuffer {
    fn device_ptr<'a>(&'a self, _stream: &'a CudaStream) -> (sys::CUdeviceptr, SyncOnDrop<'a>) {
        (self.raw, SyncOnDrop::Sync(None))
    }
}

unsafe impl<'a, 'b: 'a> PushKernelArg<&'b CudaBuffer> for LaunchArgs<'a> {
    #[inline(always)]
    fn arg(&mut self, buffer: &'b CudaBuffer) -> &mut Self {
        self.arg(&buffer.raw)
    }
}

struct CudaBufferView<'a> {
    buffer: &'a CudaBuffer,
    raw: sys::CUdeviceptr,
    len: usize,
}

impl DeviceSlice<u64> for CudaBufferView<'_> {
    fn len(&self) -> usize {
        self.len
    }

    fn stream(&self) -> &Arc<CudaStream> {
        &self.buffer.stream
    }
}

impl DevicePtr<u64> for CudaBufferView<'_> {
    fn device_ptr<'a>(&'a self, _stream: &'a CudaStream) -> (sys::CUdeviceptr, SyncOnDrop<'a>) {
        (self.raw, SyncOnDrop::Sync(None))
    }
}

struct CudaBuffers {
    planes: Vec<CudaBuffer>,
    hpcc_offset: Option<usize>,
    orphan_packets: Vec<PacketDescriptor>,
    swift_region: Option<crate::device_mechanism::SwiftRegionLayout>,
    node_count: usize,
    /// Lowered-image policy: false only for streams + Summary observations.
    finalize_sweep_required: bool,
    stream_layout: StreamLayout,
    memory_layout: CudaMemoryLayout,
    channel_stream_capacity_distribution: Vec<crate::ChannelStreamCapacityLevel>,
    round_capacity: usize,
    dispatch_capacity: usize,
}

/// Release these planes before decoding. The fault screen already consumed the control words.
/// The remaining planes hold routing inputs and exchange or worklist scratch space.
const UNREAD_PLANES: [usize; 11] = [0, 4, 5, 6, 12, 13, 19, 20, 22, 23, 24];

/// The planes readback copies whole, in its first wave.
const WHOLE_PLANES: [usize; 10] = [1, 2, 3, 7, 9, 11, 14, 18, 21, 27];

/// A plane readback has not released yet.
fn live_plane(planes: &[Option<CudaBuffer>], index: usize) -> &CudaBuffer {
    planes[index]
        .as_ref()
        .expect("readback reads only planes it has not released")
}

/// Release the selected planes once readback no longer needs them.
fn release_planes(planes: &mut [Option<CudaBuffer>], indices: &[usize]) {
    for &index in indices {
        planes[index] = None;
    }
}

impl CudaBuffers {
    fn new(
        stream: &std::sync::Arc<CudaStream>,
        plan: CudaPlan,
        provisioning: CudaProvisioning,
    ) -> Result<Self, CudaError> {
        Self::upload(stream, plan, provisioning, None)
    }

    /// Upload `plan` and append the optional partition data as the thirtieth plane.
    fn upload(
        stream: &std::sync::Arc<CudaStream>,
        mut plan: CudaPlan,
        provisioning: CudaProvisioning,
        partition: Option<Vec<u64>>,
    ) -> Result<Self, CudaError> {
        // Parameter word 35 locates the merge audit and its flow-source table.
        #[cfg(feature = "cuda-test-hooks")]
        {
            if plan.params.len() <= PARAM_MERGE_AUDIT_OFFSET {
                plan.params.resize(PARAM_MERGE_AUDIT_OFFSET + 1, 0);
            }
            let merge_audit_offset = plan.stream_state.len();
            let region = crate::merge_audit::hook_region(
                plan.params[0] as usize,
                plan.params[1] as usize,
                &plan.flows,
                FLOW_WORDS,
                plan.stream_layout.channel_count,
            );
            plan.stream_state.extend(region);
            plan.params[PARAM_MERGE_AUDIT_OFFSET] = merge_audit_offset as u64;
        }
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
        // Upload populated planes and clear the rest in place.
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
            if plan.queue_records.is_empty() {
                zero(plan.queue_plane)
            } else {
                host(plan.queue_records)
            },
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
            zero(plan.stream_records),
            host(plan.scheduler_state),
            host(plan.tcp_state),
        ]
        .into_iter()
        .chain(partition.map(PlaneSource::Host))
        .enumerate()
        .map(|(index, source)| {
            match source {
                PlaneSource::Host(words) => CudaBuffer::from_host(stream, words, provisioning),
                PlaneSource::Zero(plane) => CudaBuffer::zeroed(stream, plane, provisioning),
            }
            .map_err(|error| driver_error(format!("result plane {index} upload"), error))
        })
        .collect::<Result<Vec<_>, _>>()?;
        Ok(Self {
            planes,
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
        })
    }

    fn finish(
        self,
        direct: &DirectCuda,
        module: &RoundModule,
        run_image: &mut RunImage<'_>,
        observation_mode: ObservationMode,
        timing: CudaTiming,
        channel_floors: &crate::device_capacity::ChannelCapacityFloors,
    ) -> Result<CudaRun, AttemptFailure> {
        let control = self.screen(direct, run_image.image())?;
        if control[CONTROL_DONE] == 0 {
            return Err(CudaError::RoundLimitExceeded {
                capacity: self.round_capacity,
            }
            .into());
        }
        let memory_layout = self.memory_layout;
        let channel_stream_capacity_distribution =
            self.channel_stream_capacity_distribution.clone();
        let (decoded, _gather) = self.read_back(
            direct,
            module,
            run_image,
            observation_mode,
            |_| true,
            Some(channel_floors),
        )?;
        let Decoded {
            host_states,
            switch_states,
            summary,
            mut resident,
            ledger,
            observed_packets,
            departures,
            arrivals,
            pending_events,
            lp_state,
            channel_warm_start,
            spray,
        } = decoded;
        // A ledger seed is resident only where no other resident packet has its id.
        for (id, packet) in ledger {
            resident.entry(id).or_insert(packet);
        }
        let node_count = run_image.image().nodes.len();
        Ok(CudaRun {
            result: RunResult {
                host_states,
                switch_states,
                summary,
                resident_packets: resident.into_values().collect(),
                observed_packets: observed_packets.into_values().collect(),
                departures: departures
                    .into_iter()
                    .map(|(_, departure)| departure)
                    .collect(),
                arrivals: arrivals.into_iter().map(|(_, arrival)| arrival).collect(),
                diagnostics: None,
                pending_events,
                spray,
            },
            capacity_retry_trace: Vec::new(),
            capacity_warm_start: CapacityWarmStart {
                channel_events_by_stream: channel_warm_start,
                ..CapacityWarmStart::default()
            },
            channel_stream_capacity_distribution,
            rounds: control[CONTROL_ROUNDS],
            transitions: lp_state
                .as_chunks::<LP_STATE_WORDS>()
                .0
                .iter()
                .take(node_count)
                .map(|state| state[1])
                .fold(0_u64, u64::saturating_add),
            same_time_continuations: lp_state
                .as_chunks::<LP_STATE_WORDS>()
                .0
                .iter()
                .take(node_count)
                .map(|state| state[LP_SAME_TIME_CONTINUATIONS])
                .fold(0_u64, u64::saturating_add),
            encoded_attempts: timing.encoded_attempts,
            continuation_relaunches: control[CONTROL_RELAUNCHES],
            wave_boundary_syncs: timing.wave_boundary_syncs,
            mid_round_wave_boundary_syncs: timing.mid_round_wave_boundary_syncs,
            graph_replays: timing.graph_replays,
            graph_capture_ns: timing.graph_capture_ns,
            host_submit_ns: timing.host_submit_ns,
            device_ns: timing.device_ns,
            wall_ns: timing.wall_ns,
            memory_layout,
            round_kernel: timing.round_kernel,
            // Filled by the run, which holds the module and its load time.
            module_load_ns: 0,
            #[cfg(feature = "cuda-test-hooks")]
            launched_kernels: {
                let mut launched = timing.launched_kernels.clone();
                launched.push(identify(&[module], _gather));
                launched
            },
            #[cfg(feature = "cuda-test-hooks")]
            round_modules_at_capture: timing.round_modules_at_capture,
        })
    }

    /// The attempt's control plane, or its failure.
    fn screen(
        &self,
        direct: &DirectCuda,
        image: &SimulationImage,
    ) -> Result<Vec<u64>, AttemptFailure> {
        let stream = &direct.stream;
        // Check the control words before reading any result arena. Capacity faults need
        // LP errors and any tracked channel peaks. A segment-ledger fault also needs
        // per-flow occupancy data.
        let control = screen_plane_words(stream, self.planes[0].slice(..), "control plane screen")?;
        if control[CONTROL_ERROR] != 0 {
            let error = decode_device_error(&control);
            // Read the ledger metadata for all source flows so one retry can grow
            // several ledgers from their individual peaks. The records stay on the device.
            let ledger_high_water = matches!(
                error,
                CudaError::CapacityExceeded {
                    arena: CudaArena::TcpSegmentLedger,
                    ..
                }
            )
            .then(|| {
                let params =
                    screen_plane_words(stream, self.planes[1].slice(..), "params plane screen")?;
                let flow_rows = FlowRows::from_params(&params);
                let ledger = &self.planes[28];
                let start = (params[PARAM_LEDGER_META_OFFSET] as usize).min(ledger.len());
                let end = start
                    .saturating_add(
                        flow_rows
                            .source_count()
                            .saturating_mul(TCP_LEDGER_META_WORDS),
                    )
                    .min(ledger.len());
                let meta = screen_plane_words(
                    stream,
                    ledger.slice(start..end),
                    "ledger occupancy screen",
                )?;
                let local = ledger_high_water_vector(&meta, 0, flow_rows.source_count());
                let by_flow = if flow_rows.is_partitioned() {
                    let mut peaks: Vec<_> = (0..image.flows.len())
                        .map(|flow| flow_rows.source(flow).map_or(0, |row| local[row]))
                        .collect();
                    // Foreign ledger rows in a full plan never advance past their seeded count.
                    // Preserve those peaks in the global retry input without storing their rows.
                    for (flow, segments) in seed_tcp_ledger(image)? {
                        let global = flow.0 as usize;
                        if flow_rows.source(global).is_none() {
                            peaks[global] = u32::try_from(segments.len()).unwrap_or(u32::MAX);
                        }
                    }
                    peaks
                } else {
                    local
                };
                Ok::<_, CudaError>(by_flow)
            })
            .transpose()?;
            let mut channel_faults = crate::device_capacity::ChannelFaults::default();
            if self.stream_layout.channel_count != 0
                && matches!(error, CudaError::CapacityExceeded { .. })
            {
                let lp_state =
                    screen_plane_words(stream, self.planes[18].slice(..), "LP capacity faults")?;
                let high_water = self.channel_high_water(direct)?;
                for lp in lp_state.as_chunks::<LP_STATE_WORDS>().0 {
                    channel_faults.observe_lp(lp, &high_water);
                }
            }
            return Err(AttemptFailure {
                error,
                ledger_high_water,
                channel_faults,
            });
        }
        Ok(control)
    }

    fn channel_high_water(&self, direct: &DirectCuda) -> Result<Vec<u64>, AttemptFailure> {
        let start = self.stream_layout.channel_high_water_offset;
        if start == 0 {
            return Ok(Vec::new());
        }
        let [peaks] = bounded_plane_words(
            &direct.stream,
            [(
                &self.planes[25],
                start,
                self.stream_layout.channel_count,
                "channel high-water",
            )],
        )?;
        Ok(peaks)
    }

    /// Decode all LPs after a successful attempt, or just the LPs selected by `owned`.
    /// Return TCP ledger seeds separately from resident packets and include only seeds
    /// whose source belongs to this slice.
    fn read_back<'module>(
        self,
        direct: &DirectCuda,
        module: &'module RoundModule,
        run_image: &mut RunImage<'_>,
        observation_mode: ObservationMode,
        owned: impl Fn(usize) -> bool,
        channel_floors: Option<&crate::device_capacity::ChannelCapacityFloors>,
    ) -> Result<(Decoded, &'module CudaFunction), AttemptFailure> {
        let image = run_image.image();
        let stream = &direct.stream;
        // Release unused planes now and the others as their reads finish. This reduces
        // the memory held alongside the decoded result.
        let mut planes = self.planes.into_iter().map(Some).collect::<Vec<_>>();
        release_planes(&mut planes, &UNREAD_PLANES);

        // Batch copies in dependency order. Read fixed-width planes first, then use the
        // parameters to locate the metadata for each arena. `DirectCuda::compact` gathers
        // live records in decoder order, including rings that wrap around.
        let mut whole = Vec::with_capacity(WHOLE_PLANES.len());
        let mut readback_error = None;
        for index in WHOLE_PLANES {
            let plane = live_plane(&planes, index);
            match plane.result_words(0..plane.len()) {
                Ok(words) => whole.push(words),
                Err(error) => {
                    readback_error = Some(driver_error(
                        format!("result plane {index} readback"),
                        error,
                    ));
                    break;
                }
            }
        }
        stream
            .synchronize()
            .map_err(|error| driver_error("result-plane readback synchronization", error))?;
        if let Some(error) = readback_error {
            return Err(error.into());
        }
        let [
            params,
            node_state,
            generators,
            fel_meta,
            queue_meta,
            in_service,
            summary_words,
            lp_state,
            observation_meta,
            scheduler_state,
        ]: [Vec<u64>; 10] = whole
            .try_into()
            .expect("one readback per decoded fixed-width plane");
        #[cfg(feature = "cuda-test-hooks")]
        {
            let [rows] = bounded_plane_words(
                stream,
                [(
                    live_plane(&planes, 25),
                    params[PARAM_MERGE_AUDIT_OFFSET] as usize,
                    self.node_count
                        .saturating_mul(crate::merge_audit::MERGE_AUDIT_WORDS),
                    "merge audit rows",
                )],
            )?;
            crate::merge_audit::record(&rows);
        }
        release_planes(&mut planes, &WHOLE_PLANES);

        let node_count = image.nodes.len();
        let flow_count = image.flows.len();
        let flow_rows = FlowRows::from_params(&params);
        // A whole run also emits a channel warm start when the plan clipped a ring. Its peaks
        // immediately follow the ring metadata, so the same readback covers both.
        let meta_words = self.stream_layout.stream_count * ARENA_META_WORDS;
        let peak_words =
            if channel_floors.is_some() && self.stream_layout.channel_high_water_offset != 0 {
                self.stream_layout.channel_count
            } else {
                0
            };
        let [receiver_state, ledger_meta, stream_state] = bounded_plane_words(
            stream,
            [
                (
                    live_plane(&planes, 28),
                    params[PARAM_RECEIVER_OFFSET] as usize,
                    flow_rows.target_count().saturating_mul(TCP_RECEIVER_WORDS),
                    "per-flow TCP receiver state",
                ),
                (
                    live_plane(&planes, 28),
                    params[PARAM_LEDGER_META_OFFSET] as usize,
                    flow_rows
                        .source_count()
                        .saturating_mul(TCP_LEDGER_META_WORDS),
                    "per-flow TCP ledger metadata",
                ),
                (
                    live_plane(&planes, 25),
                    0,
                    meta_words + peak_words,
                    "per-stream ring metadata",
                ),
            ],
        )?;
        let channel_warm_start = channel_floors
            .map(|floors| floors.converged_with_high_water(&stream_state[meta_words..]))
            .unwrap_or_default();
        // Read stage rows only when the plan includes a stage region.
        let stage_rows = if params[PARAM_STAGE_OFFSET] != NONE {
            let [rows] = bounded_plane_words(
                stream,
                [(
                    live_plane(&planes, 28),
                    params[PARAM_STAGE_OFFSET] as usize,
                    crate::device_stage::stage_row_words(image),
                    "stage region rows",
                )],
            )?;
            Some(rows)
        } else {
            None
        };
        // Read the RoCE receiver region only when present (stopping before any spray region).
        let spray_offset = params
            .get(PARAM_SPRAY_OFFSET)
            .copied()
            .filter(|&off| image.has_spray() && off != NONE)
            .map(|off| off as usize);
        let roce_region = if params[PARAM_ROCE_OFFSET] != NONE {
            // The region ends where the Swift or the spray region starts.
            let start = params[PARAM_ROCE_OFFSET] as usize;
            let end = self
                .swift_region
                .map(|region| region.offset)
                .or(spray_offset)
                .or(self.hpcc_offset)
                .unwrap_or_else(|| live_plane(&planes, 28).len());
            let [region] = bounded_plane_words(
                stream,
                [(
                    live_plane(&planes, 28),
                    start,
                    end.saturating_sub(start),
                    "RoCE receiver region",
                )],
            )?;
            Some(region)
        } else {
            None
        };
        let swift_region = if let Some(layout) = self.swift_region {
            if layout.receiver_words > 0 {
                let [region] = bounded_plane_words(
                    stream,
                    [(
                        live_plane(&planes, 28),
                        layout.offset,
                        layout.receiver_words,
                        "Swift receiver region",
                    )],
                )?;
                Some(region)
            } else {
                None
            }
        } else {
            None
        };
        let spray_region = if let Some(start) = spray_offset {
            let words = crate::device_spray::spray_region_words(image)
                .ok_or_else(|| CudaError::Validation("spray region size overflows usize".into()))?;
            let [region] = bounded_plane_words(
                stream,
                [(live_plane(&planes, 28), start, words, "spray region")],
            )?;
            Some((start, region))
        } else {
            None
        };
        let hpcc_region = if let Some(offset) = self.hpcc_offset {
            let [region] = bounded_plane_words(
                stream,
                [(
                    live_plane(&planes, 28),
                    offset,
                    live_plane(&planes, 28).len().saturating_sub(offset),
                    "HPCC INT/history region",
                )],
            )?;
            Some((offset, region))
        } else {
            None
        };

        // `stream_state`'s ring metadata is on the host; the rest of the plane is device scratch.
        release_planes(&mut planes, &[25]);

        let fel_plan = arena_compaction_plan(
            "FEL record",
            CompactionShape::Linear,
            EVENT_WORDS,
            live_plane(&planes, 8).len(),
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
            live_plane(&planes, QUEUE_RECORDS_PLANE).len(),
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
            live_plane(&planes, 26).len(),
            0..self.stream_layout.service_stream_base,
            &stream_state,
        )?;
        let service_stream_plan = stream_compaction_plan(
            "service stream record",
            SERVICE_EVENT_WORDS,
            live_plane(&planes, 26).len(),
            self.stream_layout.service_stream_base..self.stream_layout.generator_stream_base,
            &stream_state,
        )?;
        let generator_stream_plan = stream_compaction_plan(
            "generator stream record",
            GENERATOR_EVENT_WORDS,
            live_plane(&planes, 26).len(),
            self.stream_layout.generator_stream_base..self.stream_layout.stream_count,
            &stream_state,
        )?;
        // The two `tcp_state` record arenas already carry WORD offsets, so they are planned
        // directly rather than through `arena_compaction_plan`'s record-offset conversion.
        let ledger_plan = CompactionPlan::new(
            "TCP segment ledger",
            CompactionShape::Ring,
            TCP_LEDGER_RECORD_WORDS,
            (0..flow_rows.source_count())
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
            live_plane(&planes, 28).len(),
        )
        .map_err(compaction_error)?;
        let receiver_range_plan = CompactionPlan::new(
            "TCP receiver range",
            CompactionShape::Linear,
            TCP_RANGE_WORDS,
            (0..flow_rows.target_count())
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
            live_plane(&planes, 28).len(),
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
                live_plane(&planes, plane).len(),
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

        let (gathered, gather) = direct.compact(
            module,
            &[
                (live_plane(&planes, 8), &fel_plan),
                (live_plane(&planes, QUEUE_RECORDS_PLANE), &queue_plan),
                (live_plane(&planes, 26), &channel_stream_plan),
                (live_plane(&planes, 26), &service_stream_plan),
                (live_plane(&planes, 26), &generator_stream_plan),
                (live_plane(&planes, 28), &ledger_plan),
                (live_plane(&planes, 28), &receiver_range_plan),
                (live_plane(&planes, 15), &observed_plan),
                (live_plane(&planes, 16), &departure_plan),
                (live_plane(&planes, 17), &arrival_plan),
            ],
        )?;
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

        // Reuse the consumed image's host and switch states or clone the owned ones of a
        // borrowed image. Each decoder must read the input state before overwriting it.
        let (mut host_states, mut switch_states) = match run_image {
            RunImage::Borrowed(image) => clone_owned_states(image, &owned),
            RunImage::Validated(_) => run_image.take_states(),
        };
        let image = run_image.image();
        if let Some(rows) = &stage_rows {
            crate::device_stage::decode_stage_rows(rows, image, &mut host_states).map_err(
                |_| CudaError::DeviceExecution {
                    code: 96,
                    node: None,
                },
            )?;
        }
        if let Some(region) = &roce_region {
            let decoded = if flow_rows.is_partitioned() {
                let receivers = host_states
                    .iter_mut()
                    .filter_map(|host| host.roce_receivers.as_deref_mut())
                    .flatten()
                    .filter(|receiver| flow_rows.target(receiver.flow.0 as usize).is_some());
                crate::device_mechanism::decode_roce_receiver_rows(region, receivers)
            } else {
                crate::device_mechanism::decode_roce_receivers(region, &mut host_states)
            };
            decoded.map_err(|_| CudaError::DeviceExecution {
                code: 96,
                node: None,
            })?;
        }
        let mut resident = BTreeMap::new();
        let mut live_spray_choices = BTreeMap::new();
        let has_spray = spray_region.is_some();
        let mut ledger = BTreeMap::new();
        resident.extend(
            self.orphan_packets
                .iter()
                .map(|&packet| (packet.id, packet)),
        );
        for node in &image.nodes {
            let lp = node.id.0 as usize;
            if !owned(lp) {
                continue;
            }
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
                    "CUDA switch {:?} queue byte counter diverged from its contents",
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
                        let offset = flow_rows
                            .source(generator.flow.0 as usize)
                            .expect("owned host owns its generator")
                            * GENERATOR_WORDS;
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
                        match &mut generator.kind {
                            FlowGeneratorKind::Constant(_) => {}
                            FlowGeneratorKind::Tcp(tcp) => {
                                tcp.total_bytes = generators[offset + 12];
                                tcp.mss_bytes = generators[offset + 13];
                                tcp.ack_size_bytes = generators[offset + 14];
                                tcp.next_sequence = generators[offset + 15];
                                tcp.highest_ack = generators[offset + 16];
                                tcp.bytes_in_flight = generators[offset + 17];
                                tcp.duplicate_acks = generators[offset + 18];
                                tcp.recovery_high_sequence = generators[offset + 19];
                                tcp.last_attempt = PayloadId(generators[offset + 20]);
                                tcp.timer_generation = generators[offset + 21];
                                tcp.active_timer =
                                    (generators[offset + 22] != 0).then(|| TcpTimerState {
                                        attempt: PayloadId(generators[offset + 23]),
                                        sequence: generators[offset + 24],
                                        deadline_ns: generators[offset + 25],
                                        generation: generators[offset + 26],
                                        rto_ns: generators[offset + 27],
                                    });
                                tcp.srtt_ns = generators[offset + 28];
                                tcp.rtt_var_ns = generators[offset + 29];
                                tcp.rto_ns = generators[offset + 30];
                                tcp.control =
                                    decode_control(&generators[offset + 31..offset + 43])?;
                            }
                            FlowGeneratorKind::Rate(rate) => {
                                rate.first_pacing_time_ns = generators[offset + 12];
                                rate.pacing_interval_ns = generators[offset + 13];
                                rate.packet_size_bytes = generators[offset + 14];
                                rate.total_bytes = generators[offset + 15];
                                rate.rate_numerator_bits_per_second = generators[offset + 16];
                                rate.rate_denominator = generators[offset + 17];
                                rate.credit_quanta = u128::from(generators[offset + 18])
                                    | (u128::from(generators[offset + 19]) << 64);
                            }
                            FlowGeneratorKind::Dcqcn(dcqcn) => {
                                crate::device_mechanism::decode_dcqcn_generator(
                                    &generators[offset..offset + GENERATOR_WORDS],
                                    dcqcn,
                                )
                                .map_err(|_| {
                                    CudaError::DeviceExecution {
                                        code: 96,
                                        node: Some(node.id),
                                    }
                                })?;
                            }
                            FlowGeneratorKind::Roce(roce) => {
                                crate::device_mechanism::decode_roce_generator(
                                    &generators[offset..offset + GENERATOR_WORDS],
                                    roce,
                                )
                                .map_err(|_| {
                                    CudaError::DeviceExecution {
                                        code: 96,
                                        node: Some(node.id),
                                    }
                                })?;
                            }
                            FlowGeneratorKind::Swift(swift) => {
                                crate::device_mechanism::decode_swift_generator(
                                    &generators[offset..offset + GENERATOR_WORDS],
                                    swift,
                                )
                                .map_err(|_| {
                                    CudaError::DeviceExecution {
                                        code: 96,
                                        node: Some(node.id),
                                    }
                                })?;
                            }
                            FlowGeneratorKind::Hpcc(hpcc) => {
                                crate::device_hpcc::decode_hpcc_generator(
                                    &generators[offset..offset + GENERATOR_WORDS],
                                    hpcc,
                                )
                                .map_err(|_| {
                                    CudaError::DeviceExecution {
                                        code: 96,
                                        node: Some(node.id),
                                    }
                                })?;
                            }
                        }
                    }
                    for receiver in &mut state.tcp_receivers {
                        // Index contiguous receiver rows from the start of the copied region.
                        // The gather packs their out-of-order ranges separately.
                        let local = flow_rows
                            .target(receiver.flow.0 as usize)
                            .expect("receiver belongs to its host");
                        let row = local * TCP_RECEIVER_WORDS;
                        receiver.ack_size_bytes = receiver_state[row + 2];
                        receiver.next_expected_sequence = receiver_state[row + 3];
                        let range_base = receiver_range_plan.destination(local);
                        receiver.out_of_order = (0..receiver_range_plan.count(local))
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
                        let row = flow_rows
                            .target(receiver.flow.0 as usize)
                            .expect("receiver belongs to its host")
                            * TCP_RECEIVER_WORDS;
                        crate::device_mechanism::decode_dcqcn_receiver(
                            &receiver_state[row..row + TCP_RECEIVER_WORDS],
                            receiver,
                        )
                        .map_err(|_| CudaError::DeviceExecution {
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
                        .map_err(CudaError::Validation)?;
                    } else if let Some(credit_offset) =
                        crate::device_credit::credit_region_offset(params[PARAM_PFC_OFFSET])
                    {
                        crate::device_credit::restore_host_credit(
                            &scheduler_state,
                            credit_offset,
                            lp,
                            state,
                        )
                        .map_err(CudaError::Validation)?;
                    }
                }
                NodeKind::Switch => {
                    let state = &mut switch_states[node.state_slot as usize];
                    if let Some(switch_queue) = state.queues.first_mut() {
                        switch_queue.queue = queue.iter().map(|packet| packet.id).collect();
                        switch_queue.in_service = service.map(|packet| packet.id);
                        switch_queue.tx_ready_pending = node_state[base + 3] != 0;
                        restore_device_scheduler(lp, image.seed, &scheduler_state, switch_queue)
                            .map_err(CudaError::Validation)?;
                        if let Some(pfc_offset) =
                            crate::device_credit::pfc_region_offset(params[PARAM_PFC_OFFSET])
                        {
                            crate::device_pfc::restore_pfc_queue(
                                &scheduler_state,
                                pfc_offset,
                                lp,
                                switch_queue,
                            )
                            .map_err(CudaError::Validation)?;
                        } else if let Some(credit_offset) =
                            crate::device_credit::credit_region_offset(params[PARAM_PFC_OFFSET])
                        {
                            crate::device_credit::restore_credit_queue(
                                &scheduler_state,
                                credit_offset,
                                lp,
                                switch_queue,
                            )
                            .map_err(CudaError::Validation)?;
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
            let decoded = if flow_rows.is_partitioned() {
                let receivers = host_states
                    .iter_mut()
                    .filter_map(|host| host.swift_receivers.as_deref_mut())
                    .flat_map(|swift| swift.receivers.iter_mut())
                    .filter(|receiver| flow_rows.target(receiver.flow.0 as usize).is_some());
                crate::device_mechanism::decode_swift_receiver_rows(region, receivers)
            } else {
                crate::device_mechanism::decode_swift_receivers(region, &mut host_states)
            };
            decoded.map_err(|_| CudaError::DeviceExecution {
                code: 96,
                node: None,
            })?;
        }
        if let Some((offset, region)) = &hpcc_region {
            crate::device_hpcc::decode_hpcc_region(
                region,
                *offset,
                image,
                &mut host_states,
                &mut switch_states,
            )
            .map_err(|_| CudaError::DeviceExecution {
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
                if has_spray && event.kind == EventKind::RemoteArrival {
                    if let Some(val) = crate::device_spray::decode_spray_bits(record[10]) {
                        live_spray_choices.insert(packet.id, val);
                    }
                }
                if event.kind != EventKind::RetransmissionTimeout {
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
                if has_spray && event.kind == EventKind::RemoteArrival {
                    if let Some(val) = crate::device_spray::decode_spray_bits(record[10]) {
                        live_spray_choices.insert(packet.id, val);
                    }
                }
                resident.insert(packet.id, packet);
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
                    return Err(CudaError::DeviceExecution {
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
                    let packet = decode_packet_fields(&record[7..14])?;
                    resident.insert(packet.id, packet);
                }
                pending_events.push(event);
            }
        }
        for (flow, descriptor) in image.flows.iter().enumerate() {
            let Some(row) = flow_rows.source(flow) else {
                continue;
            };
            let base = generator_stream_plan.destination(row);
            let target = descriptor.source.0;
            for index in 0..generator_stream_plan.count(row) {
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
                if has_spray && event.kind == EventKind::RemoteArrival {
                    if let Some(val) = crate::device_spray::decode_spray_bits(record[10]) {
                        live_spray_choices.insert(packet.id, val);
                    }
                }
                resident.insert(packet.id, packet);
                pending_events.push(event);
            }
        }
        pending_events.sort_unstable_by_key(|event| event.key);
        for flow in 0..flow_count {
            let Some(local) = flow_rows.source(flow) else {
                continue;
            };
            // Canonical decode: logical order, not physical. The ring was already resolved by the
            // gather, which applies `tcp_ledger_ring::ledger_record_slot`'s own arithmetic.
            let base = ledger_plan.destination(local);
            for index in 0..ledger_plan.count(local) {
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
                ledger.entry(packet.id).or_insert(packet);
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
            let mut keyed_departures = Vec::with_capacity(departure_words.len() / DEPARTURE_WORDS);
            let mut keyed_arrivals = Vec::with_capacity(arrival_words.len() / ARRIVAL_WORDS);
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
            departures = keyed_departures;
            keyed_arrivals.sort_unstable_by_key(|(key, _)| *key);
            arrivals = keyed_arrivals;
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
        Ok((
            Decoded {
                host_states,
                switch_states,
                summary,
                resident,
                ledger,
                observed_packets,
                departures,
                arrivals,
                pending_events,
                lp_state,
                channel_warm_start,
                spray,
            },
            gather,
        ))
    }
}

/// What readback decoded from a successful attempt, before it is shaped as a whole run's result or
/// as one partition's slice. The departures and arrivals are keyed and in key order.
struct Decoded {
    host_states: Vec<crate::HostState>,
    switch_states: Vec<crate::SwitchState>,
    summary: RunSummary,
    resident: BTreeMap<PayloadId, PacketDescriptor>,
    /// The TCP segment-ledger seeds (resident only where no other resident has their id).
    ledger: BTreeMap<PayloadId, PacketDescriptor>,
    observed_packets: BTreeMap<PayloadId, PacketDescriptor>,
    departures: Vec<(EventKey, PacketDeparture)>,
    arrivals: Vec<(EventKey, PacketArrivalObservation)>,
    pending_events: Vec<Event>,
    lp_state: Vec<u64>,
    channel_warm_start: Vec<(usize, usize)>,
    spray: Option<Box<crate::SprayRunState>>,
}

/// The maximum attempt DAG, in launch order.
///
/// Each full-grid `_sweep` computes per-block partials. A single block combines them in
/// the next launch. The launch boundary supplies the barrier between blocks.
///
/// The horizon sweep resets LPs and snapshots channels. Its combine builds the worklist.
/// Heap plans run all ten kernels. Streams skip prefix and scatter. Summary streams without
/// HPCC also skip both final checks because their merge cannot raise an LP error.
const KERNEL_NAMES: [&str; 10] = [
    "days_horizon_sweep",
    "days_horizon",
    "days_round",
    "days_round_control_sweep",
    "days_round_control",
    "days_exchange_prefix",
    "days_exchange_scatter",
    "days_exchange_merge",
    "days_round_finalize_sweep",
    "days_round_finalize",
];
/// The readback gather runs only after the attempt passes the error screen. It uses its
/// own argument layout and runs outside the captured graph.
const COMPACT_KERNEL_NAME: &str = "days_compact_gather";
/// Position of `days_round` in [`KERNEL_NAMES`]. Both mechanisms builds substitute
/// [`MECHANISMS_ROUND_KERNEL_NAME`] here.
const ROUND_KERNEL_INDEX: usize = 2;
/// Round entry point shared by the PFC and credit specializations of [`crate::RoundKernel`].
const MECHANISMS_ROUND_KERNEL_NAME: &str = "days_round_mechanisms";
// Each thread gathers one entity's live records. A block of 256 uses whole warps
// without reserving the maximum block footprint. Block size does not affect the output.
const COMPACT_THREADS_PER_BLOCK: usize = 256;
/// Kernels with fixed block sizes, independent of the requested drain width.
const CONTROL_KERNELS: [usize; 7] = [0, 1, 3, 4, 5, 8, 9];
/// Each sweep produces [`crate::device_sizing::CONTROL_SWEEP_BLOCKS`] partials.
const SWEEP_KERNELS: [usize; 3] = [0, 3, 8];
const PARALLEL_KERNELS: [usize; 3] = [2, 6, 7];
const EXCHANGE_PREFIX_KERNEL_INDEX: usize = 5;
const EXCHANGE_SCATTER_KERNEL_INDEX: usize = 6;
const EXCHANGE_MERGE_KERNEL_INDEX: usize = 7;
const TRACKED_MERGE_KERNEL_NAME: &str = "days_exchange_merge_tracked";
const FINALIZE_SWEEP_KERNEL_INDEX: usize = 8;
const FINALIZE_KERNEL_INDEX: usize = 9;

/// Whether the attempt DAG of a plan launches entry `index` of [`KERNEL_NAMES`]. Both inputs are
/// lowered-plan policy ([`crate::device_sizing::finalize_sweep_required`],
/// [`crate::device_sizing::staged_exchange_required`]), decided once per run.
const fn attempt_kernel_launched(
    index: usize,
    finalize_sweep_required: bool,
    staged_exchange_required: bool,
) -> bool {
    match index {
        FINALIZE_SWEEP_KERNEL_INDEX | FINALIZE_KERNEL_INDEX => finalize_sweep_required,
        EXCHANGE_PREFIX_KERNEL_INDEX | EXCHANGE_SCATTER_KERNEL_INDEX => staged_exchange_required,
        _ => true,
    }
}

struct DirectCuda {
    /// The device's context. Each run loads its round module into it.
    context: Arc<CudaContext>,
    /// Serializes runs on this device. It schedules device access rather than protecting Rust
    /// state, so a panic while it is held must not prevent later runs. A run holds it from its
    /// round module's load to that module's unload ([`HeldRoundModule`]).
    execution: Mutex<()>,
    stream: Arc<CudaStream>,
    /// Test-only: the round modules currently loaded in this device's context.
    #[cfg(feature = "cuda-test-hooks")]
    live_round_modules: Arc<AtomicUsize>,
    initialization_timings: CudaInitializationTimings,
    provisioning: CudaProvisioning,
}

/// One run's CUDA module and kernel handles.
///
/// Direct runs select the plain module or one of the PFC and credit mechanisms modules.
/// Each provides the ten attempt slots and readback gather. The first clipped attempt
/// also resolves the tracked merge. Every graph and gather in the run uses that same module.
///
/// [`HeldRoundModule`] keeps other runs from loading a second module into the same context
/// during buffer allocation, graph capture, execution or readback, including across retries.
struct RoundModule {
    /// The round-kernel build this module carries.
    build: RoundKernel,
    /// The resident module. Its functions share this handle and unload with it.
    handle: Arc<CudaModule>,
    /// Resolved on the first clipped attempt and reused by this run.
    tracked_merge: OnceCell<Result<CudaFunction, cudarc::driver::DriverError>>,
    /// The attempt DAG in [`KERNEL_NAMES`] order, with this module's round kernel at
    /// [`ROUND_KERNEL_INDEX`].
    functions: Vec<CudaFunction>,
    /// The readback gather from this module.
    compact_function: CudaFunction,
    /// Test-only: counts this module as loaded until it is dropped.
    #[cfg(feature = "cuda-test-hooks")]
    _live: LiveRoundModule,
}

/// Test-only: one loaded round module's entry in its device's live count. The count only observes
/// loads and unloads for the tests; no production path reads it.
#[cfg(feature = "cuda-test-hooks")]
struct LiveRoundModule(Arc<AtomicUsize>);

#[cfg(feature = "cuda-test-hooks")]
impl LiveRoundModule {
    fn register(live: &Arc<AtomicUsize>) -> Self {
        live.fetch_add(1, Ordering::SeqCst);
        record_run_step("module_loaded");
        Self(Arc::clone(live))
    }
}

#[cfg(feature = "cuda-test-hooks")]
impl Drop for LiveRoundModule {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::SeqCst);
        record_run_step("module_unloaded");
    }
}

/// What one run holds on its device from its start, before its first plan, until it ends: its
/// round module and the device's execution guard.
///
/// The module is loaded and unloaded under the guard. The guard is what makes "exactly one round
/// module in the context" hold: a concurrent run on the same device waits for it before loading
/// its own module, so it cannot load the other build's module during this run's setup, between
/// its capacity-retry attempts, or during its rounds.
///
/// A value the run owns and drops. Fields drop in
/// declaration order: the module is unloaded first, then the guard is released.
struct HeldRoundModule<'device> {
    module: RoundModule,
    /// Host time [`RoundModule::load`] took.
    load_ns: u64,
    _execution_guard: MutexGuard<'device, ()>,
}

impl RoundModule {
    /// The embedded fatbin of `build`'s module, for every one of [`KERNEL_TARGETS`].
    fn fatbin(
        build: RoundKernel,
        credit: bool,
        selective: bool,
        spray: bool,
        swift: bool,
        hpcc: bool,
    ) -> &'static [u8] {
        match build {
            RoundKernel::Plain => {
                include_bytes!(concat!(env!("OUT_DIR"), "/days_cuda_kernels.fatbin"))
            }
            RoundKernel::Mechanisms if swift && selective && credit => include_bytes!(concat!(
                env!("OUT_DIR"),
                "/days_cuda_kernels_swift_selective_credit.fatbin"
            )),
            RoundKernel::Mechanisms if swift && selective => include_bytes!(concat!(
                env!("OUT_DIR"),
                "/days_cuda_kernels_swift_selective.fatbin"
            )),
            RoundKernel::Mechanisms if swift && credit => include_bytes!(concat!(
                env!("OUT_DIR"),
                "/days_cuda_kernels_swift_credit.fatbin"
            )),
            RoundKernel::Mechanisms if swift => {
                include_bytes!(concat!(env!("OUT_DIR"), "/days_cuda_kernels_swift.fatbin"))
            }
            RoundKernel::Mechanisms if hpcc && credit => include_bytes!(concat!(
                env!("OUT_DIR"),
                "/days_cuda_kernels_hpcc_credit.fatbin"
            )),
            RoundKernel::Mechanisms if hpcc => {
                include_bytes!(concat!(env!("OUT_DIR"), "/days_cuda_kernels_hpcc.fatbin"))
            }
            RoundKernel::Mechanisms if spray && credit => include_bytes!(concat!(
                env!("OUT_DIR"),
                "/days_cuda_kernels_spray_credit.fatbin"
            )),
            RoundKernel::Mechanisms if spray => {
                include_bytes!(concat!(env!("OUT_DIR"), "/days_cuda_kernels_spray.fatbin"))
            }
            RoundKernel::Mechanisms if selective && credit => include_bytes!(concat!(
                env!("OUT_DIR"),
                "/days_cuda_kernels_selective_credit.fatbin"
            )),
            RoundKernel::Mechanisms if selective => include_bytes!(concat!(
                env!("OUT_DIR"),
                "/days_cuda_kernels_selective.fatbin"
            )),
            RoundKernel::Mechanisms if credit => {
                include_bytes!(concat!(env!("OUT_DIR"), "/days_cuda_kernels_credit.fatbin"))
            }
            RoundKernel::Mechanisms => include_bytes!(concat!(
                env!("OUT_DIR"),
                "/days_cuda_kernels_mechanisms.fatbin"
            )),
        }
    }

    /// Loads `build`'s module into the device's context, resolves the default DAG and gather, and
    /// checks the control kernels' thread limits. Fail-closed: any failure is returned before a
    /// kernel can be launched from the module.
    ///
    /// The caller holds the device's execution guard.
    fn load(
        direct: &DirectCuda,
        build: RoundKernel,
        credit: bool,
        selective: bool,
        spray: bool,
        swift: bool,
        hpcc: bool,
    ) -> Result<Self, CudaError> {
        Self::load_from(
            direct,
            build,
            Self::fatbin(build, credit, selective, spray, swift, hpcc),
        )
    }

    /// Loads the supplied fatbin and resolves the round entry point for `build`.
    /// Partitioned runs supply their own fatbin with the mechanisms round kernel.
    fn load_from(
        direct: &DirectCuda,
        build: RoundKernel,
        fatbin: &'static [u8],
    ) -> Result<Self, CudaError> {
        let module = direct
            .context
            .load_module(Ptx::from_binary(fatbin.to_vec()))
            .map_err(|error| {
                driver_error(
                    format!("embedded {build:?} round-module fatbin load"),
                    error,
                )
            })?;
        let functions = (0..KERNEL_NAMES.len())
            .map(|index| {
                let name = round_kernel_name(index, build, false);
                module
                    .load_function(name)
                    .map_err(|error| driver_error(format!("kernel `{name}` load"), error))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let compact_function = module
            .load_function(COMPACT_KERNEL_NAME)
            .map_err(|error| driver_error(format!("kernel `{COMPACT_KERNEL_NAME}` load"), error))?;
        let loaded = Self {
            build,
            handle: module,
            tracked_merge: OnceCell::new(),
            functions,
            compact_function,
            #[cfg(feature = "cuda-test-hooks")]
            _live: LiveRoundModule::register(&direct.live_round_modules),
        };
        // Only the parallel kernels depend on the LP count or requested thread count.
        let configs = attempt_launch_configs(1, 1)?;
        for index in CONTROL_KERNELS {
            let required = configs[index].block_dim.0 as usize;
            let supported = loaded.functions[index]
                .max_threads_per_block()
                .map_err(|error| {
                    driver_error(
                        format!("kernel `{}` thread limit query", KERNEL_NAMES[index]),
                        error,
                    )
                })? as usize;
            if supported < required {
                return Err(CudaError::Unavailable(format!(
                    "kernel `{}` supports only {supported} threads per block; {required} are required \
                     by its deterministic reduction",
                    KERNEL_NAMES[index]
                )));
            }
        }
        Ok(loaded)
    }

    /// The attempt DAG's functions in [`KERNEL_NAMES`] order, all from this module.
    fn attempt_functions(
        &self,
        buffers: &CudaBuffers,
    ) -> Result<[&CudaFunction; KERNEL_NAMES.len()], CudaError> {
        let mut functions = std::array::from_fn(|index| &self.functions[index]);
        if buffers.stream_layout.channel_high_water_offset != 0 {
            functions[EXCHANGE_MERGE_KERNEL_INDEX] = self
                .tracked_merge
                .get_or_init(|| self.handle.load_function(TRACKED_MERGE_KERNEL_NAME))
                .as_ref()
                .map_err(|error| {
                    driver_error(format!("kernel `{TRACKED_MERGE_KERNEL_NAME}` load"), *error)
                })?;
        }
        Ok(functions)
    }

    /// Test-only: the kernel `function` is, if this module's vectors hold this very
    /// `CudaFunction`: the name it was loaded under.
    #[cfg(feature = "cuda-test-hooks")]
    fn identify(&self, function: &CudaFunction) -> Option<&'static str> {
        if let Some(index) = self
            .functions
            .iter()
            .position(|candidate| std::ptr::eq(candidate, function))
        {
            return Some(round_kernel_name(index, self.build, false));
        }
        if matches!(self.tracked_merge.get(), Some(Ok(tracked)) if std::ptr::eq(tracked, function))
        {
            return Some(TRACKED_MERGE_KERNEL_NAME);
        }
        std::ptr::eq(&self.compact_function, function).then_some(COMPACT_KERNEL_NAME)
    }
}

impl DirectCuda {
    /// Queries the memory budget for one plan using [`plan_memory_limit`].
    ///
    /// Synchronize the stream first. If a discarded attempt used `cuMemFreeAsync`, its
    /// buffers may still be in the default pool. With a zero release threshold, synchronization
    /// returns those bytes to the free count before the next attempt checks its budget.
    fn device_memory_limit(
        &self,
        configured: Option<usize>,
        host_bytes: usize,
    ) -> Result<usize, CudaError> {
        self.stream
            .synchronize()
            .map_err(|error| driver_error("device memory query synchronization", error))?;
        let (free, total) = self
            .context
            .mem_get_info()
            .map_err(|error| driver_error("device memory query", error))?;
        Ok(plan_memory_limit(
            self.provisioning,
            free,
            total,
            configured,
            host_bytes,
        ))
    }

    fn execution_guard(&self) -> MutexGuard<'_, ()> {
        self.execution
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    /// Acquires the device's execution guard before loading the selected module. A concurrent
    /// run on this device must wait until the current run unloads its module, even if the
    /// current run is still planning. A load or thread-limit failure drops any loaded module
    /// and releases the guard before returning the error.
    fn hold_round_module(
        &self,
        build: RoundKernel,
        credit: bool,
        selective: bool,
        spray: bool,
        swift: bool,
        hpcc: bool,
    ) -> Result<HeldRoundModule<'_>, CudaError> {
        let execution_guard = self.execution_guard();
        let load_started = Instant::now();
        let module = RoundModule::load(self, build, credit, selective, spray, swift, hpcc)?;
        Ok(HeldRoundModule {
            module,
            load_ns: duration_ns(load_started.elapsed()),
            _execution_guard: execution_guard,
        })
    }

    fn new(device_index: usize) -> Result<Self, CudaError> {
        let setup_started = Instant::now();
        let context = CudaContext::new(device_index)
            .map_err(|error| driver_error(format!("device {device_index} context"), error))?;
        let stream = context
            .new_stream()
            .map_err(|error| driver_error("non-blocking execution stream", error))?;
        // This backend owns one stream per device, retains every buffer until that stream is
        // synchronized, and serializes executions per device. Automatic cross-stream event tracking would
        // add event nodes to graph capture without providing any safety here.
        unsafe {
            context.disable_event_tracking();
        }
        let context_stream_setup_ns = duration_ns(setup_started.elapsed());

        let (major, minor) = context
            .compute_capability()
            .map_err(|error| driver_error("compute capability query", error))?;
        let integrated = context
            .attribute(sys::CUdevice_attribute::CU_DEVICE_ATTRIBUTE_INTEGRATED)
            .map_err(|error| driver_error("integrated-memory capability query", error))?
            != 0;
        let managed_memory = context
            .attribute(sys::CUdevice_attribute::CU_DEVICE_ATTRIBUTE_MANAGED_MEMORY)
            .map_err(|error| driver_error("managed-memory capability query", error))?
            != 0;
        let concurrent_managed_access = context
            .attribute(sys::CUdevice_attribute::CU_DEVICE_ATTRIBUTE_CONCURRENT_MANAGED_ACCESS)
            .map_err(|error| driver_error("concurrent-managed-access capability query", error))?
            != 0;
        let provisioning =
            select_cuda_provisioning(integrated, managed_memory, concurrent_managed_access);
        if !KERNEL_TARGETS.contains(&(major, minor)) {
            return Err(CudaError::Unavailable(format!(
                "embedded kernels target {}, but device {device_index} reports sm_{major}{minor}",
                kernel_target_names()
            )));
        }

        Ok(Self {
            context,
            execution: Mutex::new(()),
            stream,
            #[cfg(feature = "cuda-test-hooks")]
            live_round_modules: Arc::new(AtomicUsize::new(0)),
            initialization_timings: CudaInitializationTimings {
                context_stream_setup_ns,
            },
            provisioning,
        })
    }

    /// Gathers each arena's live records into a dense buffer for readback.
    ///
    /// One launch per arena on the owning stream, then one synchronization for all of them. Every
    /// extent comes from [`CompactionPlan`], i.e. from device-written meta words; an arena whose
    /// device-written counts sum to zero is neither launched nor read.
    ///
    /// Returns one gathered word vector per request, in request order, and the gather handle the
    /// launches use (the run's launch record identifies it).
    fn compact<'module>(
        &self,
        module: &'module RoundModule,
        requests: &[(&CudaBuffer, &CompactionPlan)],
    ) -> Result<(Vec<Vec<u64>>, &'module CudaFunction), CudaError> {
        let compact_function = &module.compact_function;
        let mut destinations = Vec::with_capacity(requests.len());
        // The plan and argument buffers must outlive the launches, so they are retained here
        // rather than dropped at the end of each iteration.
        let mut retained = Vec::with_capacity(requests.len());
        for (source, plan) in requests {
            if plan.total_records() == 0 || plan.entity_count() == 0 {
                destinations.push(None);
                continue;
            }
            debug_assert!(plan.total_words() <= source.len());
            let destination =
                self.stream
                    .alloc_zeros::<u64>(plan.total_words())
                    .map_err(|error| {
                        driver_error(format!("{} compaction destination", plan.arena), error)
                    })?;
            crate::phase_marks::mark(
                "device_alloc",
                plan.total_words() * std::mem::size_of::<u64>(),
            );
            let plan_buffer =
                CudaBuffer::from_host(&self.stream, plan.plan_words(), self.provisioning).map_err(
                    |error| driver_error(format!("{} compaction plan", plan.arena), error),
                )?;
            let argument_buffer =
                CudaBuffer::from_host(&self.stream, plan.argument_words(), self.provisioning)
                    .map_err(|error| {
                        driver_error(format!("{} compaction arguments", plan.arena), error)
                    })?;
            let config = LaunchConfig {
                grid_dim: (
                    u32::try_from(
                        plan.entity_count()
                            .div_ceil(COMPACT_THREADS_PER_BLOCK)
                            .max(1),
                    )
                    .map_err(|_| {
                        CudaError::Validation(format!(
                            "{} compaction needs more blocks than a CUDA grid allows",
                            plan.arena
                        ))
                    })?,
                    1,
                    1,
                ),
                block_dim: (COMPACT_THREADS_PER_BLOCK as u32, 1, 1),
                shared_mem_bytes: 0,
            };
            let mut arguments = self.stream.launch_builder(compact_function);
            arguments.arg(&destination);
            arguments.arg(*source);
            arguments.arg(&plan_buffer);
            arguments.arg(&argument_buffer);
            unsafe { arguments.launch(config) }.map_err(|error| {
                driver_error(format!("{} compaction launch", plan.arena), error)
            })?;
            destinations.push(Some(destination));
            retained.push((plan_buffer, argument_buffer));
        }
        if destinations.iter().all(Option::is_none) {
            return Ok((
                requests.iter().map(|_| Vec::new()).collect(),
                compact_function,
            ));
        }

        let mut gathered = Vec::with_capacity(requests.len());
        let mut readback_error = None;
        for destination in &destinations {
            match destination {
                None => gathered.push(Vec::new()),
                Some(destination) => match self.stream.clone_dtoh(destination) {
                    Ok(words) => gathered.push(words),
                    Err(error) => {
                        readback_error = Some(driver_error("compacted arena readback", error));
                        break;
                    }
                },
            }
        }
        self.stream
            .synchronize()
            .map_err(|error| driver_error("compaction synchronization", error))?;
        drop(retained);
        let destination_bytes = destinations
            .iter()
            .flatten()
            .map(|destination| destination.len() * std::mem::size_of::<u64>())
            .sum();
        drop(destinations);
        crate::phase_marks::mark("device_free", destination_bytes);
        if let Some(error) = readback_error {
            return Err(error);
        }
        Ok((gathered, compact_function))
    }

    /// Captures and replays one attempt, launching every kernel from `module`, the run's own.
    fn run(
        &self,
        buffers: &CudaBuffers,
        config: CudaConfig,
        module: &RoundModule,
        progress: &mut Option<&mut dyn crate::Progress>,
    ) -> Result<CudaTiming, CudaError> {
        let round_kernel = module.build;
        let functions = module.attempt_functions(buffers)?;
        let parallel_threads = config.round_threads_per_block;
        let supported_parallel_threads = PARALLEL_KERNELS
            .iter()
            .map(|index| {
                functions[*index]
                    .max_threads_per_block()
                    .map(|value| value as usize)
                    .map_err(|error| {
                        driver_error(
                            format!(
                                "kernel `{}` thread limit query",
                                round_kernel_name(
                                    *index,
                                    round_kernel,
                                    buffers.stream_layout.channel_high_water_offset != 0
                                )
                            ),
                            error,
                        )
                    })
            })
            .collect::<Result<Vec<_>, _>>()?
            .into_iter()
            .min()
            .unwrap_or(0);
        if parallel_threads > supported_parallel_threads {
            return Err(CudaError::Validation(format!(
                "round_threads_per_block {parallel_threads} exceeds the supported maximum \
                 {supported_parallel_threads}"
            )));
        }

        let configs = attempt_launch_configs(buffers.node_count, parallel_threads)?;

        let wall_started = Instant::now();
        let capture_started = Instant::now();
        #[cfg(feature = "cuda-test-hooks")]
        let mut launched_kernels = Vec::new();
        let graph = self.capture_graph(
            buffers,
            &functions,
            round_kernel,
            &configs,
            config.attempts_per_graph_wave,
            #[cfg(feature = "cuda-test-hooks")]
            |function| launched_kernels.push(identify(&[module], function)),
        )?;
        let graph_capture_ns = duration_ns(capture_started.elapsed());
        record_run_step("graph_captured");
        #[cfg(feature = "cuda-test-hooks")]
        let round_modules_at_capture = self.live_round_modules.load(Ordering::SeqCst);

        let maximum_replays = buffers
            .dispatch_capacity
            .div_ceil(config.attempts_per_graph_wave)
            .max(1);
        let mut graph_replays = 0_u64;
        let mut wave_boundary_syncs = 0_u64;
        let mut mid_round_wave_boundary_syncs = 0_u64;
        let mut host_submit_ns = 0_u64;
        let mut device_ns = 0_u64;
        let mut encoded_attempts = 0_u64;

        for _ in 0..maximum_replays {
            let start = self
                .stream
                .record_event(Some(sys::CUevent_flags::CU_EVENT_DEFAULT))
                .map_err(|error| driver_error("graph-wave start event", error))?;
            let submitted = Instant::now();
            graph
                .launch()
                .map_err(|error| driver_error("CUDA Graph replay", error))?;
            host_submit_ns = host_submit_ns.saturating_add(duration_ns(submitted.elapsed()));
            if graph_replays == 0 {
                record_run_step("graph_launched");
            }
            let end = self
                .stream
                .record_event(Some(sys::CUevent_flags::CU_EVENT_DEFAULT))
                .map_err(|error| driver_error("graph-wave end event", error))?;
            let control = self
                .stream
                .clone_dtoh(&buffers.planes[0])
                .map_err(|error| driver_error("graph-wave control readback", error))?;
            // Queue the LP counter read only when due, before the existing wave wait.
            let sample = match progress.as_deref_mut() {
                Some(sink) if sink.ready() => {
                    let counters = self
                        .stream
                        .clone_dtoh(&buffers.planes[18])
                        .map_err(|error| driver_error("graph-wave progress readback", error))?;
                    Some((sink, counters))
                }
                _ => None,
            };
            // This is the explicit boundary synchronization counted below.
            self.stream.synchronize().map_err(|error| {
                driver_error("graph-wave control readback synchronization", error)
            })?;
            let elapsed_ms = start
                .elapsed_ms(&end)
                .map_err(|error| driver_error("graph-wave elapsed time", error))?;
            device_ns = device_ns.saturating_add((f64::from(elapsed_ms) * 1_000_000.0) as u64);
            graph_replays = graph_replays.saturating_add(1);
            wave_boundary_syncs = wave_boundary_syncs.saturating_add(1);
            encoded_attempts =
                encoded_attempts.saturating_add(config.attempts_per_graph_wave as u64);

            let done = control[CONTROL_DONE] != 0;
            let error = control[CONTROL_ERROR] != 0;
            let continuation = control[CONTROL_CONTINUATION] != 0;
            if let Some((sink, counters)) = sample.filter(|_| !error) {
                let events = counters
                    .as_chunks::<LP_STATE_WORDS>()
                    .0
                    .iter()
                    .take(buffers.node_count)
                    .map(|lp| u128::from(lp[1]))
                    .sum();
                sink.update(control[CONTROL_FRONTIER], events);
            }
            // Mirror partitioned CUDA (`cuda/partitioned.rs`): once a finished round brings
            // `CONTROL_ROUNDS` to `round_capacity`, every subsequent `days_horizon` returns
            // without setting `CONTROL_DONE`, so further graph replays do no work. Preserving
            // `!continuation` lets an unfinished round finish its continuations, and `finish()` /
            // `screen()` checks `CONTROL_ERROR` before `CONTROL_DONE` to preserve error precedence.
            let round_limit_reached =
                !continuation && control[CONTROL_ROUNDS] >= buffers.round_capacity as u64;
            if !done && !error && continuation {
                mid_round_wave_boundary_syncs = mid_round_wave_boundary_syncs.saturating_add(1);
            }
            if done || error || round_limit_reached {
                break;
            }
        }

        Ok(CudaTiming {
            encoded_attempts,
            graph_replays,
            wave_boundary_syncs,
            mid_round_wave_boundary_syncs,
            graph_capture_ns,
            host_submit_ns,
            device_ns,
            wall_ns: duration_ns(wall_started.elapsed()),
            round_kernel,
            #[cfg(feature = "cuda-test-hooks")]
            launched_kernels,
            #[cfg(feature = "cuda-test-hooks")]
            round_modules_at_capture,
        })
    }

    fn capture_graph(
        &self,
        buffers: &CudaBuffers,
        functions: &[&CudaFunction; KERNEL_NAMES.len()],
        round_kernel: RoundKernel,
        configs: &[LaunchConfig; KERNEL_NAMES.len()],
        attempts: usize,
        #[cfg(feature = "cuda-test-hooks")] mut record: impl FnMut(&CudaFunction),
    ) -> Result<CudaGraph, CudaError> {
        self.stream
            .begin_capture(sys::CUstreamCaptureMode::CU_STREAM_CAPTURE_MODE_THREAD_LOCAL)
            .map_err(|error| driver_error("CUDA Graph capture begin", error))?;

        let staged_exchange_required =
            crate::device_sizing::staged_exchange_required(buffers.memory_layout.streams_enabled);
        let captured = (|| {
            for _attempt in 0..attempts {
                for (index, (function, config)) in functions.iter().zip(configs).enumerate() {
                    if !attempt_kernel_launched(
                        index,
                        buffers.finalize_sweep_required,
                        staged_exchange_required,
                    ) {
                        continue;
                    }
                    launch_uniform(
                        &self.stream,
                        function,
                        buffers,
                        *config,
                        #[cfg(feature = "cuda-test-hooks")]
                        |launched| {
                            // Each wave repeats this DAG. Record its handles once.
                            if _attempt == 0 {
                                record(launched);
                            }
                        },
                    )
                    .map_err(|error| {
                        driver_error(
                            format!(
                                "capture `{}` launch",
                                round_kernel_name(
                                    index,
                                    round_kernel,
                                    buffers.stream_layout.channel_high_water_offset != 0
                                )
                            ),
                            error,
                        )
                    })?;
                }
            }
            Ok(())
        })();
        // cudarc's safe end_capture API currently exposes only the nonzero flag enum. UPLOAD is
        // valid only with cuGraphInstantiateWithParams, so use the semantics-preserving captured
        // stream priority flag here and explicitly upload below.
        let ended = self.stream.end_capture(
            sys::CUgraphInstantiate_flags::CUDA_GRAPH_INSTANTIATE_FLAG_USE_NODE_PRIORITY,
        );
        if let Err(error) = captured {
            let _ = ended;
            return Err(error);
        }
        let graph = ended
            .map_err(|error| driver_error("CUDA Graph capture end/instantiate", error))?
            .ok_or_else(|| CudaError::Unavailable("CUDA Graph capture returned no graph".into()))?;
        graph
            .upload()
            .map_err(|error| driver_error("CUDA Graph upload", error))?;
        Ok(graph)
    }
}

/// Test-only: `(module, kernel)` for each attempt kernel the graph captured from `functions`, in
/// DAG order, skipping the entries the plan omits ([`attempt_kernel_launched`]). Each entry
/// identifies the handle itself ([`identify`]), so a run that mixes modules is recorded as mixed.
#[cfg(feature = "cuda-test-hooks")]
fn launch_record(
    modules: &[&RoundModule],
    functions: &[&CudaFunction; KERNEL_NAMES.len()],
    finalize_sweep_required: bool,
    staged_exchange_required: bool,
) -> Vec<(RoundKernel, &'static str)> {
    functions
        .iter()
        .enumerate()
        .filter(|&(index, _)| {
            attempt_kernel_launched(index, finalize_sweep_required, staged_exchange_required)
        })
        .map(|(_, function)| identify(modules, function))
        .collect()
}

/// Test-only: the module and kernel `function` is, by handle identity: the one of `modules` whose
/// vectors hold this very `CudaFunction`, and the name it was loaded under. No answer is derived
/// from the run's selection. A run passes the one module it owns, so a launched handle that is
/// not that module's is a panic, not a record.
#[cfg(feature = "cuda-test-hooks")]
fn identify(modules: &[&RoundModule], function: &CudaFunction) -> (RoundKernel, &'static str) {
    modules
        .iter()
        .find_map(|module| Some((module.build, module.identify(function)?)))
        .expect("a launched CUDA function handle belongs to the run's round module")
}

/// The entry point launched at `index` of the attempt DAG for `round_kernel`.
fn round_kernel_name(
    index: usize,
    round_kernel: RoundKernel,
    track_channel_high_water: bool,
) -> &'static str {
    if index == ROUND_KERNEL_INDEX && round_kernel == RoundKernel::Mechanisms {
        MECHANISMS_ROUND_KERNEL_NAME
    } else if index == EXCHANGE_MERGE_KERNEL_INDEX && track_channel_high_water {
        TRACKED_MERGE_KERNEL_NAME
    } else {
        KERNEL_NAMES[index]
    }
}

/// One [`LaunchConfig`] per entry of [`KERNEL_NAMES`], in launch order.
///
/// The round kernel packs at most `ROUND_LPS_PER_WARP` worklist entries into each warp, and fewer
/// while `ROUND_WARPS` warps suffice.
/// Each merge row owns one receiver. Every row fits in a single warp.
fn attempt_launch_configs(
    lp_count: usize,
    threads: usize,
) -> Result<[LaunchConfig; KERNEL_NAMES.len()], CudaError> {
    let blocks_for = |lps_per_block| {
        u32::try_from(lp_count.div_ceil(lps_per_block).max(1)).map_err(|_| {
            CudaError::Validation("parallel CUDA grid does not fit in u32 blocks".into())
        })
    };
    let parallel_blocks = blocks_for(threads)?;
    let round_lps_per_block =
        (threads / 32) * ROUND_LPS_PER_WARP + (threads % 32).min(ROUND_LPS_PER_WARP);
    let spread_blocks = lp_count.min(ROUND_WARPS).div_ceil((threads / 32).max(1));
    let round_blocks = blocks_for(round_lps_per_block)?.max(spread_blocks as u32);
    let parallel_threads = u32::try_from(threads)
        .map_err(|_| CudaError::Validation("round_threads_per_block does not fit in u32".into()))?;
    let control = LaunchConfig {
        grid_dim: (1, 1, 1),
        block_dim: (LANES as u32, 1, 1),
        shared_mem_bytes: 0,
    };
    let mut configs = [control; KERNEL_NAMES.len()];
    for index in SWEEP_KERNELS {
        configs[index] = LaunchConfig {
            grid_dim: (crate::device_sizing::CONTROL_SWEEP_BLOCKS as u32, 1, 1),
            block_dim: (LANES as u32, 1, 1),
            shared_mem_bytes: 0,
        };
    }
    for index in PARALLEL_KERNELS {
        configs[index] = LaunchConfig {
            grid_dim: (parallel_blocks, 1, 1),
            block_dim: (parallel_threads, 1, 1),
            shared_mem_bytes: 0,
        };
    }
    configs[ROUND_KERNEL_INDEX].grid_dim = (round_blocks, 1, 1);
    // One block for the LP partial and one for independent channel snapshots.
    configs[0].block_dim.0 = 256;
    configs[0].grid_dim.0 *= 2;

    // Widen rows to spread the receivers over ROUND_WARPS when possible.
    // A power of two dividing the block size and 32 keeps even the last row in one warp.
    let mut width = 1;
    while width < 32 && threads.is_multiple_of(2 * width) && lp_count < ROUND_WARPS * 32 / width {
        width *= 2;
    }
    let rows = threads / width;
    configs[EXCHANGE_MERGE_KERNEL_INDEX] = LaunchConfig {
        grid_dim: (blocks_for(rows)?, 1, 1),
        block_dim: (width as u32, rows as u32, 1),
        shared_mem_bytes: 0,
    };
    Ok(configs)
}

fn launch_uniform(
    stream: &CudaStream,
    function: &CudaFunction,
    buffers: &CudaBuffers,
    config: LaunchConfig,
    #[cfg(feature = "cuda-test-hooks")] record: impl FnOnce(&CudaFunction),
) -> Result<(), cudarc::driver::DriverError> {
    debug_assert_eq!(buffers.planes.len(), 29);
    let mut arguments = stream.launch_builder(function);
    for plane in &buffers.planes {
        arguments.arg(plane);
    }
    unsafe {
        arguments.launch(config)?;
    }
    #[cfg(feature = "cuda-test-hooks")]
    record(function);
    Ok(())
}

struct CudaTiming {
    /// The round kernel build every attempt of this run launched.
    round_kernel: RoundKernel,
    /// Test-only: `(module, kernel)` for every function the attempt graph captured.
    #[cfg(feature = "cuda-test-hooks")]
    launched_kernels: Vec<(RoundKernel, &'static str)>,
    /// Test-only: the round modules loaded in the context when the graph was captured.
    #[cfg(feature = "cuda-test-hooks")]
    round_modules_at_capture: usize,
    encoded_attempts: u64,
    graph_replays: u64,
    wave_boundary_syncs: u64,
    mid_round_wave_boundary_syncs: u64,
    graph_capture_ns: u64,
    host_submit_ns: u64,
    device_ns: u64,
    wall_ns: u64,
}

/// Copies one bounded device word range to the host and waits for it.
///
/// The error screen must finish before the result arenas are transferred, so each small
/// screening copy synchronizes independently of the batched readback.
fn screen_plane_words(
    stream: &std::sync::Arc<CudaStream>,
    view: CudaBufferView<'_>,
    context: &str,
) -> Result<Vec<u64>, CudaError> {
    let words = stream
        .clone_dtoh(&view)
        .map_err(|error| driver_error(format!("{context} readback"), error));
    stream
        .synchronize()
        .map_err(|error| driver_error(format!("{context} readback synchronization"), error))?;
    words
}

fn driver_error(context: impl fmt::Display, error: cudarc::driver::DriverError) -> CudaError {
    CudaError::Unavailable(format!("{context} failed: {error:?}"))
}

fn duration_ns(duration: Duration) -> u64 {
    duration.as_nanos().min(u128::from(u64::MAX)) as u64
}

#[cfg(test)]
mod tests {
    use super::{
        CudaArena, CudaError, CudaProvisioning, decode_arena, decode_device_error,
        plan_memory_limit, run_host_bytes, select_cuda_provisioning,
    };
    use crate::CapacityRetryRecord;

    /// The runtime admits exactly the devices the build compiles for, the H100 (9.0) included.
    #[test]
    fn the_runtime_admits_exactly_the_compiled_targets() {
        assert!(super::KERNEL_TARGETS.contains(&(9, 0)), "the H100");
        assert_eq!(super::kernel_target_names(), "sm_86, sm_89, sm_90, sm_121");
        let build = include_str!("../build.rs");
        let compiled = build
            .match_indices("--generate-code=arch=")
            .map(|(at, _)| build[at..].split('"').next().unwrap())
            .collect::<std::collections::BTreeSet<_>>();
        let admitted = super::KERNEL_TARGETS.map(|(major, minor)| {
            format!("--generate-code=arch=compute_{major}{minor},code=sm_{major}{minor}")
        });
        assert_eq!(compiled, admitted.iter().map(String::as_str).collect());
    }

    #[test]
    fn cuda_round_grid_covers_the_worklist() {
        // Enumerate physical lanes independently of the launch arithmetic, including partial warps.
        for threads in 1..=256 {
            for lps in [0, 1, 31, 512, 513, 1200, 4096, 5000] {
                let configs = super::attempt_launch_configs(lps, threads).unwrap();
                assert_eq!(configs[0].grid_dim, (256, 1, 1));
                assert_eq!(configs[0].block_dim, (256, 1, 1));
                assert_eq!(configs[1].grid_dim, (1, 1, 1));
                assert_eq!(configs[1].block_dim, (1_024, 1, 1));
                for index in super::PARALLEL_KERNELS {
                    if index == super::EXCHANGE_MERGE_KERNEL_INDEX {
                        let (width, rows, depth) = configs[index].block_dim;
                        assert!(width.is_power_of_two() && width <= 32);
                        assert_eq!((width * rows, depth), (threads as u32, 1));
                        let blocks = lps.div_ceil(rows as usize).max(1) as u32;
                        assert_eq!(configs[index].grid_dim, (blocks, 1, 1));
                        continue;
                    }
                    assert_eq!(configs[index].block_dim, (threads as u32, 1, 1));
                    if index != super::ROUND_KERNEL_INDEX {
                        let blocks = lps.div_ceil(threads).max(1) as u32;
                        assert_eq!(configs[index].grid_dim, (blocks, 1, 1));
                    }
                }
                // Any number of the LPs may be active, and the round sets the LPs per warp from it.
                let blocks = configs[super::ROUND_KERNEL_INDEX].grid_dim.0 as usize;
                for active in 0..=lps {
                    let mut per_warp = 1;
                    while per_warp < super::ROUND_LPS_PER_WARP
                        && per_warp * super::ROUND_WARPS < active
                    {
                        per_warp *= 2;
                    }
                    let owners = threads / 32 * per_warp + (threads % 32).min(per_warp);
                    assert!(
                        blocks * owners >= active,
                        "{threads} threads, {active} of {lps}"
                    );
                }
            }
        }
    }

    fn test_plan(image: &crate::SimulationImage, mode: crate::ObservationMode) -> super::CudaPlan {
        super::CudaPlan::new_with_entity_capacity_floors(
            image,
            None,
            super::CudaConfig::default(),
            mode,
            &mut Default::default(),
            &mut Default::default(),
            None,
        )
        .unwrap()
    }

    #[test]
    fn empty_queues_do_not_allocate_host_records() {
        let mut image = crate::stage_sizing::tests::routed_tcp_image();
        let empty = test_plan(&image, crate::ObservationMode::Summary);
        assert!(empty.plane_words()[super::QUEUE_RECORDS_PLANE] >= super::EVENT_WORDS);
        assert_eq!(empty.queue_records.capacity(), 0);

        let packet = image.initial_packets[0];
        image.initial_events.clear();
        image.host_states[0].queue.push_back(packet.id);
        let seeded = test_plan(&image, crate::ObservationMode::Summary);
        assert_eq!(
            seeded.queue_records.len(),
            seeded.plane_words()[super::QUEUE_RECORDS_PLANE]
        );
        let record = super::read_record(&seeded.queue_records, 0);
        assert_eq!(record, super::packet_record(packet));
    }

    #[test]
    fn unclipped_stream_plan_preserves_round_table_offsets() {
        let image = crate::cpu::target_interleaved_outbox_image();
        let plan = test_plan(&image, crate::ObservationMode::Summary);
        let layout = plan.stream_layout;
        assert!(layout.channel_count > 0);
        assert_eq!(layout.channel_high_water_offset, 0);
        assert_eq!(
            layout.lp_stream_meta_offset,
            layout.stream_count * super::ARENA_META_WORDS,
            "LP metadata immediately follows ring metadata on an unclipped plan"
        );
        assert_eq!(
            layout.round_scratch_offset,
            layout.staging_channel_offset + layout.channel_count,
            "the retired identity words preserve the round scratch address"
        );
    }

    /// Readback adds a copy of the states only for borrowed images. The host budget uses
    /// the larger of that copy and the upload planes, whose lifetimes do not overlap.
    #[test]
    fn the_host_heap_counts_a_readback_copy_only_when_readback_clones() {
        let switch = crate::SwitchState {
            physical_switch: 0,
            queues: Vec::new(),
            next_origin_seq: 0,
            arrived_packets: 0,
            dropped_packets: 0,
            departed_packets: 0,
        };
        let image = crate::SimulationImage {
            stop_time_ns: 0,
            nodes: Vec::new(),
            host_states: Vec::new(),
            switch_states: vec![switch; 4],
            flows: Vec::new(),
            initial_packets: Vec::new(),
            links: Vec::new(),
            channels: Vec::new(),
            initial_events: Vec::new(),
            seed: 0,
            stage_joins: Vec::new(),
            seeded_all_to_alls: Vec::new(),
            stage_streams: Box::default(),
            spray: None,
        };
        let states = 4 * std::mem::size_of::<crate::SwitchState>();
        assert_eq!(run_host_bytes(&image, 0, false), states);
        assert_eq!(run_host_bytes(&image, 0, true), 2 * states);
        assert_eq!(run_host_bytes(&image, 1 << 20, true), states + (1 << 20));
    }

    #[test]
    fn integrated_managed_device_selects_managed_provisioning() {
        assert_eq!(
            select_cuda_provisioning(true, true, true),
            CudaProvisioning::Managed
        );
    }

    #[test]
    fn integrated_device_without_concurrent_managed_access_keeps_device_provisioning() {
        assert_eq!(
            select_cuda_provisioning(true, true, false),
            CudaProvisioning::Device
        );
    }

    #[test]
    fn discrete_device_keeps_explicit_device_provisioning() {
        assert_eq!(
            select_cuda_provisioning(false, true, true),
            CudaProvisioning::Device
        );
    }

    #[test]
    fn integrated_device_without_managed_memory_keeps_device_provisioning() {
        assert_eq!(
            select_cuda_provisioning(true, false, true),
            CudaProvisioning::Device
        );
    }

    /// Managed allocations share physical memory with the host. A 100 GB plan and a 30 GB
    /// host heap exceed the budget after reserving 8 GiB on this device. Explicit device
    /// allocations use the free count independently of the host heap.
    #[test]
    fn managed_provisioning_leaves_room_for_the_host_heap() {
        const GB: usize = 1_000_000_000;
        let (free, total) = (83_136_438_272, 130_594_156_544);
        let limit = plan_memory_limit(CudaProvisioning::Managed, free, total, None, 30 * GB);
        assert_eq!(limit, 122_004_221_952 - 30 * GB);
        assert!(
            100 * GB > limit,
            "a 100 GB plan beside a 30 GB host heap is refused"
        );
        assert_eq!(
            plan_memory_limit(CudaProvisioning::Managed, free, total, None, total),
            0
        );
        assert_eq!(
            plan_memory_limit(CudaProvisioning::Device, free, total, None, 30 * GB),
            free
        );
        assert_eq!(
            plan_memory_limit(CudaProvisioning::Managed, free, total, Some(1_000), 30 * GB),
            1_000
        );
    }

    #[test]
    fn managed_provisioning_checks_plans_against_total_memory_less_a_reserve() {
        const GIB: usize = 1 << 30;
        // Here `total / 16` is 8,162,134,784 bytes, below the 8 GiB floor.
        let (free, total) = (83_136_438_272, 130_594_156_544);
        assert_eq!(
            plan_memory_limit(CudaProvisioning::Managed, free, total, None, 0),
            total - 8 * GIB
        );
        assert_eq!(
            plan_memory_limit(CudaProvisioning::Managed, free, total, None, 0),
            122_004_221_952
        );
        // A small device keeps the 8 GiB floor.
        assert_eq!(
            plan_memory_limit(CudaProvisioning::Managed, 0, 32 * GIB, None, 0),
            24 * GIB
        );
        // A large device keeps a sixteenth.
        assert_eq!(
            plan_memory_limit(CudaProvisioning::Managed, 0, 512 * GIB, None, 0),
            480 * GIB
        );
        // A device smaller than the reserve admits nothing.
        assert_eq!(
            plan_memory_limit(CudaProvisioning::Managed, 0, 4 * GIB, None, 0),
            0
        );
        assert_eq!(
            plan_memory_limit(CudaProvisioning::Managed, free, total, Some(1_000), 0),
            1_000
        );
        assert_eq!(
            plan_memory_limit(CudaProvisioning::Managed, free, total, Some(usize::MAX), 0),
            total - 8 * GIB
        );
    }

    /// On a discrete GPU the free figure is the memory a plan can still allocate.
    #[test]
    fn device_provisioning_checks_plans_against_free_memory() {
        let (free, total) = (20_818_296_832, 21_464_350_720);
        assert_eq!(
            plan_memory_limit(CudaProvisioning::Device, free, total, None, 0),
            free
        );
        assert_eq!(
            plan_memory_limit(CudaProvisioning::Device, free, total, Some(1_000), 0),
            1_000
        );
        assert_eq!(
            plan_memory_limit(CudaProvisioning::Device, free, total, Some(usize::MAX), 0),
            free
        );
    }

    #[test]
    fn cuda_decodes_tcp_capacity_arenas_with_metal_parity() {
        assert_eq!(decode_arena(11), CudaArena::TcpReceiverRanges);
        assert_eq!(decode_arena(12), CudaArena::TcpSegmentLedger);
        assert_eq!(decode_arena(13), CudaArena::RemoteStaging);
    }

    #[test]
    fn cuda_capacity_fault_decodes_observed_demand() {
        let mut control = vec![0_u64; 20];
        control[0] = 1;
        control[1] = 12;
        control[2] = 7;
        control[3] = 8;
        control[19] = 9;

        assert_eq!(
            decode_device_error(&control),
            CudaError::CapacityExceeded {
                arena: CudaArena::TcpSegmentLedger,
                node: None,
                flow: Some(crate::FlowId(7)),
                stream: None,
                capacity: 8,
                demand: 9,
            }
        );
    }

    #[test]
    fn cuda_channel_capacity_fault_decodes_stream_identity() {
        let mut control = vec![0_u64; 20];
        control[0] = 1;
        control[1] = 8;
        control[2] = 73;
        control[3] = 8;
        control[19] = 9;

        assert_eq!(
            decode_device_error(&control),
            CudaError::CapacityExceeded {
                arena: CudaArena::ChannelInbox,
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
            CudaError::DeviceExecution {
                code: 45,
                node: None,
            },
            "a channel index must not be displayed as an LP for the order diagnostic",
        );
    }

    /// Only the host plan check emits `MechanismsKernelRequired`. No device error word
    /// decodes to that refusal.
    #[test]
    fn no_device_word_decodes_as_a_plain_kernel_refusal() {
        let mut control = vec![0_u64; 20];
        control[2] = 7;
        for code in 3..=200 {
            control[0] = code;
            assert!(
                !matches!(
                    decode_device_error(&control),
                    CudaError::MechanismsKernelRequired { .. }
                ),
                "raw code {code}"
            );
        }
    }

    /// Pins the three `#[inline(always)]` attributes used in the readback loop. Verifying
    /// that `CudaBuffers::finish` has no out-of-line calls also requires inspecting the
    /// compiled release binary.
    #[test]
    fn readback_event_decode_is_force_inlined() {
        let source = include_str!("cuda.rs");
        for signature in [
            "fn decode_event(record: &[u64])",
            "fn decode_packet_kind(value: u64, metadata: &[u64])",
            "fn decode_packet_fields(words: &[u64])",
        ] {
            assert!(
                source.contains(&format!("#[inline(always)]\n{signature}")),
                "`{signature}` must be #[inline(always)]"
            );
        }
    }

    #[test]
    fn cuda_semantic_fault_decodes_the_word_the_kernels_write() {
        let source = include_str!("cuda_kernels.cu");
        assert!(source.contains("constexpr ulong ERROR_SEMANTIC = 3;"));
        // The ring producer reports channel order as semantic error 42. Continuation control
        // copies the channel identity into the control plane.
        assert!(source.contains("set_semantic_error(error, 42, channel);"));

        let mut control = vec![0_u64; 20];
        // An LP semantic fault (here semantic 25, raw 28) keeps the LP it names.
        control[0] = 28;
        assert_eq!(
            decode_device_error(&control),
            CudaError::DeviceExecution {
                code: 28,
                node: Some(crate::NodeId(0)),
            },
        );
        // Raw 45 is semantic 42: its identity slot is never an LP.
        control[0] = 45;
        assert_eq!(
            decode_device_error(&control),
            CudaError::DeviceExecution {
                code: 45,
                node: None,
            },
        );
        control[2] = u64::MAX;
        assert_eq!(
            decode_device_error(&control),
            CudaError::DeviceExecution {
                code: 45,
                node: None,
            },
        );
    }

    #[test]
    fn cuda_terminal_failure_retains_every_capacity_retry() {
        let retry = CapacityRetryRecord {
            retry: 1,
            arena: CudaArena::Queue,
            node: Some(crate::NodeId(3)),
            flow: None,
            stream: None,
            capacity: 0,
            demand: 1,
            grown_capacity: 2,
        };
        let error =
            CudaError::Unavailable("injected terminal failure".into()).with_retry_trace(&[retry]);

        assert_eq!(
            error,
            CudaError::RetryFailed {
                error: Box::new(CudaError::Unavailable("injected terminal failure".into())),
                capacity_retry_trace: vec![retry],
            }
        );
    }

    #[test]
    fn stage_event_bound_updates_round_and_dispatch_limits_without_growing_planes() {
        let build = |image: &crate::SimulationImage, config, mode| {
            super::CudaPlan::new_with_entity_capacity_floors(
                image,
                None,
                config,
                mode,
                &mut Default::default(),
                &mut Default::default(),
                None,
            )
            .unwrap()
        };
        let local = crate::stage_sizing::tests::local_request_reply_image();
        crate::validate(&local, crate::Backend::Cuda).expect("valid local notify image");

        // E = 2 (1 initial event + 1), D = 4 (1 scheduled notify + 1 blocked compute + 1 blocked notify).
        // R = min(time_bound, E + D + 2) = 8; dispatch = 8 + ceil(6 / 4096) = 9.
        let summary = build(
            &local,
            super::CudaConfig::default(),
            crate::ObservationMode::Summary,
        );
        assert_eq!(summary.round_capacity, 8);
        assert_eq!(summary.dispatch_capacity, 9);
        assert_eq!(summary.params[13], 8);

        // Explicit max_rounds override is preserved and changes zero plane words.
        let explicit = build(
            &local,
            super::CudaConfig {
                max_rounds: Some(2),
                ..super::CudaConfig::default()
            },
            crate::ObservationMode::Summary,
        );
        assert_eq!(explicit.round_capacity, 2);
        assert_eq!(explicit.dispatch_capacity, 3);
        assert_eq!(explicit.params[13], 2);
        assert_eq!(summary.plane_words(), explicit.plane_words());
        assert_eq!(summary.tcp_state.len(), explicit.tcp_state.len());

        // Full observation parameter stays on E = 2 (not E + D = 6).
        let full = build(
            &local,
            super::CudaConfig::default(),
            crate::ObservationMode::Full,
        );
        assert_eq!(full.round_capacity, 8);
        assert_eq!(full.params[5], 2);

        // Small LP transition budget covers continuations via ceil((E + D) / budget).
        let small_budget = build(
            &local,
            super::CudaConfig {
                max_transitions_per_lp_per_round: 1,
                ..super::CudaConfig::default()
            },
            crate::ObservationMode::Summary,
        );
        assert_eq!(small_budget.round_capacity, 8);
        assert_eq!(small_budget.dispatch_capacity, 8 + 6);
        assert_eq!(summary.plane_words(), small_budget.plane_words());
        assert_eq!(summary.tcp_state.len(), small_budget.tcp_state.len());

        // No-channel compute chain preserves R = 2 and covers continuations via E + D.
        let no_channel = crate::stage_sizing::tests::no_channel_compute_chain_image(5);
        crate::validate(&no_channel, crate::Backend::Cuda).expect("valid no-channel image");
        let no_channel_plan = build(
            &no_channel,
            super::CudaConfig {
                max_transitions_per_lp_per_round: 1,
                ..super::CudaConfig::default()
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
            super::CudaConfig::default(),
            crate::ObservationMode::Summary,
        );
        assert_eq!(no_event_plan.round_capacity, 1);

        // Routed TCP execution allowance grows round/dispatch limits with horizon while keeping
        // Full observation_capacity (E) and device plane sizes unchanged.
        let tcp = crate::stage_sizing::tests::routed_tcp_image();
        crate::validate(&tcp, crate::Backend::Cuda).expect("valid routed TCP image");
        let tcp_short = super::CudaPlan::new_with_entity_capacity_floors(
            &tcp,
            Some(10_000),
            super::CudaConfig::default(),
            crate::ObservationMode::Full,
            &mut Default::default(),
            &mut Default::default(),
            None,
        )
        .unwrap();
        let tcp_long = test_plan(&tcp, crate::ObservationMode::Full);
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
            crate::partition::frame::tests::late_request_reply(crate::Backend::Cuda, 0),
            crate::partition::frame::tests::terminal_reply_at_max(),
        ] {
            crate::validate(&endpoint, crate::Backend::Cuda).unwrap();
            let plan = build(
                &endpoint,
                super::CudaConfig::default(),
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
            super::CudaConfig {
                max_rounds: Some(2),
                ..super::CudaConfig::default()
            },
            crate::ObservationMode::Summary,
        );
        assert_eq!(finished_plan.round_capacity, 2);
        assert_eq!(finished_plan.dispatch_capacity, 3);
    }

    #[test]
    fn direct_cuda_stops_submitting_waves_at_explicit_round_limit() {
        if super::RoundModule::fatbin(super::RoundKernel::Plain, false, false, false, false, false)
            .is_empty()
        {
            // Host-only `cuda-planner-test` builds embed empty files instead of kernels, so that
            // planner tests compile and run without nvcc or a CUDA device.
            let error = super::CudaExecutor::new().err().expect("no kernels to run");
            assert!(error.to_string().contains("this build has no CUDA kernels"));
            return;
        }
        let executor = super::CudaExecutor::new().expect("CUDA executor");
        let run_direct = |image: &crate::SimulationImage,
                          horizon_ns: Option<u64>,
                          max_rounds: usize,
                          lp_budget: usize| {
            let config = super::CudaConfig {
                max_rounds: Some(max_rounds),
                max_transitions_per_lp_per_round: lp_budget,
                ..super::CudaConfig::default()
            };
            let (round_kernel, credit, selective, spray, swift, hpcc) =
                super::selected_round_kernel(image, config);
            let direct = executor.direct_for(config.device_index).unwrap();
            let held = direct
                .hold_round_module(round_kernel, credit, selective, spray, swift, hpcc)
                .unwrap();
            let mut channel_floors = Default::default();
            let mut tcp_floors = Default::default();
            let plan = super::CudaPlan::new_with_entity_capacity_floors(
                image,
                horizon_ns,
                config,
                crate::ObservationMode::Summary,
                &mut channel_floors,
                &mut tcp_floors,
                None,
            )
            .unwrap();
            if round_kernel == super::RoundKernel::Plain {
                plan.refuse_plain_round_kernel().unwrap();
            }
            let buffers =
                super::CudaBuffers::new(&direct.stream, plan, direct.provisioning).unwrap();
            let timing = direct
                .run(&buffers, config, &held.module, &mut None)
                .unwrap();
            let counts = (
                timing.wave_boundary_syncs,
                timing.mid_round_wave_boundary_syncs,
                timing.encoded_attempts,
            );
            let mut run_image = crate::RunImage::from(image);
            let failure = buffers
                .finish(
                    &direct,
                    &held.module,
                    &mut run_image,
                    crate::ObservationMode::Summary,
                    timing,
                    &channel_floors,
                )
                .expect_err("explicit max_rounds must fail");
            (counts, failure.error)
        };

        let tcp = crate::stage_sizing::tests::routed_tcp_image();
        crate::validate(&tcp, crate::Backend::Cuda).expect("valid routed TCP image");
        // Assert bounded wave counts on the short horizons before running the full 10,000 s
        // horizon so any regression fails promptly instead of launching hundreds of millions of
        // idle waves.
        for horizon_ns in [100_000_u64, 1_000_000, 10_000_000] {
            let ((waves, _, attempts), error) = run_direct(&tcp, Some(horizon_ns), 2, 4_096);
            assert_eq!(
                error,
                CudaError::RoundLimitExceeded { capacity: 2 },
                "horizon={horizon_ns}"
            );
            assert_eq!(
                waves, 1,
                "explicit max_rounds=2 at horizon {horizon_ns} ns submitted {waves} waves ({attempts} attempts)"
            );
            assert!(attempts <= 64);
        }
        let ((waves, _, attempts), error) = run_direct(&tcp, None, 2, 4_096);
        assert_eq!(error, CudaError::RoundLimitExceeded { capacity: 2 });
        assert_eq!(
            waves, 1,
            "full-horizon max_rounds=2 submitted {waves} waves ({attempts} attempts)"
        );
        assert!(attempts <= 64);

        let cont = crate::stage_sizing::tests::no_channel_compute_chain_image(70);
        crate::validate(&cont, crate::Backend::Cuda).expect("valid continuation chain");
        let ((waves, mid_round_syncs, attempts), error) = run_direct(&cont, None, 1, 1);
        assert_eq!(error, CudaError::RoundLimitExceeded { capacity: 1 });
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
        let meta = super::packet_metadata(kind);
        assert_eq!(meta, [17, 4, 0]);
        assert_eq!(super::decode_packet_kind(word, &meta).unwrap(), kind);
        assert!(super::decode_packet_kind(word, &[17, 0, 0]).is_err());
        assert!(super::decode_packet_kind(word, &[17, 4, 1]).is_err());
    }

    #[test]
    fn only_credit_images_select_the_credit_module() {
        let config = super::CudaConfig::default();
        let mut image = crate::device_credit::tests::sample_credit_image();
        assert_eq!(
            super::selected_round_kernel(&image, config),
            (
                super::RoundKernel::Mechanisms,
                true,
                false,
                false,
                false,
                false
            )
        );
        image.host_states[0].pfc = Some(Box::default());
        image.switch_states[0].queues[0].pfc = None;
        assert_eq!(
            super::selected_round_kernel(&image, config),
            (
                super::RoundKernel::Mechanisms,
                false,
                false,
                false,
                false,
                false
            )
        );
        let plain = crate::stage_sizing::tests::routed_tcp_image();
        assert_eq!(
            super::selected_round_kernel(&plain, config),
            (super::RoundKernel::Plain, false, false, false, false, false)
        );
    }

    /// The spray offset sits in the word where a partition keeps its flow counts.
    #[test]
    fn a_spray_offset_is_not_read_as_a_partition_directory() {
        let mut params = vec![0_u64; super::PARAM_SPRAY_OFFSET + 1];
        params[1] = 3;
        params[super::PARAM_SPRAY_OFFSET] = 27;
        let rows = super::FlowRows::from_params(&params);
        assert!(!rows.is_partitioned());
        assert_eq!((rows.source_count(), rows.target_count()), (3, 3));
    }

    #[test]
    fn cuda_plan_packs_credit_region_and_refuses_plain_kernel() {
        let image = crate::device_credit::tests::sample_credit_image();
        let plan = test_plan(&image, crate::ObservationMode::Summary);
        let raw_param = plan.params[super::PARAM_PFC_OFFSET];
        assert_eq!(crate::device_credit::pfc_region_offset(raw_param), None);
        let region = crate::device_credit::credit_region_offset(raw_param)
            .expect("credit region tagged on PARAM_PFC_OFFSET");
        assert!(matches!(
            plan.refuse_plain_round_kernel(),
            Err(CudaError::MechanismsKernelRequired { .. })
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
