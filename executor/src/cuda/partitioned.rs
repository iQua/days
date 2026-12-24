//! CUDA execution of partitioned safe-horizon rounds.
//!
//! Each plan holds one partition's LPs ([`PlanOwnership`]) and advances one round at a time
//! to the horizon computed by all runners. One runner per device holds its execution guard
//! and the partitioned module for the attempt. It launches its plans in turn on one thread.
//! Each runner owns its partitions' planes and exchanges frames with peers only through round
//! messages. `days_partition_end` reads a shadow ring only after its producer finishes the round.
//!
//! Each round, per partition: the host writes the round's frontier and exclusive horizon into the
//! control words, arms the round, stages the frames received after the previous round in the
//! partition plane's import region and launches the round graph (`DAYS_ROUND_MODULE == 2` in
//! `cuda_kernels.cu`); a round that needs a relaunch is launched again unarmed. It then reads the
//! control words (the partition's least pending time, its transitions, each frame's length), copies
//! the frames out and sends them with its least time; every runner computes the next frontier from
//! the same messages. The last round's frames are imported before readback, which decodes only the
//! owned LPs into the partition's [`RunResultSlice`](crate::partition::RunResultSlice).
//!
//! All device partitions share one [`DeviceRetry`](crate::cuda::partitioned::DeviceRetry).
//! A fault raises a capacity floor keyed by global ID, then every partition restarts at the
//! beginning of the window. Since each ring drains separately, the fault sequence can differ
//! from a single device's.

use cudarc::driver::CudaEvent;

use super::*;
use crate::partition::frame::Frame;
use crate::partition::protocol::{CapacityFault, Exchanged, PeerLinks, RoundStatus};
use crate::partition::run::{
    DeviceTurn, PartitionError, PartitionMemory, PartitionOutcome, PartitionRoundRecord,
    RunnerError,
};
use crate::partition::slice::RunResultSlice;
use crate::partition::{
    CHANNEL_RECORD_WORDS, FRAME_HEADER_WORDS, FrameRecord, PartitionClock, PartitionMap,
};
use crate::scalar::ExecutionError;

// The production implementation reserves no counter words and does no frame walks.
#[cfg_attr(feature = "cuda-test-hooks", path = "partitioned/test_hooks.rs")]
pub(super) mod hooks;

// The partitioned module's control words (`cuda_kernels.cu`).
const C_PART_ARMED: usize = 20;
const C_PART_IMPORT_MIN: usize = 21;
const C_PART_IMPORT_VALID: usize = 22;
const C_PART_LOCAL_MIN: usize = 23;
const C_PART_LOCAL_VALID: usize = 24;
const C_PART_TRANSITIONS: usize = 25;
const C_PART_EXPORT_WORDS: usize = C_PART_TRANSITIONS + 1 + hooks::CONTROL_WORDS;
const CONTROL_HORIZON_LO: usize = 5;
const CONTROL_HORIZON_HI: usize = 6;
const CONTROL_FRONTIER: usize = 16;

// The partition plane's header.
const PP_ME: usize = 0;
const PP_IMPORT_TABLE_OFFSET: usize = 1;
const PP_EXPORT_DEST_COUNT: usize = 2;
const PP_EXPORT_DEST_OFFSET: usize = 3;
const PP_OWNED_COUNT: usize = 4;
const PP_OWNED_OFFSET: usize = 5;
const PP_HEADER_WORDS: usize = 6;
const PP_EXPORT_DEST_WORDS: usize = 5;
const IMPORT_ROW_WORDS: usize = 3;
// The import replaces an overflowing segment's count and payload offset with its
// flagged capacity and demand. The channel id in its first word stays intact.
const PP_IMPORT_OVERFLOW: u64 = 1 << 63;
const SEGMENT_HEADER_WORDS: usize = 2;

/// The partitioned module's fatbin: every shared kernel, the mechanisms round kernel and the
/// partition kernels.
fn partitioned_fatbin() -> &'static [u8] {
    include_bytes!(concat!(
        env!("OUT_DIR"),
        "/days_cuda_kernels_partitioned.fatbin"
    ))
}

const IMPORT_KERNEL_NAME: &str = "days_partition_import";
const START_KERNEL_NAME: &str = "days_partition_start";
const END_KERNEL_NAME: &str = "days_partition_end";

/// The partitioned module, loaded for multiple partitions or explicit round recording.
struct PartitionedModule {
    round: RoundModule,
    import: CudaFunction,
    start: CudaFunction,
    end: CudaFunction,
}

/// The partitioned module and the device's execution guard, held for one attempt. Fields drop in
/// declaration order: the module is unloaded first, then the guard is released.
struct HeldPartitionedModule<'device> {
    module: PartitionedModule,
    _execution_guard: MutexGuard<'device, ()>,
}

/// Release the next ordinal after acquiring this guard. Unwinding also releases its waiter.
fn acquire_in_turn<G>(
    next: Option<crossbeam::channel::Sender<()>>,
    acquire: impl FnOnce() -> G,
) -> G {
    let guard = acquire();
    drop(next);
    guard
}

impl DirectCuda {
    /// Takes the device's execution guard, then loads the partitioned module under it.
    fn hold_partitioned_module(
        &self,
        next_device: Option<crossbeam::channel::Sender<()>>,
    ) -> Result<HeldPartitionedModule<'_>, CudaError> {
        let execution_guard = acquire_in_turn(next_device, || self.execution_guard());
        let round = RoundModule::load_from(self, RoundKernel::Mechanisms, partitioned_fatbin())?;
        let load = |name: &str| {
            round
                .handle
                .load_function(name)
                .map_err(|error| driver_error(format!("kernel `{name}` load"), error))
        };
        let import = load(IMPORT_KERNEL_NAME)?;
        let start = load(START_KERNEL_NAME)?;
        let end = load(END_KERNEL_NAME)?;
        for (name, function) in [
            (IMPORT_KERNEL_NAME, &import),
            (START_KERNEL_NAME, &start),
            (END_KERNEL_NAME, &end),
        ] {
            let supported = function.max_threads_per_block().map_err(|error| {
                driver_error(format!("kernel `{name}` thread limit query"), error)
            })? as usize;
            if supported < LANES {
                return Err(CudaError::Unavailable(format!(
                    "kernel `{name}` supports only {supported} threads per block; {LANES} are \
                     required by its deterministic reduction"
                )));
            }
        }
        Ok(HeldPartitionedModule {
            module: PartitionedModule {
                round,
                import,
                start,
                end,
            },
            _execution_guard: execution_guard,
        })
    }
}

/// A device partition's capacity fault, as the protocol carries it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct DeviceFault {
    /// The least errored LP of the faulting partition (the LP whose error a single device would
    /// report), or `u64::MAX` for a fault no LP raised (an import).
    pub(crate) rank: u64,
    pub(crate) partition: usize,
    pub(crate) failure: AttemptFailure,
}

/// The capacity-retry state the device partitions of a run share (see the module comment).
#[derive(Clone, Debug)]
pub(crate) struct DeviceRetry {
    config: CudaConfig,
    channel_floors: crate::device_capacity::ChannelCapacityFloors,
    tcp_floors: crate::device_capacity::TcpCapacityFloors,
    trace: Vec<CapacityRetryRecord<CudaArena>>,
}

impl DeviceRetry {
    /// The retry state of a run whose device partitions are configured by `config`.
    pub(crate) fn new(config: CudaConfig) -> Result<Self, CudaError> {
        validate_partition_config(config)?;
        Ok(Self {
            config,
            channel_floors: Default::default(),
            tcp_floors: Default::default(),
            trace: Vec::new(),
        })
    }

    /// Checks that another device partition's `config` is this run's, but for its device.
    pub(crate) fn admit(&self, config: CudaConfig) -> Result<(), CudaError> {
        validate_partition_config(config)?;
        let same = CudaConfig {
            device_index: self.config.device_index,
            ..config
        };
        if same != self.config {
            return Err(CudaError::Validation(
                "every device partition's configuration must be equal but for its device".into(),
            ));
        }
        Ok(())
    }

    /// One retry step after an attempt whose least-ranked device fault is `fault`. `planned` is
    /// the state the attempt planned with: its floors record each planned entity's base capacity.
    pub(crate) fn apply(
        &mut self,
        planned: Option<DeviceRetry>,
        fault: DeviceFault,
    ) -> Result<(), CudaError> {
        if let Some(planned) = planned {
            self.channel_floors = planned.channel_floors;
            self.tcp_floors = planned.tcp_floors;
        }
        let budget = self.config.max_capacity_retries;
        RetryState {
            config: &mut self.config,
            channel_floors: &mut self.channel_floors,
            tcp_floors: &mut self.tcp_floors,
            trace: &mut self.trace,
            budget,
        }
        .apply(fault.failure)
    }

    pub(crate) fn trace(&self) -> &[CapacityRetryRecord<CudaArena>] {
        &self.trace
    }

    pub(crate) fn into_trace(self) -> Vec<CapacityRetryRecord<CudaArena>> {
        self.trace
    }
}

/// Checks a CUDA kind's configuration for a partitioned run.
fn validate_partition_config(config: CudaConfig) -> Result<(), CudaError> {
    validate_config(config)?;
    if !config.streams_enabled {
        return Err(CudaError::Validation(
            "a device partition needs the stream-decomposed FEL (streams_enabled)".into(),
        ));
    }
    Ok(())
}

/// What one device runner runs.
pub(crate) struct DeviceTask<'task> {
    pub(crate) image: &'task SimulationImage,
    pub(crate) map: &'task PartitionMap,
    /// The device's configuration (its partitions' configurations are equal but for nothing).
    pub(crate) config: CudaConfig,
    /// The partitions on this device, ascending; `links` holds theirs in the same order.
    pub(crate) partitions: &'task [usize],
    pub(crate) observation_mode: ObservationMode,
    pub(crate) exclusive_horizon_ns: Option<u64>,
    pub(crate) run_end: u128,
    pub(crate) minimum_lookahead_ns: Option<u64>,
    pub(crate) round_records: bool,
    pub(crate) timing: bool,
    /// The run's retry state, cloned for this attempt.
    pub(crate) retry: DeviceRetry,
}

pub(crate) enum DeviceEnd {
    /// The device's outcomes and opt-in clocks, each ascending by partition.
    Done(Vec<PartitionOutcome>, Vec<(usize, PartitionClock)>),
    /// Every partition's capacity faults of the aborted attempt, and the retry state the
    /// attempt planned with.
    Capacity(Vec<CapacityFault>, Box<DeviceRetry>),
}

/// Where a partition's plane keeps what the host stages and reads each round.
pub(super) struct PlaneLayout {
    /// Planned records by global stream, or NONE for a channel this partition cannot import.
    import_capacities: Vec<u64>,
    slot_count: usize,
    import_table_offset: usize,
    // Indexed by target LP. Only cursors of LPs present in the current frames are used or reset.
    import_cursors: Vec<usize>,
    import_nodes: Vec<usize>,
    import_words: Vec<u64>,
    staged_rows: std::ops::Range<usize>,
    import_records_capacity: usize,
    /// Per other partition, ascending: `(target, frame offset)`.
    exports: Vec<(usize, usize)>,
    /// The partition's LPs: the per-LP kernels' grid follows them.
    owned_count: usize,
}

/// Put one LP's incoming descriptors in the ascending channel order of its declared streams.
/// Each split resolves the highest differing bit, bounding recursion depth at 64.
/// Payloads stay in place: their offsets travel with the descriptors.
fn order_import_rows(rows: &mut [[u64; IMPORT_ROW_WORDS]]) {
    if rows.is_sorted_by_key(|row| row[0]) {
        return;
    }
    let first = rows[0][0];
    let different = rows.iter().fold(0, |bits, row| bits | (row[0] ^ first));
    let bit = 1_u64 << different.ilog2();
    let mut split = 0;
    for index in 0..rows.len() {
        if rows[index][0] & bit == 0 {
            rows.swap(split, index);
            split += 1;
        }
    }
    let (lower, upper) = rows.split_at_mut(split);
    order_import_rows(lower);
    order_import_rows(upper);
}

impl PlaneLayout {
    /// Pack one contiguous upload. Count segments per touched LP, prefix-sum their ranges, then
    /// scatter each descriptor to its LP's range. Payloads stay in frame order. All frames for
    /// the same LP share one group even when several peer partitions sent them. A valid
    /// oversize segment aborts this attempt before we pack or upload any records.
    fn stage_import(
        &mut self,
        frames: &[Frame],
        image: &SimulationImage,
        map: &PartitionMap,
    ) -> Result<Option<AttemptFailure>, ExecutionError> {
        self.import_nodes.clear();
        let mut segments = 0;
        let mut payload_words = 0;
        let mut primary = None;
        let mut channel_faults = crate::device_capacity::ChannelFaults::default();
        let mut previous_source = None;
        for frame in frames {
            let header = frame.header();
            if previous_source.is_some_and(|source| source >= header.source) {
                return Err(ExecutionError::InvalidFrame(
                    "frames do not ascend by source",
                ));
            }
            previous_source = Some(header.source);
            for (channel, payload) in frame.segments() {
                let capacity = self
                    .import_capacities
                    .get(channel)
                    .copied()
                    .filter(|&capacity| capacity != NONE)
                    .ok_or(ExecutionError::InvalidFrame(
                        "a frame names a channel this partition does not consume",
                    ))? as usize;
                let descriptor = &image.channels[channel];
                let node = descriptor.target.0 as usize;
                if map.owner(descriptor.source.0 as usize) != header.source
                    || map.owner(node) != header.target
                {
                    return Err(ExecutionError::InvalidFrame(
                        "a frame names the wrong channel owners",
                    ));
                }
                // A CPU producer has no shadow-ring limit. Match days_partition_import's
                // least-stream selection and retain the other demands for the same retry.
                // The kernel still checks live occupancy when the batch itself fits.
                let demand = payload.len() / CHANNEL_RECORD_WORDS;
                if demand > capacity {
                    channel_faults.observe(channel, capacity, demand, 0);
                    if primary.is_none_or(|(stream, _, _)| channel < stream) {
                        primary = Some((channel, capacity, demand));
                    }
                }
                if self.import_cursors[node] == 0 {
                    self.import_nodes.push(node);
                }
                self.import_cursors[node] += 1;
                segments += 1;
                payload_words += payload.len();
            }
        }
        if segments > self.slot_count
            || (primary.is_none() && payload_words > self.import_records_capacity)
        {
            return Err(ExecutionError::InvalidFrame(
                "a round's frames exceed the import region",
            ));
        }
        if let Some((stream, capacity, demand)) = primary {
            return Ok(Some(AttemptFailure {
                error: CudaError::CapacityExceeded {
                    arena: CudaArena::ChannelInbox,
                    node: None,
                    flow: None,
                    stream: Some(stream),
                    capacity,
                    demand,
                },
                ledger_high_water: None,
                channel_faults,
            }));
        }

        let group_count = self.import_nodes.len();
        let rows_start = 2 + 2 * group_count;
        let rows_end = rows_start + segments * IMPORT_ROW_WORDS;
        self.staged_rows =
            self.import_table_offset + rows_start..self.import_table_offset + rows_end;
        let words = &mut self.import_words;
        words.clear();
        words.reserve(rows_end + payload_words);
        words.push(group_count as u64);
        let mut first = 0;
        for &node in &self.import_nodes {
            words.extend_from_slice(&[first as u64, node as u64]);
            let count = self.import_cursors[node];
            self.import_cursors[node] = first;
            first += count;
        }
        words.push(first as u64);
        words.resize(rows_end, 0);
        for frame in frames {
            for (channel, payload) in frame.segments() {
                let node = image.channels[channel].target.0 as usize;
                let row = rows_start + self.import_cursors[node] * IMPORT_ROW_WORDS;
                self.import_cursors[node] += 1;
                let offset = words.len() as u64;
                words[row..row + IMPORT_ROW_WORDS].copy_from_slice(&[
                    channel as u64,
                    (payload.len() / CHANNEL_RECORD_WORDS) as u64,
                    offset,
                ]);
                words.extend_from_slice(payload);
            }
        }
        // Each peer already sends its channels in ascending order. Only groups assembled
        // from multiple nonempty frames can need reordering. At k = 2 there is one peer.
        if frames.len() > 1
            && frames
                .iter()
                .filter(|f| f.header().segments != 0)
                .nth(1)
                .is_some()
        {
            for group in 0..group_count {
                let first = words[1 + 2 * group] as usize;
                let end = words[3 + 2 * group] as usize;
                let range =
                    rows_start + first * IMPORT_ROW_WORDS..rows_start + end * IMPORT_ROW_WORDS;
                order_import_rows(words[range].as_chunks_mut::<IMPORT_ROW_WORDS>().0);
            }
        }
        for &node in &self.import_nodes {
            self.import_cursors[node] = 0;
        }
        Ok(None)
    }
}

/// Builds partition `me`'s plane over `plan` (whose stream metadata holds the channel
/// capacities), and the layout the host stages frames with.
fn partition_plane(
    image: &SimulationImage,
    map: &PartitionMap,
    me: usize,
    plan: &mut CudaPlan,
) -> Result<(Vec<u64>, PlaneLayout), CudaError> {
    let owner = |node: NodeId| map.owner(node.0 as usize);
    let capacity = |channel: usize| plan.stream_state[channel * ARENA_META_WORDS + 1] as usize;
    let mut import_capacities = vec![NONE; image.channels.len()];
    let mut inbound = Vec::new();
    let mut import_lps = BTreeSet::new();
    let mut outbound = vec![Vec::new(); map.partitions()];
    for (channel, descriptor) in image.channels.iter().enumerate() {
        let (source, target) = (owner(descriptor.source), owner(descriptor.target));
        if target == me && source != me {
            import_capacities[channel] = capacity(channel) as u64;
            inbound.push(channel);
            import_lps.insert(descriptor.target.0);
        } else if source == me && target != me {
            outbound[target].push(channel);
        }
    }
    let words = |records: usize| -> Result<usize, CudaError> {
        records
            .checked_mul(CHANNEL_RECORD_WORDS)
            .ok_or_else(|| CudaError::Validation("partition plane size overflows usize".into()))
    };
    let owned = (0..image.nodes.len())
        .filter(|slot| map.owner(*slot) == me)
        .map(|slot| slot as u64)
        .collect::<Vec<_>>();
    let mut next = PP_HEADER_WORDS;
    let owned_offset = next;
    next += owned.len();
    let import_table_offset = next;
    // Group count, (first row, LP) pairs and a terminal row index, then segment rows and payload.
    next += 2 + 2 * import_lps.len() + inbound.len() * IMPORT_ROW_WORDS;
    let import_records_capacity = inbound.iter().try_fold(0_usize, |total, channel| {
        total
            .checked_add(words(import_capacities[*channel] as usize)?)
            .ok_or_else(|| CudaError::Validation("partition plane size overflows usize".into()))
    })?;
    next += import_records_capacity;
    let destinations = (0..map.partitions())
        .filter(|partition| *partition != me)
        .collect::<Vec<_>>();
    let export_dest_offset = next;
    next += destinations.len() * PP_EXPORT_DEST_WORDS;
    let mut lists = Vec::with_capacity(destinations.len());
    for target in &destinations {
        lists.push(next);
        next += outbound[*target].len();
    }
    let mut exports = Vec::with_capacity(destinations.len());
    for target in &destinations {
        let mut frame_words = FRAME_HEADER_WORDS;
        for channel in &outbound[*target] {
            frame_words += SEGMENT_HEADER_WORDS + words(capacity(*channel))?;
        }
        exports.push((*target, next));
        next += frame_words;
    }

    let mut plane = vec![0_u64; next];
    plane[PP_ME] = me as u64;
    plane[PP_IMPORT_TABLE_OFFSET] = import_table_offset as u64;
    plane[PP_EXPORT_DEST_COUNT] = destinations.len() as u64;
    plane[PP_EXPORT_DEST_OFFSET] = export_dest_offset as u64;
    plane[PP_OWNED_COUNT] = owned.len() as u64;
    plane[PP_OWNED_OFFSET] = owned_offset as u64;
    plane[owned_offset..owned_offset + owned.len()].copy_from_slice(&owned);
    // append_remote already has the remote metadata plane. After the fixed LP prefix, give
    // each channel its bitmap bit address (NONE for local and incoming channels), followed by
    // one word-aligned bitmap per destination. An export sees the same ascending channel order
    // as the list the frame format uses, including when adjacent bits have different producers.
    let bit_table = plan.remote_meta.len();
    debug_assert_eq!(bit_table, image.nodes.len() * ARENA_META_WORDS);
    plan.remote_meta
        .resize(bit_table + image.channels.len(), NONE);
    for (index, target) in destinations.iter().enumerate() {
        let bitmap = plan.remote_meta.len();
        plan.remote_meta
            .resize(bitmap + outbound[*target].len().div_ceil(64), 0);
        let row = export_dest_offset + index * PP_EXPORT_DEST_WORDS;
        plane[row] = *target as u64;
        plane[row + 1] = lists[index] as u64;
        plane[row + 2] = outbound[*target].len() as u64;
        plane[row + 3] = exports[index].1 as u64;
        plane[row + 4] = bitmap as u64;
        for (position, &channel) in outbound[*target].iter().enumerate() {
            plane[lists[index] + position] = channel as u64;
            plan.remote_meta[bit_table + channel] = (bitmap as u64) * 64 + position as u64;
            // A shadow ring has no consumer, so its head and count never change. If its
            // initial header is invalid, ensure the first export reports ERROR_SHADOW_RING.
            let header = channel * ARENA_META_WORDS;
            if plan.stream_state[header + 2] != 0 || plan.stream_state[header + 3] != 0 {
                plan.remote_meta[bitmap + position / 64] |= 1 << (position % 64);
            }
        }
    }
    Ok((
        plane,
        PlaneLayout {
            import_capacities,
            slot_count: inbound.len(),
            import_table_offset,
            import_cursors: vec![0; image.nodes.len()],
            import_nodes: Vec::new(),
            import_words: Vec::new(),
            staged_rows: 0..0,
            import_records_capacity,
            exports,
            owned_count: owned.len(),
        },
    ))
}

/// One device partition during an attempt.
struct DevicePartition {
    partition: usize,
    buffers: CudaBuffers,
    graph: CudaGraph,
    layout: PlaneLayout,
    /// The control words as the last launch left them.
    control: Vec<u64>,
    /// Frames received for the next import, ascending by source.
    inbound: Vec<Frame>,
    visits: hooks::ExchangeVisits,
    planned_bytes: usize,
    seeded_events: u64,
    rounds: u64,
    transitions: u64,
    events: u128,
    cross_records: u128,
    records: Vec<PartitionRoundRecord>,
    owned_hosts: Vec<bool>,
    owned_switches: Vec<bool>,
}

/// Only timed attempts allocate this side table. Timestamps stay paired with their partition
/// until the round loop has completed.
#[derive(Default)]
struct DeviceClock {
    clock: PartitionClock,
    frame_copy_ns: u64,
    graph_events: Vec<(CudaEvent, CudaEvent)>,
}

impl DeviceClock {
    fn finish(self) -> Result<PartitionClock, CudaError> {
        let mut graph_device_ns = 0_u64;
        // As at k = 1, elapsed_ms synchronizes both events. The existing control readbacks
        // already completed them, and we make these calls only after the round loop.
        for (start, end) in self.graph_events {
            let elapsed_ms = start
                .elapsed_ms(&end)
                .map_err(|error| driver_error("partition graph elapsed time", error))?;
            graph_device_ns =
                graph_device_ns.saturating_add((f64::from(elapsed_ms) * 1_000_000.0) as u64);
        }
        Ok(PartitionClock {
            graph_device_ns: Some(graph_device_ns),
            frame_copy_ns: Some(self.frame_copy_ns),
            ..self.clock
        })
    }
}

/// Runs the device's partitions to the end, an abort, or a failure. A failure is reported with
/// the partition it ranks as (the device's least errored LP's).
pub(crate) fn run_device_partitions(
    task: DeviceTask<'_>,
    links: &mut [PeerLinks],
    turn: DeviceTurn,
) -> Result<DeviceEnd, Vec<(usize, RunnerError)>> {
    let first = task.partitions[0];
    let device = task.config.device_index;
    let fail_all = |links: &[PeerLinks], exchange: u64, error: PartitionError, rank: u64| {
        for link in links {
            link.broadcast_failure(exchange);
        }
        vec![(
            first,
            RunnerError {
                exchange,
                error,
                peer: false,
                rank,
            },
        )]
    };
    if task.image.has_selective_roce() {
        return Err(fail_all(
            links,
            0,
            PartitionError::Cuda(CudaError::Validation(
                "partitioned CUDA execution does not yet support selective RoCE recovery".into(),
            )),
            0,
        ));
    }
    if task.image.has_spray() {
        return Err(fail_all(
            links,
            0,
            PartitionError::Cuda(CudaError::Validation(
                "partitioned CUDA execution does not support per-packet spraying".into(),
            )),
            0,
        ));
    }
    let mut retry = task.retry.clone();
    let next_device = turn.wait();
    let direct = match direct_cuda(device) {
        Ok(direct) => direct,
        Err(error) => return Err(fail_all(links, 0, error.into(), u64::MAX)),
    };
    let held = match direct.hold_partitioned_module(next_device) {
        Ok(held) => held,
        Err(error) => return Err(fail_all(links, 0, error.into(), u64::MAX)),
    };
    let module = &held.module;
    let mut partitions = Vec::with_capacity(task.partitions.len());
    // The device bytes this runner's earlier plans hold on the device (counted under managed
    // provisioning, whose limit does not fall as plans are allocated).
    let mut admitted = 0_usize;
    for &partition in task.partitions {
        match set_up(&task, &direct, module, partition, &mut retry, admitted) {
            Ok((set_up, planned_bytes)) => {
                admitted = admitted.saturating_add(planned_bytes);
                partitions.push(set_up);
            }
            Err(CudaError::DeviceMemoryExceeded {
                planned_bytes,
                limit_bytes,
            }) => {
                let error = PartitionError::DeviceMemory {
                    device,
                    planned_bytes,
                    limit_bytes,
                    restarts: retry.trace.clone(),
                };
                return Err(fail_all(links, 0, error, u64::MAX));
            }
            Err(error) => return Err(fail_all(links, 0, error.into(), u64::MAX)),
        }
    }
    let mut runner = DeviceRunner {
        task: &task,
        direct: &direct,
        module,
        exchange: 0,
    };
    let mut timing = if task.timing {
        (0..partitions.len())
            .map(|_| DeviceClock::default())
            .collect()
    } else {
        Vec::new()
    };
    match runner.drive(&mut partitions, links, &mut timing) {
        Ok(Driven::Done) => {}
        Ok(Driven::Capacity(faults)) => {
            return Ok(DeviceEnd::Capacity(faults, Box::new(retry)));
        }
        Err(Failure::Peer) => {
            return Err(vec![(first, RunnerError::peer(runner.exchange))]);
        }
        Err(Failure::Own {
            exchange,
            error,
            rank,
        }) => return Err(fail_all(links, exchange, error, rank)),
    }
    let mut clocks = Vec::with_capacity(timing.len());
    for (&partition, timing) in task.partitions.iter().zip(timing) {
        let clock = timing
            .finish()
            .map_err(|error| vec![(partition, RunnerError::own(u64::MAX, error.into()))])?;
        clocks.push((partition, clock));
    }
    let mut outcomes = Vec::with_capacity(partitions.len());
    for partition in partitions {
        let me = partition.partition;
        match read_back_slice(&task, &direct, &module.round, partition) {
            Ok(outcome) => outcomes.push(outcome),
            Err(error) => {
                // The peers have finished their rounds; this failure is reported as the run's.
                return Err(vec![(me, RunnerError::own(u64::MAX, error.into()))]);
            }
        }
    }
    Ok(DeviceEnd::Done(outcomes, clocks))
}

/// Bytes available to the next partition plan. On a discrete GPU, `free` is read after each
/// allocation and already excludes earlier plans. With managed provisioning, [`plan_memory_limit`]
/// uses a fixed share of total memory, so we charge the bytes already `admitted` on this device
/// to prevent each plan from claiming the whole budget.
fn partition_memory_limit(
    provisioning: CudaProvisioning,
    free: usize,
    total: usize,
    configured: Option<usize>,
    host_bytes: usize,
    admitted: usize,
) -> usize {
    let host_bytes = match provisioning {
        CudaProvisioning::Device => host_bytes,
        CudaProvisioning::Managed => host_bytes.saturating_add(admitted),
    };
    plan_memory_limit(provisioning, free, total, configured, host_bytes)
}

impl DirectCuda {
    /// [`Self::device_memory_limit`] for one more partition plan, after this runner admitted
    /// `admitted` device bytes on the device ([`partition_memory_limit`]).
    fn partition_memory_limit(
        &self,
        configured: Option<usize>,
        host_bytes: usize,
        admitted: usize,
    ) -> Result<usize, CudaError> {
        self.stream
            .synchronize()
            .map_err(|error| driver_error("device memory query synchronization", error))?;
        let (free, total) = self
            .context
            .mem_get_info()
            .map_err(|error| driver_error("device memory query", error))?;
        Ok(partition_memory_limit(
            self.provisioning,
            free,
            total,
            configured,
            host_bytes,
            admitted,
        ))
    }
}

/// Materialize the same exchange storage for device admission and host-only sizing.
pub(super) fn prepare_exchange(
    image: &SimulationImage,
    map: &PartitionMap,
    partition: usize,
    plan: &mut CudaPlan,
) -> Result<(Vec<u64>, PlaneLayout, usize), CudaError> {
    if map.partitions() == 1 {
        // The singleton planner emits whole-image rows. The recording graph uses
        // module 2, which indexes even those rows through the flow directory.
        let mut params = partition_params(image, PlanOwnership::new(map, partition));
        params[..plan.params.len()].copy_from_slice(&plan.params);
        plan.params = params;
    }
    let (plane, layout) = partition_plane(image, map, partition, plan)?;
    plan.control
        .resize(C_PART_EXPORT_WORDS + layout.exports.len(), 0);
    let planned_bytes = plan
        .device_bytes()
        .saturating_add(plane.len().saturating_mul(std::mem::size_of::<u64>()));
    Ok((plane, layout, planned_bytes))
}

/// What a CUDA run asks of one card, and what the card has.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CudaDevicePlan {
    pub device: usize,
    /// The LPs the card runs.
    pub lps: usize,
    pub planned_bytes: usize,
    /// The bytes a plan may take now: a discrete card's free memory, or a managed device's total
    /// less the system reserve and the image.
    pub available_bytes: usize,
}

impl CudaDevicePlan {
    pub fn fits(&self) -> bool {
        self.planned_bytes <= self.available_bytes
    }
}

/// Sizes the first attempt of a run of `map` on `devices` (one partition per device, in order),
/// one card after another. The planner refuses a plan above its cap with the plan's exact bytes
/// before it builds any arena, so a cap of one byte sizes a plan without building it.
pub fn cuda_device_plans(
    image: &SimulationImage,
    exclusive_horizon_ns: Option<u64>,
    config: CudaConfig,
    observation_mode: ObservationMode,
    map: &PartitionMap,
    devices: &[usize],
) -> Result<Vec<CudaDevicePlan>, CudaError> {
    if devices.len() != map.partitions() {
        return Err(CudaError::Validation(
            "a plan needs one device per partition".into(),
        ));
    }
    validate_partition_config(config)?;
    let sizing = CudaConfig {
        max_device_bytes: Some(1),
        ..config
    };
    devices
        .iter()
        .enumerate()
        .map(|(partition, &device)| {
            let (mut channel_floors, mut tcp_floors) = Default::default();
            let sized = if devices.len() == 1 {
                CudaPlan::new_with_entity_capacity_floors(
                    image,
                    exclusive_horizon_ns,
                    sizing,
                    observation_mode,
                    &mut channel_floors,
                    &mut tcp_floors,
                    None,
                )
            } else {
                CudaPlan::new_partitioned(
                    image,
                    exclusive_horizon_ns,
                    sizing,
                    observation_mode,
                    &mut channel_floors,
                    &mut tcp_floors,
                    PlanOwnership::new(map, partition),
                )
            };
            let planned_bytes = match sized {
                Err(CudaError::DeviceMemoryExceeded { planned_bytes, .. }) => planned_bytes,
                Err(error) => return Err(error),
                Ok(plan) => plan.device_bytes(),
            };
            Ok(CudaDevicePlan {
                device,
                lps: map.owned_count(partition),
                planned_bytes,
                available_bytes: direct_cuda(device)?.partition_memory_limit(
                    config.max_device_bytes,
                    run_host_bytes(image, 0, true),
                    0,
                )?,
            })
        })
        .collect()
}

/// Plans, uploads and captures partition `partition`, admitted against the device's memory less
/// `admitted`; returns it with its device bytes.
fn set_up(
    task: &DeviceTask<'_>,
    direct: &DirectCuda,
    module: &PartitionedModule,
    partition: usize,
    retry: &mut DeviceRetry,
    admitted: usize,
) -> Result<(DevicePartition, usize), CudaError> {
    let image = task.image;
    // Refuse a plan that cannot fit before building its arenas on the host.
    let planning = CudaConfig {
        max_device_bytes: Some(direct.partition_memory_limit(
            retry.config.max_device_bytes,
            run_host_bytes(image, 0, true),
            admitted,
        )?),
        ..retry.config
    };
    let mut plan = CudaPlan::new_partitioned(
        image,
        task.exclusive_horizon_ns,
        planning,
        task.observation_mode,
        &mut retry.channel_floors,
        &mut retry.tcp_floors,
        PlanOwnership::new(task.map, partition),
    )?;
    let (plane, layout, planned_bytes) = prepare_exchange(image, task.map, partition, &mut plan)?;
    let limit_bytes = direct.partition_memory_limit(
        retry.config.max_device_bytes,
        run_host_bytes(image, plan.host_bytes(), true),
        admitted,
    )?;
    if planned_bytes > limit_bytes {
        return Err(CudaError::DeviceMemoryExceeded {
            planned_bytes,
            limit_bytes,
        });
    }
    let control = plan.control.clone();
    let buffers = CudaBuffers::upload(&direct.stream, plan, direct.provisioning, Some(plane))?;
    let graph = capture(direct, module, &buffers, retry.config, layout.owned_count)?;
    let owner = |node: &crate::NodeDescriptor| task.map.owner(node.id.0 as usize) == partition;
    let mut owned_hosts = vec![false; image.host_states.len()];
    let mut owned_switches = vec![false; image.switch_states.len()];
    for node in &image.nodes {
        let owned = owner(node);
        match node.kind {
            NodeKind::Host => owned_hosts[node.state_slot as usize] = owned,
            NodeKind::Switch => owned_switches[node.state_slot as usize] = owned,
        }
    }
    let seeded_events = image
        .initial_events
        .iter()
        .filter(|event| task.map.owner(event.target.0 as usize) == partition)
        .count() as u64;
    Ok((
        DevicePartition {
            partition,
            buffers,
            graph,
            layout,
            control,
            inbound: Vec::new(),
            visits: Default::default(),
            planned_bytes,
            seeded_events,
            rounds: 0,
            transitions: 0,
            events: 0,
            cross_records: 0,
            records: Vec::new(),
            owned_hosts,
            owned_switches,
        },
        planned_bytes,
    ))
}

/// Launches `function` with every plane of `buffers`, the partition plane included.
fn launch(
    stream: &CudaStream,
    function: &CudaFunction,
    buffers: &CudaBuffers,
    config: LaunchConfig,
) -> Result<(), cudarc::driver::DriverError> {
    debug_assert_eq!(buffers.planes.len(), 30);
    let mut arguments = stream.launch_builder(function);
    for plane in &buffers.planes {
        arguments.arg(plane);
    }
    unsafe {
        arguments.launch(config)?;
    }
    Ok(())
}

/// One round's graph (see `cuda_kernels.cu`): the import and the post-import sweep and start, one
/// attempt of the round without `days_horizon` and the staged exchange, then the sweep after the
/// merge and the end.
fn capture(
    direct: &DirectCuda,
    module: &PartitionedModule,
    buffers: &CudaBuffers,
    config: CudaConfig,
    owned_lps: usize,
) -> Result<CudaGraph, CudaError> {
    let functions = module.round.attempt_functions(buffers)?;
    let threads = config.round_threads_per_block;
    let supported = PARALLEL_KERNELS
        .iter()
        .map(|index| {
            functions[*index]
                .max_threads_per_block()
                .map(|value| value as usize)
                .map_err(|error| driver_error("partition kernel thread limit query", error))
        })
        .collect::<Result<Vec<_>, _>>()?
        .into_iter()
        .min()
        .unwrap_or(0);
    if threads > supported {
        return Err(CudaError::Validation(format!(
            "round_threads_per_block {threads} exceeds the supported maximum {supported}"
        )));
    }
    // The per-LP kernels sweep the owned LPs only (`OWNED_LP` in `cuda_kernels.cu`).
    let configs = attempt_launch_configs(owned_lps, threads)?;
    let single = LaunchConfig {
        grid_dim: (1, 1, 1),
        block_dim: (LANES as u32, 1, 1),
        shared_mem_bytes: 0,
    };
    let mut sequence: Vec<(&CudaFunction, LaunchConfig, &str)> = vec![
        (&module.import, single, IMPORT_KERNEL_NAME),
        (functions[0], configs[0], KERNEL_NAMES[0]),
        (&module.start, single, START_KERNEL_NAME),
    ];
    for index in 2..KERNEL_NAMES.len() {
        if !attempt_kernel_launched(index, buffers.finalize_sweep_required, false) {
            continue;
        }
        sequence.push((
            functions[index],
            configs[index],
            round_kernel_name(
                index,
                RoundKernel::Mechanisms,
                buffers.stream_layout.channel_high_water_offset != 0,
            ),
        ));
    }
    sequence.push((functions[0], configs[0], KERNEL_NAMES[0]));
    sequence.push((&module.end, single, END_KERNEL_NAME));

    #[cfg(feature = "cuda-test-hooks")]
    {
        // Check the handles in the assembled launch sequence, independently of their labels.
        let original = KERNEL_NAMES[EXCHANGE_MERGE_KERNEL_INDEX];
        let expected = if buffers.stream_layout.channel_high_water_offset == 0 {
            original
        } else {
            TRACKED_MERGE_KERNEL_NAME
        };
        let merges: Vec<_> = sequence
            .iter()
            .filter_map(|(handle, _, _)| module.round.identify(handle))
            .filter(|&name| name == original || name == TRACKED_MERGE_KERNEL_NAME)
            .collect();
        assert_eq!(merges, [expected], "partition graph merge handle");
    }

    let stream = &direct.stream;
    stream
        .begin_capture(sys::CUstreamCaptureMode::CU_STREAM_CAPTURE_MODE_THREAD_LOCAL)
        .map_err(|error| driver_error("partition graph capture begin", error))?;
    let captured = sequence.iter().try_for_each(|(function, config, name)| {
        launch(stream, function, buffers, *config)
            .map_err(|error| driver_error(format!("capture `{name}` launch"), error))
    });
    let ended = stream
        .end_capture(sys::CUgraphInstantiate_flags::CUDA_GRAPH_INSTANTIATE_FLAG_USE_NODE_PRIORITY);
    captured?;
    let graph = ended
        .map_err(|error| driver_error("partition graph capture end/instantiate", error))?
        .ok_or_else(|| CudaError::Unavailable("CUDA Graph capture returned no graph".into()))?;
    graph
        .upload()
        .map_err(|error| driver_error("partition graph upload", error))?;
    Ok(graph)
}

enum Driven {
    Done,
    Capacity(Vec<CapacityFault>),
}

enum Failure {
    /// A peer failed.
    Peer,
    /// This device failed, at `exchange`; `rank` orders it among failures there.
    Own {
        exchange: u64,
        error: PartitionError,
        rank: u64,
    },
}

struct DeviceRunner<'run, 'image> {
    task: &'run DeviceTask<'image>,
    direct: &'run DirectCuda,
    module: &'run PartitionedModule,
    /// The next exchange's index.
    exchange: u64,
}

/// What one partition reported after a round.
struct Reported {
    status: RoundStatus,
    minimum_ns: Option<u64>,
    frames: Vec<Option<Frame>>,
}

impl Reported {
    fn capacity(fault: CapacityFault) -> Self {
        Self {
            status: RoundStatus::Capacity(vec![fault]),
            minimum_ns: None,
            frames: Vec::new(),
        }
    }
}

impl DeviceRunner<'_, '_> {
    fn own(&self, error: impl Into<PartitionError>, rank: u64) -> Failure {
        Failure::Own {
            exchange: self.exchange,
            error: error.into(),
            rank,
        }
    }

    fn launch_round(
        &self,
        partition: &DevicePartition,
        timing: Option<&mut DeviceClock>,
        context: &str,
    ) -> Result<(), Failure> {
        let record = || {
            self.direct
                .stream
                .record_event(Some(sys::CUevent_flags::CU_EVENT_DEFAULT))
                .map_err(|error| self.own(driver_error("partition graph event", error), u64::MAX))
        };
        let start = if timing.is_some() {
            Some(record()?)
        } else {
            None
        };
        partition
            .graph
            .launch()
            .map_err(|error| self.own(driver_error(context, error), u64::MAX))?;
        if let (Some(timing), Some(start)) = (timing, start) {
            timing.graph_events.push((start, record()?));
        }
        Ok(())
    }

    /// Sends every partition's report, then receives every partition's exchange. Every partition
    /// must see the same frontier.
    fn exchange(
        &mut self,
        partitions: &mut [DevicePartition],
        links: &mut [PeerLinks],
        reports: Vec<Reported>,
        timing: &mut [DeviceClock],
    ) -> Result<Result<Option<u64>, Vec<CapacityFault>>, Failure> {
        let exchange = self.exchange;
        self.exchange += 1;
        let mut statuses = Vec::with_capacity(reports.len());
        for (index, (link, report)) in links.iter().zip(reports).enumerate() {
            let clock = timing.get_mut(index).map(|timing| &mut timing.clock);
            let started = clock.as_ref().map(|_| Instant::now());
            link.send(exchange, &report.status, report.minimum_ns, report.frames);
            statuses.push((report.status, report.minimum_ns));
            if let (Some(clock), Some(started)) = (clock, started) {
                clock.exchange_host_ns += duration_ns(started.elapsed());
            }
        }
        let mut frontier = None;
        let mut faults = None;
        for (index, ((link, partition), (status, minimum_ns))) in links
            .iter_mut()
            .zip(partitions.iter_mut())
            .zip(statuses)
            .enumerate()
        {
            let mut clock = timing.get_mut(index).map(|timing| &mut timing.clock);
            let started = clock
                .as_ref()
                .map(|clock| (Instant::now(), clock.exchange_wait_ns));
            let received = link.receive(
                exchange,
                status,
                minimum_ns,
                clock
                    .as_deref_mut()
                    .map(|clock| &mut clock.exchange_wait_ns),
            );
            match received {
                Ok(Exchanged::Continue {
                    frontier_ns,
                    frames,
                }) => {
                    if frontier.is_some_and(|frontier| frontier != frontier_ns) {
                        return Err(Failure::Own {
                            exchange,
                            error: ExecutionError::InvalidPartition(
                                "partitions disagree on the rounds",
                            )
                            .into(),
                            rank: u64::MAX,
                        });
                    }
                    frontier = Some(frontier_ns);
                    partition.inbound = frames;
                }
                Ok(Exchanged::Capacity(round_faults)) => faults = Some(round_faults),
                Ok(Exchanged::PeerFailed) => return Err(Failure::Peer),
                Err(error) => {
                    return Err(Failure::Own {
                        exchange,
                        error: error.into(),
                        rank: u64::MAX,
                    });
                }
            }
            if let (Some(clock), Some((started, prior_wait_ns))) = (clock, started) {
                let wait_ns = clock.exchange_wait_ns - prior_wait_ns;
                clock.exchange_host_ns += duration_ns(started.elapsed()).saturating_sub(wait_ns);
            }
        }
        if let Some(faults) = faults {
            return Ok(Err(faults));
        }
        Ok(Ok(frontier.flatten()))
    }

    fn drive(
        &mut self,
        partitions: &mut [DevicePartition],
        links: &mut [PeerLinks],
        timing: &mut [DeviceClock],
    ) -> Result<Driven, Failure> {
        if !timing.is_empty() {
            // Graph upload is queued on the runner's stream. Finish setup before the clock.
            self.direct.stream.synchronize().map_err(|error| {
                self.own(
                    driver_error("partition timing setup synchronization", error),
                    u64::MAX,
                )
            })?;
        }
        // The setup exchange: each partition's least seeded time (its streams start empty).
        let reports = partitions
            .iter()
            .map(|partition| Reported {
                status: RoundStatus::Running,
                minimum_ns: self
                    .task
                    .image
                    .initial_events
                    .iter()
                    .filter(|event| {
                        self.task.map.owner(event.target.0 as usize) == partition.partition
                    })
                    .map(|event| event.key.time_ns)
                    .min(),
                frames: Vec::new(),
            })
            .collect();
        let mut frontier = match self.exchange(partitions, links, reports, &mut [])? {
            Ok(frontier) => frontier,
            Err(_) => {
                return Err(self.own(ExecutionError::WorkerChannelDisconnected, u64::MAX));
            }
        };
        let wall_started = (!timing.is_empty()
            && frontier.is_some_and(|frontier| u128::from(frontier) < self.task.run_end))
        .then(Instant::now);
        let mut round = 0_u64;
        while let Some(frontier_ns) = frontier {
            if u128::from(frontier_ns) >= self.task.run_end {
                break;
            }
            let lookahead_end = self
                .task
                .minimum_lookahead_ns
                .map_or(1_u128 << 64, |delay| {
                    (u128::from(frontier_ns) + u128::from(delay)).min(1_u128 << 64)
                });
            let horizon = self.task.run_end.min(lookahead_end);
            // A rejected import skips its graph but still owes every peer a report.
            let mut rejected = Vec::new();
            for (index, partition) in partitions.iter_mut().enumerate() {
                let mut clock = timing.get_mut(index);
                if let Some(fault) =
                    self.arm(partition, frontier_ns, horizon, clock.as_deref_mut())?
                {
                    rejected.push((index, fault));
                } else {
                    self.launch_round(partition, clock, "partition round launch")?;
                }
            }
            let mut rejected = rejected.into_iter().peekable();
            let mut reports = Vec::with_capacity(partitions.len());
            let mut failures = Vec::new();
            for (index, partition) in partitions.iter_mut().enumerate() {
                if let Some((_, fault)) = rejected.next_if(|(i, _)| *i == index) {
                    reports.push(Reported::capacity(fault));
                    continue;
                }
                match self.complete(
                    partition,
                    round,
                    frontier_ns,
                    horizon,
                    timing.get_mut(index),
                ) {
                    Ok(report) => reports.push(report),
                    Err(failure) => failures.push(failure),
                }
            }
            if let Some(failure) = least_failure(failures) {
                return Err(failure);
            }
            match self.exchange(partitions, links, reports, timing)? {
                Ok(next) => frontier = next,
                Err(faults) => return Ok(Driven::Capacity(faults)),
            }
            round += 1;
        }
        if let Some(started) = wall_started {
            let loop_wall_ns = duration_ns(started.elapsed());
            for timing in timing {
                timing.clock.loop_wall_ns = loop_wall_ns;
            }
        }
        // Import the last round's frames before readback.
        let mut faults = Vec::new();
        for partition in partitions.iter_mut() {
            if partition.inbound.is_empty() {
                continue;
            }
            let frontier_ns = partition.control[CONTROL_FRONTIER];
            let horizon = u128::from(partition.control[CONTROL_HORIZON_LO])
                | (u128::from(partition.control[CONTROL_HORIZON_HI]) << 64);
            if let Some(fault) = self.arm(partition, frontier_ns, horizon, None)? {
                faults.push(fault);
                continue;
            }
            let single = LaunchConfig {
                grid_dim: (1, 1, 1),
                block_dim: (LANES as u32, 1, 1),
                shared_mem_bytes: 0,
            };
            launch(
                &self.direct.stream,
                &self.module.import,
                &partition.buffers,
                single,
            )
            .map_err(|error| self.own(driver_error("final import launch", error), u64::MAX))?;
            partition.control = self.read_control(partition)?;
            if partition.control[CONTROL_ERROR] != 0 {
                faults.push(self.capacity_fault(partition, u64::MAX)?);
                continue;
            }
            if self.task.round_records {
                self.audit_exchange_visits(partition, &[])?;
            }
        }
        if faults.is_empty() {
            Ok(Driven::Done)
        } else {
            Ok(Driven::Capacity(faults))
        }
    }

    /// Writes the round's frontier and horizon, arms it and stages the frames received after the
    /// previous round in the partition plane.
    fn arm(
        &self,
        partition: &mut DevicePartition,
        frontier_ns: u64,
        horizon: u128,
        mut timing: Option<&mut DeviceClock>,
    ) -> Result<Option<CapacityFault>, Failure> {
        let frame_started = timing.as_ref().map(|_| Instant::now());
        let layout = &mut partition.layout;
        if let Some(failure) = layout
            .stage_import(&partition.inbound, self.task.image, self.task.map)
            .map_err(|error| self.own(error, u64::MAX))?
        {
            return Ok(Some(CapacityFault::Device(Box::new(DeviceFault {
                rank: u64::MAX,
                partition: partition.partition,
                failure,
            }))));
        }
        let control = &mut partition.control;
        control[CONTROL_FRONTIER] = frontier_ns;
        control[CONTROL_HORIZON_LO] = horizon as u64;
        control[CONTROL_HORIZON_HI] = (horizon >> 64) as u64;
        control[C_PART_ARMED] = 1;
        partition.visits.reset(control, &partition.inbound);
        partition.inbound.clear();
        if let (Some(timing), Some(started)) = (timing.as_deref_mut(), frame_started) {
            timing.clock.exchange_host_ns += duration_ns(started.elapsed());
        }
        let stream = &self.direct.stream;
        let planes = &partition.buffers.planes;
        write_words(stream, &planes[0], 0, &partition.control)
            .map_err(|error| self.own(driver_error("partition round staging", error), u64::MAX))?;
        let copy_started = timing.as_ref().map(|_| Instant::now());
        write_words(
            stream,
            &planes[29],
            layout.import_table_offset,
            &layout.import_words,
        )
        .map_err(|error| self.own(driver_error("partition round staging", error), u64::MAX))?;
        if let (Some(timing), Some(started)) = (timing, copy_started) {
            timing.frame_copy_ns += duration_ns(started.elapsed());
        }
        // Finish staging before the graph consumes the partition plane.
        stream.synchronize().map_err(|error| {
            self.own(
                driver_error("partition staging synchronization", error),
                u64::MAX,
            )
        })?;
        Ok(None)
    }

    fn read_control(&self, partition: &DevicePartition) -> Result<Vec<u64>, Failure> {
        screen_plane_words(
            &self.direct.stream,
            partition.buffers.planes[0].slice(..),
            "partition control",
        )
        .map_err(|error| self.own(error, u64::MAX))
    }

    /// Screens the LP errors and, when the import itself stopped the launch, its rejected rows.
    fn capacity_fault(
        &self,
        partition: &DevicePartition,
        rank: u64,
    ) -> Result<CapacityFault, Failure> {
        let mut failure = match partition.buffers.screen(self.direct, self.task.image) {
            Err(failure) if matches!(failure.error, CudaError::CapacityExceeded { .. }) => failure,
            Err(failure) => return Err(self.own(failure.error, rank)),
            Ok(control) => return Err(self.own(decode_device_error(&control), rank)),
        };
        // The partition start disarms a successful import before processing. A failed import
        // leaves the arm set, including when it is the final import before readback.
        if partition.control[C_PART_ARMED] != 0 {
            let layout = &partition.layout;
            let rows = screen_plane_words(
                &self.direct.stream,
                partition.buffers.planes[29].slice(layout.staged_rows.clone()),
                "partition import faults",
            )
            .map_err(|error| self.own(error, rank))?;
            for &[channel, count, offset] in rows.as_chunks::<IMPORT_ROW_WORDS>().0 {
                if count & PP_IMPORT_OVERFLOW != 0 {
                    let stream = channel as usize;
                    let capacity = (count & !PP_IMPORT_OVERFLOW) as usize;
                    let demand = offset as usize;
                    // Successful publications stayed within capacity, so this rejected demand
                    // already exceeds every previous high-water for the same ring.
                    failure.channel_faults.observe(stream, capacity, demand, 0);
                }
            }
        }
        Ok(CapacityFault::Device(Box::new(DeviceFault {
            rank,
            partition: partition.partition,
            failure,
        })))
    }

    /// Waits for the partition's round (relaunching it while it needs to), then reads its least
    /// time, its transitions and its frames.
    fn complete(
        &self,
        partition: &mut DevicePartition,
        round: u64,
        frontier_ns: u64,
        horizon: u128,
        mut timing: Option<&mut DeviceClock>,
    ) -> Result<Reported, Failure> {
        let mut control = self.read_control(partition)?;
        while control[CONTROL_ERROR] == 0 && control[CONTROL_CONTINUATION] == 1 {
            self.launch_round(partition, timing.as_deref_mut(), "partition relaunch")?;
            control = self.read_control(partition)?;
        }
        partition.control = control;
        let control = &partition.control;
        if control[CONTROL_ERROR] != 0 {
            let rank = self.least_errored_lp(partition)?;
            return Ok(Reported::capacity(self.capacity_fault(partition, rank)?));
        }
        // The launch whose round brings the count to the plan's round capacity skips the sweep
        // after the merge and `days_partition_end` (their guards stop at the capacity), so its
        // least time, transitions and frames are not written. One device fails there too: it
        // cannot launch the attempt that would find the run done. So does every partition, before
        // it reads any of those words; the run attaches the retry trace (`run.rs`).
        if control[CONTROL_ROUNDS] != round + 1
            || control[CONTROL_ROUNDS] >= partition.buffers.round_capacity as u64
        {
            return Err(self.own(
                CudaError::RoundLimitExceeded {
                    capacity: partition.buffers.round_capacity,
                },
                u64::MAX,
            ));
        }
        partition.rounds += 1;
        let transitions = control[C_PART_TRANSITIONS];
        let events = transitions.saturating_sub(partition.transitions);
        partition.transitions = transitions;
        partition.events += u128::from(events);
        let mut minimum_ns =
            (control[C_PART_LOCAL_VALID] != 0).then_some(control[C_PART_LOCAL_MIN]);
        let post_import_minimum_ns =
            (control[C_PART_IMPORT_VALID] != 0).then_some(control[C_PART_IMPORT_MIN]);
        let frame_started = timing
            .as_ref()
            .map(|timing| (Instant::now(), timing.frame_copy_ns));
        let mut frames = (0..self.task.map.partitions())
            .map(|_| None)
            .collect::<Vec<Option<Frame>>>();
        let mut frame_records = Vec::with_capacity(partition.layout.exports.len());
        for (index, (target, offset)) in partition.layout.exports.iter().enumerate() {
            let length = control[C_PART_EXPORT_WORDS + index] as usize;
            let copy_started = timing.as_ref().map(|_| Instant::now());
            let words = screen_plane_words(
                &self.direct.stream,
                partition.buffers.planes[29].slice(*offset..*offset + length),
                "partition frame",
            )
            .map_err(|error| self.own(error, u64::MAX))?;
            if let (Some(timing), Some(started)) = (timing.as_deref_mut(), copy_started) {
                timing.frame_copy_ns += duration_ns(started.elapsed());
            }
            let frame = Frame::parse(words).map_err(|error| self.own(error, u64::MAX))?;
            let header = frame.header();
            if header.round != round
                || header.source != partition.partition
                || header.target != *target
            {
                return Err(self.own(
                    ExecutionError::InvalidFrame("a device frame's header names another round"),
                    u64::MAX,
                ));
            }
            minimum_ns = match (minimum_ns, header.min_time_ns) {
                (Some(left), Some(right)) => Some(left.min(right)),
                (left, right) => left.or(right),
            };
            partition.cross_records += u128::from(header.records);
            frame_records.push(FrameRecord {
                source: header.source,
                target: header.target,
                segments: header.segments,
                records: header.records,
                fnv1a64: if self.task.round_records {
                    frame.fnv1a64()
                } else {
                    0
                },
            });
            frames[*target] = Some(frame);
        }
        if let (Some(timing), Some((started, prior_copy_ns))) = (timing, frame_started) {
            let copy_ns = timing.frame_copy_ns - prior_copy_ns;
            timing.clock.exchange_host_ns += duration_ns(started.elapsed()).saturating_sub(copy_ns);
        }
        if self.task.round_records {
            self.audit_exchange_visits(partition, &frame_records)?;
            partition.records.push(PartitionRoundRecord {
                frontier_ns,
                exclusive_horizon_ns: horizon,
                events,
                frames: frame_records,
                post_import_minimum_ns,
            });
        }
        Ok(Reported {
            status: RoundStatus::Running,
            minimum_ns,
            frames,
        })
    }

    /// The least LP whose error word is set, as `days_round_control` chooses the error a single
    /// device reports, or `u64::MAX` when no LP raised it.
    fn least_errored_lp(&self, partition: &DevicePartition) -> Result<u64, Failure> {
        let lp_state = screen_plane_words(
            &self.direct.stream,
            partition.buffers.planes[18].slice(..),
            "partition LP state",
        )
        .map_err(|error| self.own(error, u64::MAX))?;
        Ok(lp_state
            .as_chunks::<LP_STATE_WORDS>()
            .0
            .iter()
            .take(self.task.image.nodes.len())
            .position(|state| state[2] != 0)
            .map_or(u64::MAX, |lp| lp as u64))
    }
}

/// The failure of a round that ranks first: the least errored LP's, ties to the lowest partition
/// (the failures are in partition order).
fn least_failure(failures: Vec<Failure>) -> Option<Failure> {
    failures.into_iter().min_by_key(|failure| match failure {
        Failure::Own { rank, .. } => *rank,
        Failure::Peer => u64::MAX,
    })
}

/// Copies `words` to `plane` at word `offset` on `stream` (synchronous for pageable memory).
fn write_words(
    stream: &Arc<CudaStream>,
    plane: &CudaBuffer,
    offset: usize,
    words: &[u64],
) -> Result<(), cudarc::driver::DriverError> {
    if words.is_empty() {
        return Ok(());
    }
    assert!(
        offset + words.len() <= plane.len,
        "partition staging is out of bounds"
    );
    let destination = plane.raw + (offset * std::mem::size_of::<u64>()) as u64;
    stream.context().bind_to_thread()?;
    unsafe { cudarc::driver::result::memcpy_htod_async(destination, words, stream.cu_stream()) }
}

/// The highest fill of the event heaps and channel rings, read from the planes of a finished run.
/// The kernels record it for the channel rings. A heap writes a new event behind its last one and
/// clears no slot, and its plane starts as zeros, so its peak is the number of slots that are not
/// zero. Reading it slot by slot needs no copy of the plane.
fn arena_peaks(
    image: &SimulationImage,
    direct: &DirectCuda,
    buffers: &CudaBuffers,
) -> Result<PartitionMemory, CudaError> {
    let stream = &direct.stream;
    let read = |plane: usize, start: usize, words: usize| {
        let words = stream.clone_dtoh(&buffers.planes[plane].slice(start..start + words));
        stream
            .synchronize()
            .and(words)
            .map_err(|error| driver_error("arena peak readback", error))
    };
    let mut memory = PartitionMemory::default();
    let heaps = read(7, 0, buffers.node_count * ARENA_META_WORDS)?;
    for heap in heaps.as_chunks::<ARENA_META_WORDS>().0 {
        let written = |slot: u64| {
            let record = read(8, (heap[0] + slot) as usize * EVENT_WORDS, EVENT_WORDS)?;
            Ok::<_, CudaError>(record.iter().any(|&word| word != 0))
        };
        memory.heap_capacity = memory.heap_capacity.max(heap[1]);
        // Most heaps need the one read that shows they never passed the peak found so far.
        let (mut low, mut high) = (memory.heap_peak, heap[1]);
        if low >= high || !written(low)? {
            continue;
        }
        while low < high {
            let middle = low + (high - low) / 2;
            if written(middle)? {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        memory.heap_peak = low;
    }
    let (peaks, channels) = (
        buffers.stream_layout.channel_high_water_offset,
        buffers.stream_layout.channel_count,
    );
    if peaks != 0 {
        let rings = read(25, 0, channels * ARENA_META_WORDS)?;
        let peaks = read(25, peaks, channels)?;
        let host = |lp: NodeId| image.nodes[lp.0 as usize].kind == NodeKind::Host;
        let mut leaf_port = vec![false; image.nodes.len()];
        for channel in image.channels.iter().filter(|c| host(c.target)) {
            leaf_port[channel.source.0 as usize] = true;
        }
        let rings = rings.as_chunks::<ARENA_META_WORDS>().0;
        for ((ring, peak), channel) in rings.iter().zip(peaks).zip(&image.channels) {
            let kind = match (host(channel.source), host(channel.target)) {
                (true, true) => 0,
                (true, false) => 1,
                (false, false) => 2 + usize::from(leaf_port[channel.target.0 as usize]),
                (false, true) => 4,
            };
            memory.channel_peaks[kind] = memory.channel_peaks[kind].max(peak);
            if peak > memory.channel_peak {
                (memory.channel_capacity, memory.channel_peak) = (ring[1], peak);
            }
        }
    }
    Ok(memory)
}

/// Reads back partition `partition`'s share of the run's complete state.
fn read_back_slice(
    task: &DeviceTask<'_>,
    direct: &DirectCuda,
    module: &RoundModule,
    partition: DevicePartition,
) -> Result<PartitionOutcome, CudaError> {
    let relaunches = partition.control[CONTROL_RELAUNCHES];
    let DevicePartition {
        partition: me,
        buffers,
        graph,
        planned_bytes,
        seeded_events,
        rounds,
        events,
        cross_records,
        records,
        owned_hosts,
        owned_switches,
        ..
    } = partition;
    drop(graph);
    buffers
        .screen(direct, task.image)
        .map_err(|failure| failure.error)?;
    let memory = PartitionMemory {
        planned_bytes: planned_bytes as u64,
        ..arena_peaks(task.image, direct, &buffers)?
    };
    let owner = |lp: usize| task.map.owner(lp) == me;
    let mut run_image = RunImage::Borrowed(task.image);
    let (decoded, _gather) = buffers
        .read_back(
            direct,
            module,
            &mut run_image,
            task.observation_mode,
            owner,
            None,
        )
        .map_err(|failure| failure.error)?;
    let slice = RunResultSlice {
        partition: me,
        host_states: decoded
            .host_states
            .into_iter()
            .enumerate()
            .filter(|(slot, _)| owned_hosts[*slot])
            .collect(),
        switch_states: decoded
            .switch_states
            .into_iter()
            .enumerate()
            .filter(|(slot, _)| owned_switches[*slot])
            .collect(),
        summary: decoded.summary,
        resident_packets: decoded.resident.into_values().collect(),
        tcp_segment_ledger: decoded.ledger.into_values().collect(),
        observed_packets: decoded.observed_packets.into_values().collect(),
        departures: decoded.departures,
        arrivals: decoded.arrivals,
        diagnostics: None,
        pending_events: decoded.pending_events,
    };
    Ok(PartitionOutcome {
        slice,
        memory,
        seeded_events,
        rounds,
        events,
        cross_records,
        records,
        relaunches,
    })
}

#[cfg(test)]
mod exchange_tests;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_next_device_is_released_only_after_guard_acquisition() {
        use crossbeam::channel::TryRecvError::{Disconnected, Empty};

        let lock = std::sync::Mutex::new(());
        let (next, higher) = crossbeam::channel::bounded(0);
        let guard = acquire_in_turn(Some(next), || {
            let guard = lock.try_lock().unwrap();
            assert_eq!(higher.try_recv(), Err(Empty));
            guard
        });
        assert_eq!(higher.try_recv(), Err(Disconnected));
        assert!(lock.try_lock().is_err());
        drop(guard);

        let (next, higher) = crossbeam::channel::bounded(0);
        assert!(
            std::panic::catch_unwind(|| acquire_in_turn(Some(next), || panic!(
                "acquisition failed"
            )))
            .is_err()
        );
        assert_eq!(higher.try_recv(), Err(Disconnected));
    }

    const GIB: usize = 1 << 30;

    /// Two partition plans of 60% of a managed device's total each: the first fits, the second is
    /// refused, because the limit counts the first.
    #[test]
    fn a_managed_device_admits_partition_plans_cumulatively() {
        let total = 128 * GIB;
        let plan = total / 10 * 6;
        let first = partition_memory_limit(CudaProvisioning::Managed, 0, total, None, 0, 0);
        assert!(plan <= first, "the first plan fits: {plan} against {first}");
        let second = partition_memory_limit(CudaProvisioning::Managed, 0, total, None, 0, plan);
        assert!(
            plan > second,
            "the second plan is refused: {plan} against {second}"
        );
        assert_eq!(first - second, plan);
        // The per-plan cap still applies.
        assert_eq!(
            partition_memory_limit(CudaProvisioning::Managed, 0, total, Some(GIB), 0, plan),
            GIB
        );
        // A discrete GPU's free memory already excludes the plans allocated on it.
        assert_eq!(
            partition_memory_limit(CudaProvisioning::Device, 20 * GIB, 24 * GIB, None, 0, plan),
            20 * GIB
        );
    }
}
