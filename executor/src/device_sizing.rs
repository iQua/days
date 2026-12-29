//! Host-only projection of the common default GPU execution plan.
//!
//! This module shares semantic capacity derivation with the CUDA and Metal planners, but retains
//! only small host-side capacity vectors and uses a backend-neutral layout projection. It never
//! materializes event planes or initializes a device backend. Exact allocated layouts come from
//! `size_cuda_plan_for_testing` and `size_metal_plan_for_testing`.

use std::cell::LazyCell;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fmt;

use num_bigint::BigUint;

use crate::device_event_record::{
    CHANNEL_EVENT_WORDS, EVENT_WORDS, GENERATOR_EVENT_WORDS, SERVICE_EVENT_WORDS,
};
use crate::device_scheduler::{QUEUE_META_WORDS, device_scheduler_word_count};
use crate::{
    EventKind, FlowGeneratorKind, GeneratorStatus, LinkId, NodeKind, PacketKind, SimulationImage,
    serialization_time_ns,
};

pub(crate) const NODE_WORDS: usize = 11;
pub(crate) const GENERATOR_WORDS: usize = 43;
pub(crate) const FLOW_WORDS: usize = 6;
pub(crate) const LINK_WORDS: usize = 4;
pub(crate) const ARENA_META_WORDS: usize = 4;
pub(crate) const SUMMARY_COUNTERS: usize = 12;
pub(crate) const LP_STATE_WORDS: usize = 7;
pub(crate) const OBSERVATION_META_WORDS: usize = ARENA_META_WORDS * 3;
pub(crate) const INBOUND_META_WORDS: usize = 2;
pub(crate) const LP_STREAM_META_WORDS: usize = 4;
pub(crate) const OUTBOUND_META_WORDS: usize = 2;
pub(crate) const OUTBOUND_ENTRY_WORDS: usize = 2;
pub(crate) const CHANNEL_BATCH_WORDS: usize = 4;
pub(crate) const ACTIVE_STREAM_ENTRY_WORDS: usize = 5;
const CONTROL_WORDS: usize = 20;
const PARAM_WORDS: usize = 35;
pub(crate) const TCP_RECEIVER_WORDS: usize = 7;
pub(crate) const TCP_RANGE_WORDS: usize = 2;
const WORD_BYTES: usize = std::mem::size_of::<u64>();

// The streams path reserves one extra fallback record per paced controller
// beyond the live timer chains charged to a legacy heap.
pub(crate) const DCQCN_FALLBACK_SLOTS: usize = 2;
pub(crate) const ROCE_FALLBACK_SLOTS: usize = 3;
pub(crate) const SWIFT_DRAIN_FALLBACK_SLOTS: usize = 1;
// A queue pair may retransmit a short segment. Size both data and feedback
// for the shortest serialization interval the production planners admit.
pub(crate) const ROCE_MIN_PACKET_BYTES: u64 = 1;

/// Outbox slots reserved by a plan that writes directly to channel rings.
///
/// Only the staged exchange uses the outbox. `days_exchange_prefix` assigns compaction offsets,
/// `days_exchange_scatter` copies staged events there and `days_exchange_merge` drains them into
/// target heaps. That path needs full staging and outbox arenas.
///
/// With streams enabled, `append_remote` writes directly to the consumer's ring. Neither the
/// outbox capacity nor the staging capacities limit these writes. A single outbox record and a
/// one-word `remote_staging` placeholder keep both device buffers nonempty.
pub(crate) const STREAMS_OUTBOX_RECORD_SLOTS: usize = 1;

/// Words per LP for the root of its future-event list in `stream_state`.
///
/// Once per round, `days_horizon_sweep` caches the root time and a validity flag.
/// Worklist construction reads that snapshot and does not search the event lists again.
/// This scratch space stays on the device and outside complete state.
pub const ROUND_SCRATCH_CACHE_WORDS: usize = 2;

/// Stock block size for CUDA round and exchange dispatches.
pub const DEFAULT_CUDA_ROUND_THREADS_PER_BLOCK: usize = 64;

/// Metal threadgroups or CUDA blocks in a control sweep.
///
/// A full-grid dispatch writes one partial per block. A separate width-one dispatch reduces
/// them after all writes finish. Both kernels and the host use the same fixed grid size, so
/// the combine knows how many rows to read. Even an idle block writes the identity element
/// to prevent a stale partial from an earlier round.
pub const CONTROL_SWEEP_BLOCKS: usize = 128;

/// Words one sweep block publishes. The widest consumer is `days_round_finalize_sweep`, which
/// carries a first-error index plus three clamped observation-log totals and their capacity flags:
/// seven. Eight keeps the row a power of two.
pub const ROUND_SCRATCH_PARTIAL_WORDS: usize = 8;

/// Words the per-block reduction partials occupy inside `stream_state`.
pub const ROUND_SCRATCH_PARTIAL_TOTAL_WORDS: usize =
    CONTROL_SWEEP_BLOCKS * ROUND_SCRATCH_PARTIAL_WORDS;

/// One word per LP, reserved for per-block counts of worklist compaction.
///
/// No CUDA kernel uses these words. They remain in the layout that both engines share. The
/// smallest block has one lane, so `N` LPs need at most `N` counts. An empty image keeps one word.
pub const fn round_compaction_count_words(node_count: usize) -> usize {
    if node_count == 0 { 1 } else { node_count }
}

/// Whether a lowered device plan must dispatch the full-width finalize sweep.
///
/// Summary observations need no cumulative log totals. With streams, continuation control
/// already collects drain errors, including ring capacity and order faults. Stream merge writes
/// no LP errors, so Summary needs no sweep after it. CUDA then also skips the width-one finalize
/// and counts the round in `days_round_control`. Metal still dispatches the finalize. Full
/// observations and the staged exchange need the sweep. With HPCC both engines always launch it,
/// because that merge can report an LP error.
///
/// This selector depends only on lowering inputs, never on timing, occupancy, or prior rounds.
#[doc(hidden)]
pub const fn finalize_sweep_required(full_observations: bool, streams_enabled: bool) -> bool {
    full_observations || !streams_enabled
}

/// Whether a lowered device plan dispatches the legacy staged exchange: `days_exchange_prefix`
/// (each producer's outbox compaction base) and `days_exchange_scatter` (the copy into the
/// outbox).
///
/// With streams, the ring positions are recorded at the start of the round.
/// Producers write remote events directly into those slots and `days_exchange_merge` publishes
/// them. Like [`finalize_sweep_required`], the choice depends only on lowering inputs.
#[doc(hidden)]
pub const fn staged_exchange_required(streams_enabled: bool) -> bool {
    !streams_enabled
}

/// Scratch words in `stream_state` for the cached roots (two per LP), reduction partials
/// (1,024 words) and the words of [`round_compaction_count_words`].
pub fn round_scratch_words(node_count: usize) -> Option<usize> {
    node_count
        .checked_mul(ROUND_SCRATCH_CACHE_WORDS)?
        .checked_add(ROUND_SCRATCH_PARTIAL_TOTAL_WORDS)
        .and_then(|words| words.checked_add(round_compaction_count_words(node_count)))
}

const PLANE_NAMES: [&str; 28] = [
    "control",
    "params",
    "node_state",
    "generators",
    "flows",
    "routes",
    "links",
    "fel_meta",
    "fel_records",
    "queue_meta",
    "queue_records",
    "in_service",
    "outbox",
    "worklist",
    "summary",
    "observed",
    "departures",
    "arrivals",
    "lp_state",
    "remote_meta",
    "remote_staging",
    "observation_meta",
    "inbound_meta",
    "inbound_producers",
    "merge_cursors",
    "stream_state",
    "stream_records",
    "scheduler_state",
];

/// Exact size of one `u64` device plane in the default production GPU plan.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DevicePlaneSizing {
    pub index: usize,
    pub name: &'static str,
    /// Plan length before the upload minimum.
    pub words: usize,
    /// Physical upload bytes, including a word for an empty plane.
    pub bytes: usize,
}

/// Exact event-arena sizing fields reported by production GPU runs.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct DeviceEventArenaSizing {
    pub legacy_heap_event_slots: usize,
    pub fallback_heap_event_slots: usize,
    pub channel_stream_event_slots: usize,
    pub service_stream_event_slots: usize,
    pub generator_stream_event_slots: usize,
    pub heap_arena_bytes: usize,
    pub stream_arena_bytes: usize,
    pub legacy_heap_arena_bytes: usize,
}

impl DeviceEventArenaSizing {
    pub fn total_event_arena_bytes(self) -> usize {
        self.heap_arena_bytes
            .saturating_add(self.stream_arena_bytes)
    }
}

/// Space for DCQCN, PFC and RoCE in a production device plan. Receiver markers reuse existing
/// rows. PFC and RoCE regions are allocated only when the image needs them.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct MechanismPlaneWords {
    /// Words of the PFC region appended to the scheduler plane; zero without PFC state.
    pub pfc_region_words: usize,
    /// Per-flow transport receiver rows that carry DCQCN notification-point state. The rows
    /// already exist for every flow, so DCQCN itself adds no words.
    pub dcqcn_receiver_rows: usize,
    /// One shared parameter word holds a PFC offset, a tagged credit offset or `u64::MAX`
    /// when neither form of link flow control is present.
    pub pfc_params_words: usize,
    /// Words of the RoCE receiver region appended to `tcp_state`; zero without queue pairs.
    pub roce_region_words: usize,
    /// Per-flow receiver rows that carry the RoCE queue-pair marker (they already exist for every
    /// flow; the receiver state lives in the region).
    pub roce_receiver_rows: usize,
    /// Packed data class, feedback class XOR mask and queue-pair slot for each flow in
    /// the PFC region. The vector is empty without PFC state.
    pub pfc_class_words: Vec<u64>,
}

/// Complete host-only sizing report for a projected or exact GPU device plan.
///
/// Both device planners allocate 28 planes plus a packed `tcp_state` buffer for every image.
/// It holds per-flow receiver and ledger rows, TCP receive ranges and segment ledgers, followed
/// by the stage and RoCE receiver regions when present.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeviceSizingReport {
    pub planes: Vec<DevicePlaneSizing>,
    pub total_device_bytes: usize,
    pub event_arenas: DeviceEventArenaSizing,
    /// Ascending capacity levels for the channel streams represented by this exact plan.
    pub channel_stream_capacity_distribution: Vec<crate::ChannelStreamCapacityLevel>,
}

/// Failure to derive an exact device plan size.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeviceSizingError(String);

/// The ABI lengths before packing. The two backends supply their own
/// control, parameter and generator row counts.
pub(crate) struct PlanDimensions {
    pub control: usize,
    pub params: usize,
    pub generator_rows: usize,
    pub routes: usize,
    pub fel_slots: usize,
    pub queue_slots: usize,
    pub outbox_slots: usize,
    pub worklist: usize,
    pub observations: usize,
    pub staging_slots: usize,
    pub inbound: usize,
    pub stream_state: usize,
    pub stream_records: usize,
    pub scheduler: usize,
}

impl PlanDimensions {
    pub(crate) fn plane_words(
        &self,
        image: &SimulationImage,
    ) -> Result<[usize; 28], DeviceSizingError> {
        let nodes = image.nodes.len();
        Ok([
            self.control,
            self.params,
            checked_product(nodes, NODE_WORDS, "node-state plane")?,
            checked_product(self.generator_rows, GENERATOR_WORDS, "generator plane")?.max(1),
            checked_product(image.flows.len().max(1), FLOW_WORDS, "flow plane")?,
            self.routes.max(1),
            checked_product(image.links.len().max(1), LINK_WORDS, "link plane")?,
            checked_product(nodes, ARENA_META_WORDS, "FEL metadata plane")?,
            checked_product(self.fel_slots, EVENT_WORDS, "FEL record plane")?.max(1),
            checked_product(nodes, QUEUE_META_WORDS, "queue metadata plane")?,
            checked_product(self.queue_slots, EVENT_WORDS, "queue record plane")?.max(1),
            checked_product(nodes, EVENT_WORDS, "in-service plane")?.max(1),
            checked_product(self.outbox_slots, EVENT_WORDS, "outbox plane")?.max(1),
            self.worklist.max(1),
            checked_product(nodes.max(1), SUMMARY_COUNTERS * 2, "summary plane")?,
            checked_product(self.observations, OBSERVED_WORDS, "observed plane")?.max(1),
            checked_product(self.observations, DEPARTURE_WORDS, "departures plane")?.max(1),
            checked_product(self.observations, ARRIVAL_WORDS, "arrivals plane")?.max(1),
            checked_product(nodes.max(1), LP_STATE_WORDS, "LP-state plane")?,
            checked_product(nodes, ARENA_META_WORDS, "remote metadata plane")?,
            checked_product(self.staging_slots, EVENT_WORDS, "remote staging plane")?.max(1),
            checked_product(nodes, OBSERVATION_META_WORDS, "observation metadata plane")?,
            checked_product(nodes, INBOUND_META_WORDS, "inbound metadata plane")?,
            self.inbound,
            self.inbound.max(1),
            self.stream_state.max(1),
            self.stream_records.max(1),
            self.scheduler,
        ])
    }
}

pub(crate) const OBSERVED_WORDS: usize = 7;
pub(crate) const DEPARTURE_WORDS: usize = 12;
pub(crate) const ARRIVAL_WORDS: usize = 13;

/// Check the allocator's per-vector limit separately from the aggregate byte
/// count. Even a zero-length host vector takes one word at upload.
pub(crate) fn device_bytes(
    words: &[usize; 28],
    tcp_words: usize,
) -> Result<usize, DeviceSizingError> {
    upload_bytes(words, tcp_words, None)
}

pub(crate) fn upload_bytes(
    words: &[usize; 28],
    tcp_words: usize,
    exchange_words: Option<usize>,
) -> Result<usize, DeviceSizingError> {
    words
        .iter()
        .copied()
        .chain([tcp_words])
        .chain(exchange_words)
        .enumerate()
        .try_fold(0_usize, |total, (index, len)| {
            let bytes = std::alloc::Layout::array::<u64>(len.max(1))
                .map_err(|_| {
                    sizing_error(format!(
                        "{} plane exceeds the host byte layout",
                        match index {
                            28 => "tcp_state",
                            29 => "partition exchange",
                            _ => PLANE_NAMES[index],
                        }
                    ))
                })?
                .size();
            total
                .checked_add(bytes)
                .ok_or_else(|| sizing_error("total device bytes overflow usize"))
        })
}

/// Only device planner hooks and unit tests supply materialized plane lengths.
#[cfg(any(
    test,
    all(feature = "planner-test-hooks", feature = "cuda"),
    all(
        feature = "planner-test-hooks",
        feature = "metal",
        target_vendor = "apple"
    )
))]
pub(crate) use plan_report as exact_plan_report;

pub(crate) fn plan_report(
    words: [usize; 28],
    tcp_words: usize,
    event_arenas: DeviceEventArenaSizing,
    channel_stream_capacity_distribution: Vec<crate::ChannelStreamCapacityLevel>,
) -> Result<DeviceSizingReport, DeviceSizingError> {
    let total_device_bytes = device_bytes(&words, tcp_words)?;
    let planes = PLANE_NAMES
        .into_iter()
        .chain(["tcp_state"])
        .zip(words.into_iter().chain([tcp_words]))
        .enumerate()
        .map(|(index, (name, words))| DevicePlaneSizing {
            index,
            name,
            words,
            bytes: words.max(1) * WORD_BYTES,
        })
        .collect();
    Ok(DeviceSizingReport {
        planes,
        total_device_bytes,
        event_arenas,
        channel_stream_capacity_distribution,
    })
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct RateDeviceWork {
    pub pacing_ticks: usize,
    pub packets: usize,
    pub payload_allocations: usize,
}

/// Upper bounds on the device work one DCQCN reaction point can still perform.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct DcqcnDeviceWork {
    /// Pacing-timer transitions until the flow finishes or the stop time passes.
    pub pacing_ticks: usize,
    /// Data packets the flow can still source.
    pub packets: usize,
}

/// Bounds a DCQCN source's remaining work without simulating its controller.
///
/// The Mellanox controller has no separate timer event. Pacing ticks drive emission.
/// Its rate never falls below `dcqcn_rate_floor_bps(minimum)` (the cut floors at
/// the minimum, and the average truncates each half), so every pacing tick adds at least
/// `floor * interval` credit quanta and one packet needs at most
/// `ceil(packet_bits * denominator * 1e9 / (floor * interval))` ticks. Pacing therefore ends
/// within that many ticks per remaining packet, and never after the stop time. Every packet costs
/// at least one tick, so `packets <= pacing_ticks`. The bounds are outward-safe: they size arenas
/// and the round bound, and an over-estimate costs only memory.
pub(crate) fn dcqcn_device_work(
    image: &SimulationImage,
    generator: &crate::FlowGeneratorState,
    dcqcn: crate::DcqcnGenerator,
) -> DcqcnDeviceWork {
    let stop = image.stop_time_ns;
    let control = &dcqcn.controller;
    let rate = dcqcn.rate;
    if !matches!(
        generator.next_emission.status,
        GeneratorStatus::Scheduled | GeneratorStatus::Blocked
    ) || generator.bytes_emitted >= rate.total_bytes
        || generator.next_emission.departure_time_ns > stop
    {
        return DcqcnDeviceWork::default();
    }
    let stop_ticks = 1 + u128::from(stop - generator.next_emission.departure_time_ns)
        / u128::from(rate.pacing_interval_ns.max(1));
    let remaining = rate.total_bytes - generator.bytes_emitted;
    let packets = u128::from(remaining.div_ceil(rate.packet_size_bytes.max(1)));
    let cost = u128::from(rate.packet_size_bytes)
        .saturating_mul(8)
        .saturating_mul(u128::from(rate.rate_denominator))
        .saturating_mul(1_000_000_000);
    let tick = u128::from(crate::dcqcn::dcqcn_rate_floor_bps(
        control.config.minimum_rate_bps,
    ))
    .saturating_mul(u128::from(rate.pacing_interval_ns.max(1)));
    let ticks_per_packet = cost.div_ceil(tick).max(1);
    let pacing_ticks = stop_ticks.min(packets.saturating_mul(ticks_per_packet).saturating_add(1));
    DcqcnDeviceWork {
        pacing_ticks: usize::try_from(pacing_ticks).unwrap_or(usize::MAX),
        packets: usize::try_from(packets.min(pacing_ticks)).unwrap_or(usize::MAX),
    }
}

/// Estimate RoCE data packets for the event and queue arenas. Count the remaining fresh
/// packets, one Go-back-N resend of the outstanding bytes and one extra slot. Cap the sum
/// at the remaining pacing ticks. More losses can cause additional resends. On overflow,
/// the capacity retry grows the arena and replays the run from its initial state.
pub(crate) fn roce_data_packet_estimate(
    image: &SimulationImage,
    generator: &crate::FlowGeneratorState,
    roce: crate::RoceGenerator,
) -> usize {
    let mtu = roce.pacer.mtu_bytes.max(1);
    let fresh = (roce
        .pacer
        .total_bytes
        .saturating_sub(generator.bytes_emitted))
    .div_ceil(mtu);
    let resend = (generator.bytes_emitted.saturating_sub(roce.snd_una)).div_ceil(mtu);
    let ticks =
        crate::validate::frame_slots(image.stop_time_ns, generator, &roce.pacer, roce.pacer_armed);
    usize::try_from((u128::from(fresh) + u128::from(resend) + 1).min(ticks)).unwrap_or(usize::MAX)
}

/// Estimate Swift data packets for the event and queue arenas: remaining fresh packets plus one
/// resend of outstanding bytes and small recovery slack. On overflow, capacity retry grows.
pub(crate) fn swift_data_packet_estimate(
    generator: &crate::FlowGeneratorState,
    swift: crate::SwiftGenerator,
) -> usize {
    if matches!(
        generator.next_emission.status,
        GeneratorStatus::Finished | GeneratorStatus::Stopped
    ) || swift.snd_una >= swift.total_bytes
    {
        return 0;
    }
    let mtu = swift.mtu_bytes.max(1);
    let fresh = swift
        .total_bytes
        .saturating_sub(generator.bytes_emitted)
        .div_ceil(mtu);
    let resend = generator
        .bytes_emitted
        .saturating_sub(swift.snd_una)
        .div_ceil(mtu);
    usize::try_from(u128::from(fresh) + u128::from(resend) + 4).unwrap_or(usize::MAX)
}

pub(crate) fn rate_device_work(
    image: &SimulationImage,
    generator: &crate::FlowGeneratorState,
    rate: crate::RateGenerator,
) -> Result<RateDeviceWork, DeviceSizingError> {
    if !matches!(
        generator.next_emission.status,
        GeneratorStatus::Scheduled | GeneratorStatus::Blocked
    ) || generator.bytes_emitted >= rate.total_bytes
        || generator.next_emission.departure_time_ns > image.stop_time_ns
    {
        return Ok(RateDeviceWork::default());
    }
    let available_ticks = BigUint::from(crate::validate::ticks_from(
        generator.next_emission.departure_time_ns,
        image.stop_time_ns,
        rate.pacing_interval_ns,
    ));
    let credit = BigUint::from(rate.credit_quanta);
    let tick =
        BigUint::from(rate.rate_numerator_bits_per_second) * BigUint::from(rate.pacing_interval_ns);
    let scale = BigUint::from(rate.rate_denominator) * BigUint::from(1_000_000_000_u64);
    let remaining = rate.total_bytes - generator.bytes_emitted;
    let full_packets = (remaining - 1) / rate.packet_size_bytes;
    let last_size = remaining - full_packets * rate.packet_size_bytes;
    let full_cost = BigUint::from(rate.packet_size_bytes) * BigUint::from(8_u8) * &scale;
    let last_cost = BigUint::from(last_size) * BigUint::from(8_u8) * &scale;

    fn ceil_deficit(deficit: BigUint, tick: &BigUint) -> BigUint {
        if deficit == BigUint::from(0_u8) {
            BigUint::from(0_u8)
        } else {
            (deficit + tick - BigUint::from(1_u8)) / tick
        }
    }
    fn sub_floor(left: BigUint, right: &BigUint) -> BigUint {
        if left > *right {
            left - right
        } else {
            BigUint::from(0_u8)
        }
    }
    fn full_by_ticks(
        ticks: &BigUint,
        full_packets: u64,
        credit: &BigUint,
        tick: &BigUint,
        cost: &BigUint,
    ) -> BigUint {
        let by_credit = (credit + ticks * tick) / cost;
        by_credit
            .min(ticks.clone())
            .min(BigUint::from(full_packets))
    }
    fn packet_count(
        ticks: &BigUint,
        full_packets: u64,
        credit: &BigUint,
        tick: &BigUint,
        full_cost: &BigUint,
        last_cost: &BigUint,
    ) -> BigUint {
        let full = full_by_ticks(ticks, full_packets, credit, tick, full_cost);
        if full < BigUint::from(full_packets) {
            return full;
        }
        let full_count = BigUint::from(full_packets);
        let full_deficit = sub_floor(&full_count * full_cost, credit);
        let ticks_for_full = full_count.clone().max(ceil_deficit(full_deficit, tick));
        let credit_after_full = credit + &ticks_for_full * tick - &full_count * full_cost;
        let last_deficit = sub_floor(last_cost.clone(), &credit_after_full);
        let extra = BigUint::from(1_u8).max(ceil_deficit(last_deficit, tick));
        full_count + BigUint::from(u8::from(ticks_for_full + extra <= *ticks))
    }

    let packets = packet_count(
        &available_ticks,
        full_packets,
        &credit,
        &tick,
        &full_cost,
        &last_cost,
    );
    let prior_ticks = sub_floor(available_ticks.clone(), &BigUint::from(1_u8));
    let payload_allocations = packet_count(
        &prior_ticks,
        full_packets,
        &credit,
        &tick,
        &full_cost,
        &last_cost,
    )
    .min(BigUint::from(full_packets));
    let all_packets = BigUint::from(full_packets + 1);
    let pacing_ticks = if packets == all_packets {
        let full_count = BigUint::from(full_packets);
        let full_deficit = sub_floor(&full_count * &full_cost, &credit);
        let ticks_for_full = full_count.clone().max(ceil_deficit(full_deficit, &tick));
        let credit_after_full = &credit + &ticks_for_full * &tick - &full_count * &full_cost;
        let last_deficit = sub_floor(last_cost, &credit_after_full);
        ticks_for_full + BigUint::from(1_u8).max(ceil_deficit(last_deficit, &tick))
    } else {
        available_ticks
    };
    Ok(RateDeviceWork {
        pacing_ticks: pacing_ticks.try_into().unwrap_or(usize::MAX),
        packets: packets.try_into().unwrap_or(usize::MAX),
        payload_allocations: payload_allocations.try_into().unwrap_or(usize::MAX),
    })
}

/// Smallest packet that can still be emitted by a finite, fixed-MTU generator.
///
/// Rate-based and collective generators truncate their final packet to the remaining byte count,
/// so a non-divisible transfer has a tail smaller than the nominal packet size. A finished
/// generator returns one byte, which is conservative and keeps zero out of serialization and
/// byte-capacity divisors.
pub(crate) fn finite_generator_minimum_packet_size(
    total_bytes: u64,
    bytes_emitted: u64,
    packet_size_bytes: u64,
) -> u64 {
    let packet_size_bytes = packet_size_bytes.max(1);
    let remaining = total_bytes.saturating_sub(bytes_emitted);
    let tail = remaining % packet_size_bytes;
    if tail == 0 {
        packet_size_bytes.min(remaining.max(1))
    } else {
        tail
    }
}

impl fmt::Display for DeviceSizingError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.0)
    }
}

impl std::error::Error for DeviceSizingError {}

/// Projects a default streams-enabled, summary-observation GPU plan without allocating its planes.
///
/// This shares capacity semantics with the production backends but is not an exact Metal or CUDA
/// layout report. Use the backend sizing hooks when byte-exact physical allocation matters.
pub fn size_default_device_plan(
    image: &SimulationImage,
) -> Result<DeviceSizingReport, DeviceSizingError> {
    let node_count = image.nodes.len();
    let flow_count = image.flows.len();
    let (flow_packet_counts, flow_feedback_counts) = flow_packet_counts(image)?;
    let flow_data_counts = flow_packet_counts
        .iter()
        .zip(&flow_feedback_counts)
        .map(|(total, feedback)| total.saturating_sub(*feedback))
        .collect::<Vec<_>>();
    let minimum_lookahead_ns = image
        .channels
        .iter()
        .map(|channel| channel.min_delay_ns)
        .min();
    let context = CapacityContext::new(
        image,
        &flow_data_counts,
        &flow_feedback_counts,
        minimum_lookahead_ns,
    )?;
    // Build the resident packet index only for a nonempty switch queue.
    let initial_by_payload = LazyCell::new(|| {
        image
            .initial_packets
            .iter()
            .map(|packet| (packet.id, packet))
            .collect::<BTreeMap<_, _>>()
    });
    // Use the same stage concurrency groups for queue and event charges.
    let concurrency = crate::stage_sizing::SizingConcurrency::for_image(image);
    let mut queue_charges = crate::stage_sizing::ConcurrentCharges::default();
    let mut fel_charges = crate::stage_sizing::ConcurrentCharges::default();

    let mut queue_capacities = vec![1_usize; node_count];
    let mut aggregate_queue_packets = vec![0_usize; node_count];
    let mut minimum_queue_packet_bytes = vec![u64::MAX; node_count];
    let mut runtime_timer_slots = 0_usize;
    let mut legacy_fel_capacities = vec![8_usize; node_count];
    for event in &image.initial_events {
        legacy_fel_capacities[event.target.0 as usize] =
            legacy_fel_capacities[event.target.0 as usize].saturating_add(1);
    }
    for (flow_index, flow) in image.flows.iter().enumerate() {
        let packet_count = flow_packet_counts[flow_index];
        let feedback_count = flow_feedback_counts[flow_index];
        let data_count = packet_count.saturating_sub(feedback_count);
        let source_slot = flow.source.0 as usize;
        let group = concurrency
            .as_ref()
            .and_then(|concurrency| concurrency.group(flow_index));
        // Use the queue pair's window estimate when the planners can limit host backlog.
        let window = concurrency
            .as_ref()
            .and_then(|concurrency| concurrency.window_packets(flow_index));
        crate::stage_sizing::charge(
            &mut queue_capacities,
            &mut queue_charges,
            concurrency
                .as_ref()
                .and_then(|concurrency| concurrency.host_queue_group(flow_index)),
            source_slot,
            crate::stage_sizing::CLASS_DATA,
            window.map_or(context.source_queue_bounds[flow_index], |window| {
                data_count.min(window)
            }),
        );
        if let Some(window) = window {
            crate::stage_sizing::charge(
                &mut queue_capacities,
                &mut queue_charges,
                group,
                flow.target.0 as usize,
                crate::stage_sizing::CLASS_FEEDBACK,
                feedback_count.min(window),
            );
        }
        legacy_fel_capacities[source_slot] = legacy_fel_capacities[source_slot].saturating_add(4);
        let (legacy, fallback) = match context.generators[flow_index] {
            Some(FlowGeneratorKind::Dcqcn(_)) => (1, DCQCN_FALLBACK_SLOTS),
            Some(FlowGeneratorKind::Roce(_) | FlowGeneratorKind::Hpcc(_)) => {
                (2, ROCE_FALLBACK_SLOTS)
            }
            Some(FlowGeneratorKind::Swift(_)) => {
                legacy_fel_capacities[flow.target.0 as usize] =
                    legacy_fel_capacities[flow.target.0 as usize].saturating_add(1);
                runtime_timer_slots =
                    runtime_timer_slots.saturating_add(SWIFT_DRAIN_FALLBACK_SLOTS);
                (2, ROCE_FALLBACK_SLOTS)
            }
            Some(FlowGeneratorKind::Tcp(_)) => {
                let live = tcp_fallback_timer_packet_bound(data_count);
                (live, live)
            }
            _ => (0, 0),
        };
        legacy_fel_capacities[source_slot] =
            legacy_fel_capacities[source_slot].saturating_add(legacy);
        runtime_timer_slots = runtime_timer_slots.saturating_add(fallback);
        let mut route_capacities = FlowRouteCapacities {
            group,
            fel_charges: &mut fel_charges,
            fel: &mut legacy_fel_capacities,
            queue: &mut queue_capacities,
            aggregate_queue_packets: &mut aggregate_queue_packets,
            minimum_queue_packet_bytes: &mut minimum_queue_packet_bytes,
        };
        add_flow_route_capacities(
            image,
            &context,
            flow_index,
            data_count,
            PacketKind::Data,
            &mut route_capacities,
        );
        add_flow_route_capacities(
            image,
            &context,
            flow_index,
            feedback_count,
            PacketKind::Feedback,
            &mut route_capacities,
        );
    }
    let mut compute_timer_slots = 0_usize;
    if let Some(concurrency) = &concurrency {
        queue_charges.apply(concurrency, &mut queue_capacities);
        fel_charges.apply(concurrency, &mut legacy_fel_capacities);
        concurrency.add_compute_timers(&mut legacy_fel_capacities);
        compute_timer_slots = concurrency
            .compute_timer_slots()
            .ok_or_else(|| sizing_error("compute timer slots overflow usize"))?;
    }
    // Include unfired stage notifications at both ends of each lane.
    let notify = notify_capacities(image);
    let notify_sources = notify.as_ref().map_or(0, |notify| {
        notify
            .sources
            .iter()
            .fold(0_usize, |total, (_, count)| total.saturating_add(*count))
    });
    if let Some(notify) = &notify {
        for &(node, count) in notify.sources.iter().chain(&notify.targets) {
            legacy_fel_capacities[node] = legacy_fel_capacities[node].saturating_add(count);
        }
    }
    for node in &image.nodes {
        let slot = node.id.0 as usize;
        match node.kind {
            NodeKind::Host => {
                let state = &image.host_states[node.state_slot as usize];
                queue_capacities[slot] = queue_capacities[slot].max(state.queue.len());
            }
            NodeKind::Switch => {
                let state = &image.switch_states[node.state_slot as usize];
                let queue = state.queues.first();
                let initial = queue.map_or(0, |queue| queue.queue.len());
                aggregate_queue_packets[slot] = aggregate_queue_packets[slot].max(initial);
                if let Some(queue) = queue {
                    for payload in &queue.queue {
                        let packet = initial_by_payload.get(payload).ok_or_else(|| {
                            sizing_error(format!(
                                "switch queue references missing initial packet {payload:?}"
                            ))
                        })?;
                        minimum_queue_packet_bytes[slot] =
                            minimum_queue_packet_bytes[slot].min(packet.size_bytes);
                    }
                }
                queue_capacities[slot] = queue_capacities[slot].max(initial);
                if let Some(queue) = queue {
                    match queue.drop_mark {
                        crate::DropMarkPolicy::TailDrop if queue.queue_capacity_packets != 0 => {
                            queue_capacities[slot] = queue_capacities[slot].min(
                                usize::try_from(queue.queue_capacity_packets).unwrap_or(usize::MAX),
                            );
                        }
                        crate::DropMarkPolicy::EcnRamp(policy) => {
                            queue_capacities[slot] = ecn_queue_packet_bound(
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
    }

    // One slot per LP, all imported events and the source-owned timers.
    let fallback_fel_event_slots = node_count
        .checked_add(image.initial_events.len())
        .and_then(|slots| slots.checked_add(runtime_timer_slots))
        .and_then(|slots| slots.checked_add(compute_timer_slots))
        .and_then(|slots| slots.checked_add(notify_sources))
        .ok_or_else(|| sizing_error("fallback FEL slots overflow usize"))?;
    let legacy_heap_event_slots = checked_sum(&legacy_fel_capacities, "legacy FEL slots")?;
    let queue_slots = checked_sum(&queue_capacities, "queue slots")?;
    let mut channel_capacities = derived_channel_stream_capacities(image, &context)?;
    if let Some(notify) = &notify {
        for &(channel, count) in &notify.lanes {
            channel_capacities[channel] = channel_capacities[channel].saturating_add(count);
        }
    }
    let channel_stream_event_slots = checked_sum(&channel_capacities, "channel stream slots")?;
    let service_stream_event_slots = node_count
        .checked_mul(2)
        .ok_or_else(|| sizing_error("service stream slots overflow usize"))?;
    let generator_stream_event_slots = flow_count
        .checked_mul(generator_ring_records(image))
        .ok_or_else(|| sizing_error("generator stream slots overflow usize"))?;
    let stream_record_words = stream_record_words(
        channel_stream_event_slots,
        service_stream_event_slots,
        generator_stream_event_slots,
    )
    .ok_or_else(|| sizing_error("stream record words overflow usize"))?;
    let stream_state_words = stream_state_words(image)?.max(1);
    let (inbound, _) = inbound_producers(image, notify.as_ref(), true, true);
    let inbound_producer_words = inbound.iter().map(BTreeSet::len).sum();
    drop(inbound);

    let has_hpcc = image.host_states.iter().any(|s| {
        s.hpcc_state().is_some()
            || s.generators
                .iter()
                .any(|g| matches!(g.kind, FlowGeneratorKind::Hpcc(_)))
    }) || image
        .switch_states
        .iter()
        .any(|s| s.queues.iter().any(|q| q.int_state().is_some()))
        || image.initial_packets.iter().any(|p| {
            matches!(
                p.kind,
                PacketKind::HpccData(_)
                    | PacketKind::HpccAck(_)
                    | PacketKind::HpccNack(_)
                    | PacketKind::HpccPacingTimer
            )
        });
    let words = PlanDimensions {
        control: CONTROL_WORDS,
        params: if image.spray.is_some() || has_hpcc {
            // Metal places the shared spray and HPCC word at 40 (41 words) and CUDA at 36 (37).
            PARAM_WORDS.max(41)
        } else {
            PARAM_WORDS
        },
        generator_rows: flow_count.max(1),
        routes: distinct_route_words(image)?,
        fel_slots: fallback_fel_event_slots,
        queue_slots,
        outbox_slots: STREAMS_OUTBOX_RECORD_SLOTS,
        worklist: node_count,
        observations: 0,
        staging_slots: 0,
        inbound: inbound_producer_words,
        stream_state: stream_state_words,
        stream_records: stream_record_words,
        scheduler: device_scheduler_word_count(image).map_err(DeviceSizingError)?,
    }
    .plane_words(image)?;
    // Even without TCP flows, both planners reserve receiver and ledger rows in `tcp_state`.
    // Stage and RoCE regions share that buffer.
    let has_stages = concurrency
        .as_ref()
        .is_some_and(|concurrency| concurrency.has_stages());
    let tcp_words = packed_tcp_state_words(image, has_stages, &flow_data_counts, &context)?;
    let hpcc_words = if has_hpcc {
        let fel_caps = vec![fallback_fel_event_slots / node_count.max(1); node_count];
        let remote_caps = vec![0_usize; node_count];
        crate::device_hpcc::plan_hpcc_region(
            image,
            &queue_capacities,
            &fel_caps,
            &channel_capacities,
            &remote_caps,
            true,
        )
        .map_err(|e| sizing_error(e.to_owned()))?
        .map_or(0, |plan| plan.total_words)
    } else {
        0
    };
    let tcp_words = tcp_words
        .checked_add(hpcc_words)
        .ok_or_else(|| sizing_error("TCP state plane overflows usize"))?;
    let heap_arena_bytes = event_arena_bytes(fallback_fel_event_slots, node_count)?;
    let stream_arena_bytes = checked_product(stream_state_words, WORD_BYTES, "stream state bytes")?
        .checked_add(checked_product(
            stream_record_words,
            WORD_BYTES,
            "stream record bytes",
        )?)
        .ok_or_else(|| sizing_error("stream arena bytes overflow usize"))?;
    let legacy_heap_arena_bytes = event_arena_bytes(legacy_heap_event_slots, node_count)?;

    plan_report(
        words,
        tcp_words,
        DeviceEventArenaSizing {
            legacy_heap_event_slots,
            fallback_heap_event_slots: fallback_fel_event_slots,
            channel_stream_event_slots,
            service_stream_event_slots,
            generator_stream_event_slots,
            heap_arena_bytes,
            stream_arena_bytes,
            legacy_heap_arena_bytes,
        },
        crate::device_capacity::channel_capacity_distribution(&channel_capacities),
    )
}

pub(crate) fn distinct_route_words(image: &SimulationImage) -> Result<usize, DeviceSizingError> {
    // Count identical routes once, as in `device_plane::RoutePlane`.
    image
        .flows
        .iter()
        .flat_map(|flow| [flow.route.as_slice(), flow.reverse_route.as_slice()])
        .filter(|route| !route.is_empty())
        .collect::<std::collections::BTreeSet<_>>()
        .into_iter()
        .try_fold(0_usize, |total, route| {
            total
                .checked_add(route.len())
                .ok_or_else(|| sizing_error("route plane overflows usize"))
        })
}

// Zero denotes an absent size until all packets and generators have been
// visited. A packet of exactly u64::MAX bytes is a real minimum.
pub(crate) fn update_minimum_packet_size(minimum: &mut u64, size: u64) {
    debug_assert_ne!(size, 0, "device validation rejects zero packet sizes");
    if *minimum == 0 || size < *minimum {
        *minimum = size;
    }
}

pub(crate) fn materialize_minimum_packet_sizes(minimums: &mut [[u64; 2]]) {
    for minimum in minimums {
        for size in minimum {
            if *size == 0 {
                *size = 1;
            }
        }
    }
}

struct CapacityContext<'a> {
    data_counts: &'a [usize],
    feedback_counts: &'a [usize],
    source_queue_bounds: Vec<usize>,
    generator_round_bursts: Vec<usize>,
    minimum_packet_sizes: Vec<[u64; 2]>,
    generators: Vec<Option<&'a FlowGeneratorKind>>,
    lookahead: Option<u64>,
}

impl<'a> CapacityContext<'a> {
    fn tcp_generator(&self, flow: usize) -> Option<crate::TcpGenerator> {
        match self.generators[flow] {
            Some(FlowGeneratorKind::Tcp(tcp)) => Some(*tcp),
            _ => None,
        }
    }

    fn new(
        image: &'a SimulationImage,
        data_counts: &'a [usize],
        feedback_counts: &'a [usize],
        lookahead: Option<u64>,
    ) -> Result<Self, DeviceSizingError> {
        let flow_count = image.flows.len();
        let mut generator_round_bursts = vec![0_usize; flow_count];
        let mut minimum_packet_sizes = vec![[0; 2]; flow_count];
        let mut generators = vec![None; flow_count];
        for state in &image.host_states {
            for generator in &state.generators {
                let index = generator.flow.0 as usize;
                generators[index].get_or_insert(&generator.kind);
                if matches!(
                    generator.next_emission.status,
                    GeneratorStatus::Scheduled | GeneratorStatus::Blocked
                ) {
                    let packets = data_counts[index];
                    generator_round_bursts[index] = generator_round_bursts[index]
                        .saturating_add(generator_round_burst(&generator.kind, packets, lookahead));
                }
                let [data, feedback] = &mut minimum_packet_sizes[index];
                match generator.kind {
                    FlowGeneratorKind::Constant(constant) => {
                        if constant.packet_size_bytes != 0 {
                            update_minimum_packet_size(data, constant.packet_size_bytes);
                        }
                    }
                    FlowGeneratorKind::Tcp(tcp) => {
                        // A finite flow can end with a one-byte tail.
                        *data = 1;
                        update_minimum_packet_size(feedback, tcp.ack_size_bytes);
                    }
                    FlowGeneratorKind::Rate(rate) => {
                        update_minimum_packet_size(
                            data,
                            finite_generator_minimum_packet_size(
                                rate.total_bytes,
                                generator.bytes_emitted,
                                rate.packet_size_bytes,
                            ),
                        );
                    }
                    FlowGeneratorKind::Dcqcn(dcqcn) => {
                        update_minimum_packet_size(
                            data,
                            finite_generator_minimum_packet_size(
                                dcqcn.rate.total_bytes,
                                generator.bytes_emitted,
                                dcqcn.rate.packet_size_bytes,
                            ),
                        );
                        update_minimum_packet_size(feedback, dcqcn.cnp_size_bytes);
                    }
                    FlowGeneratorKind::Roce(_)
                    | FlowGeneratorKind::Swift(_)
                    | FlowGeneratorKind::Hpcc(_) => {
                        *data = ROCE_MIN_PACKET_BYTES;
                        *feedback = ROCE_MIN_PACKET_BYTES;
                    }
                }
            }
        }
        for packet in &image.initial_packets {
            if matches!(
                packet.kind,
                PacketKind::RocePacingTimer
                    | PacketKind::SwiftPacingTimer
                    | PacketKind::SwiftDrainTimer
                    | PacketKind::HpccPacingTimer
                    | PacketKind::StageNotify
                    | PacketKind::CreditReturn(_)
            ) || (packet.kind == PacketKind::Data && packet.size_bytes == 0)
            {
                continue;
            }
            let class = usize::from(!packet.kind.is_data());
            update_minimum_packet_size(
                &mut minimum_packet_sizes[packet.flow.0 as usize][class],
                packet.size_bytes,
            );
        }
        materialize_minimum_packet_sizes(&mut minimum_packet_sizes);
        let source_queue_bounds =
            source_queue_bounds(image, data_counts, &minimum_packet_sizes, lookahead)?;
        Ok(Self {
            data_counts,
            feedback_counts,
            source_queue_bounds,
            generator_round_bursts,
            minimum_packet_sizes,
            generators,
            lookahead,
        })
    }
}

/// Event slots for stage notifications in both planners and the host projection.
///
/// Each unfired notification needs a source timer and a delivery on its host pair's lane.
/// The staged exchange also reserves source outbox space and a target heap slot. Once the
/// notification fires, any remaining arrival is already counted among the initial events.
#[derive(Debug, Default, Eq, PartialEq)]
pub(crate) struct NotifyCapacities {
    /// `(node slot, unfired notifies sourced there)`, ascending by node.
    pub sources: Vec<(usize, usize)>,
    /// `(node slot, unfired notifies targeting it)`, ascending by node.
    pub targets: Vec<(usize, usize)>,
    /// `(channel index, unfired notifies on that lane)`, ascending by channel.
    pub lanes: Vec<(usize, usize)>,
}

/// The stage notifies' capacity terms, or `None` for an image without one (decided in one pass
/// over the stage tables; a stageless image reads no generator).
pub(crate) fn notify_capacities(image: &SimulationImage) -> Option<NotifyCapacities> {
    use std::collections::BTreeMap;
    let mut pairs = BTreeMap::<(crate::NodeId, crate::NodeId), usize>::new();
    for state in image
        .host_states
        .iter()
        .filter(|state| !state.stages.is_empty())
    {
        for (position, generator) in state.generators.iter().enumerate() {
            let Some(stage) = state.stage(position) else {
                continue;
            };
            if matches!(stage.role, crate::StageRole::Collective(_))
                && matches!(generator.kind, crate::FlowGeneratorKind::Constant(_))
                && matches!(
                    generator.next_emission.status,
                    crate::GeneratorStatus::Blocked | crate::GeneratorStatus::Scheduled
                )
            {
                let flow = image.flows.get(generator.flow.0 as usize)?;
                *pairs.entry((flow.source, flow.target)).or_default() += 1;
            }
        }
    }
    if pairs.is_empty() {
        return None;
    }
    let mut sources = BTreeMap::<usize, usize>::new();
    let mut targets = BTreeMap::<usize, usize>::new();
    let mut lanes = BTreeMap::<usize, usize>::new();
    for (index, channel) in image.channels.iter().enumerate() {
        let Some(link) = image.links.get(channel.link.0 as usize) else {
            continue;
        };
        if link.source != channel.source || link.target != channel.target {
            continue;
        }
        if let Some(count) = pairs.remove(&(channel.source, channel.target)) {
            *sources.entry(channel.source.0 as usize).or_default() += count;
            *targets.entry(channel.target.0 as usize).or_default() += count;
            lanes.insert(index, count);
        }
    }
    Some(NotifyCapacities {
        sources: sources.into_iter().collect(),
        targets: targets.into_iter().collect(),
        lanes: lanes.into_iter().collect(),
    })
}

/// Source host and target slot for each stage-notification lane in the inbound merge.
pub(crate) fn notify_lane_producers<'a>(
    image: &'a SimulationImage,
    notify: Option<&'a NotifyCapacities>,
) -> impl Iterator<Item = (u64, usize)> + 'a {
    notify
        .map_or(&[][..], |notify| &notify.lanes)
        .iter()
        .map(|&(channel, _)| {
            let channel = image.channels[channel];
            (channel.source.0, channel.target.0 as usize)
        })
}

/// Whether to count an initial packet against its flow's queue, staging and channel capacity.
/// RoCE pacing tokens and zero-byte compute tokens stay local. PFC frames and credit returns
/// use reverse control lanes. Stage notifications travel on dedicated host-to-host lanes.
pub(crate) fn initial_packet_is_routed(packet: &crate::PacketDescriptor) -> bool {
    !(matches!(
        packet.kind,
        PacketKind::RocePacingTimer
            | PacketKind::SwiftPacingTimer
            | PacketKind::SwiftDrainTimer
            | PacketKind::HpccPacingTimer
            | PacketKind::Pfc(_)
            | PacketKind::CreditReturn(_)
            | PacketKind::StageNotify
    ) || (packet.kind == PacketKind::Data && packet.size_bytes == 0))
}

fn flow_packet_counts(
    image: &SimulationImage,
) -> Result<(Vec<usize>, Vec<usize>), DeviceSizingError> {
    // Only resident TCP data needs a distinction between a live packet and a ledger record.
    let live_payloads = LazyCell::new(|| crate::tcp_ledger::initial_live_payloads(image));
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
    // A stage notification also uses a pacing timer. Only Rate and DCQCN
    // generators need to subtract a pacing token from the packet count.
    let pacing_timer_tokens = LazyCell::new(|| {
        image
            .initial_events
            .iter()
            .filter(|event| event.kind == EventKind::PacingTimer)
            .map(|event| (event.target, event.payload, event.key.time_ns))
            .collect::<HashSet<_>>()
    });
    for state in &image.host_states {
        for generator in &state.generators {
            let index = generator.flow.0 as usize;
            match generator.kind {
                FlowGeneratorKind::Constant(constant) => {
                    if generator.next_emission.status != GeneratorStatus::Scheduled {
                        continue;
                    }
                    let termination_count = match constant.termination {
                        crate::GeneratorTermination::Bytes(bytes) => {
                            if generator.bytes_emitted >= bytes {
                                0
                            } else {
                                (bytes - generator.bytes_emitted)
                                    .div_ceil(constant.packet_size_bytes)
                            }
                        }
                        crate::GeneratorTermination::DurationNs(duration) => {
                            let end = constant
                                .first_departure_ns
                                .checked_add(duration)
                                .ok_or_else(|| {
                                    sizing_error("generator duration endpoint overflows")
                                })?;
                            if generator.next_emission.departure_time_ns >= end {
                                0
                            } else {
                                1 + (end - 1 - generator.next_emission.departure_time_ns)
                                    / constant.interval_ns
                            }
                        }
                    };
                    let stop_count =
                        if generator.next_emission.departure_time_ns > image.stop_time_ns {
                            0_u128
                        } else {
                            1_u128
                                + u128::from(
                                    image.stop_time_ns - generator.next_emission.departure_time_ns,
                                ) / u128::from(constant.interval_ns)
                        };
                    let future = usize::try_from(u128::from(termination_count).min(stop_count))
                        .unwrap_or(usize::MAX);
                    data_counts[index] =
                        data_counts[index].saturating_add(future.saturating_sub(1));
                }
                FlowGeneratorKind::Tcp(tcp) => {
                    let future = tcp_future_data_attempt_bound(generator, tcp);
                    data_counts[index] = data_counts[index].saturating_add(future);
                }
                FlowGeneratorKind::Rate(rate) => {
                    let work = rate_device_work(image, generator, rate)?;
                    let owns_timer_token = pacing_timer_tokens.contains(&(
                        image.flows[index].source,
                        generator.next_emission.payload,
                        generator.next_emission.departure_time_ns,
                    ));
                    if owns_timer_token {
                        data_counts[index] = data_counts[index].saturating_sub(1);
                    }
                    data_counts[index] = data_counts[index].saturating_add(work.packets);
                }
                FlowGeneratorKind::Dcqcn(dcqcn) => {
                    let work = dcqcn_device_work(image, generator, dcqcn);
                    let owns_timer_token = pacing_timer_tokens.contains(&(
                        image.flows[index].source,
                        generator.next_emission.payload,
                        generator.next_emission.departure_time_ns,
                    ));
                    if owns_timer_token {
                        data_counts[index] = data_counts[index].saturating_sub(1);
                    }
                    data_counts[index] = data_counts[index].saturating_add(work.packets);
                }
                FlowGeneratorKind::Roce(roce) => {
                    data_counts[index] = data_counts[index]
                        .saturating_add(roce_data_packet_estimate(image, generator, roce));
                }
                FlowGeneratorKind::Swift(swift) => {
                    data_counts[index] = data_counts[index]
                        .saturating_add(swift_data_packet_estimate(generator, swift));
                }
                FlowGeneratorKind::Hpcc(hpcc) => {
                    let mtu = hpcc.pacer.mtu_bytes.max(1);
                    let fresh = (hpcc
                        .pacer
                        .total_bytes
                        .saturating_sub(generator.bytes_emitted))
                    .div_ceil(mtu);
                    let resend =
                        (generator.bytes_emitted.saturating_sub(hpcc.snd_una)).div_ceil(mtu);
                    let ticks = crate::validate::frame_slots(
                        image.stop_time_ns,
                        generator,
                        &hpcc.pacer,
                        hpcc.pacer_armed,
                    );
                    let est =
                        usize::try_from((u128::from(fresh) + u128::from(resend) + 1).min(ticks))
                            .unwrap_or(usize::MAX);
                    data_counts[index] = data_counts[index].saturating_add(est);
                }
            }
        }
    }
    for state in &image.host_states {
        for generator in &state.generators {
            // Allow one TCP ACK or at most one DCQCN CNP per packet. A RoCE or Swift receiver sends
            // at most one ACK or NACK per arrival and echoes ECN in feedback without a separate CNP.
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

fn packed_tcp_state_words(
    image: &SimulationImage,
    has_stages: bool,
    data_counts: &[usize],
    context: &CapacityContext,
) -> Result<usize, DeviceSizingError> {
    // Each flow's ledger metadata includes the ring head and occupancy high-water mark.
    const LEDGER_META_WORDS: usize = crate::tcp_ledger_ring::TCP_LEDGER_META_WORDS;
    const LEDGER_RECORD_WORDS: usize = crate::tcp_ledger_ring::TCP_LEDGER_RECORD_WORDS;
    let flow_count = image.flows.len();
    let receiver_range_slots = image
        .host_states
        .iter()
        .flat_map(|state| &state.tcp_receivers)
        .try_fold(0_usize, |total, receiver| {
            let flow = receiver.flow.0 as usize;
            let bound = context
                .tcp_generator(flow)
                .map_or(1, |tcp| tcp_receiver_range_bound(tcp, data_counts[flow]));
            total
                .checked_add(bound.max(receiver.out_of_order.len()))
                .ok_or_else(|| sizing_error("TCP receiver range slots overflow usize"))
        })?;
    let ledger = crate::tcp_ledger::seed_image(image).map_err(|conflict| {
        sizing_error(format!(
            "TCP flow {:?} sequence {} changed segment size from {} to {} bytes",
            conflict.flow,
            conflict.sequence,
            conflict.original_size_bytes,
            conflict.replacement_size_bytes
        ))
    })?;
    let ledger_record_slots = (0..image.flows.len()).try_fold(0_usize, |total, flow| {
        let resident = ledger
            .get(&crate::FlowId(flow as u64))
            .map_or(0, BTreeMap::len);
        let bound = context.tcp_generator(flow).map_or(0, |tcp| {
            tcp_ledger_segment_bound(
                tcp,
                data_counts[flow],
                tcp_horizon_round_trips(
                    planning_horizon_ns(image.stop_time_ns, None),
                    tcp_minimum_round_trip_ns(image, flow, tcp),
                ),
            )
        });
        total
            .checked_add(bound.max(resident))
            .ok_or_else(|| sizing_error("TCP ledger record slots overflow usize"))
    })?;
    // The planners allocate the receiver, range and ledger regions as one buffer of at least one
    // word, then append the stage and RoCE regions.
    let packed = [
        checked_product(flow_count, TCP_RECEIVER_WORDS, "TCP receiver rows")?,
        checked_product(receiver_range_slots, TCP_RANGE_WORDS, "TCP receive ranges")?,
        checked_product(flow_count, LEDGER_META_WORDS, "TCP ledger metadata")?,
        checked_product(
            ledger_record_slots,
            LEDGER_RECORD_WORDS,
            "TCP ledger records",
        )?,
    ]
    .into_iter()
    .try_fold(0_usize, |total, words| {
        total
            .checked_add(words)
            .ok_or_else(|| sizing_error("TCP state plane overflows usize"))
    })?
    .max(1);
    let stage_words = if has_stages {
        stage_region_words(image)?
    } else {
        0
    };
    let spray_words = crate::device_spray::spray_region_words(image)
        .ok_or_else(|| sizing_error("spray region overflows usize"))?;
    [
        stage_words,
        roce_region_words(image)?,
        swift_region_words(image)?,
        spray_words,
    ]
    .into_iter()
    .try_fold(packed, |total, words| {
        total
            .checked_add(words)
            .ok_or_else(|| sizing_error("TCP state plane overflows usize"))
    })
}

/// Fixed header words per Swift receiver record before its `2 * rx_packets` FIFO ring words.
pub(crate) const SWIFT_RECEIVER_HEADER_WORDS: usize = 22;

/// Words of the Swift region at the tail of `tcp_state`: receiver records plus deduplicated
/// 130-word flow-scaling tables; zero on non-Swift images.
pub(crate) fn swift_region_words(image: &SimulationImage) -> Result<usize, DeviceSizingError> {
    swift_region_words_filtered(image, |_| true, |_| true)
}

/// Filtered Swift region word count matching `append_swift_region_filtered`.
pub(crate) fn swift_region_words_filtered(
    image: &SimulationImage,
    owns_source: impl Fn(usize) -> bool,
    owns_target: impl Fn(usize) -> bool,
) -> Result<usize, DeviceSizingError> {
    let mut total = 0_usize;
    for receiver in image
        .host_states
        .iter()
        .filter_map(|state| state.swift_receivers.as_deref())
        .flat_map(|swift| swift.receivers.iter())
    {
        if !owns_target(receiver.flow.0 as usize) {
            continue;
        }
        let ring_words = checked_product(receiver.ring.len(), 2, "Swift receiver ring")?;
        let record_words = SWIFT_RECEIVER_HEADER_WORDS
            .checked_add(ring_words)
            .ok_or_else(|| sizing_error("Swift receiver record overflows usize"))?;
        total = total
            .checked_add(record_words)
            .ok_or_else(|| sizing_error("Swift region overflows usize"))?;
    }
    let mut tables = BTreeSet::<(u64, u64, u64)>::new();
    for generator in image.host_states.iter().flat_map(|state| &state.generators) {
        if let FlowGeneratorKind::Swift(swift) = generator.kind {
            if owns_source(generator.flow.0 as usize) && swift.flow_scale_ns > 0 {
                tables.insert((
                    swift.min_cwnd_q16,
                    swift.max_cwnd_packets * crate::swift::SWIFT_Q16,
                    swift.flow_scale_ns,
                ));
            }
        }
    }
    let table_words = checked_product(
        tables.len(),
        crate::swift::SWIFT_SCALE_TABLE_LEN,
        "Swift flow-scaling tables",
    )?;
    total
        .checked_add(table_words)
        .ok_or_else(|| sizing_error("Swift region overflows usize"))
}

/// Words of one queue-pair receiver record in the RoCE region (`device_mechanism`).
pub(crate) const ROCE_RECEIVER_WORDS: usize = 10;
/// Header words of one selective RoCE receiver record (followed by `bitmap_words` words).
pub(crate) const ROCE_SELECTIVE_RX_HEADER_WORDS: usize = 8;
/// Header words of one selective RoCE sender record (followed by `2 * bitmap_words` words).
pub(crate) const ROCE_SELECTIVE_TX_HEADER_WORDS: usize = 12;

/// Words of the RoCE region at the tail of `tcp_state`: GBN receiver records plus selective
/// receiver and sender records (`device_mechanism::append_roce_region`).
pub(crate) fn roce_region_words(image: &SimulationImage) -> Result<usize, DeviceSizingError> {
    let gbn = image
        .host_states
        .iter()
        .filter_map(|state| state.roce_receivers.as_deref())
        .try_fold(0_usize, |total, receivers| {
            total
                .checked_add(checked_product(
                    receivers.len(),
                    ROCE_RECEIVER_WORDS,
                    "RoCE region",
                )?)
                .ok_or_else(|| sizing_error("RoCE region overflows usize"))
        })?;
    image
        .host_states
        .iter()
        .filter_map(|state| state.roce_selective.as_deref())
        .try_fold(gbn, |mut total, sel| {
            for rx in sel.receivers.iter() {
                let words = ROCE_SELECTIVE_RX_HEADER_WORDS
                    .checked_add(rx.received.len())
                    .ok_or_else(|| sizing_error("selective RoCE receiver overflows usize"))?;
                total = total
                    .checked_add(words)
                    .ok_or_else(|| sizing_error("RoCE region overflows usize"))?;
            }
            for tx in sel.senders.iter() {
                let words = ROCE_SELECTIVE_TX_HEADER_WORDS
                    .checked_add(tx.acked.len())
                    .and_then(|w| w.checked_add(tx.pending_repairs.len()))
                    .ok_or_else(|| sizing_error("selective RoCE sender overflows usize"))?;
                total = total
                    .checked_add(words)
                    .ok_or_else(|| sizing_error("RoCE region overflows usize"))?;
            }
            Ok(total)
        })
}

/// Words of one stage row in the stage region (`device_stage`).
pub(crate) const STAGE_ROW_WORDS: usize = 5;

/// Words of the stage region before the RoCE region (`device_stage::encode_stage_region`): a row
/// per flow, then one successor entry per local and per inbound predecessor, and one credit word
/// per distinct inbound predecessor of a join; zero without stages.
pub(crate) fn stage_region_words(image: &SimulationImage) -> Result<usize, DeviceSizingError> {
    if image
        .host_states
        .iter()
        .all(|state| state.stages.is_empty())
    {
        return Ok(0);
    }
    let mut successors = 0_usize;
    // Many stages can share a join. Count every edge, but keep only one bit
    // per flow for credit words, allocated on the first inbound join.
    let mut credited = Vec::<u64>::new();
    for stage in image
        .host_states
        .iter()
        .flat_map(|state| state.stages.iter().flatten())
    {
        let deps = &stage.dependencies;
        successors = successors
            .saturating_add(deps.local.count() as usize)
            .saturating_add(deps.inbound.count() as usize);
        let join = deps.inbound.join_run(&image.stage_joins);
        if join.is_empty() {
            continue;
        }
        if credited.is_empty() {
            credited.resize(image.flows.len().div_ceil(64), 0);
        }
        for &crate::FlowId(flow) in join {
            if flow >= image.flows.len() as u64 {
                return Err(sizing_error("inbound join references an unknown flow"));
            }
            credited[flow as usize / 64] |= 1 << (flow % 64);
        }
    }
    let credits = credited.iter().map(|word| word.count_ones() as usize).sum();
    checked_product(
        image.flows.len().max(1),
        STAGE_ROW_WORDS,
        "stage region rows",
    )?
    .checked_add(successors)
    .and_then(|words| words.checked_add(credits))
    .ok_or_else(|| sizing_error("stage region overflows usize"))
}

pub(crate) fn paced_single_source_queue_bound(
    packet_count: usize,
    emission_interval_ns: u64,
    serialization_ns: u64,
) -> usize {
    if emission_interval_ns >= serialization_ns {
        packet_count.min(1)
    } else {
        packet_count
    }
}

/// Multiplier on the encoded window for reordering and Reno fast recovery.
/// Receiver sizing starts with twice the window before adding recovery space and applying
/// the data cap. The ledger also allows for growth over [`tcp_horizon_round_trips`].
pub(crate) const TCP_WINDOW_SLACK_FACTOR: usize = 2;
/// Extra ledger records for a partial cumulative ACK boundary and recovery retransmissions.
pub(crate) const TCP_LEDGER_RECOVERY_ALLOWANCE: usize = 8;
/// Extra receiver gaps for the head-truncation/coalescing boundary during recovery.
pub(crate) const TCP_RECEIVER_RECOVERY_ALLOWANCE: usize = 4;
/// Recovery attempts reserved for each segment already outstanding in a TCP checkpoint.
pub(crate) const TCP_DATA_RECOVERY_ATTEMPTS_PER_OUTSTANDING: usize = 4;
/// Additional TCP data-attempt slots reserved for recovery and refill boundaries.
pub(crate) const TCP_DATA_RECOVERY_ALLOWANCE: usize = 8;
/// Fallback-heap records one source-owned TCP flow can occupy at once.
///
/// Each backend removes a superseded retransmission timeout from the pending set in the
/// transition that supersedes it. Disarming before rearming keeps the peak at one live timer.
pub(crate) const TCP_LIVE_TIMER_RECORDS_PER_FLOW: usize = 1;

fn u64_segments(bytes: u64, mss_bytes: u64) -> usize {
    usize::try_from(bytes.div_ceil(mss_bytes.max(1))).unwrap_or(usize::MAX)
}

/// Future TCP data-attempt slots used by both production planners and the host-only projection.
///
/// Fresh sequence space is reserved once. Retransmissions replace an existing ledger record, so
/// recovery head-room depends on the segments already outstanding, not twice the whole remaining
/// flow. This is a practical finite device reservation, not a hard all-trajectory bound: an image
/// that exceeds it reports an exact capacity fault and the retry policy grows from observed demand.
pub(crate) fn tcp_future_data_attempt_bound(
    generator: &crate::FlowGeneratorState,
    tcp: crate::TcpGenerator,
) -> usize {
    if matches!(
        generator.next_emission.status,
        GeneratorStatus::Finished | GeneratorStatus::Stopped
    ) || tcp.highest_ack >= tcp.total_bytes
    {
        return 0;
    }
    let fresh = u64_segments(
        tcp.total_bytes.saturating_sub(tcp.next_sequence),
        tcp.mss_bytes,
    );
    let outstanding = u64_segments(tcp.bytes_in_flight, tcp.mss_bytes);
    let attempts = fresh
        .saturating_add(outstanding.saturating_mul(TCP_DATA_RECOVERY_ATTEMPTS_PER_OUTSTANDING))
        .saturating_add(TCP_DATA_RECOVERY_ALLOWANCE);
    attempts.saturating_sub(usize::from(
        generator.next_emission.status == GeneratorStatus::Scheduled,
    ))
}

/// Conservative horizon-aware bound on future execution transitions for one active TCP generator
/// beyond the finite packet estimate already included in `event_bound`.
///
/// Mirrors the trigger bound in `validate.rs`: nominal fresh segments are sent once, and each
/// send-plan trigger can add at most one retransmission and one congestion-window-limited
/// fragment, with each data packet answered by at most one ACK. Runtime ACKs are serialized over
/// the flow's non-preemptive final reverse-route link (`ack_ser_ns`), timeouts re-arm at least
/// `min_rto_ns` later, and preloaded ACK arrivals are bounded by the initial-packet portion of
/// `estimated_flow_packets`. Feeds only the scalar round and dispatch limits (never arena sizing
/// or `ObservationMode::Full` observation capacity).
#[allow(dead_code)]
pub(crate) fn tcp_execution_transition_bound(
    image: &SimulationImage,
    generator: &crate::FlowGeneratorState,
    tcp: crate::TcpGenerator,
    estimated_flow_packets: usize,
    first_event_ns: Option<u64>,
    exclusive_horizon_ns: Option<u64>,
    has_pfc: bool,
) -> usize {
    if matches!(
        generator.next_emission.status,
        GeneratorStatus::Finished | GeneratorStatus::Stopped
    ) || tcp.highest_ack >= tcp.total_bytes
    {
        return 0;
    }
    let Some(first_ns) = first_event_ns else {
        return 0;
    };
    let run_end = exclusive_horizon_ns
        .map(u128::from)
        .unwrap_or(1_u128 << 64)
        .min(u128::from(image.stop_time_ns) + 1);
    let horizon_span = run_end.saturating_sub(u128::from(first_ns));
    if horizon_span == 0 {
        return 0;
    }

    let flow = &image.flows[generator.flow.0 as usize];
    let ack_ser_ns = flow
        .reverse_route
        .last()
        .and_then(|link_id| image.links.get(link_id.0 as usize))
        .and_then(|link| crate::serialization_time_ns(tcp.ack_size_bytes, link.rate_bps).ok())
        .unwrap_or(1)
        .max(1);
    let min_rto_ns = tcp
        .rto_ns
        .min(tcp.active_timer.map_or(u64::MAX, |timer| timer.rto_ns))
        .clamp(1, crate::TcpGenerator::INITIAL_RTO_NS);

    let already_budgeted_future = tcp_future_data_attempt_bound(generator, tcp).saturating_mul(2);
    let preloaded_ack_bound = estimated_flow_packets.saturating_sub(already_budgeted_future);
    let runtime_acks = horizon_span.div_ceil(u128::from(ack_ser_ns));
    let timeouts = horizon_span.div_ceil(u128::from(min_rto_ns));
    let triggers = 1_u128
        .saturating_add(preloaded_ack_bound as u128)
        .saturating_add(runtime_acks)
        .saturating_add(timeouts);

    let fresh = u128::from(
        tcp.total_bytes
            .saturating_sub(tcp.next_sequence)
            .div_ceil(tcp.mss_bytes.max(1)),
    );
    let total_packets = fresh
        .saturating_add(triggers.saturating_mul(2))
        .saturating_mul(2);
    let extra_packets = total_packets.saturating_sub(already_budgeted_future as u128);

    let hops = flow.route.len().max(flow.reverse_route.len()) as u128;
    let per_hop = if has_pfc { 5_u128 } else { 3_u128 };
    let per_packet = 1_u128.saturating_add(hops.saturating_mul(per_hop));
    let transitions = extra_packets
        .saturating_mul(per_packet)
        .saturating_add(timeouts);
    usize::try_from(transitions).unwrap_or(usize::MAX)
}

fn tcp_encoded_window_segments(tcp: crate::TcpGenerator) -> usize {
    let outstanding = u64_segments(tcp.bytes_in_flight, tcp.mss_bytes);
    let (cwnd, slow_start_ceiling) = match tcp.control {
        crate::TcpCongestionControl::Reno(state) | crate::TcpCongestionControl::Dctcp(state, _) => {
            (
                u64_segments(state.cwnd_bytes, state.mss_bytes),
                u64_segments(state.ssthresh_bytes, state.mss_bytes),
            )
        }
        crate::TcpCongestionControl::Cubic(state) => (
            usize::try_from(state.cwnd_scaled.div_ceil(crate::CUBIC_WINDOW_SCALE))
                .unwrap_or(usize::MAX),
            usize::try_from(state.ssthresh_scaled.div_ceil(crate::CUBIC_WINDOW_SCALE))
                .unwrap_or(usize::MAX),
        ),
    };
    outstanding.max(cwnd).max(slow_start_ceiling).max(1)
}

fn tcp_window_plane_bound(
    tcp: crate::TcpGenerator,
    planned_data_capacity: usize,
    recovery_allowance: usize,
    head_room_segments: usize,
) -> usize {
    let outstanding = u64_segments(tcp.bytes_in_flight, tcp.mss_bytes);
    let finite_cap = planned_data_capacity.max(outstanding).max(1);
    tcp_encoded_window_segments(tcp)
        .saturating_add(head_room_segments)
        .saturating_add(recovery_allowance)
        .min(finite_cap)
}

/// Maximum round trips that fit in the horizon at the minimum round-trip time.
///
/// The encoded window `W` covers the initial flight, congestion window and slow-start
/// threshold. Reno congestion avoidance can grow the window by one segment per round trip.
/// The ledger therefore reserves `W + max(W, round_trips) + 8` records before applying the
/// finite data cap. Short runs keep room for recovery. Long runs allow for growth beyond
/// twice the initial window.
///
/// Ledger retries grow individual flows. With staggered starts, each attempt might discover
/// only one undersized flow, so the initial reservation must account for growth across the
/// whole population. Duplicate ACKs during recovery can still inflate the window beyond this
/// estimate and trigger a capacity retry.
pub(crate) fn tcp_horizon_round_trips(horizon_ns: u64, minimum_round_trip_ns: u64) -> usize {
    usize::try_from(horizon_ns / minimum_round_trip_ns.max(1)).unwrap_or(usize::MAX)
}

/// Lower bound on one flow's round trip: one MSS out, one ACK back, no queueing anywhere.
///
/// Serialization and propagation on every link of the flow's own canonical route and reverse
/// route. Using a *lower* bound on the round trip is what makes the round-trip count in
/// [`tcp_horizon_round_trips`] an upper bound, which is the direction sizing has to err in.
pub(crate) fn tcp_minimum_round_trip_ns(
    image: &SimulationImage,
    flow: usize,
    tcp: crate::TcpGenerator,
) -> u64 {
    let Some(descriptor) = image.flows.get(flow) else {
        return 1;
    };
    let leg = |links: &[crate::LinkId], size_bytes: u64| {
        links.iter().fold(0_u64, |total, link| {
            let Some(link) = image.links.get(link.0 as usize) else {
                return total;
            };
            total.saturating_add(link.delay_ns(size_bytes.max(1)).unwrap_or(1))
        })
    };
    leg(&descriptor.route, tcp.mss_bytes)
        .saturating_add(leg(&descriptor.reverse_route, tcp.ack_size_bytes))
        .max(1)
}

/// The horizon the plan is sized for: the image's own endpoint, or an earlier probe endpoint.
pub(crate) fn planning_horizon_ns(stop_time_ns: u64, exclusive_horizon_ns: Option<u64>) -> u64 {
    exclusive_horizon_ns.map_or(stop_time_ns, |horizon| horizon.min(stop_time_ns))
}

pub(crate) fn tcp_ledger_segment_bound(
    tcp: crate::TcpGenerator,
    planned_data_capacity: usize,
    horizon_round_trips: usize,
) -> usize {
    let head_room = horizon_round_trips.max(tcp_encoded_window_segments(tcp));
    tcp_window_plane_bound(
        tcp,
        planned_data_capacity,
        TCP_LEDGER_RECOVERY_ALLOWANCE,
        head_room,
    )
}

/// Receiver ranges use the encoded window even for long horizons. A receiver overflow
/// raises the reservation for its entire class on retry, so a single fault can cover many
/// flows with the same demand.
pub(crate) fn tcp_receiver_range_bound(
    tcp: crate::TcpGenerator,
    planned_data_capacity: usize,
) -> usize {
    tcp_window_plane_bound(
        tcp,
        planned_data_capacity,
        TCP_RECEIVER_RECOVERY_ALLOWANCE,
        tcp_encoded_window_segments(tcp) * (TCP_WINDOW_SLACK_FACTOR - 1),
    )
}

/// Outward-safe fallback-heap residency of one source-owned TCP flow.
///
/// `min` with the planned data capacity keeps the bound exact for a flow that can never arm a
/// timer, so an image with no sendable bytes still plans zero records for it.
pub(crate) fn tcp_fallback_timer_packet_bound(planned_data_capacity: usize) -> usize {
    planned_data_capacity.min(TCP_LIVE_TIMER_RECORDS_PER_FLOW)
}

/// `ceil(L/S)+1` horizon emissions, `ceil(P/S)` propagation residency, and two records of
/// outward slack, with the finite whole-flow count as the final absolute cap. Capacity overflow
/// remains fail-stop and adaptive re-planning grows any execution-specific underestimate.
pub(crate) fn horizon_queue_packet_bound(
    whole_flow_packets: usize,
    lookahead_ns: Option<u64>,
    serialization_ns: u64,
    propagation_ns: u64,
) -> usize {
    let serialization_ns = serialization_ns.max(1);
    let emissions = lookahead_ns.map_or(whole_flow_packets, |lookahead| {
        usize::try_from(lookahead.div_ceil(serialization_ns))
            .unwrap_or(usize::MAX)
            .saturating_add(1)
    });
    let residency =
        usize::try_from(propagation_ns.div_ceil(serialization_ns)).unwrap_or(usize::MAX);
    whole_flow_packets.min(emissions.saturating_add(residency).saturating_add(2))
}

/// Converts the ECN ramp's byte capacity into an outward-safe queue-record bound.
///
/// The admission decision reads the waiting queue before enqueue and accepts only when the
/// post-enqueue byte depth is at most `C`. If every routed or resident packet is at least `m`
/// bytes, `waiting * m <= queued_bytes <= C`, hence `waiting <= floor(C / m)`. Intersecting that
/// queue-level invariant with the aggregate finite-flow packet count is safe across horizons;
/// summing per-flow horizon arrivals is not, because waiting packets persist between horizons.
/// The in-service packet is stored in its own plane and therefore is not part of this bound.
pub(crate) fn ecn_queue_packet_bound(
    aggregate_flow_packets: usize,
    policy: crate::EcnRampPolicy,
    minimum_packet_bytes: u64,
) -> usize {
    let semantic_packet_limit = policy.capacity_bytes / minimum_packet_bytes.max(1);
    aggregate_flow_packets.min(usize::try_from(semantic_packet_limit).unwrap_or(usize::MAX))
}

fn source_queue_bounds(
    image: &SimulationImage,
    packet_counts: &[usize],
    minimum_packet_sizes: &[[u64; 2]],
    lookahead: Option<u64>,
) -> Result<Vec<usize>, DeviceSizingError> {
    let flow_count = image.flows.len();
    let mut flows_per_source = vec![0_usize; image.nodes.len()];
    for flow in &image.flows {
        flows_per_source[flow.source.0 as usize] =
            flows_per_source[flow.source.0 as usize].saturating_add(1);
    }
    let mut initial_data_count = vec![0_usize; flow_count];
    let mut initial_data_payload = vec![None; flow_count];
    let mut initial_data_size = vec![0_u64; flow_count];
    let mut payload_to_flow = BTreeMap::new();
    for packet in &image.initial_packets {
        if packet.kind == PacketKind::Data {
            let index = packet.flow.0 as usize;
            initial_data_count[index] = initial_data_count[index].saturating_add(1);
            initial_data_payload[index].get_or_insert(packet.id);
            initial_data_size[index] = packet.size_bytes;
            payload_to_flow.insert(packet.id, index);
        }
    }
    let mut matching_arrivals = vec![0_usize; flow_count];
    for event in &image.initial_events {
        let Some(&flow_index) = payload_to_flow.get(&event.payload) else {
            continue;
        };
        let flow = &image.flows[flow_index];
        let source = &image.nodes[flow.source.0 as usize];
        if source.kind != NodeKind::Host {
            continue;
        }
        let state = &image.host_states[source.state_slot as usize];
        let [generator] = state.generators.as_slice() else {
            continue;
        };
        if event.target == flow.source
            && event.kind == EventKind::PacketArrival
            && event.payload == generator.next_emission.payload
            && event.key.time_ns == generator.next_emission.departure_time_ns
        {
            matching_arrivals[flow_index] = matching_arrivals[flow_index].saturating_add(1);
        }
    }

    image
        .flows
        .iter()
        .enumerate()
        .map(|(flow_index, flow)| {
            let packet_count = packet_counts[flow_index];
            if packet_count == 0 {
                return Ok(0);
            }
            let Some(first_link) = flow.route.first().copied() else {
                return Ok(packet_count);
            };
            let link = image.links[first_link.0 as usize];
            let serialization =
                serialization_time_ns(minimum_packet_sizes[flow_index][0], link.rate_bps).map_err(
                    |error| sizing_error(format!("source serialization failed: {error}")),
                )?;
            let horizon_bound = horizon_queue_packet_bound(
                packet_count,
                lookahead,
                serialization,
                link.propagation_ns,
            );
            if flows_per_source[flow.source.0 as usize] != 1 {
                return Ok(horizon_bound);
            }
            let source = &image.nodes[flow.source.0 as usize];
            if source.kind != NodeKind::Host {
                return Ok(packet_count);
            }
            let state = &image.host_states[source.state_slot as usize];
            let [generator] = state.generators.as_slice() else {
                return Ok(packet_count);
            };
            if generator.flow.0 as usize != flow_index
                || generator.next_emission.status != GeneratorStatus::Scheduled
                || generator.packets_emitted != 0
                || generator.bytes_emitted != 0
                || !state.queue.is_empty()
                || state.in_service.is_some()
                || state.tx_ready_pending
                || initial_data_count[flow_index] != 1
                || initial_data_payload[flow_index] != Some(generator.next_emission.payload)
                || matching_arrivals[flow_index] != 1
            {
                return Ok(packet_count);
            };
            if first_link != state.egress_link {
                return Ok(packet_count);
            }
            let FlowGeneratorKind::Constant(constant) = generator.kind else {
                return Ok(packet_count);
            };
            if initial_data_size[flow_index] != constant.packet_size_bytes {
                return Ok(packet_count);
            }
            let serialization = serialization_time_ns(constant.packet_size_bytes, link.rate_bps)
                .map_err(|error| sizing_error(format!("source serialization failed: {error}")))?;
            let paced =
                paced_single_source_queue_bound(packet_count, constant.interval_ns, serialization);
            Ok(if paced == packet_count {
                packet_count
            } else {
                state.queue.len().saturating_add(paced).min(packet_count)
            })
        })
        .collect()
}

struct FlowRouteCapacities<'a> {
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
    context: &CapacityContext,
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
        let mut hops = Vec::new();
        let sf = &image.spray.as_deref().unwrap().flows[flow_index];
        if sf.routed {
            crate::spray::collect_pair_forward_hops(
                &image.spray.as_deref().unwrap().fabric,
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
                context,
                flow_index,
                packet_count,
                packet_kind,
                link_id,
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
                    .min(context.minimum_packet_sizes[flow_index][0]);
                let queue = image.switch_states[image.nodes[target_slot].state_slot as usize]
                    .queues
                    .first();
                let contribution = if queue.is_some_and(|queue| {
                    matches!(queue.drop_mark, crate::DropMarkPolicy::EcnRamp(_))
                }) {
                    let link = image.links[link_id.0 as usize];
                    horizon_queue_packet_bound(
                        packet_count,
                        context.lookahead,
                        flow_link_serialization_ns(
                            image,
                            context,
                            flow_index,
                            packet_kind,
                            link_id,
                        ),
                        link.propagation_ns,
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
        PacketKind::Data
        | PacketKind::TcpData(_)
        | PacketKind::RoceData(_)
        | PacketKind::SwiftData(_)
        | PacketKind::HpccData(_)
        | PacketKind::RoceTrimmed(_) => (flow.route.as_slice(), flow.target),
        PacketKind::Feedback
        | PacketKind::TcpAck(_)
        | PacketKind::Pfc(_)
        | PacketKind::CreditReturn(_)
        | PacketKind::DcqcnCnp(_)
        | PacketKind::RoceAck(_)
        | PacketKind::RoceNack(_)
        | PacketKind::RoceSelectiveAck(_)
        | PacketKind::RoceSelectiveNack(_)
        | PacketKind::SwiftAck(_)
        | PacketKind::SwiftNack(_)
        | PacketKind::SwiftResourceNack(_)
        | PacketKind::HpccAck(_)
        | PacketKind::HpccNack(_)
        | PacketKind::RoceNsccAck(_)
        | PacketKind::TcpSackAck(_) => (flow.reverse_route.as_slice(), flow.source),
        PacketKind::RocePacingTimer
        | PacketKind::SwiftPacingTimer
        | PacketKind::SwiftDrainTimer
        | PacketKind::HpccPacingTimer
        | PacketKind::StageNotify => return,
    };
    for index in 0..route.len() {
        let target = route
            .get(index + 1)
            .map(|next| image.links[next.0 as usize].source)
            .unwrap_or(terminal);
        let target_slot = target.0 as usize;
        let burst = flow_link_fel_bound(
            image,
            context,
            flow_index,
            packet_count,
            packet_kind,
            route[index],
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
            let class = usize::from(!packet_kind.is_data());
            capacities.minimum_queue_packet_bytes[target_slot] = capacities
                .minimum_queue_packet_bytes[target_slot]
                .min(context.minimum_packet_sizes[flow_index][class]);
            let queue = image.switch_states[image.nodes[target_slot].state_slot as usize]
                .queues
                .first();
            let contribution = if queue
                .is_some_and(|queue| matches!(queue.drop_mark, crate::DropMarkPolicy::EcnRamp(_)))
            {
                let link = image.links[route[index].0 as usize];
                horizon_queue_packet_bound(
                    packet_count,
                    context.lookahead,
                    flow_link_serialization_ns(
                        image,
                        context,
                        flow_index,
                        packet_kind,
                        route[index],
                    ),
                    link.propagation_ns,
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
    context: &CapacityContext,
    flow_index: usize,
    packet_kind: PacketKind,
    link_id: LinkId,
) -> u64 {
    if matches!(
        packet_kind,
        PacketKind::RocePacingTimer
            | PacketKind::SwiftPacingTimer
            | PacketKind::SwiftDrainTimer
            | PacketKind::HpccPacingTimer
            | PacketKind::StageNotify
    ) {
        return 0;
    }
    let minimum_size =
        context.minimum_packet_sizes[flow_index][usize::from(!packet_kind.is_data())];
    serialization_time_ns(minimum_size, image.links[link_id.0 as usize].rate_bps)
        .expect("lowered GPU image has positive finite serialization intervals")
}

pub(crate) fn generator_round_burst(
    kind: &FlowGeneratorKind,
    packets: usize,
    lookahead: Option<u64>,
) -> usize {
    let interval = match kind {
        FlowGeneratorKind::Constant(generator) => generator.interval_ns,
        FlowGeneratorKind::Rate(generator) => generator.pacing_interval_ns,
        FlowGeneratorKind::Tcp(_)
        | FlowGeneratorKind::Dcqcn(_)
        | FlowGeneratorKind::Roce(_)
        | FlowGeneratorKind::Swift(_)
        | FlowGeneratorKind::Hpcc(_) => {
            return packets;
        }
    };
    lookahead.map_or(packets, |horizon| {
        packets.min(
            usize::try_from(horizon / interval)
                .unwrap_or(usize::MAX)
                .saturating_add(1),
        )
    })
}

fn flow_link_round_bound(
    image: &SimulationImage,
    context: &CapacityContext,
    flow_index: usize,
    packet_count: usize,
    packet_kind: PacketKind,
    link_id: LinkId,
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
                    context.source_queue_bounds[flow_index]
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
        flow_link_serialization_ns(image, context, flow_index, packet_kind, link_id);
    let service_burst = context.lookahead.map_or(packet_count, |lookahead| {
        usize::try_from(lookahead.div_ceil(serialization)).unwrap_or(usize::MAX)
    });
    let generator_burst =
        if packet_kind == PacketKind::Data && link.source == image.flows[flow_index].source {
            context.generator_round_bursts[flow_index]
        } else {
            0
        };
    packet_count.min(
        queue_bound
            .saturating_add(1)
            .saturating_add(service_burst)
            .saturating_add(generator_burst),
    )
}

fn flow_link_fel_bound(
    image: &SimulationImage,
    context: &CapacityContext,
    flow_index: usize,
    packet_count: usize,
    packet_kind: PacketKind,
    link_id: LinkId,
) -> usize {
    if packet_count == 0 {
        return 0;
    }
    let link = image.links[link_id.0 as usize];
    let serialization =
        flow_link_serialization_ns(image, context, flow_index, packet_kind, link_id);
    let in_flight =
        usize::try_from(link.propagation_ns.div_ceil(serialization)).unwrap_or(usize::MAX);
    packet_count.min(
        flow_link_round_bound(
            image,
            context,
            flow_index,
            packet_count,
            packet_kind,
            link_id,
        )
        .saturating_add(in_flight),
    )
}

/// A reverse PFC lane can share a packet channel's link and target in either order.
/// Only the packet channel originates at the link's source port.
pub(crate) fn packet_channel_indices(
    image: &SimulationImage,
) -> BTreeMap<(LinkId, crate::NodeId), usize> {
    // Reserve before filtering so the map's bulk build keeps one allocation for its input.
    let mut entries = Vec::with_capacity(image.channels.len());
    for (index, channel) in image.channels.iter().enumerate() {
        let link = image.links[channel.link.0 as usize];
        if channel.source == link.source {
            entries.push(((channel.link, channel.target), index));
        }
    }
    entries.into_iter().collect()
}

fn derived_channel_stream_capacities(
    image: &SimulationImage,
    context: &CapacityContext,
) -> Result<Vec<usize>, DeviceSizingError> {
    let channels = packet_channel_indices(image);
    let mut packet_counts = vec![0_usize; image.channels.len()];
    let mut minimum_serialization = vec![None::<u64>; image.channels.len()];
    let mut spray_hops = Vec::new();
    for (flow_index, flow) in image.flows.iter().enumerate() {
        let feedback_count = context.feedback_counts[flow_index];
        let data_count = context.data_counts[flow_index];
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
                        sizing_error(format!(
                            "no stream classification for link {link_id:?} to node {target:?}"
                        ))
                    })?;
                    packet_counts[channel] = packet_counts[channel].saturating_add(data_count);
                    let serialization = flow_link_serialization_ns(
                        image,
                        context,
                        flow_index,
                        PacketKind::Data,
                        link_id,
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
                        sizing_error(format!(
                            "no stream classification for link {link_id:?} to node {target:?}"
                        ))
                    })?;
                    packet_counts[channel] = packet_counts[channel].saturating_add(feedback_count);
                    let serialization = flow_link_serialization_ns(
                        image,
                        context,
                        flow_index,
                        PacketKind::Feedback,
                        *link_id,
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
                    sizing_error(format!(
                        "no stream classification for link {link_id:?} to node {target:?}"
                    ))
                })?;
                packet_counts[channel] = packet_counts[channel].saturating_add(packet_count);
                let serialization =
                    flow_link_serialization_ns(image, context, flow_index, packet_kind, *link_id);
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
            let horizon_emissions = context.lookahead.map_or(packet_count, |horizon| {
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

/// Records that a plan gives the generator ring of every flow. Only handling a `PacketArrival`
/// schedules another one, so a run that starts without any leaves these rings empty.
pub(crate) fn generator_ring_records(image: &SimulationImage) -> usize {
    let arrives = |event: &crate::Event| event.kind == crate::EventKind::PacketArrival;
    if image.initial_events.iter().any(arrives) {
        2
    } else {
        0
    }
}

pub(crate) fn stream_record_words(
    channel_stream_event_slots: usize,
    service_stream_event_slots: usize,
    generator_stream_event_slots: usize,
) -> Option<usize> {
    channel_stream_event_slots
        .checked_mul(CHANNEL_EVENT_WORDS)
        .and_then(|words| {
            service_stream_event_slots
                .checked_mul(SERVICE_EVENT_WORDS)
                .and_then(|service| words.checked_add(service))
        })
        .and_then(|words| {
            generator_stream_event_slots
                .checked_mul(GENERATOR_EVENT_WORDS)
                .and_then(|generator| words.checked_add(generator))
        })
}

fn stream_state_words(image: &SimulationImage) -> Result<usize, DeviceSizingError> {
    let node_count = image.nodes.len();
    let channel_count = image.channels.len();
    let service_stream_base = channel_count;
    let generator_stream_base = service_stream_base
        .checked_add(node_count)
        .ok_or_else(|| sizing_error("service stream count overflows usize"))?;
    let stream_count = generator_stream_base
        .checked_add(image.flows.len())
        .ok_or_else(|| sizing_error("generator stream count overflows usize"))?;
    let mut lp_streams = vec![BTreeSet::new(); node_count];
    for (channel, descriptor) in image.channels.iter().enumerate() {
        lp_streams[descriptor.target.0 as usize].insert(channel);
    }
    for (node, streams) in lp_streams.iter_mut().enumerate() {
        streams.insert(service_stream_base + node);
    }
    for state in &image.host_states {
        for generator in &state.generators {
            lp_streams[image.flows[generator.flow.0 as usize].source.0 as usize]
                .insert(generator_stream_base + generator.flow.0 as usize);
        }
    }
    // Store only inbound channels and the service stream in the static list. Owned generator
    // streams also contribute to the active list's capacity.
    let lp_stream_id_words = lp_streams.iter().try_fold(0_usize, |total, streams| {
        total
            .checked_add(streams.range(..generator_stream_base).count())
            .ok_or_else(|| sizing_error("LP stream-list size overflows usize"))
    })?;
    let lp_active_id_words = lp_streams.iter().try_fold(0_usize, |total, streams| {
        total
            .checked_add(
                streams
                    .len()
                    .saturating_add(1)
                    .saturating_mul(ACTIVE_STREAM_ENTRY_WORDS),
            )
            .ok_or_else(|| sizing_error("active stream-list size overflows usize"))
    })?;

    let mut outbound_targets = vec![BTreeSet::new(); node_count];
    for descriptor in &image.channels {
        if !outbound_targets[descriptor.source.0 as usize].insert(descriptor.target) {
            return Err(sizing_error(
                "stream classification requires one channel per source-target LP pair",
            ));
        }
    }

    [
        checked_product(stream_count, ARENA_META_WORDS, "stream metadata")?,
        checked_product(node_count, LP_STREAM_META_WORDS, "LP stream metadata")?,
        lp_stream_id_words,
        lp_active_id_words,
        checked_product(node_count, OUTBOUND_META_WORDS, "outbound metadata")?,
        checked_product(
            channel_count,
            OUTBOUND_ENTRY_WORDS,
            "outbound channel entries",
        )?,
        checked_product(channel_count, CHANNEL_BATCH_WORDS, "channel batches")?,
        channel_count,
        round_scratch_words(node_count)
            .ok_or_else(|| sizing_error("round scratch size overflows usize"))?,
    ]
    .into_iter()
    .try_fold(0_usize, |total, words| {
        total
            .checked_add(words)
            .ok_or_else(|| sizing_error("stream state size overflows usize"))
    })
}

pub(crate) fn inbound_producers(
    image: &SimulationImage,
    notify: Option<&NotifyCapacities>,
    include_pfc: bool,
    include_credit: bool,
) -> (Vec<BTreeSet<u64>>, Option<usize>) {
    let mut inbound = vec![BTreeSet::new(); image.nodes.len()];
    // Index control lanes before adding data and notify lanes. Each validated
    // target owns one egress, so its reverse producers are its controllers.
    let max_controllers = include_pfc.then(|| {
        let mut max = 0;
        for (producer, target) in crate::device_pfc::pfc_control_lane_producers(image) {
            inbound[target].insert(producer);
            max = max.max(inbound[target].len());
        }
        max
    });
    if include_credit {
        for (producer, target) in crate::device_credit::credit_control_lane_producers(image) {
            inbound[target].insert(producer);
        }
    }
    let mut spray_hops = Vec::new();
    for (flow_index, flow) in image.flows.iter().enumerate() {
        if let Some(spray) = image.spray.as_deref() {
            let sf = &spray.flows[flow_index];
            if sf.routed {
                spray_hops.clear();
                crate::spray::collect_pair_forward_hops(
                    &spray.fabric,
                    sf.src_slot as usize,
                    sf.dst_slot as usize,
                    &mut spray_hops,
                );
                for &(link_id, next_link) in &spray_hops {
                    let producer = image.links[link_id.0 as usize].source.0;
                    let target = next_link
                        .map_or(flow.target, |next| image.links[next.0 as usize].source)
                        .0 as usize;
                    inbound[target].insert(producer);
                }
            }
            for (step, link_id) in flow.reverse_route.iter().enumerate() {
                let producer = image.links[link_id.0 as usize].source.0;
                let target = flow
                    .reverse_route
                    .get(step + 1)
                    .map_or(flow.source, |next| image.links[next.0 as usize].source)
                    .0 as usize;
                inbound[target].insert(producer);
            }
            continue;
        }
        for (route, terminal) in [
            (flow.route.as_slice(), flow.target),
            (flow.reverse_route.as_slice(), flow.source),
        ] {
            for (step, link_id) in route.iter().enumerate() {
                let producer = image.links[link_id.0 as usize].source.0;
                let target = route
                    .get(step + 1)
                    .map_or(terminal, |next| image.links[next.0 as usize].source)
                    .0 as usize;
                inbound[target].insert(producer);
            }
        }
    }
    // Each stage notification adds its source host to the target's inbound producers.
    for (producer, target) in notify_lane_producers(image, notify) {
        inbound[target].insert(producer);
    }
    (inbound, max_controllers)
}

fn event_arena_bytes(record_slots: usize, node_count: usize) -> Result<usize, DeviceSizingError> {
    record_slots
        .checked_mul(EVENT_WORDS)
        .and_then(|words| {
            node_count
                .checked_mul(ARENA_META_WORDS)
                .and_then(|meta_words| words.checked_add(meta_words))
        })
        .and_then(|words| words.checked_mul(WORD_BYTES))
        .ok_or_else(|| sizing_error("event arena byte size overflows usize"))
}

fn checked_sum(values: &[usize], label: &str) -> Result<usize, DeviceSizingError> {
    values.iter().try_fold(0_usize, |total, value| {
        total
            .checked_add(*value)
            .ok_or_else(|| sizing_error(format!("{label} overflow usize")))
    })
}

fn checked_product(left: usize, right: usize, label: &str) -> Result<usize, DeviceSizingError> {
    left.checked_mul(right)
        .ok_or_else(|| sizing_error(format!("{label} overflows usize")))
}

fn sizing_error(message: impl Into<String>) -> DeviceSizingError {
    DeviceSizingError(message.into())
}

#[cfg(test)]
mod tests {
    use super::{
        ecn_queue_packet_bound, exact_plan_report, finite_generator_minimum_packet_size,
        horizon_queue_packet_bound, paced_single_source_queue_bound, planning_horizon_ns,
        tcp_fallback_timer_packet_bound, tcp_ledger_segment_bound, tcp_receiver_range_bound,
    };
    use crate::{DeviceEventArenaSizing, EcnRampPolicy, TcpCongestionControl, TcpGenerator};

    /// Compute and pacing tokens identify local timers. Nonempty data uses the route.
    #[test]
    fn compute_timer_tokens_and_pacing_tokens_are_not_routed() {
        let packet = |kind, size_bytes| crate::PacketDescriptor {
            id: crate::PayloadId(1),
            flow: crate::FlowId(0),
            size_bytes,
            ecn_marked: false,
            kind,
        };
        assert!(!super::initial_packet_is_routed(&packet(
            crate::PacketKind::Data,
            0
        )));
        assert!(!super::initial_packet_is_routed(&packet(
            crate::PacketKind::RocePacingTimer,
            0
        )));
        assert!(super::initial_packet_is_routed(&packet(
            crate::PacketKind::Data,
            1
        )));
    }

    #[test]
    fn each_device_plane_checks_its_byte_layout_and_the_plan_checks_the_sum() {
        let report = |words, tcp| {
            exact_plan_report(words, tcp, DeviceEventArenaSizing::default(), Vec::new())
        };
        let limit = isize::MAX as usize / size_of::<u64>();
        for index in 0..29 {
            let mut words = [1; 29];
            words[index] = limit;
            assert!(report(words[..28].try_into().unwrap(), words[28]).is_ok());
            words[index] += 1;
            assert!(
                report(words[..28].try_into().unwrap(), words[28]).is_err(),
                "plane {index}"
            );
        }
        assert!(report([limit; 28], 1).is_err());
    }

    #[test]
    fn exact_plan_report_sums_production_plane_words() {
        let mut words = [0_usize; 28];
        words[0] = 20;
        words[12] = 40;
        let report =
            exact_plan_report(words, 10, DeviceEventArenaSizing::default(), Vec::new()).unwrap();

        assert_eq!(report.planes.len(), 29);
        assert_eq!(report.planes[12].name, "outbox");
        assert_eq!(report.planes[28].name, "tcp_state");
        // The 26 empty planes each upload a physical word.
        assert_eq!(report.planes[1].words, 0);
        assert_eq!(report.planes[1].bytes, size_of::<u64>());
        assert_eq!(report.total_device_bytes, (70 + 26) * size_of::<u64>());
    }

    #[test]
    fn paced_single_source_queue_bound_pins_service_rate_contract() {
        assert_eq!(paced_single_source_queue_bound(65_536, 21, 21), 1);
        assert_eq!(paced_single_source_queue_bound(65_536, 22, 21), 1);
        assert_eq!(paced_single_source_queue_bound(65_536, 20, 21), 65_536);
    }

    #[test]
    fn window_sized_tcp_planes_cover_encoded_flight_and_recovery() {
        let mut tcp = TcpGenerator::new(1 << 20, 1_024, 64, TcpCongestionControl::reno(1_024));
        tcp.bytes_in_flight = 3_073;

        // For at most `W` round trips, `W + max(W, round_trips) + 8` stays at `2 * W + 8`.
        assert_eq!(tcp_ledger_segment_bound(tcp, 1_024, 0), 136);
        assert_eq!(tcp_ledger_segment_bound(tcp, 1_024, 64), 136);
        assert_eq!(tcp_receiver_range_bound(tcp, 1_024), 132);
        assert_eq!(tcp_ledger_segment_bound(tcp, 16, 0), 16);
        assert_eq!(tcp_ledger_segment_bound(tcp, 16, 1_000_000), 16);
        assert_eq!(tcp_receiver_range_bound(tcp, 16), 16);
    }

    /// At MSS 1,460 the 65,535-byte slow-start threshold gives a 45-segment window. The ledger
    /// needs room beyond 98 records after 45 round trips. A long enough horizon reaches the
    /// planned data capacity for the 20,000 segments and their recovery allowance.
    #[test]
    fn a_run_to_completion_horizon_sizes_the_ledger_past_the_encoded_window() {
        let tcp = TcpGenerator::new(29_200_000, 1_460, 1_460, TcpCongestionControl::reno(1_460));
        let planned_data_capacity = 20_008;

        assert_eq!(tcp_ledger_segment_bound(tcp, planned_data_capacity, 0), 98);
        assert_eq!(tcp_ledger_segment_bound(tcp, planned_data_capacity, 45), 98);
        assert_eq!(tcp_ledger_segment_bound(tcp, planned_data_capacity, 46), 99);
        // A four-second horizon admits 314,317 round trips at 12,726 ns each.
        assert_eq!(
            tcp_ledger_segment_bound(tcp, planned_data_capacity, 314_317),
            planned_data_capacity,
            "a horizon long enough to drain the flow can only be bounded by the flow itself"
        );
        // Receiver ranges deliberately keep the encoded-window form; see the doc comment.
        assert_eq!(tcp_receiver_range_bound(tcp, planned_data_capacity), 94);
    }

    /// The 262,144-flow workload encodes a 256-segment window at MSS 256. Its 1,152,000 ns
    /// horizon admits 94 cross-pod round trips at 12,246 ns each. The ledger stays at 520 records
    /// until the round-trip count exceeds 256.
    #[test]
    fn the_frontier_floor_is_unchanged_because_its_horizon_is_inside_its_window() {
        let mut reno = TcpCongestionControl::reno(256);
        let TcpCongestionControl::Reno(ref mut state) = reno else {
            unreachable!("reno constructor returns Reno")
        };
        state.ssthresh_bytes = 256 * 256;
        let tcp = TcpGenerator::new(1 << 24, 256, 64, reno);

        assert_eq!(tcp_ledger_segment_bound(tcp, 131_074, 94), 520);
        assert_eq!(tcp_ledger_segment_bound(tcp, 131_074, 256), 520);
        assert_eq!(tcp_ledger_segment_bound(tcp, 131_074, 257), 521);
    }

    #[test]
    fn the_planning_horizon_is_the_earlier_of_the_image_and_the_probe_endpoint() {
        assert_eq!(planning_horizon_ns(4_000_000_000, None), 4_000_000_000);
        assert_eq!(
            planning_horizon_ns(4_000_000_000, Some(1_152_000)),
            1_152_000
        );
        assert_eq!(
            planning_horizon_ns(1_152_000, Some(4_000_000_000)),
            1_152_000
        );
    }

    #[test]
    fn live_timer_and_horizon_queue_bounds_are_outward_and_whole_flow_capped() {
        assert_eq!(tcp_fallback_timer_packet_bound(65_536), 1);
        assert_eq!(tcp_fallback_timer_packet_bound(512), 1);
        assert_eq!(tcp_fallback_timer_packet_bound(1), 1);
        assert_eq!(tcp_fallback_timer_packet_bound(0), 0);
        assert_eq!(horizon_queue_packet_bound(100, Some(1_000), 100, 250), 16);
        assert_eq!(horizon_queue_packet_bound(10, Some(1_000), 100, 250), 10);
        assert_eq!(horizon_queue_packet_bound(100, None, 100, 250), 100);
    }

    #[test]
    fn semantic_ecn_bound_covers_cross_horizon_k32_queue_residency() {
        let per_flow_horizon = horizon_queue_packet_bound(65_536, Some(1_021), 21, 1_000);
        assert_eq!(per_flow_horizon, 100);
        assert_eq!(1 + 8 * per_flow_horizon, 801);

        let whole_flow_packets = 8 * 65_536;
        let byte_policy = EcnRampPolicy {
            capacity_bytes: 262_144,
            kmin_bytes: 262_144,
            kmax_bytes: 262_144,
            pmax_numerator: 1,
            pmax_denominator: 1,
        };
        assert_eq!(
            ecn_queue_packet_bound(whole_flow_packets, byte_policy, 256),
            1_024
        );
        assert_eq!(
            ecn_queue_packet_bound(800, byte_policy, 256),
            800,
            "the semantic bound remains capped by the aggregate finite-flow count"
        );
    }

    #[test]
    fn finite_rate_tail_is_included_in_the_byte_queue_minimum() {
        let minimum = finite_generator_minimum_packet_size(1_025, 0, 256);
        assert_eq!(minimum, 1);
        assert_eq!(finite_generator_minimum_packet_size(1_024, 0, 256), 256);
        assert_eq!(finite_generator_minimum_packet_size(1_025, 256, 256), 1);
        assert_eq!(
            ecn_queue_packet_bound(
                2_000,
                EcnRampPolicy {
                    capacity_bytes: 1_024,
                    kmin_bytes: 1_024,
                    kmax_bytes: 1_024,
                    pmax_numerator: 1,
                    pmax_denominator: 1,
                },
                minimum,
            ),
            1_024,
            "the reachable one-byte tail must control byte-capacity composition"
        );
    }

    #[test]
    fn tcp_execution_transition_bound_is_horizon_aware_and_saturating() {
        use super::tcp_execution_transition_bound;
        use crate::{
            FlowDescriptor, FlowGeneratorKind, FlowGeneratorState, FlowId, GeneratorFeedbackState,
            GeneratorStatus, LinkDescriptor, LinkId, NodeId, PayloadId, ScheduledEmission,
            SimulationImage, TcpCongestionControl, TcpGenerator,
        };

        let tcp = TcpGenerator::new(1_000, 1_000, 40, TcpCongestionControl::reno(1_000));
        let mut generator = FlowGeneratorState {
            flow: FlowId(0),
            packets_emitted: 0,
            bytes_emitted: 0,
            next_emission: ScheduledEmission {
                status: GeneratorStatus::Blocked,
                departure_time_ns: 0,
                payload: PayloadId(0),
            },
            rng_state: 0,
            feedback: GeneratorFeedbackState {
                arrivals: 0,
                outstanding_bytes: 0,
                unacknowledged_bytes: 0,
            },
            kind: FlowGeneratorKind::Tcp(tcp),
        };
        let image = SimulationImage {
            stop_time_ns: 10_000_000_000_000,
            nodes: Vec::new(),
            host_states: Vec::new(),
            switch_states: Vec::new(),
            flows: vec![FlowDescriptor {
                id: FlowId(0),
                source: NodeId(0),
                target: NodeId(1),
                priority: 0,
                feedback_priority: 0,
                dctcp: false,
                route: vec![LinkId(0)],
                reverse_route: vec![LinkId(1)],
            }],
            initial_packets: Vec::new(),
            links: vec![
                LinkDescriptor {
                    id: LinkId(0),
                    source: NodeId(0),
                    target: NodeId(1),
                    rate_bps: 100_000_000_000,
                    propagation_ns: 500,
                },
                LinkDescriptor {
                    id: LinkId(1),
                    source: NodeId(1),
                    target: NodeId(0),
                    rate_bps: 100_000_000_000,
                    propagation_ns: 500,
                },
            ],
            channels: Vec::new(),
            initial_events: Vec::new(),
            seed: 0,
            stage_joins: Vec::new(),
            seeded_all_to_alls: Vec::new(),
            stage_streams: Box::default(),
            spray: None,
        };

        // Already-estimated finite TCP packets: 2 * (1 + 8) = 18.
        let est = 18;
        assert_eq!(
            tcp_execution_transition_bound(&image, &generator, tcp, est, None, None, false),
            0
        );
        assert_eq!(
            tcp_execution_transition_bound(
                &image,
                &generator,
                tcp,
                est,
                Some(100),
                Some(100),
                false
            ),
            0
        );

        let short =
            tcp_execution_transition_bound(&image, &generator, tcp, est, Some(0), Some(40), false);
        let long =
            tcp_execution_transition_bound(&image, &generator, tcp, est, Some(0), None, false);
        let short_pfc =
            tcp_execution_transition_bound(&image, &generator, tcp, est, Some(0), Some(40), true);
        assert!(short > 0);
        assert!(long > short);
        assert!(short_pfc > short);

        // Full u64::MAX domain saturates cleanly without overflow in debug or release.
        let mut full_domain = image.clone();
        full_domain.stop_time_ns = u64::MAX;
        assert_eq!(
            tcp_execution_transition_bound(
                &full_domain,
                &generator,
                tcp,
                est,
                Some(0),
                None,
                false
            ),
            usize::MAX
        );

        // Finished or fully acknowledged TCP flows contribute zero.
        generator.next_emission.status = GeneratorStatus::Finished;
        assert_eq!(
            tcp_execution_transition_bound(&image, &generator, tcp, est, Some(0), None, false),
            0
        );
        generator.next_emission.status = GeneratorStatus::Blocked;
        let mut acked = tcp;
        acked.highest_ack = acked.total_bytes;
        assert_eq!(
            tcp_execution_transition_bound(&image, &generator, acked, est, Some(0), None, false),
            0
        );
    }

    fn periodic_generator_image() -> crate::SimulationImage {
        use std::collections::VecDeque;

        use crate::{
            ConstantGenerator, Event, EventKey, EventKind, FlowDescriptor, FlowGeneratorKind,
            FlowGeneratorState, FlowId, GeneratorFeedbackState, GeneratorStatus,
            GeneratorTermination, HostState, LinkDescriptor, LinkId, NodeDescriptor, NodeId,
            NodeKind, PacketDescriptor, PacketKind, PayloadId, RemoteChannel, ScheduledEmission,
            SimulationImage, event_phase,
        };

        let forward = LinkDescriptor {
            id: LinkId(0),
            source: NodeId(0),
            target: NodeId(1),
            rate_bps: 8_000_000_000,
            propagation_ns: 0,
        };
        let first_packet = PacketDescriptor {
            id: PayloadId(0),
            flow: FlowId(0),
            size_bytes: 2,
            ecn_marked: false,
            kind: PacketKind::Data,
        };
        SimulationImage {
            stop_time_ns: u64::MAX,
            nodes: vec![
                NodeDescriptor {
                    id: NodeId(0),
                    kind: NodeKind::Host,
                    state_slot: 0,
                },
                NodeDescriptor {
                    id: NodeId(1),
                    kind: NodeKind::Host,
                    state_slot: 1,
                },
            ],
            host_states: vec![
                HostState {
                    egress_link: LinkId(0),
                    queue: VecDeque::new(),
                    in_service: None,
                    tx_ready_pending: false,
                    generators: vec![FlowGeneratorState {
                        flow: FlowId(0),
                        packets_emitted: 0,
                        bytes_emitted: 0,
                        next_emission: ScheduledEmission {
                            status: GeneratorStatus::Scheduled,
                            departure_time_ns: 0,
                            payload: PayloadId(0),
                        },
                        rng_state: 7,
                        feedback: GeneratorFeedbackState {
                            arrivals: 0,
                            outstanding_bytes: 0,
                            unacknowledged_bytes: 0,
                        },
                        kind: FlowGeneratorKind::Constant(ConstantGenerator {
                            first_departure_ns: 0,
                            interval_ns: 1,
                            packet_size_bytes: 2,
                            termination: GeneratorTermination::Bytes(64),
                        }),
                    }],
                    stages: Vec::new(),
                    tcp_receivers: crate::TcpReceivers::new(),
                    dcqcn_receivers: None,
                    roce_receivers: None,
                    roce_selective: None,
                    swift_receivers: None,
                    pfc: None,
                    next_origin_seq: 1,
                    next_payload_seq: 1,
                    sourced_packets: 0,
                    departed_packets: 0,
                    received_packets: 0,
                },
                HostState {
                    egress_link: LinkId(1),
                    queue: VecDeque::new(),
                    in_service: None,
                    tx_ready_pending: false,
                    generators: Vec::new(),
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
            switch_states: Vec::new(),
            flows: vec![FlowDescriptor {
                id: FlowId(0),
                source: NodeId(0),
                target: NodeId(1),
                priority: 0,
                feedback_priority: 0,
                dctcp: false,
                route: vec![LinkId(0)],
                reverse_route: vec![LinkId(1)],
            }],
            initial_packets: vec![first_packet],
            links: vec![
                forward,
                LinkDescriptor {
                    id: LinkId(1),
                    source: NodeId(1),
                    target: NodeId(0),
                    rate_bps: 8_000_000_000,
                    propagation_ns: 0,
                },
            ],
            channels: vec![
                RemoteChannel::for_packet_link(forward, first_packet.size_bytes).unwrap(),
            ],
            initial_events: vec![Event {
                key: EventKey {
                    time_ns: 0,
                    phase: event_phase(EventKind::PacketArrival),
                    origin_node: NodeId(0),
                    origin_seq: 0,
                },
                target: NodeId(0),
                kind: EventKind::PacketArrival,
                payload: PayloadId(0),
            }],
            seed: 1,
            stage_joins: Vec::new(),
            seeded_all_to_alls: Vec::new(),
            stage_streams: Box::default(),
            spray: None,
        }
    }

    #[test]
    fn host_delivery_capacity_stays_with_the_packet_source_in_either_channel_order() {
        let mut image = periodic_generator_image();
        // Model the shared (link, target) key of a reverse PFC lane from another port.
        let control = crate::RemoteChannel {
            source: crate::NodeId(2),
            ..image.channels[0]
        };
        image.channels.insert(0, control);
        let capacities = |image: &crate::SimulationImage| {
            let context = super::CapacityContext::new(image, &[32], &[0], None).unwrap();
            super::derived_channel_stream_capacities(image, &context).unwrap()
        };
        assert_eq!(capacities(&image), [2, 34]);
        image.channels.reverse();
        assert_eq!(capacities(&image), [34, 2]);
    }

    #[test]
    fn shared_and_overlapping_inbound_joins_charge_one_credit_per_flow() {
        use crate::{
            CollectiveStage, ComputeStage, FlowId, StageDependencies, StagePredecessors, StageRole,
        };

        let mut image = periodic_generator_image();
        image.flows.resize(65, image.flows[0].clone());
        image.stage_joins = vec![FlowId(62), FlowId(63), FlowId(64)];
        for first in [0, 0, 1] {
            image.host_states[1].stages.push(Some(CollectiveStage {
                role: StageRole::Compute(ComputeStage {
                    compute_id: 0,
                    group_size: 1,
                    rank: 0,
                    duration_ns: 1,
                }),
                dependencies: StageDependencies {
                    local: StagePredecessors::None,
                    inbound: StagePredecessors::Join { first, count: 2 },
                    inbound_predecessor_bytes: 2,
                    inbound_bytes_received: 0,
                    local_completed: 0,
                },
                activated: false,
            }));
        }
        // Six successor entries share three credit words across the 64-flow boundary.
        let rows = 65 * super::STAGE_ROW_WORDS;
        assert_eq!(super::stage_region_words(&image).unwrap(), rows + 6 + 3);
        image.stage_joins[2] = FlowId(65);
        assert!(super::stage_region_words(&image).is_err());
    }

    #[test]
    fn maximum_packet_size_is_distinct_from_an_absent_feedback_packet() {
        let mut image = periodic_generator_image();
        image.host_states[0].generators.clear();
        image.initial_packets[0].size_bytes = u64::MAX;
        let context = super::CapacityContext::new(&image, &[1], &[0], None).unwrap();
        assert_eq!(context.minimum_packet_sizes, [[u64::MAX, 1]]);
    }

    #[test]
    fn periodic_generator_stop_count_handles_u64_max_without_overflow() {
        let mut image = periodic_generator_image();
        let full_stop = super::size_default_device_plan(&image).unwrap();
        image.stop_time_ns = 1_000;
        let finite_stop = super::size_default_device_plan(&image).unwrap();
        assert_eq!(full_stop, finite_stop);
    }
}
