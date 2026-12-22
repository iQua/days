//! Load-time validation for backend-neutral simulation images.

mod broadcast;
mod control;
mod credit;
mod dcqcn;
mod hierarchy;
mod hpcc;
mod inventory;
mod nvls;
mod pacing;
mod parked;
mod partitions;
mod pfc;
mod qp;
mod recursive;
mod selective;
mod source;
mod sp;
pub(crate) mod spray;
mod stages;
mod structure;
pub mod swift;
mod tcp;
mod trees;
mod wfq;

use pfc::reserve;

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::error::Error;
use std::fmt;

use num_bigint::BigUint;

use crate::{
    EventKind, FlowDescriptor, FlowGeneratorKind, GeneratorStatus, GeneratorTermination,
    LinkDescriptor, LinkId, NodeDescriptor, NodeId, NodeKind, PacketKind, PayloadId, SchedulerKind,
    SimulationImage, resolve_transition,
};

/// Execution target whose representational limits are checked before running.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Backend {
    Scalar,
    Cpu { workers: usize },
    Metal,
    Cuda,
}

/// Validator-derived lower bound between timer-clocked source emission opportunities.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RateSourceLookahead {
    pub source: NodeId,
    pub flow: crate::FlowId,
    pub lower_bound_ns: u64,
}

/// Reports the per-source pacing bounds consumed by validation.
pub fn rate_source_lookahead(image: &SimulationImage) -> Vec<RateSourceLookahead> {
    image
        .nodes
        .iter()
        .filter(|node| node.kind == NodeKind::Host)
        .flat_map(|owner| {
            image.host_states[owner.state_slot as usize]
                .generators
                .iter()
                .filter_map(|generator| {
                    let FlowGeneratorKind::Rate(rate) = generator.kind else {
                        return None;
                    };
                    Some(RateSourceLookahead {
                        source: owner.id,
                        flow: generator.flow,
                        lower_bound_ns: rate.pacing_interval_ns,
                    })
                })
        })
        .collect()
}

impl Backend {
    const fn is_parallel(self) -> bool {
        !matches!(self, Self::Scalar)
    }

    const fn capacity_limit(self) -> Option<u64> {
        match self {
            Self::Scalar | Self::Cpu { .. } => None,
            Self::Metal | Self::Cuda => Some(u32::MAX as u64),
        }
    }
}

impl fmt::Display for Backend {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Scalar => formatter.write_str("Scalar"),
            Self::Cpu { .. } => formatter.write_str("Cpu"),
            Self::Metal => formatter.write_str("Metal"),
            Self::Cuda => formatter.write_str("Cuda"),
        }
    }
}

/// A specific malformed, unsound, or backend-incompatible image property.
#[derive(Clone, Eq, PartialEq)]
pub struct ValidationError {
    detail: ValidationDetail,
}

#[derive(Clone, Eq, PartialEq)]
enum ValidationDetail {
    Message(String),
    Execution(Box<crate::ExecutionError>),
}

impl ValidationError {
    fn new(message: impl Into<String>) -> Self {
        Self {
            detail: ValidationDetail::Message(message.into()),
        }
    }
}

impl fmt::Display for ValidationError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.detail {
            ValidationDetail::Message(message) => formatter.write_str(message),
            ValidationDetail::Execution(error) => fmt::Display::fmt(error, formatter),
        }
    }
}

impl fmt::Debug for ValidationError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut debug = formatter.debug_struct("ValidationError");
        match &self.detail {
            ValidationDetail::Message(message) => debug.field("message", message),
            ValidationDetail::Execution(error) => debug.field("source", error),
        }
        .finish()
    }
}

impl Error for ValidationError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match &self.detail {
            ValidationDetail::Message(_) => None,
            ValidationDetail::Execution(error) => Some(error.as_ref()),
        }
    }
}

/// Per-flow counts of preloaded TCP acknowledgment arrivals.
#[derive(Clone, Copy, Default, Eq, PartialEq)]
struct PreloadedTcpAcks {
    /// Raw table count for the independent index comparison.
    total: u64,
    /// Arrivals through the inclusive stop.
    within_stop_time: u64,
    /// Distinct instants already covered by the runtime trigger allowance.
    serialized: u64,
    last_serialized_ns: u64,
}

impl PreloadedTcpAcks {
    // Each count is bounded by the length of the initial event table.
    fn observe(&mut self, time: u64, admissible: bool, serialized: impl FnOnce() -> bool) {
        self.total += 1;
        if admissible {
            self.within_stop_time += 1;
            if (self.serialized == 0 || self.last_serialized_ns != time) && serialized() {
                self.serialized += 1;
                self.last_serialized_ns = time;
            }
        }
    }

    fn extra_triggers(self, status: GeneratorStatus) -> u64 {
        // A scheduled source emission can use the same instant independently.
        if status == GeneratorStatus::Scheduled {
            self.within_stop_time
        } else {
            self.within_stop_time - self.serialized
        }
    }
}

/// No new transmission can complete on the reverse route's final link at or
/// before the first pending instant. A later completion also excludes a second
/// arrival in that slot if the link is still serving this ACK. Service and
/// sibling validation check the owner, payload and exact propagation delay.
fn serialized_tcp_ack(
    image: &SimulationImage,
    event: &crate::Event,
    flow: &FlowDescriptor,
) -> bool {
    let Some(egress) = flow.reverse_route.last().and_then(|&id| link(image, id)) else {
        return false;
    };
    tcp::serialized(
        *event,
        egress.propagation_ns,
        image.initial_events[0].key.time_ns,
        |key| {
            image
                .initial_events
                .binary_search_by_key(&key, |e| e.key)
                .ok()
                .map(|index| image.initial_events[index])
        },
    )
}

/// Generator-keyed views of the initial packet and event tables, and a flow-keyed view of the
/// generators, built once per `validate` call.
///
/// The validator asks "which initial packets, or preloaded ACK arrivals, belong to this flow?" —
/// and "how many initial timeout events carry this timer's executable identity?" — once per
/// generator at ten call sites. Answering those with a linear filter makes the whole pass
/// quadratic in the flow count, so each table is indexed once instead: a CSR grouping over
/// `initial_packets` keyed by dense flow slot, a per-flow count of preloaded TCP ACK arrivals, and
/// a count of retransmission-timeout events keyed by their `(target, payload, deadline)` identity.
/// All are built by a single forward pass over each table, so every group lists its members in
/// initial-table order and an indexed walk visits exactly the elements the filter visited, in
/// exactly the same order — the diagnostics that name the first offending element are unchanged.
///
/// Stage validation looks up a flow's generator once per flow, once per initial packet and at each
/// stage predecessor. Record the first occurrence of each dense flow in one pass to preserve scan
/// order. Only images with stage generators need these slots and the collective position index in
/// [`StageLookups`].
struct FlowIndex {
    // Shared only by the passes of this validation. Position queries are optional (PFC/DRR/ECN).
    live_payloads: OnceCell<BTreeSet<PayloadId>>,
    positions: OnceCell<HashMap<PayloadId, PacketPosition>>,
    drr_frames: OnceCell<DrrFrameBounds>,
    /// Origin of the sole RemoteArrival for a PFC or credit-return packet.
    pfc_arrival_origins: HashMap<PayloadId, control::Origin>,
    /// CSR offsets into `packet_items`; one entry per dense flow slot plus a terminator.
    packet_offsets: Vec<usize>,
    /// `initial_packets` indices grouped by flow slot, ascending inside every group.
    packet_items: Vec<usize>,
    /// `initial_packets` indices whose flow falls outside the dense flow table.
    unindexed_packets: Vec<usize>,
    /// Only flows with pending ACK arrivals need trigger bookkeeping.
    preloaded_tcp_acks: HashMap<crate::FlowId, PreloadedTcpAcks>,
    /// Retransmission-timeout event counts per `(target, payload, deadline_ns)` identity.
    ///
    /// A `BTreeMap` rather than a flow-slot vector because the query key is a timer's executable
    /// identity, not a flow: the same key is what `validate_generators` uses to reject two flows
    /// whose active timers would consume the same event.
    retransmission_timeouts: BTreeMap<(NodeId, PayloadId, u64), u64>,
    /// Smallest initial event time at or below the stop time; invariant across generators.
    first_admissible_event_time_ns: Option<u64>,
    /// The generator lookups; `None` exactly when no generator carries a stage.
    stage_lookups: Option<StageLookups>,
}

/// The generator lookups of a [`FlowIndex`] over an image with at least one stage generator.
struct StageLookups {
    /// The first generator of each dense flow slot, as `(host_states index, generators index)`.
    ///
    /// "First" is in `host_states`-then-`generators` order, the order the linear
    /// `flat_map(..).find(|generator| generator.flow == id)` it replaces visits them in, so a
    /// lookup returns the very generator the scan returned even when an invalid image lists two
    /// generators for one flow.
    generator_slots: Vec<Option<(usize, usize)>>,
    /// Generators whose flow falls outside the dense flow table, in the same order.
    unindexed_generators: Vec<(usize, usize)>,
    /// The first collective stage generator at each `(collective, phase, channel, rank, step)`
    /// position,
    /// in the same `host_states`-then-`generators` order. Empty on an image without collectives.
    collective_stages: BTreeMap<CollectivePosition, (usize, usize)>,
    /// The latency of the first channel along each host-to-host link, by `(source, target)`: the
    /// stage-notify lane candidates, which `validate_notify_lanes` pins to one per pair.
    notify_lanes: BTreeMap<(NodeId, NodeId), u64>,
    /// The initial events of each stage-notify payload, as `(kind, target, time)` in event order.
    notify_events: BTreeMap<PayloadId, Vec<(EventKind, NodeId, u64)>>,
}

/// A collective stage's position: `(collective_id, phase, channel, rank, step)`.
type CollectivePosition = (u64, crate::CollectivePhase, u32, u32, u32);

/// Returns the dense flow-table slot of `id`, exactly when `flow(image, id)` resolves.
fn dense_flow_slot(image: &SimulationImage, id: crate::FlowId) -> Option<usize> {
    let slot = usize::try_from(id.0).ok()?;
    image.flows.get(slot).filter(|flow| flow.id == id)?;
    Some(slot)
}

impl FlowIndex {
    fn build(image: &SimulationImage) -> Self {
        let flow_count = image.flows.len();
        let mut packet_offsets = vec![0_usize; flow_count + 1];
        let mut unindexed_packets = Vec::new();
        for (index, packet) in image.initial_packets.iter().enumerate() {
            match dense_flow_slot(image, packet.flow) {
                Some(slot) => packet_offsets[slot + 1] += 1,
                None => unindexed_packets.push(index),
            }
        }
        for slot in 0..flow_count {
            packet_offsets[slot + 1] += packet_offsets[slot];
        }
        let mut cursors = packet_offsets.clone();
        let mut packet_items = vec![0_usize; packet_offsets[flow_count]];
        for (index, packet) in image.initial_packets.iter().enumerate() {
            if let Some(slot) = dense_flow_slot(image, packet.flow) {
                packet_items[cursors[slot]] = index;
                cursors[slot] += 1;
            }
        }

        let mut preloaded_tcp_acks = HashMap::<_, PreloadedTcpAcks>::new();
        let mut pfc_arrival_origins = HashMap::<PayloadId, control::Origin>::new();
        let mut retransmission_timeouts = BTreeMap::new();
        let mut first_admissible_event_time_ns: Option<u64> = None;
        for event in &image.initial_events {
            let admissible = tcp::include_instant(
                &mut first_admissible_event_time_ns,
                event.key.time_ns,
                image.stop_time_ns,
            );
            if event.kind == EventKind::RetransmissionTimeout {
                // Bounded by `initial_events.len()`, so the count cannot leave `u64`.
                *retransmission_timeouts
                    .entry((event.target, event.payload, event.key.time_ns))
                    .or_insert(0) += 1;
            }
            if event.kind != EventKind::RemoteArrival {
                continue;
            }
            let Some(packet) = packet(image, event.payload) else {
                continue;
            };
            if matches!(
                packet.kind,
                PacketKind::Pfc(_) | PacketKind::CreditReturn(_)
            ) {
                pfc_arrival_origins
                    .entry(event.payload)
                    .or_default()
                    .note(event.key.origin_node);
                continue;
            }
            if !matches!(packet.kind, PacketKind::TcpAck(_)) {
                continue;
            }
            let Some(slot) = dense_flow_slot(image, packet.flow) else {
                continue;
            };
            if event.target != image.flows[slot].source {
                continue;
            }
            // All counts are bounded by initial_events.len(). Credit at most
            // one ACK per flow and instant, even in a burst of imported ACKs.
            let counts = preloaded_tcp_acks.entry(packet.flow).or_default();
            counts.observe(event.key.time_ns, admissible, || {
                serialized_tcp_ack(image, event, &image.flows[slot])
            });
        }

        // `validate_stage_tables` established that every stage table is empty or has a stage, so
        // a non-empty table is exactly a host with a stage generator, and a stageless image reads
        // no generator here.
        let stage_lookups = image
            .host_states
            .iter()
            .any(|state| !state.stages.is_empty())
            .then(|| StageLookups::build(image));

        Self {
            live_payloads: OnceCell::new(),
            positions: OnceCell::new(),
            drr_frames: OnceCell::new(),
            pfc_arrival_origins,
            packet_offsets,
            packet_items,
            unindexed_packets,
            preloaded_tcp_acks,
            retransmission_timeouts,
            first_admissible_event_time_ns,
            stage_lookups,
        }
    }

    fn live_payloads(&self, image: &SimulationImage) -> &BTreeSet<PayloadId> {
        self.live_payloads
            .get_or_init(|| crate::tcp_ledger::initial_live_payloads(image))
    }

    fn position(&self, image: &SimulationImage, id: PayloadId) -> PacketPosition {
        self.positions
            .get_or_init(|| packet_positions(image))
            .get(&id)
            .copied()
            .unwrap_or_default()
    }

    /// Whether any generator carries a stage.
    const fn has_stage_generators(&self) -> bool {
        self.stage_lookups.is_some()
    }

    /// Returns the first collective stage generator, in `host_states`-then-`generators` order, at
    /// `position`.
    ///
    /// Exactly equivalent to the `flat_map(..).find(..)` over every generator whose collective
    /// identity matches all four components: the build pass keeps the first generator it meets at
    /// each position, and it meets them in that order.
    ///
    /// Without stage lookups no generator has a collective identity, so the scan finds none.
    fn collective_stage<'a>(
        &self,
        image: &'a SimulationImage,
        position: CollectivePosition,
    ) -> Option<StagedGenerator<'a>> {
        self.stage_lookups
            .as_ref()?
            .collective_stages
            .get(&position)
            .map(|&(host, index)| staged_generator(&image.host_states[host], index))
    }

    /// Returns the first generator, in `host_states`-then-`generators` order, whose flow is `id`.
    ///
    /// Exactly equivalent to `image.host_states.iter().flat_map(staged_generators)
    /// .find(|generator| generator.flow == id)`: a dense slot records the first generator that
    /// resolves to it, and an identifier outside the dense table falls back to the same `find`
    /// over the unindexed generators, which keep their relative order.
    ///
    /// Without stage lookups it is that scan itself. Validation queries it only from stage
    /// validators, which run only when a generator has a stage; the equality gates query it on
    /// every image.
    fn generator_for_flow<'a>(
        &self,
        image: &'a SimulationImage,
        id: crate::FlowId,
    ) -> Option<StagedGenerator<'a>> {
        let Some(lookups) = &self.stage_lookups else {
            return image
                .host_states
                .iter()
                .flat_map(staged_generators)
                .find(|generator| generator.flow == id);
        };
        let at = |(host, index): (usize, usize)| staged_generator(&image.host_states[host], index);
        match dense_flow_slot(image, id) {
            Some(slot) => lookups.generator_slots[slot].map(at),
            None => lookups
                .unindexed_generators
                .iter()
                .copied()
                .map(at)
                .find(|generator| generator.flow == id),
        }
    }

    /// Whether a compute (delay-only) stage owns this flow.
    ///
    /// Without stage lookups no generator is a compute stage, so the answer is `false` without a
    /// lookup, exactly as the lookup would answer.
    fn is_compute_flow(&self, image: &SimulationImage, id: crate::FlowId) -> bool {
        self.has_stage_generators()
            && self
                .generator_for_flow(image, id)
                .is_some_and(is_compute_generator)
    }

    /// The latency of the stage-notify lane from `source` to `target`, if one is declared.
    fn notify_lane(&self, source: NodeId, target: NodeId) -> Option<u64> {
        self.stage_lookups
            .as_ref()?
            .notify_lanes
            .get(&(source, target))
            .copied()
    }

    /// How many initial events of `kind` at `target` carry the stage-notify `payload`, at `time`
    /// when given.
    fn notify_event_count(
        &self,
        payload: PayloadId,
        kind: EventKind,
        target: NodeId,
        time: Option<u64>,
    ) -> usize {
        self.stage_lookups
            .as_ref()
            .and_then(|lookups| lookups.notify_events.get(&payload))
            .map_or(0, |events| {
                events
                    .iter()
                    .filter(|(event_kind, event_target, event_time)| {
                        *event_kind == kind
                            && *event_target == target
                            && time.is_none_or(|time| *event_time == time)
                    })
                    .count()
            })
    }

    /// Whether a stage notify owns this flow: a same-server collective message, whose
    /// stage rides a constant timer generator. `false` without a lookup on a stageless image.
    fn is_notify_flow(&self, image: &SimulationImage, id: crate::FlowId) -> bool {
        self.has_stage_generators()
            && self
                .generator_for_flow(image, id)
                .is_some_and(is_notify_generator)
    }

    /// Yields the initial packets of `id`, in `initial_packets` order.
    ///
    /// Exactly equivalent to `initial_packets.iter().filter(|packet| packet.flow == id)`: a dense
    /// group holds precisely the packets whose flow resolves to that slot, and an identifier
    /// outside the dense table falls back to an equality filter over the unindexed group.
    fn packets_for_flow<'a>(
        &'a self,
        image: &'a SimulationImage,
        id: crate::FlowId,
    ) -> impl Iterator<Item = &'a crate::PacketDescriptor> + 'a {
        let (group, unindexed) = match dense_flow_slot(image, id) {
            Some(slot) => (
                &self.packet_items[self.packet_offsets[slot]..self.packet_offsets[slot + 1]],
                false,
            ),
            None => (self.unindexed_packets.as_slice(), true),
        };
        group
            .iter()
            .map(|index| &image.initial_packets[*index])
            .filter(move |packet| !unindexed || packet.flow == id)
    }

    /// Returns the preloaded TCP ACK arrival counts of `id`.
    fn preloaded_tcp_acks(&self, id: crate::FlowId) -> PreloadedTcpAcks {
        self.preloaded_tcp_acks
            .get(&id)
            .copied()
            .unwrap_or_default()
    }

    /// Returns how many initial retransmission-timeout events carry this executable identity.
    ///
    /// Exactly equivalent to counting `initial_events` with `kind == RetransmissionTimeout &&
    /// target == owner && payload == attempt && key.time_ns == deadline_ns`: the build pass keys
    /// each such event by that same quadruple and increments its bucket, and `count` is
    /// order-insensitive.
    fn retransmission_timeout_events(
        &self,
        owner: NodeId,
        attempt: PayloadId,
        deadline_ns: u64,
    ) -> u64 {
        self.retransmission_timeouts
            .get(&(owner, attempt, deadline_ns))
            .copied()
            .unwrap_or(0)
    }

    /// Returns how many initial retransmission-timeout events carry `payload` at `owner`, at any
    /// deadline: one ordered range of the same buckets.
    fn retransmission_timeout_events_with_payload(&self, owner: NodeId, payload: PayloadId) -> u64 {
        self.retransmission_timeouts
            .range((owner, payload, 0)..=(owner, payload, u64::MAX))
            .map(|(_, count)| *count)
            .sum()
    }
}

impl StageLookups {
    /// One pass over the generators in `host_states`-then-`generators` order, keeping the first
    /// generator met at each dense flow slot and at each collective position.
    fn build(image: &SimulationImage) -> Self {
        let mut generator_slots = vec![None; image.flows.len()];
        let mut unindexed_generators = Vec::new();
        let mut collective_stages = BTreeMap::new();
        for (host, state) in image.host_states.iter().enumerate() {
            for (index, generator) in staged_generators(state).enumerate() {
                match dense_flow_slot(image, generator.flow) {
                    Some(slot) => {
                        generator_slots[slot].get_or_insert((host, index));
                    }
                    None => unindexed_generators.push((host, index)),
                }
                if let Some(stage) = collective_identity(generator) {
                    collective_stages
                        .entry((
                            stage.collective_id,
                            stage.phase,
                            stage.channel,
                            stage.rank,
                            stage.step,
                        ))
                        .or_insert((host, index));
                }
            }
        }
        let is_host = |id: NodeId| {
            usize::try_from(id.0)
                .ok()
                .and_then(|slot| image.nodes.get(slot))
                .is_some_and(|node| node.id == id && node.kind == NodeKind::Host)
        };
        let mut notify_lanes = BTreeMap::new();
        for channel in &image.channels {
            let Some(link) = link(image, channel.link) else {
                continue;
            };
            if is_host(link.source)
                && is_host(link.target)
                && channel.source == link.source
                && channel.target == link.target
            {
                notify_lanes
                    .entry((link.source, link.target))
                    .or_insert(channel.min_delay_ns);
            }
        }
        let mut notify_events = BTreeMap::<PayloadId, Vec<_>>::new();
        if !notify_lanes.is_empty() {
            for event in &image.initial_events {
                if event.kind != EventKind::RetransmissionTimeout
                    && packet(image, event.payload)
                        .is_some_and(|packet| packet.kind == PacketKind::StageNotify)
                {
                    notify_events.entry(event.payload).or_default().push((
                        event.kind,
                        event.target,
                        event.key.time_ns,
                    ));
                }
            }
        }
        Self {
            generator_slots,
            unindexed_generators,
            collective_stages,
            notify_lanes,
            notify_events,
        }
    }
}

/// CSR grouping of the executable resident packets by dense flow slot, in resident-table order.
///
/// `future_work`'s PFC reservation asks "which executable residents belong to this flow?" twice
/// per `(PFC ingress, flow)` pair — an `O(ingresses x F x P)` per-flow filter with the same shape
/// as the ones `FlowIndex` removed. `FlowIndex` cannot answer it: the resident table is *derived*
/// by `executable_resident_packets`, not stored on the image, so it is grouped separately, by the
/// same construction and with the same guarantees.
struct ResidentFlowGroups {
    /// CSR offsets into `items`; one entry per dense flow slot plus a terminator.
    offsets: Vec<usize>,
    /// Resident-table indices grouped by flow slot, ascending inside every group.
    items: Vec<usize>,
    /// Resident-table indices whose flow falls outside the dense flow table.
    unindexed: Vec<usize>,
}

impl ResidentFlowGroups {
    fn build(image: &SimulationImage, residents: &[&crate::PacketDescriptor]) -> Self {
        let flow_count = image.flows.len();
        let mut offsets = vec![0_usize; flow_count + 1];
        let mut unindexed = Vec::new();
        for (index, packet) in residents.iter().enumerate() {
            match dense_flow_slot(image, packet.flow) {
                Some(slot) => offsets[slot + 1] += 1,
                None => unindexed.push(index),
            }
        }
        for slot in 0..flow_count {
            offsets[slot + 1] += offsets[slot];
        }
        let mut cursors = offsets.clone();
        let mut items = vec![0_usize; offsets[flow_count]];
        for (index, packet) in residents.iter().enumerate() {
            if let Some(slot) = dense_flow_slot(image, packet.flow) {
                items[cursors[slot]] = index;
                cursors[slot] += 1;
            }
        }
        Self {
            offsets,
            items,
            unindexed,
        }
    }

    /// Yields the residents of `id`, in resident-table order.
    ///
    /// Exactly equivalent to `residents.iter().filter(|packet| packet.flow == id)`, by the same
    /// argument as [`FlowIndex::packets_for_flow`]: a dense group holds precisely the residents
    /// whose flow resolves to that slot, and an identifier outside the dense table falls back to
    /// an equality filter over the shared unindexed group.
    fn group<'a>(
        &'a self,
        image: &SimulationImage,
        residents: &'a [&'a crate::PacketDescriptor],
        id: crate::FlowId,
    ) -> impl Iterator<Item = &'a crate::PacketDescriptor> + 'a {
        let (group, unindexed) = match dense_flow_slot(image, id) {
            Some(slot) => (
                &self.items[self.offsets[slot]..self.offsets[slot + 1]],
                false,
            ),
            None => (self.unindexed.as_slice(), true),
        };
        group
            .iter()
            .map(|index| residents[*index])
            .filter(move |packet| !unindexed || packet.flow == id)
    }
}

/// Groups initial payload sequences by their node-strided owner, in `initial_packets` order.
///
/// The owner of `PayloadId(value)` is `value % node_count` and its sequence is
/// `value / node_count`. Recovering that per node with a full packet rescan costs one scan per
/// LP; one bucketing pass answers it for every node at once, and because `initial_packets` is
/// strictly ascending in `PayloadId` each bucket is ascending in sequence — so the first bucket
/// entry meeting a predicate is the same packet the rescan would have reported first.
fn payload_sequences_by_owner(image: &SimulationImage) -> Vec<Vec<u64>> {
    let mut sequences = vec![Vec::<u64>::new(); image.nodes.len()];
    let node_count = image.nodes.len() as u64;
    if node_count == 0 {
        return sequences;
    }
    for packet in &image.initial_packets {
        sequences[(packet.id.0 % node_count) as usize].push(packet.id.0 / node_count);
    }
    sequences
}

/// Validates all scenario-dependent assumptions required by the selected backend.
pub fn validate(image: &SimulationImage, backend: Backend) -> Result<(), ValidationError> {
    validate_passes(image, backend, None)
}

/// Capture needs the same node IDs and state ownership as execution, including on
/// from-zero test images that deliberately exercise guards outside production limits.
pub(crate) fn validate_node_layout(image: &SimulationImage) -> Result<(), ValidationError> {
    validate_node_ids(image)?;
    validate_state_ownership(image)
}

/// An image validated once for the backend that will run it.
///
/// A device run used to validate its image twice: `compile` for Scalar, then the device entry for
/// the device (431 G instructions at the 1,024-GPU flagship). A `ValidatedImage` carries the
/// verdict instead: its fields are private and it hands out only shared references. A device
/// entry can reuse its own verdict until [`RunImage::take_states`] extracts the state tables.
///
/// What it accepts is exactly what the two validations together accepted. For a device backend
/// [`ValidatedImage::new`] runs the Scalar validation and then the device's own refusals, reusing
/// the Scalar passes' products: the device's capability checks, its queue capacity limit
/// (`validate_owned_service_state`) and the parallel backends' zero-delay channel check, in
/// [`validate`]'s order, so the first device error is the one the device validation reports.
/// Time capacity is a property of the image and is identical on every backend.
#[derive(Clone, Debug)]
pub struct ValidatedImage {
    image: SimulationImage,
    backend: Backend,
}

impl ValidatedImage {
    /// Validates `image` for `backend` once (for a device backend, for Scalar and the device).
    pub fn new(image: SimulationImage, backend: Backend) -> Result<Self, ValidationError> {
        match backend {
            Backend::Metal | Backend::Cuda => {
                validate_passes(&image, Backend::Scalar, Some(backend))
            }
            Backend::Scalar | Backend::Cpu { .. } => validate(&image, backend),
        }?;
        Ok(Self { image, backend })
    }

    /// The backend this image was validated for.
    pub fn backend(&self) -> Backend {
        self.backend
    }

    /// The image, giving up the validation verdict.
    pub fn into_image(self) -> SimulationImage {
        self.image
    }
}

impl std::ops::Deref for ValidatedImage {
    type Target = SimulationImage;

    fn deref(&self) -> &SimulationImage {
        &self.image
    }
}

/// The image a device run is given: borrowed, which the run validates for its backend as it always
/// has, or a [`ValidatedImage`] it takes over, which it revalidates for another backend
/// or after state extraction.
#[derive(Debug)]
pub enum RunImage<'image> {
    Borrowed(&'image SimulationImage),
    Validated(Box<ValidatedImage>),
}

impl<'image> From<&'image SimulationImage> for RunImage<'image> {
    fn from(image: &'image SimulationImage) -> Self {
        Self::Borrowed(image)
    }
}

impl From<ValidatedImage> for RunImage<'_> {
    fn from(image: ValidatedImage) -> Self {
        Self::Validated(Box::new(image))
    }
}

impl RunImage<'_> {
    /// The image to run.
    pub fn image(&self) -> &SimulationImage {
        match self {
            Self::Borrowed(image) => image,
            Self::Validated(image) => image,
        }
    }

    /// Reuses the verdict only while the image still owns its validated tables.
    pub fn validate_for(&self, backend: Backend) -> Result<(), ValidationError> {
        if let Self::Validated(image) = self {
            // Validation proves a bijection between nodes and state slots. The only mutation
            // possible is take_states, which empties both tables and leaves the nodes intact.
            if image.backend() == backend
                && image.host_states.len() + image.switch_states.len() == image.nodes.len()
            {
                return Ok(());
            }
        }
        validate(self.image(), backend)
    }

    /// The host and switch states a run's readback rebuilds into its result: a borrowed
    /// image's are cloned, as before; a validated image's are moved out, since the run consumes
    /// it, so the result does not hold a second copy beside the image. Taken once, after the
    /// run's last attempt succeeded: a validated image keeps its other tables for the decoders,
    /// which then read the input states only through what this returns.
    #[doc(hidden)]
    pub fn take_states(&mut self) -> (Vec<crate::HostState>, Vec<crate::SwitchState>) {
        match self {
            Self::Borrowed(image) => (image.host_states.clone(), image.switch_states.clone()),
            Self::Validated(image) => (
                std::mem::take(&mut image.image.host_states),
                std::mem::take(&mut image.image.switch_states),
            ),
        }
    }
}

/// [`validate`] for `backend`, then, with `device`, the device's own refusals (see
/// [`ValidatedImage`]).
fn validate_passes(
    image: &SimulationImage,
    backend: Backend,
    device: Option<Backend>,
) -> Result<(), ValidationError> {
    // Counted by tests through the phase hook; empty in production builds.
    crate::phase_marks::mark("validation_pipeline", 0);
    if matches!(backend, Backend::Cpu { workers: 0 }) {
        return Err(ValidationError::new(
            "parallel backend Cpu requires at least one worker",
        ));
    }

    validate_node_ids(image)?;
    validate_link_ids(image)?;
    validate_flow_ids(image)?;
    validate_packet_ids(image)?;
    validate_stage_tables(image)?;
    // Dense flow identifiers, strictly ascending payload identifiers and canonical stage tables
    // are established above, which is everything the flow index needs; it reads the image and
    // cannot itself reject.
    let flow_index = FlowIndex::build(image);
    validate_state_ownership(image)?;
    validate_links(image)?;
    validate_flows(image, &flow_index)?;
    if !flow_index.retransmission_timeouts.is_empty() {
        validate_timeout_owners(image, &flow_index)?;
    }
    let has_preloaded_arrivals = validate_generators(image, &flow_index)?;
    spray::validate_spray_image(image)?;
    validate_backend_capabilities(image, backend)?;
    // The image is immutable. Derive the executable residents once, in packet
    // order, and reuse the slice through the last capacity check that needs it.
    let resident_packets = executable_resident_packets(image, &flow_index);
    let derived_delays = validate_packets_and_derive_delays(image, &flow_index, &resident_packets)?;
    validate_tcp_segment_ledger(image)?;
    validate_owned_service_state(image, &flow_index, backend)?;
    let (mut out_of_band_channels, pfc_ingresses, credit_ingresses) =
        validate_pfc(image, &flow_index, &resident_packets)?;
    let lane_channels = validate_notify_lanes(image, &flow_index, &derived_delays)?;
    out_of_band_channels.extend(lane_channels.iter().copied());
    validate_channels(image, backend, &derived_delays, &out_of_band_channels)?;
    let (actions, credit_inflight) = validate_events(
        image,
        &out_of_band_channels,
        &lane_channels,
        &pfc_ingresses,
        &credit_ingresses,
    )?;
    validate_pfc_causal_consistency(image, &actions)?;
    validate_credit_conservation(&credit_ingresses, &credit_inflight)?;
    // `future_work` is a pure function of the image and was previously recomputed by
    // `validate_counters`. It is computed at its first consumer so that a rejection raised while
    // deriving it still surfaces from `validate_global_time_capacity`, exactly as before.
    let future_work = validate_global_time_capacity(image, &flow_index, &resident_packets)?;
    drop(resident_packets);
    validate_service_event_consistency(image)?;
    control::validate_order(image, &pfc_ingresses, &actions, &future_work)?;
    validate_counters(image, &future_work)?;
    validate_origin_sequences(image, &flow_index, &future_work, &actions, &credit_inflight)?;
    validate_payload_sequences(image, &flow_index, &future_work)?;
    if has_preloaded_arrivals {
        validate_preloaded_arrival_capacity(image)?;
    }
    validate_initial_payload_positions(image, &pfc_ingresses, &credit_ingresses)?;
    validate_hpcc_state(image, &flow_index)?;
    if let Some(device) = device {
        validate_backend_capabilities(image, device)?;
        validate_owned_service_state(image, &flow_index, device)?;
        validate_channels(image, device, &derived_delays, &out_of_band_channels)?;
    }
    Ok(())
}

fn validate_backend_capabilities(
    image: &SimulationImage,
    backend: Backend,
) -> Result<(), ValidationError> {
    if !matches!(backend, Backend::Metal | Backend::Cuda) {
        return Ok(());
    }
    // Metal and CUDA support DCQCN, RoCE, link and host PFC, separate feedback classes, TCP and
    // RoCE collectives, compute stages and same-server notifications. Their join counters can
    // represent up to 65,535 local predecessors per stage. Skip the scan for images without joins.
    for stage in image
        .host_states
        .iter()
        .filter(|_| !image.stage_joins.is_empty())
        .flat_map(|state| state.stages.iter().flatten())
    {
        if stage.dependencies.local.count() > 0xffff {
            return Err(ValidationError::new(format!(
                "backend {backend} counts at most 65535 local predecessors of a stage"
            )));
        }
    }
    for queue in image.switch_states.iter().flat_map(|state| &state.queues) {
        match queue.scheduler {
            SchedulerKind::Fifo
            | SchedulerKind::StaticPriority { .. }
            | SchedulerKind::DeficitRoundRobin(_)
            | SchedulerKind::WeightedRoundRobin(_) => {}
            SchedulerKind::WeightedFairQueue(_) => {
                return Err(ValidationError::new(format!(
                    "{backend} rejected this image. {}",
                    crate::device_scheduler::WFQ_DEVICE_REFUSAL
                )));
            }
        }
    }
    Ok(())
}

const fn congestion_control_mss_bytes(control: crate::TcpCongestionControl) -> u64 {
    match control {
        crate::TcpCongestionControl::Reno(state) | crate::TcpCongestionControl::Dctcp(state, _) => {
            state.mss_bytes
        }
        crate::TcpCongestionControl::Cubic(state) => state.mss_bytes,
    }
}

/// Every host's stage table has one of its two canonical shapes: empty, or one entry per generator
/// with at least one stage.
///
/// Under this rule a host's generators, each with its stage record, determine the table, which is
/// why `HostState`'s `Debug` rendering, and with it every image and result fingerprint, prints the
/// records inline and not the table.
fn validate_stage_tables(image: &SimulationImage) -> Result<(), ValidationError> {
    if let Some((slot, state)) = image
        .host_states
        .iter()
        .enumerate()
        .find(|(_, state)| !state.stages_are_canonical())
    {
        return Err(ValidationError::new(
            if state.stages.len() == state.generators.len() {
                format!(
                    "host state slot {slot} has a stage table without a stage; a host without stages \
                 has an empty table"
                )
            } else {
                format!(
                    "host state slot {slot} has {} stage table entries for {} generators; the table \
                 is empty or has one entry per generator",
                    state.stages.len(),
                    state.generators.len()
                )
            },
        ));
    }
    Ok(())
}

fn validate_node_ids(image: &SimulationImage) -> Result<(), ValidationError> {
    structure::node_ids(&image.nodes).map_err(|refusal| refusal.report(&image.nodes))
}

fn validate_link_ids(image: &SimulationImage) -> Result<(), ValidationError> {
    let mut seen = BTreeSet::new();
    let count = image.links.len() as u64;
    for (index, link) in image.links.iter().enumerate() {
        if !seen.insert(link.id) {
            return Err(ValidationError::new(format!(
                "duplicate link ID {:?} at descriptor {index}",
                link.id
            )));
        }
        if link.id.0 >= count {
            return Err(ValidationError::new(format!(
                "link ID {:?} at descriptor {index} is outside dense range 0..{count}",
                link.id
            )));
        }
        if link.id.0 != index as u64 {
            return Err(ValidationError::new(format!(
                "link ID {:?} at descriptor {index} does not match dense table index {index}",
                link.id
            )));
        }
    }
    Ok(())
}

fn validate_flow_ids(image: &SimulationImage) -> Result<(), ValidationError> {
    let mut seen = BTreeSet::new();
    let count = image.flows.len() as u64;
    for (index, flow) in image.flows.iter().enumerate() {
        if !seen.insert(flow.id) {
            return Err(ValidationError::new(format!(
                "duplicate flow ID {:?} at descriptor {index}",
                flow.id
            )));
        }
        if flow.id.0 >= count {
            return Err(ValidationError::new(format!(
                "flow ID {:?} at descriptor {index} is outside dense range 0..{count}",
                flow.id
            )));
        }
        if flow.id.0 != index as u64 {
            return Err(ValidationError::new(format!(
                "flow ID {:?} at descriptor {index} does not match dense table index {index}",
                flow.id
            )));
        }
    }
    Ok(())
}

fn validate_packet_ids(image: &SimulationImage) -> Result<(), ValidationError> {
    for (previous_index, pair) in image.initial_packets.windows(2).enumerate() {
        let previous = pair[0].id;
        let id = pair[1].id;
        if id <= previous {
            let index = previous_index + 1;
            // The preceding IDs are strictly ascending. Recover the original duplicate
            // diagnostic from this prefix only when a descriptor breaks that order.
            if previous == id
                || image.initial_packets[..previous_index]
                    .binary_search_by_key(&id, |packet| packet.id)
                    .is_ok()
            {
                return Err(ValidationError::new(format!(
                    "duplicate packet ID {id:?} at descriptor {index}"
                )));
            }
            return Err(ValidationError::new(format!(
                "packet ID {id:?} at descriptor {index} does not advance previous packet ID {previous:?}"
            )));
        }
    }
    Ok(())
}

fn validate_state_ownership(image: &SimulationImage) -> Result<(), ValidationError> {
    let mut host_owners = vec![None; image.host_states.len()];
    let mut switch_owners = vec![None; image.switch_states.len()];

    for node in &image.nodes {
        let (owners, arena_len) = match node.kind {
            NodeKind::Host => (&mut host_owners, image.host_states.len()),
            NodeKind::Switch => (&mut switch_owners, image.switch_states.len()),
        };
        let Ok(slot) = usize::try_from(node.state_slot) else {
            return Err(invalid_state_slot(node, arena_len));
        };
        let Some(owner) = owners.get_mut(slot) else {
            return Err(invalid_state_slot(node, arena_len));
        };
        if let Some(first) = owner {
            return Err(ValidationError::new(format!(
                "{:?} state slot {} is owned by both node {first:?} and node {:?}",
                node.kind, node.state_slot, node.id
            )));
        }
        *owner = Some(node.id);
    }

    if let Some(slot) = host_owners.iter().position(Option::is_none) {
        return Err(ValidationError::new(format!(
            "Host state slot {slot} has no owner node"
        )));
    }
    if let Some(slot) = switch_owners.iter().position(Option::is_none) {
        return Err(ValidationError::new(format!(
            "Switch state slot {slot} has no owner node"
        )));
    }
    Ok(())
}

fn invalid_state_slot(node: &NodeDescriptor, arena_len: usize) -> ValidationError {
    ValidationError::new(format!(
        "node {:?} has {:?} state slot {}, but the arena length is {arena_len}",
        node.id, node.kind, node.state_slot
    ))
}

fn validate_links(image: &SimulationImage) -> Result<(), ValidationError> {
    for link in &image.links {
        if node(image, link.source).is_none() {
            return Err(ValidationError::new(format!(
                "link {:?} names unknown source node {:?}",
                link.id, link.source
            )));
        }
        if node(image, link.target).is_none() {
            return Err(ValidationError::new(format!(
                "link {:?} names unknown target node {:?}",
                link.id, link.target
            )));
        }
        if link.rate_bps == 0 {
            return Err(ValidationError::new(format!(
                "link {:?} rate_bps must be positive",
                link.id
            )));
        }
    }
    Ok(())
}

fn validate_flows(image: &SimulationImage, flow_index: &FlowIndex) -> Result<(), ValidationError> {
    // Whether each host's generator table is strictly ascending by flow, checked once per host
    // at its first lookup.
    let mut ascending = BTreeMap::<u32, bool>::new();
    for flow in &image.flows {
        if flow.priority > 7 {
            return Err(ValidationError::new(format!(
                "flow {:?} priority {} is outside IEEE 802.1Q range 0..=7",
                flow.id, flow.priority
            )));
        }
        if flow.feedback_priority > 7 {
            return Err(ValidationError::new(format!(
                "flow {:?} feedback priority {} is outside IEEE 802.1Q range 0..=7",
                flow.id, flow.feedback_priority
            )));
        }
        // Only a DCQCN or RoCE receiver sends feedback that may ride its own class (a CNP, a RoCE
        // ACK or NACK). A TCP ACK rides the data class. DCTCP also needs a TCP source,
        // including for imported images that contain a descriptor without a generator.
        if (flow.feedback_priority != flow.priority || flow.dctcp)
            && !node(image, flow.source)
                .filter(|source| source.kind == NodeKind::Host)
                .and_then(|source| {
                    image
                        .host_states
                        .get(source.state_slot as usize)
                        .map(|state| (source.state_slot, state))
                })
                .is_some_and(|(slot, state)| {
                    let feedback_transport = |generator: &crate::FlowGeneratorState| {
                        if flow.dctcp {
                            return flow.feedback_priority == flow.priority
                                && matches!(generator.kind, FlowGeneratorKind::Tcp(_));
                        }
                        matches!(
                            generator.kind,
                            FlowGeneratorKind::Dcqcn(_)
                                | FlowGeneratorKind::Roce(_)
                                | FlowGeneratorKind::Swift(_)
                                | FlowGeneratorKind::Hpcc(_)
                        )
                    };
                    if *ascending
                        .entry(slot)
                        .or_insert_with(|| generators_ascend(state))
                    {
                        ascending_generator(state, flow.id).is_some_and(feedback_transport)
                    } else {
                        scan_generators(state).any(|generator| {
                            generator.flow == flow.id && feedback_transport(generator)
                        })
                    }
                })
        {
            if flow.dctcp {
                return Err(ValidationError::new(format!(
                    "flow {:?} DCTCP echo requires a TCP generator and matching priorities",
                    flow.id
                )));
            }
            return Err(ValidationError::new(format!(
                "flow {:?} feedback priority {} differs from its priority {}, which only a DCQCN or RoCE flow may do",
                flow.id, flow.feedback_priority, flow.priority
            )));
        }
        let source = node(image, flow.source).ok_or_else(|| {
            ValidationError::new(format!(
                "flow {:?} names unknown source node {:?}",
                flow.id, flow.source
            ))
        })?;
        let target = node(image, flow.target).ok_or_else(|| {
            ValidationError::new(format!(
                "flow {:?} names unknown target node {:?}",
                flow.id, flow.target
            ))
        })?;
        if source.kind != NodeKind::Host || target.kind != NodeKind::Host {
            return Err(ValidationError::new(format!(
                "flow {:?} endpoints must both be Host nodes, got {:?} and {:?}",
                flow.id, source.kind, target.kind
            )));
        }
        if flow_index.is_compute_flow(image, flow.id) {
            // A compute stage is a timer on its own host: it sends nothing and has no route.
            if flow.source != flow.target
                || !flow.route.is_empty()
                || !flow.reverse_route.is_empty()
            {
                return Err(ValidationError::new(format!(
                    "compute flow {:?} must stay on its host with empty routes",
                    flow.id
                )));
            }
            continue;
        }
        if flow_index.is_notify_flow(image, flow.id) {
            // A stage notify crosses its host pair's lane out of band: no fabric route.
            if flow.source == flow.target
                || !flow.route.is_empty()
                || !flow.reverse_route.is_empty()
            {
                return Err(ValidationError::new(format!(
                    "stage notify flow {:?} must join two hosts with empty routes",
                    flow.id
                )));
            }
            continue;
        }
        if flow.route.is_empty() {
            return Err(ValidationError::new(format!(
                "flow {:?} has an empty route",
                flow.id
            )));
        }
        validate_route(image, flow, &flow.route, flow.source, flow.target, "route")?;
        if !flow.reverse_route.is_empty() {
            validate_route(
                image,
                flow,
                &flow.reverse_route,
                flow.target,
                flow.source,
                "reverse route",
            )?;
        }
    }
    Ok(())
}

fn validate_route(
    image: &SimulationImage,
    flow: &FlowDescriptor,
    route: &[LinkId],
    start: NodeId,
    terminal: NodeId,
    label: &str,
) -> Result<(), ValidationError> {
    for (step, link_id) in route.iter().enumerate() {
        if link(image, *link_id).is_none() {
            return Err(ValidationError::new(format!(
                "flow {:?} {label} step {step} references unknown link {link_id:?}",
                flow.id,
            )));
        }
    }

    let mut expected_source = start;
    let mut visited = BTreeSet::from([physical_location(image, start)]);
    for (step, link_id) in route.iter().enumerate() {
        let link = link(image, *link_id).expect("route links were resolved before validation");
        if link.source != expected_source {
            return Err(ValidationError::new(format!(
                "flow {:?} {label} step {step} link {:?} starts at {:?}, expected {:?}",
                flow.id, link.id, link.source, expected_source,
            )));
        }
        if step > 0 {
            let interior =
                node(image, link.source).expect("link validation established every route source");
            if interior.kind != NodeKind::Switch {
                return Err(ValidationError::new(format!(
                    "flow {:?} {label} step {step} uses interior {:?} node {:?}; only Switch nodes may forward",
                    flow.id, interior.kind, interior.id,
                )));
            }
        }
        let direct_target = route_target(image, route, step, terminal)
            .expect("flow route lookup established the next link");
        let physical_target = physical_location(image, link.target);
        if step + 1 < route.len() && physical_target != physical_location(image, direct_target) {
            return Err(ValidationError::new(format!(
                "flow {:?} {label} step {step} physical link {:?} reaches {:?}, but next egress LP {:?} belongs to a different physical node",
                flow.id, link.id, link.target, direct_target,
            )));
        }
        if step + 1 == route.len() && link.target != terminal {
            return Err(ValidationError::new(format!(
                "flow {:?} {label} ends at node {:?}, expected {:?}",
                flow.id, link.target, terminal,
            )));
        }
        if !visited.insert(physical_target) {
            return Err(ValidationError::new(format!(
                "flow {:?} {label} revisits physical node {:?} at step {step}",
                flow.id, link.target,
            )));
        }
        if step + 1 < route.len() {
            let interior = node(image, direct_target)
                .expect("link validation established the direct route target");
            if interior.kind != NodeKind::Switch {
                return Err(ValidationError::new(format!(
                    "flow {:?} {label} reaches interior {:?} node {:?} at step {step}; only Switch nodes may forward",
                    flow.id, interior.kind, interior.id,
                )));
            }
        }
        expected_source = direct_target;
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum PhysicalLocation {
    Host(NodeId),
    Switch(u64),
}

fn physical_location(image: &SimulationImage, id: NodeId) -> PhysicalLocation {
    let descriptor = node(image, id).expect("link and flow validation established the node");
    match descriptor.kind {
        NodeKind::Host => PhysicalLocation::Host(id),
        NodeKind::Switch => PhysicalLocation::Switch(
            image.switch_states[descriptor.state_slot as usize].physical_switch,
        ),
    }
}

struct TransportFrames<'a> {
    image: &'a SimulationImage,
    index: &'a FlowIndex,
    cnp: BTreeSet<crate::FlowId>,
}

impl pfc::forecast::Transport for TransportFrames<'_> {
    fn tcp_limit(&self, generator: &crate::FlowGeneratorState, tcp: crate::TcpGenerator) -> u64 {
        tcp_future_data_max_frame(self.image, self.index, generator, tcp)
    }
    fn live_tcp(&self, id: crate::FlowId) -> bool {
        live_tcp_data(self.image, self.index, id)
    }
    fn can_mark(&self, id: crate::FlowId) -> bool {
        self.cnp.contains(&id)
    }
    fn resident_roce(&self, id: crate::FlowId) -> bool {
        resident_roce_data(self.image, self.index, id)
    }
    fn reply_size(&self, flow: &FlowDescriptor) -> u64 {
        roce_feedback_max_bytes(self.image, flow)
    }
}

/// The largest frame each priority can still put on each of `links`, for the PFC headroom
/// check: from the resident packets that can still cross the link and the generators whose
/// route (data) or reverse route (feedback) holds it.
///
/// One pass over the image's packets and generators serves every controlled link: a rail
/// switch monitors each ingress link at every egress queue, so a pass per monitor would cost
/// O(monitors x flows).
fn derived_pfc_max_frame_bytes(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    resident_packets: &[&crate::PacketDescriptor],
    links: &BTreeSet<LinkId>,
) -> Result<BTreeMap<LinkId, [u64; 8]>, ValidationError> {
    let mut maxima = links
        .iter()
        .map(|&link| (link, [0_u64; 8]))
        .collect::<BTreeMap<_, _>>();
    let live_dcqcn_cnp_flows = live_cnp_flows(image, flow_index, resident_packets);
    let transport = TransportFrames {
        image,
        index: flow_index,
        cnp: live_dcqcn_cnp_flows,
    };
    let mut residents = resident_packets.iter().map(|&packet| {
        let flow = flow(image, packet.flow).expect("packet validation established the flow");
        (flow, packet, flow_index.position(image, packet.id))
    });
    let mut sources = image
        .host_states
        .iter()
        .flat_map(staged_generators)
        .map(|generator| {
            let attempts = executable_generator_packets(image, flow_index, generator)?;
            let flow =
                flow(image, generator.flow).expect("generator validation established the flow");
            Ok::<_, ValidationError>((flow, generator.generator, attempts))
        });
    pfc::forecast::frames(
        &mut maxima,
        &transport,
        || residents.next(),
        || sources.next(),
    )?;
    if image.spray.is_some() {
        for flow in &image.flows {
            let mut max_data = 0_u64;
            for &link_id in &flow.route {
                if let Some(entry) = maxima.get(&link_id) {
                    max_data = max_data.max(entry[usize::from(flow.priority)]);
                }
            }
            if max_data == 0 {
                continue;
            }
            let prio = usize::from(flow.priority);
            spray::for_each_forward_link(image, flow, |link_id| {
                if let Some(entry) = maxima.get_mut(&link_id) {
                    entry[prio] = entry[prio].max(max_data);
                }
            });
        }
    }
    Ok(maxima)
}

/// Each validated monitor maps its controller, upstream LP and controlled link to one lane.
type PfcIngresses<'image> = HashMap<(NodeId, NodeId, LinkId), &'image crate::PfcIngressState>;
/// Validated credit-flow-control tables produced once for event, conservation and position checks.
#[derive(Default)]
struct CreditValidation<'image> {
    ingresses: HashMap<(NodeId, NodeId, LinkId), &'image crate::CreditIngressState>,
    egresses: BTreeMap<LinkId, crate::CreditEgressState>,
}
/// In-flight credit-unit and control-frame totals collected during `validate_events`.
#[derive(Default)]
struct CreditInFlight {
    data_units_by_link: BTreeMap<LinkId, u128>,
    return_units_by_link: BTreeMap<LinkId, u128>,
    imported_returns_by_channel: HashMap<u32, u64>,
}
/// In-flight assignments per control lane and priority, in ascending event-key order.
#[derive(Default)]
struct PendingControls {
    assignments: Vec<bool>,
    last_ns: u64,
}

type PfcActions = HashMap<(u32, u8), PendingControls>;

fn undeclared_controller(
    held: &[BTreeSet<NodeId>; 8],
    expected: Option<&[BTreeSet<NodeId>; 8]>,
) -> Option<(usize, NodeId)> {
    let mut controllers = held
        .iter()
        .enumerate()
        .flat_map(|(p, set)| set.iter().map(move |&id| (p, id)));
    pfc::undeclared(
        || controllers.next(),
        |p, id| expected.is_some_and(|sets| sets[p].contains(&id)),
    )
}

fn validate_pfc<'image>(
    image: &'image SimulationImage,
    flow_index: &FlowIndex,
    resident_packets: &[&crate::PacketDescriptor],
) -> Result<
    (
        BTreeSet<usize>,
        PfcIngresses<'image>,
        CreditValidation<'image>,
    ),
    ValidationError,
> {
    if crate::device_pfc::image_has_credit(image) {
        let (lanes, credit) = validate_credit(image, flow_index, resident_packets)?;
        return Ok((lanes, PfcIngresses::new(), credit));
    }
    // Each controlled link's frame bound, computed for every link at the first monitor.
    let mut frame_bounds: Option<BTreeMap<LinkId, [u64; 8]>> = None;
    let mut control_lanes = BTreeSet::new();
    let mut ingresses = PfcIngresses::new();
    let mut controller_monitors = BTreeSet::<(LinkId, NodeId)>::new();
    let mut controlled_priorities = BTreeSet::<(LinkId, u8)>::new();
    let mut controllers_by_link_priority = BTreeMap::<LinkId, [BTreeSet<NodeId>; 8]>::new();
    for owner in image
        .nodes
        .iter()
        .filter(|node| node.kind == NodeKind::Switch)
    {
        let state = &image.switch_states[owner.state_slot as usize];
        for (queue_index, queue) in state.queues.iter().enumerate() {
            let Some(pfc) = queue.pfc_state() else {
                continue;
            };
            for ingress in &pfc.ingresses {
                let (controlled, reverse_delay) = pfc::lane(
                    (owner.id, ingress),
                    &image.channels,
                    |id| link(image, id),
                    |id| physical_location(image, id),
                    |id| {
                        let source = node(image, id)
                            .expect("link validation established the controlled-link source");
                        match source.kind {
                            NodeKind::Host => {
                                let host = &image.host_states[source.state_slot as usize];
                                pfc::Upstream::Host(host.egress_link, host.pfc_state().is_some())
                            }
                            NodeKind::Switch => {
                                let queue = image.switch_states[source.state_slot as usize]
                                    .queues
                                    .first();
                                pfc::Upstream::Switch(
                                    queue.and_then(|q| q.egress_link),
                                    queue.is_some_and(|q| q.pfc_state().is_some()),
                                )
                            }
                        }
                    },
                    &mut |id, controller| controller_monitors.insert((id, controller)),
                    &mut |channel| control_lanes.insert(channel),
                )
                .map_err(|error| error.report(owner.id, queue_index, ingress))?;
                if !flow_index.pfc_arrival_origins.is_empty() {
                    ingresses.insert((owner.id, controlled.source, controlled.id), ingress);
                }
                if frame_bounds.is_none() {
                    // Every controlled link, bounded in one pass at the first monitor.
                    let controlled_links = image
                        .switch_states
                        .iter()
                        .flat_map(|state| &state.queues)
                        .filter_map(|queue| queue.pfc_state())
                        .flat_map(|pfc| &pfc.ingresses)
                        .map(|ingress| ingress.controlled_link)
                        .collect::<BTreeSet<_>>();
                    frame_bounds = Some(derived_pfc_max_frame_bytes(
                        image,
                        flow_index,
                        resident_packets,
                        &controlled_links,
                    )?);
                }
                let reachable_frame_bytes = frame_bounds
                    .as_ref()
                    .and_then(|bounds| bounds.get(&controlled.id))
                    .expect("every controlled link has a frame bound");

                pfc::monitor(
                    (owner.id, ingress),
                    controlled,
                    reverse_delay,
                    reachable_frame_bytes,
                    queue.queue.as_slices(),
                    |payload| {
                        let packet = packet(image, payload)
                            .expect("owned-state validation established queue payloads");
                        let flow =
                            flow(image, packet.flow).expect("packet validation established flow");
                        (
                            flow,
                            packet,
                            packet_incoming_link_at(image, packet, owner.id),
                        )
                    },
                    &mut |link, priority, controller| {
                        controlled_priorities.insert((link, priority));
                        controllers_by_link_priority.entry(link).or_default()
                            [usize::from(priority)]
                        .insert(controller);
                    },
                )
                .map_err(|error| error.report(owner.id, queue_index, ingress))?;
            }
        }
    }

    let mut missing_tags = BTreeMap::new();
    let mut monitored_sp = false;
    for owner in image
        .nodes
        .iter()
        .filter(|node| node.kind == NodeKind::Switch)
    {
        for (queue_index, queue) in image.switch_states[owner.state_slot as usize]
            .queues
            .iter()
            .enumerate()
        {
            let (Some(egress_link), Some(pfc)) = (queue.egress_link, queue.pfc_state()) else {
                continue;
            };
            monitored_sp |= matches!(queue.scheduler, SchedulerKind::StaticPriority { .. });
            if let SchedulerKind::WeightedFairQueue(wfq) = &queue.scheduler {
                if !wfq.packet_finish_times.is_empty() {
                    let switch = &image.switch_states[owner.state_slot as usize];
                    if let Some(masks) = wfq_bypassed_priorities(
                        image,
                        switch,
                        queue,
                        wfq,
                        egress_link,
                        &controlled_priorities,
                    )? {
                        missing_tags.insert(egress_link, masks);
                    }
                }
            }
            let expected = controllers_by_link_priority.get(&egress_link);
            if let Some((priority, controller)) =
                undeclared_controller(&pfc.paused_by_controller, expected)
            {
                return Err(ValidationError::new(format!(
                    "switch node {:?} queue {queue_index} PFC priority {priority} has pause state for undeclared controller {:?}",
                    owner.id, controller
                )));
            }
        }
    }

    if monitored_sp {
        validate_sp_pfc_priorities(image, flow_index)?;
    }
    if !missing_tags.is_empty() {
        // A departed packet has no descriptor. Check all historical gaps in one route
        // pass, requiring another priority of the same WFQ class on this egress.
        for flow in &image.flows {
            // Generic feedback uses the data priority on the reverse path. CNPs
            // and RoCE replies can use a separate feedback priority there.
            let data = 1u8 << flow.priority;
            spray::for_each_forward_link(image, flow, |link| {
                if let Some(masks) = missing_tags.get_mut(&link) {
                    wfq::route(masks, flow.id, data);
                }
            });
            for link in &flow.reverse_route {
                if let Some(masks) = missing_tags.get_mut(link) {
                    wfq::route(masks, flow.id, data | (1 << flow.feedback_priority));
                }
            }
        }
        for (link, masks) in missing_tags {
            if let Some(class) = masks.iter().position(|&mask| mask != 0) {
                return Err(ValidationError::new(format!(
                    "link {link:?} WFQ class {class} has no route at a bypassing priority"
                )));
            }
        }
    }

    // Host-link PFC: one scan of the host table when no host owns pause state.
    let host_pause_state = image
        .host_states
        .iter()
        .any(|state| state.pfc_state().is_some());
    for owner in image
        .nodes
        .iter()
        .filter(|node| host_pause_state && node.kind == NodeKind::Host)
    {
        let state = &image.host_states[owner.state_slot as usize];
        let Some(pfc) = state.pfc_state() else {
            continue;
        };
        if !frame_bounds
            .as_ref()
            .is_some_and(|bounds| bounds.contains_key(&state.egress_link))
        {
            return Err(ValidationError::new(format!(
                "host node {:?} owns egress PFC state, but its egress link is not PFC-controlled ({:?})",
                owner.id, state.egress_link
            )));
        }
        let expected = controllers_by_link_priority.get(&state.egress_link);
        if let Some((priority, controller)) =
            undeclared_controller(&pfc.paused_by_controller, expected)
        {
            return Err(ValidationError::new(format!(
                "host node {:?} PFC priority {priority} has pause state for undeclared controller {:?}",
                owner.id, controller
            )));
        }
        let parked = expected_pause_parked(image, state, pfc);
        if pfc.pause_parked != parked {
            return Err(ValidationError::new(format!(
                "host node {:?} PFC parked list {:?} differs from its paused, parked, restartable queue pairs {:?}",
                owner.id, pfc.pause_parked, parked
            )));
        }
    }

    validate_pfc_deadlock_scope(image, flow_index, &controlled_priorities)?;

    for packet in image
        .initial_packets
        .iter()
        .filter(|packet| matches!(packet.kind, PacketKind::Pfc(_)))
    {
        if flow_index
            .pfc_arrival_origins
            .get(&packet.id)
            .copied()
            .unwrap_or_default()
            .unique()
            .is_none()
        {
            return Err(ValidationError::new(format!(
                "initial PFC packet {:?} must own exactly one RemoteArrival event",
                packet.id
            )));
        }
    }
    Ok((control_lanes, ingresses, CreditValidation::default()))
}

fn validate_credit<'image>(
    image: &'image SimulationImage,
    flow_index: &FlowIndex,
    resident_packets: &[&crate::PacketDescriptor],
) -> Result<(BTreeSet<usize>, CreditValidation<'image>), ValidationError> {
    // Credit flow control and PFC are mutually exclusive mechanisms on an image.
    if image
        .initial_packets
        .iter()
        .any(|packet| matches!(packet.kind, PacketKind::Pfc(_)))
    {
        return Err(ValidationError::new(
            "image cannot mix PFC packets with hop-by-hop credit flow control",
        ));
    }
    for owner in &image.nodes {
        match owner.kind {
            NodeKind::Host => {
                if let Some(pfc) = image.host_states[owner.state_slot as usize].pfc.as_deref() {
                    if !credit::exclusive(
                        pfc.credit_state().copied(),
                        &pfc.paused_by_controller,
                        BTreeSet::is_empty,
                    ) {
                        return Err(ValidationError::new(format!(
                            "host node {:?} cannot mix PFC pause state with hop-by-hop credit flow control",
                            owner.id
                        )));
                    }
                }
            }
            NodeKind::Switch => {
                for (queue_index, queue) in image.switch_states[owner.state_slot as usize]
                    .queues
                    .iter()
                    .enumerate()
                {
                    if queue.pfc_state().is_some() {
                        return Err(ValidationError::new(format!(
                            "switch node {:?} queue {queue_index} cannot mix PFC state with hop-by-hop credit flow control",
                            owner.id
                        )));
                    }
                }
            }
        }
    }

    let mut control_lanes = BTreeSet::new();
    let mut ingresses = HashMap::new();
    let mut egresses = BTreeMap::<LinkId, crate::CreditEgressState>::new();
    let mut controller_monitors = BTreeSet::<(LinkId, NodeId)>::new();

    for owner in image
        .nodes
        .iter()
        .filter(|node| node.kind == NodeKind::Switch)
    {
        let state = &image.switch_states[owner.state_slot as usize];
        for (queue_index, queue) in state.queues.iter().enumerate() {
            let Some(credit) = queue.credit_state() else {
                continue;
            };
            let mut reserved = credit::Reservation::default();
            for ingress in &credit.ingresses {
                let (controlled, upstream) = credit::lane(
                    (owner.id, ingress),
                    &image.channels,
                    |id| link(image, id),
                    |id| physical_location(image, id),
                    |id, link| {
                        let source = node(image, id)
                            .expect("link validation established the controlled-link source");
                        let slot = source.state_slot as usize;
                        match source.kind {
                            NodeKind::Switch => {
                                image.switch_states[slot]
                                    .queues
                                    .iter()
                                    .find(|q| q.egress_link == Some(link))?
                                    .credit_state()?
                                    .egress
                            }
                            NodeKind::Host => {
                                let host = &image.host_states[slot];
                                if host.egress_link != link {
                                    return None;
                                }
                                host.credit_state().copied()
                            }
                        }
                    },
                    &mut |link, node| controller_monitors.insert((link, node)),
                    &mut |index| control_lanes.insert(index),
                )
                .map_err(|error| error.report(owner.id, queue_index, ingress))?;
                egresses.insert(controlled.id, upstream);
                ingresses.insert((owner.id, controlled.source, controlled.id), ingress);
                let mut waiting = queue.queue.iter();
                credit::occupancy(ingress, || {
                    let packet = packet(image, *waiting.next()?)
                        .expect("owned-state validation established queue payloads");
                    Some((
                        packet_incoming_link_at(image, packet, owner.id),
                        packet.size_bytes,
                    ))
                })
                .map_err(|error| error.report(owner.id, queue_index, ingress))?;
                reserved.include(upstream);
            }
            if !reserved.fits(&queue.drop_mark, queue.queue_capacity_packets) {
                return Err(ValidationError::new(match queue.drop_mark {
                    crate::DropMarkPolicy::TailDrop if reserved.bytes > u128::from(u64::MAX) => {
                        format!(
                            "switch node {:?} queue {queue_index} credited TailDrop byte reservation exceeds u64::MAX ({} bytes)",
                            owner.id, reserved.bytes
                        )
                    }
                    crate::DropMarkPolicy::TailDrop => format!(
                        "switch node {:?} queue {queue_index} capacity {} packets is below sum of credited input pools ({} units); credited switch queues must be lossless",
                        owner.id, queue.queue_capacity_packets, reserved.packets
                    ),
                    crate::DropMarkPolicy::EcnRamp(policy) => format!(
                        "switch node {:?} queue {queue_index} ECN byte capacity {} is below sum of credited input pools ({} bytes); credited switch queues must be lossless",
                        owner.id, policy.capacity_bytes, reserved.bytes
                    ),
                }));
            }
        }
    }

    // Verify every host and switch egress owning credit state is monitored by at least one
    // downstream ingress tracker, and pin every host's credit-parked RoCE queue-pair set.
    for owner in &image.nodes {
        match owner.kind {
            NodeKind::Host => {
                let state = &image.host_states[owner.state_slot as usize];
                let Some(pfc) = state.pfc.as_deref() else {
                    continue;
                };
                let Some(credit) = pfc.credit_state().copied() else {
                    continue;
                };
                if !egresses.contains_key(&state.egress_link) {
                    return Err(ValidationError::new(format!(
                        "host node {:?} owns credit state for egress link {:?}, which has no downstream credit ingress tracker",
                        owner.id, state.egress_link
                    )));
                }
                if !credit::valid(credit) {
                    return Err(ValidationError::new(format!(
                        "host node {:?} owns invalid egress credit state {credit:?}",
                        owner.id
                    )));
                }
                let parked = expected_pause_parked(image, state, pfc);
                if pfc.pause_parked != parked {
                    return Err(ValidationError::new(format!(
                        "host node {:?} credit parked list {:?} differs from its credit-blocked, parked, restartable queue pairs {:?}",
                        owner.id, pfc.pause_parked, parked
                    )));
                }
            }
            NodeKind::Switch => {
                for (queue_index, queue) in image.switch_states[owner.state_slot as usize]
                    .queues
                    .iter()
                    .enumerate()
                {
                    let Some(credit) = queue.credit_state() else {
                        continue;
                    };
                    if let Some(egress) = credit.egress {
                        let Some(egress_link) = queue.egress_link else {
                            return Err(ValidationError::new(format!(
                                "switch node {:?} queue {queue_index} owns egress credit state without an egress link",
                                owner.id
                            )));
                        };
                        if !egresses.contains_key(&egress_link) {
                            return Err(ValidationError::new(format!(
                                "switch node {:?} queue {queue_index} owns credit state for egress link {egress_link:?}, which has no downstream credit ingress tracker",
                                owner.id
                            )));
                        }
                        if !credit::valid(egress) {
                            return Err(ValidationError::new(format!(
                                "switch node {:?} queue {queue_index} owns invalid egress credit state {egress:?}",
                                owner.id
                            )));
                        }
                    }
                }
            }
        }
    }

    // Verify route coverage: every reachable packet traversing a credited link into a downstream
    // switch LP (or entering a credited switch LP from any link) must hit a credit ingress tracker
    // on that LP so no credit can leak and no uncredited arrival can overflow a credited queue.
    let credited_downstream_nodes: BTreeSet<NodeId> = controller_monitors
        .iter()
        .map(|&(_, downstream)| downstream)
        .collect();
    let mut reverse_route_flows = BTreeSet::<crate::FlowId>::new();
    for packet in &image.initial_packets {
        if matches!(
            packet.kind,
            PacketKind::Feedback
                | PacketKind::TcpAck(_)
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
        ) {
            reverse_route_flows.insert(packet.flow);
        }
    }
    for host in &image.host_states {
        for generator in staged_generators(host) {
            if matches!(
                generator.kind,
                FlowGeneratorKind::Tcp(_)
                    | FlowGeneratorKind::Dcqcn(_)
                    | FlowGeneratorKind::Roce(_)
                    | FlowGeneratorKind::Swift(_)
                    | FlowGeneratorKind::Hpcc(_)
            ) {
                reverse_route_flows.insert(generator.flow);
            }
        }
        for receiver in &host.tcp_receivers {
            reverse_route_flows.insert(receiver.flow);
        }
        for receiver in host.dcqcn_receivers_slice() {
            reverse_route_flows.insert(receiver.flow);
        }
        for receiver in host.roce_receivers.iter().flat_map(|rows| rows.iter()) {
            reverse_route_flows.insert(receiver.flow);
        }
        if let Some(sel) = &host.roce_selective {
            for receiver in sel.receivers.iter() {
                reverse_route_flows.insert(receiver.flow);
            }
        }
        if let Some(swift) = host.swift_receivers.as_deref() {
            for receiver in swift.receivers.iter() {
                reverse_route_flows.insert(receiver.flow);
            }
        }
    }
    for flow in &image.flows {
        let check_route = |route: &[LinkId]| -> Result<(), ValidationError> {
            if let Some((link, downstream)) = credit::uncovered(
                route,
                |id| {
                    link(image, id)
                        .expect("flow validation established route links")
                        .source
                },
                |id| egresses.contains_key(&id),
                |node| credited_downstream_nodes.contains(&node),
                |id, node| controller_monitors.contains(&(id, node)),
            ) {
                return Err(ValidationError::new(format!(
                    "flow {:?} crosses link {link:?} into switch LP {downstream:?} without a matching credit ingress tracker",
                    flow.id
                )));
            }
            Ok(())
        };
        check_route(&flow.route)?;
        if image.spray.is_some() {
            let mut missing_hop = None;
            spray::for_each_forward_hop(image, flow, |link_id, target| {
                if missing_hop.is_some() {
                    return;
                }
                if (egresses.contains_key(&link_id) || credited_downstream_nodes.contains(&target))
                    && node(image, target).is_some_and(|n| n.kind == NodeKind::Switch)
                    && !controller_monitors.contains(&(link_id, target))
                {
                    missing_hop = Some((link_id, target));
                }
            });
            if let Some((link, downstream)) = missing_hop {
                return Err(ValidationError::new(format!(
                    "flow {:?} crosses link {link:?} into switch LP {downstream:?} without a matching credit ingress tracker",
                    flow.id
                )));
            }
        }
        if reverse_route_flows.contains(&flow.id) {
            check_route(&flow.reverse_route)?;
        }
    }

    // Admission refusal 1: initial credits must be at least the largest reachable packet's units.
    let credited_links: BTreeSet<LinkId> = egresses.keys().copied().collect();
    let frame_bounds =
        derived_pfc_max_frame_bytes(image, flow_index, resident_packets, &credited_links)?;
    for (&controlled_link, &egress) in &egresses {
        let max_frame_bytes = frame_bounds
            .get(&controlled_link)
            .into_iter()
            .flatten()
            .copied()
            .max()
            .unwrap_or(0);
        if let Some(max_units) = credit::shortfall(egress, max_frame_bytes) {
            return Err(ValidationError::new(format!(
                "credited link {controlled_link:?} initial_credits {} is below largest reachable packet requirement {max_units} units ({max_frame_bytes} bytes at {} bytes/unit)",
                egress.initial_credits, egress.unit_bytes
            )));
        }
    }

    // Admission refusal 2: multi-tier credit domains must have acyclic credit dependencies
    // (up/down deadlock-free routing).
    validate_credit_deadlock_scope(image, &credited_links)?;

    for packet in image
        .initial_packets
        .iter()
        .filter(|packet| matches!(packet.kind, PacketKind::CreditReturn(_)))
    {
        if flow_index
            .pfc_arrival_origins
            .get(&packet.id)
            .copied()
            .unwrap_or_default()
            .unique()
            .is_none()
        {
            return Err(ValidationError::new(format!(
                "initial credit-return packet {:?} must own exactly one RemoteArrival event",
                packet.id
            )));
        }
    }

    Ok((
        control_lanes,
        CreditValidation {
            ingresses,
            egresses,
        },
    ))
}

fn validate_credit_deadlock_scope(
    image: &SimulationImage,
    credited: &BTreeSet<LinkId>,
) -> Result<(), ValidationError> {
    let mut edges = pfc::scope::Edges::new();
    let mut indegree = pfc::scope::Degrees::new();
    for &link in credited {
        edges.entry((link, 0)).or_default();
        indegree.entry((link, 0)).or_default();
    }
    for flow in &image.flows {
        pfc::scope::credit(&mut edges, &mut indegree, flow);
    }
    if !pfc::scope::solve(&edges, &mut indegree) {
        let cycle = indegree
            .iter()
            .filter_map(|(&(link, _), degree)| (*degree != 0).then_some(link))
            .collect::<Vec<_>>();
        return Err(ValidationError::new(format!(
            "multi-tier credit domain has cyclic credit dependency (routing is not up/down): {cycle:?}"
        )));
    }
    Ok(())
}

fn validate_credit_conservation(
    credit: &CreditValidation<'_>,
    inflight: &CreditInFlight,
) -> Result<(), ValidationError> {
    if credit.egresses.is_empty() {
        return Ok(());
    }
    let mut downstream_by_link = BTreeMap::<LinkId, u128>::new();
    for ingress in credit.ingresses.values() {
        let entry = downstream_by_link
            .entry(ingress.controlled_link)
            .or_default();
        credit::downstream(ingress, entry).map_err(|()| {
            ValidationError::new(format!(
                "credit conservation sum overflows u128 for link {:?}",
                ingress.controlled_link
            ))
        })?;
    }
    for (&controlled_link, &egress) in &credit.egresses {
        let avail = u128::from(egress.available_credits);
        let data_in_flight = inflight
            .data_units_by_link
            .get(&controlled_link)
            .copied()
            .unwrap_or(0);
        let downstream = downstream_by_link
            .get(&controlled_link)
            .copied()
            .unwrap_or(0);
        let returns_in_flight = inflight
            .return_units_by_link
            .get(&controlled_link)
            .copied()
            .unwrap_or(0);
        credit::conservation(egress, data_in_flight, downstream, returns_in_flight)
            .map_err(|error| ValidationError::new(match error {
                credit::BalanceError::Overflow => format!(
                    "credit conservation sum overflows u128 for link {controlled_link:?}"
                ),
                credit::BalanceError::Mismatch(total) => format!(
                    "credited link {controlled_link:?} violates credit conservation: available ({avail}) + in_flight_data ({data_in_flight}) + downstream_occupied_and_pending ({downstream}) + in_flight_returns ({returns_in_flight}) = {total} != initial_credits ({})",
                    egress.initial_credits
                ),
            }))?;
    }
    Ok(())
}

/// Whether `priority` (or next packet under credit flow control) is blocked at host `owner`'s egress.
fn host_roce_pacer_blocked(
    image: &SimulationImage,
    owner: NodeId,
    priority: u8,
    roce: crate::RoceGenerator,
    selective: Option<&crate::RoceSelectiveSenderState>,
) -> bool {
    node(image, owner)
        .filter(|descriptor| descriptor.kind == NodeKind::Host)
        .and_then(|descriptor| {
            image.host_states[descriptor.state_slot as usize]
                .pfc
                .as_deref()
        })
        .is_some_and(|pfc| {
            if let Some(credit) = pfc.credit_state().copied() {
                if let Some(sel) = selective {
                    let needed = crate::roce_selective::next_ordinal(&roce, sel).map_or(0, |ord| {
                        credit.packet_units(crate::roce_selective::size_of_ord(
                            roce.pacer.mtu_bytes,
                            roce.pacer.total_bytes,
                            ord,
                        ))
                    });
                    credit.available_credits < needed
                } else {
                    credit::blocked(credit, &roce)
                }
            } else if pfc.is_pfc() {
                pfc.is_paused(usize::from(priority))
            } else {
                false
            }
        })
}

/// The bytes a link can put on the wire during a PFC reaction window: one controlled-link
/// propagation plus the reverse link's 64-byte pause-frame delay, at the controlled link's rate,
/// rounded up. The first term of [`pfc_required_headroom_bytes`].
pub fn pfc_line_rate_bytes(
    controlled_rate_bps: u64,
    controlled_propagation_ns: u64,
    reverse_pause_delay_ns: u64,
) -> Result<u128, &'static str> {
    let reaction_ns = u128::from(controlled_propagation_ns)
        .checked_add(u128::from(reverse_pause_delay_ns))
        .ok_or("PFC reaction window overflows u128")?;
    let line_numerator = u128::from(controlled_rate_bps)
        .checked_mul(reaction_ns)
        .ok_or("PFC line-rate headroom product overflows u128")?;
    Ok(line_numerator
        .checked_add(8_000_000_000_u128 - 1)
        .ok_or("PFC headroom rounding overflows u128")?
        / 8_000_000_000_u128)
}

/// The headroom above XOFF that validation requires of a PFC ingress priority whose largest
/// reachable frame is `maximum_frame_bytes`: a frame already started when XOFF is crossed, the
/// line-rate bytes of the reaction window ([`pfc_line_rate_bytes`]), and one more frame.
pub fn pfc_required_headroom_bytes(
    maximum_frame_bytes: u64,
    line_rate_bytes: u128,
) -> Result<u128, &'static str> {
    if maximum_frame_bytes == 0 {
        return Ok(0);
    }
    u128::from(maximum_frame_bytes - 1)
        .checked_add(line_rate_bytes)
        .and_then(|value| value.checked_add(u128::from(maximum_frame_bytes)))
        .ok_or("PFC required headroom overflows u128")
}

/// Reconstruct each class's parked list. Include active pairs with data left whose pacers
/// parked on a PFC pause or insufficient link credits. Exclude armed, stopped and window-parked
/// pacers because a RESUME or credit return must leave them alone.
pub(crate) fn expected_pause_parked(
    image: &SimulationImage,
    state: &crate::HostState,
    pfc: &crate::HostPfcState,
) -> [BTreeSet<usize>; 8] {
    let mut expected: [BTreeSet<usize>; 8] = Default::default();
    if state.roce_selective.is_none() {
        parked::inventory(
            &state.generators,
            &state.stages,
            pfc.credit_state().copied(),
            |id| flow(image, id).map(|flow| flow.priority),
            |class| pfc.is_pfc() && pfc.is_paused(class),
            &mut |class, position| {
                expected[class].insert(position);
            },
        );
        return expected;
    }
    for (position, (generator, stage)) in state.generators_with_stages().enumerate() {
        let FlowGeneratorKind::Roce(sender) = generator.kind else {
            continue;
        };
        if stage.is_some_and(|s| !s.activated)
            || sender.pacer_armed
            || sender.window_parked
            || generator.next_emission.status != GeneratorStatus::Blocked
        {
            continue;
        }
        let Some(class) = flow(image, generator.flow).map(|f| usize::from(f.priority)) else {
            continue;
        };
        let (has_work, blocked) = match state.selective_sender(generator.flow) {
            Some(sel) => {
                let work = crate::roce_selective::has_send_work(&sender, sel);
                let blk = match pfc.credit_state().copied() {
                    Some(credit) => {
                        let needed =
                            crate::roce_selective::next_ordinal(&sender, sel).map_or(0, |ord| {
                                credit.packet_units(crate::roce_selective::size_of_ord(
                                    sender.pacer.mtu_bytes,
                                    sender.pacer.total_bytes,
                                    ord,
                                ))
                            });
                        credit.available_credits < needed
                    }
                    None => pfc.is_paused(class),
                };
                (work, blk)
            }
            None => {
                let work = sender.next_psn < sender.pacer.total_bytes
                    && sender.snd_una < sender.pacer.total_bytes;
                let blk = match pfc.credit_state().copied() {
                    Some(credit) => credit::blocked(credit, &sender),
                    None => pfc.is_paused(class),
                };
                (work, blk)
            }
        };
        if has_work && blocked {
            expected[class].insert(position);
        }
    }
    expected
}

/// Pending `PacingTimer` events at `owner` that carry `payload`, at any time: a range of the
/// `(node, payload, time)` map, so the count costs a lookup and the matching entries, and
/// validation stays linear in the pending events.
fn pending_ticks_with_payload(
    pacing_counts: &BTreeMap<(NodeId, PayloadId, u64), usize>,
    owner: NodeId,
    payload: PayloadId,
) -> usize {
    pacing_counts
        .range((owner, payload, 0)..=(owner, payload, u64::MAX))
        .map(|(_, count)| *count)
        .sum()
}

/// A Go-back-N packet boundary: a multiple of the MTU, or the total byte count.
const fn roce_boundary(psn: u64, mtu_bytes: u64, total_bytes: u64) -> bool {
    psn == total_bytes || psn.is_multiple_of(mtu_bytes) && psn < total_bytes
}

/// The invariants of one RoCE queue pair's sender (design note `qp-design.md` §7).
#[allow(clippy::too_many_arguments)]
fn validate_roce_generator(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    owner: NodeId,
    generator: StagedGenerator<'_>,
    flow: &FlowDescriptor,
    roce: crate::RoceGenerator,
    pacing_counts: &BTreeMap<(NodeId, PayloadId, u64), usize>,
) -> Result<(), ValidationError> {
    let invalid =
        |what: &str| ValidationError::new(format!("flow {:?} RoCE queue pair {what}", flow.id));
    qp::mode(&roce).map_err(invalid)?;
    roce.controller
        .config
        .validate()
        .map_err(|error| invalid(&format!("has an invalid DCQCN configuration: {error}")))?;
    dcqcn::controller_state(roce.controller).map_err(invalid)?;
    let token = roce.pacing_timer_payload;
    let owner_state = node(image, owner)
        .filter(|d| d.kind == NodeKind::Host)
        .and_then(|d| image.host_states.get(d.state_slot as usize));
    if let Some(sel) = owner_state.and_then(|s| s.selective_sender(flow.id)) {
        return selective::validate_sender(
            generator.generator,
            &roce,
            sel,
            generator.stage.is_some_and(|stage| !stage.activated),
            image.stop_time_ns,
            flow_index.first_admissible_event_time_ns,
            packet(image, token),
            |time| match time {
                Some(ns) => pacing_counts.get(&(owner, token, ns)).copied().unwrap_or(0),
                None => pending_ticks_with_payload(pacing_counts, owner, token),
            },
            || host_roce_pacer_blocked(image, owner, flow.priority, roce, Some(sel)),
            |time| match time {
                Some(ns) => flow_index.retransmission_timeout_events(owner, token, ns),
                None => flow_index.retransmission_timeout_events_with_payload(owner, token),
            },
            !flow.reverse_route.is_empty(),
            || roce_selective_receiver(image, flow),
        )
        .map_err(|error| ValidationError::new(error.message(&generator, &roce)));
    }
    qp::validate_sender(
        generator.generator,
        &roce,
        generator.stage.is_some_and(|stage| !stage.activated),
        image.stop_time_ns,
        flow_index.first_admissible_event_time_ns,
        packet(image, token),
        |time| match time {
            Some(ns) => pacing_counts.get(&(owner, token, ns)).copied().unwrap_or(0),
            None => pending_ticks_with_payload(pacing_counts, owner, token),
        },
        || host_roce_pacer_blocked(image, owner, flow.priority, roce, None),
        |time| match time {
            Some(ns) => flow_index.retransmission_timeout_events(owner, token, ns),
            None => flow_index.retransmission_timeout_events_with_payload(owner, token),
        },
        !flow.reverse_route.is_empty(),
        || roce_receiver(image, flow).copied(),
    )
    .map_err(|error| ValidationError::new(error.message(&generator, &roce)))
}

/// Every resident RoCE or Swift packet belongs to a queue pair and matches its PSN arithmetic.
fn validate_roce_packets(image: &SimulationImage) -> Result<(), ValidationError> {
    let mut swift_remote_arrival_times: Option<BTreeMap<PayloadId, u64>> = None;
    for packet in &image.initial_packets {
        match packet.kind {
            PacketKind::RoceData(_)
            | PacketKind::RoceAck(_)
            | PacketKind::RoceNack(_)
            | PacketKind::RoceSelectiveAck(_)
            | PacketKind::RoceSelectiveNack(_)
            | PacketKind::RocePacingTimer => {
                let invalid = || {
                    ValidationError::new(format!(
                        "RoCE packet {:?} of flow {:?} is inconsistent with its queue pair",
                        packet.id, packet.flow
                    ))
                };
                let flow = flow(image, packet.flow).ok_or_else(invalid)?;
                let source = node(image, flow.source).ok_or_else(invalid)?;
                let source_state = image
                    .host_states
                    .get(source.state_slot as usize)
                    .ok_or_else(invalid)?;
                let generator = ascending_generator(source_state, flow.id).ok_or_else(invalid)?;
                if let Some(sel) = source_state.selective_sender(flow.id) {
                    let peer = roce_selective_receiver(image, flow).ok_or_else(invalid)?;
                    selective::packet(packet, generator, sel, peer).map_err(|error| match error {
                        qp::PacketRefusal::Inconsistent => invalid(),
                        qp::PacketRefusal::ReplySize(size) => ValidationError::new(format!(
                            "RoCE selective reply {:?} of flow {:?} has size {}, expected receiver ack_size_bytes {}",
                            packet.id, packet.flow, packet.size_bytes, size
                        )),
                    })?;
                    continue;
                }
                if matches!(
                    packet.kind,
                    PacketKind::RoceSelectiveAck(_) | PacketKind::RoceSelectiveNack(_)
                ) {
                    return Err(invalid());
                }
                qp::packet(packet, generator, || {
                    roce_receiver(image, flow).map(|r| (r.expected_psn, r.ack_size_bytes))
                })
                .map_err(|error| match error {
                    qp::PacketRefusal::Inconsistent => invalid(),
                    qp::PacketRefusal::ReplySize(size) => ValidationError::new(format!(
                        "RoCE reply {:?} of flow {:?} has size {}, expected receiver ack_size_bytes {}",
                        packet.id, packet.flow, packet.size_bytes, size
                    )),
                })?;
            }
            PacketKind::SwiftData(_)
            | PacketKind::SwiftAck(_)
            | PacketKind::SwiftNack(_)
            | PacketKind::SwiftResourceNack(_)
            | PacketKind::SwiftPacingTimer
            | PacketKind::SwiftDrainTimer => {
                let arrival_times = swift_remote_arrival_times.get_or_insert_with(|| {
                    let mut map = BTreeMap::<PayloadId, u64>::new();
                    for event in &image.initial_events {
                        if event.kind == EventKind::RemoteArrival {
                            map.insert(event.payload, event.key.time_ns);
                        }
                    }
                    map
                });
                let invalid = || {
                    ValidationError::new(format!(
                        "Swift packet {:?} of flow {:?} is inconsistent with its queue pair",
                        packet.id, packet.flow
                    ))
                };
                let flow = flow(image, packet.flow).ok_or_else(invalid)?;
                let source = node(image, flow.source).ok_or_else(invalid)?;
                let generator = image
                    .host_states
                    .get(source.state_slot as usize)
                    .and_then(|state| ascending_generator(state, flow.id))
                    .ok_or_else(invalid)?;
                let receiver = swift_receiver(image, flow).ok_or_else(invalid)?;
                let arrival_time = arrival_times.get(&packet.id).copied();
                swift::validate_packet(
                    packet,
                    generator,
                    receiver.expected_psn,
                    receiver.ack_size_bytes,
                    arrival_time,
                )
                .map_err(|r| ValidationError::new(r.message(flow.id)))?;
            }
            _ => {}
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn validate_swift_generator(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    owner: NodeId,
    generator: StagedGenerator<'_>,
    flow: &FlowDescriptor,
    sender: crate::SwiftGenerator,
    pacing_counts: &BTreeMap<(NodeId, PayloadId, u64), usize>,
) -> Result<(), ValidationError> {
    let forward_hops = u32::try_from(flow.route.len()).map_err(|_| {
        ValidationError::new(format!(
            "flow {:?} Swift forward route length exceeds u32",
            flow.id
        ))
    })?;
    if flow.reverse_route.is_empty() {
        return Err(ValidationError::new(format!(
            "flow {:?} Swift queue pair requires a non-empty reverse route",
            flow.id
        )));
    }
    swift::validate_sender_config(&sender, forward_hops, image.stop_time_ns)
        .map_err(|r| ValidationError::new(r.message(flow.id)))?;
    swift::validate_sender_state(generator.generator, &sender, image.stop_time_ns)
        .map_err(|r| ValidationError::new(r.message(flow.id)))?;
    let token = sender.pacing_timer_payload;
    let ticks = if sender.pacer_armed {
        pacing_counts
            .get(&(owner, token, generator.next_emission.departure_time_ns))
            .copied()
            .unwrap_or(0)
    } else {
        pending_ticks_with_payload(pacing_counts, owner, token)
    };
    let rto_total = flow_index.retransmission_timeout_events_with_payload(owner, token);
    let rto_at_deadline = if sender.rto_ns > 0 && sender.snd_una < generator.bytes_emitted {
        flow_index.retransmission_timeout_events(owner, token, sender.rto_deadline_ns)
    } else {
        0
    };
    swift::validate_sender_timers(
        generator.generator,
        &sender,
        generator.stage.is_some_and(|stage| !stage.activated),
        packet(image, token),
        ticks,
        rto_total,
        rto_at_deadline,
    )
    .map_err(|r| ValidationError::new(r.message(flow.id)))?;
    if sender.pacer_armed && pending_ticks_with_payload(pacing_counts, owner, token) != ticks {
        return Err(ValidationError::new(format!(
            "flow {:?} Swift queue pair has extra PacingTimer events for token {:?}",
            flow.id, token
        )));
    }
    if sender.pause_parked {
        let host = node(image, owner)
            .and_then(|n| image.host_states.get(n.state_slot as usize))
            .ok_or_else(|| {
                ValidationError::new(format!(
                    "flow {:?} Swift queue pair owner {:?} not found",
                    flow.id, owner
                ))
            })?;
        if host.pfc.is_none() {
            return Err(ValidationError::new(format!(
                "flow {:?} Swift queue pair is pause_parked on a host without PFC or credit control",
                flow.id
            )));
        }
    }
    let receiver = swift_receiver(image, flow).ok_or_else(|| {
        ValidationError::new(format!(
            "flow {:?} Swift queue pair has no receiver state at target {:?}",
            flow.id, flow.target
        ))
    })?;
    let drain_token = receiver.drain_timer_payload;
    let drain_ticks_total = pending_ticks_with_payload(pacing_counts, flow.target, drain_token);
    let drain_ticks_at_head = if receiver.ring_len > 0 {
        let head = receiver.ring[receiver.ring_head as usize].finish_ns;
        pacing_counts
            .get(&(flow.target, drain_token, head))
            .copied()
            .unwrap_or(0)
    } else {
        0
    };
    swift::validate_receiver_state(
        &sender,
        generator.bytes_emitted,
        receiver,
        image.stop_time_ns,
        packet(image, drain_token),
        drain_ticks_total,
        drain_ticks_at_head,
    )
    .map_err(|r| ValidationError::new(r.message(flow.id)))
}

// Generic Feedback follows the reverse route in the data class. Only
// imported packets can still demand service there in that class.
fn first_generic_selection(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    flow: crate::FlowId,
) -> usize {
    let mut packets = flow_index.packets_for_flow(image, flow);
    pfc::scope::first(
        || packets.next(),
        |id| flow_index.position(image, id).first_selection,
    )
}

/// SP rows do not carry packet kind. On a split-priority flow, the writer
/// assigns the feedback class to every monitored reverse egress. No data-class
/// packet may be served there, including service already in progress at a cut.
fn validate_sp_pfc_priorities(
    image: &SimulationImage,
    flow_index: &FlowIndex,
) -> Result<(), ValidationError> {
    let mut forward = Vec::new();
    for flow in &image.flows {
        if flow.priority == flow.feedback_priority || flow.reverse_route.len() < 2 {
            continue;
        }
        // One byte per link, reused across flows. Do not rescan a route per hop.
        forward.resize(image.links.len(), false);
        if image.spray.is_some() {
            spray::for_each_forward_link(image, flow, |link| {
                forward[link.0 as usize] = true;
            });
        } else {
            sp::mark(&mut forward, &flow.route, true);
        }
        let generic_from = first_generic_selection(image, flow_index, flow.id);
        if let Some(link) = sp::ambiguous(flow, &forward, generic_from, |link| {
            let source = image.links[link.0 as usize].source;
            let slot = image.nodes[source.0 as usize].state_slot;
            let queue = image.switch_states[slot as usize].queues.first()?;
            if queue.egress_link != Some(link)
                || queue.pfc_state().is_none()
                || !matches!(queue.scheduler, SchedulerKind::StaticPriority { .. })
            {
                return None;
            }
            Some(queue.in_service.and_then(|id| packet(image, id)))
        }) {
            return Err(ValidationError::new(format!(
                "flow {:?} has ambiguous SP PFC priority on reverse egress {link:?} (data {}, feedback {})",
                flow.id, flow.priority, flow.feedback_priority
            )));
        }
        if image.spray.is_some() {
            spray::for_each_forward_link(image, flow, |link| {
                forward[link.0 as usize] = false;
            });
        } else {
            sp::mark(&mut forward, &flow.route, false);
        }
    }
    Ok(())
}

fn validate_pfc_deadlock_scope(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    controlled: &BTreeSet<(LinkId, u8)>,
) -> Result<(), ValidationError> {
    if controlled.is_empty() {
        return Ok(());
    }
    let mut edges = pfc::scope::Edges::new();
    let mut indegree = pfc::scope::Degrees::new();
    for &vertex in controlled {
        edges.insert(vertex, BTreeSet::new());
        indegree.insert(vertex, 0);
    }
    for flow in &image.flows {
        pfc::scope::declare(&mut edges, &mut indegree, flow, || {
            first_generic_selection(image, flow_index, flow.id)
        });
        if let Some(spray) = image.spray.as_deref() {
            if let Some(sf) = spray.flows.get(flow.id.0 as usize).filter(|sf| sf.routed) {
                let mut hops = Vec::new();
                if crate::spray::collect_pair_forward_hops(
                    &spray.fabric,
                    sf.src_slot as usize,
                    sf.dst_slot as usize,
                    &mut hops,
                ) {
                    for (prev, next_opt) in hops {
                        if let Some(next) = next_opt {
                            let a = (prev, flow.priority);
                            let b = (next, flow.priority);
                            if edges.contains_key(&a)
                                && edges.contains_key(&b)
                                && edges.get_mut(&a).expect("controlled source").insert(b)
                            {
                                *indegree.get_mut(&b).expect("controlled target") += 1;
                            }
                        }
                    }
                }
            }
        }
    }
    if !pfc::scope::solve(&edges, &mut indegree) {
        let cycle = indegree
            .iter()
            .filter_map(|(vertex, degree)| (*degree != 0).then_some(*vertex))
            .collect::<Vec<_>>();
        return Err(ValidationError::new(format!(
            "PFC circular pause dependency rejected by static deadlock scope: {cycle:?}"
        )));
    }
    Ok(())
}

fn validate_pfc_causal_consistency(
    image: &SimulationImage,
    actions: &PfcActions,
) -> Result<(), ValidationError> {
    for controller in image
        .nodes
        .iter()
        .filter(|node| node.kind == NodeKind::Switch)
    {
        let controller_state = &image.switch_states[controller.state_slot as usize];
        for (controller_queue_index, queue) in controller_state.queues.iter().enumerate() {
            let Some(pfc) = queue.pfc_state() else {
                continue;
            };
            for ingress in &pfc.ingresses {
                let controlled = link(image, ingress.controlled_link)
                    .expect("PFC structural validation established the controlled link");
                let upstream = node(image, controlled.source)
                    .expect("link validation established the controlled-link source");
                // The structural check established the controlled port.
                // A switch LP, like a host, owns at most one queue.
                let upstream_paused_sets = match upstream.kind {
                    NodeKind::Switch => image.switch_states[upstream.state_slot as usize]
                        .queues
                        .first()
                        .and_then(|queue| queue.pfc_state())
                        .map(|pfc| &pfc.paused_by_controller),
                    NodeKind::Host => image.host_states[upstream.state_slot as usize]
                        .pfc_state()
                        .map(|pfc| &pfc.paused_by_controller),
                }
                .expect("PFC structural validation established upstream controller state");

                let held = |priority: usize, id| upstream_paused_sets[priority].contains(&id);
                let history = |lane, priority| control::history(actions, lane, priority);
                if let Some(priority) = control::mismatch(controller.id, ingress, held, history) {
                    let upstream_paused = held(priority, controller.id);
                    let asserted = ingress.pause_asserted[priority];
                    let pending = history(ingress.control_channel_index, priority as u8)
                        .iter()
                        .map(|pause| if *pause { "pause" } else { "resume" })
                        .collect::<Vec<_>>();
                    return Err(ValidationError::new(format!(
                        "switch node {:?} queue 0 PFC causal pause-state mismatch for controlled link {:?} priority {priority} and controller {:?} queue {controller_queue_index}: upstream paused={upstream_paused}, controller asserted={asserted}, in-flight actions={pending:?}",
                        upstream.id, controlled.id, controller.id
                    )));
                }
            }
        }
    }
    Ok(())
}

fn route_target(
    image: &SimulationImage,
    route: &[LinkId],
    index: usize,
    terminal: NodeId,
) -> Option<NodeId> {
    route
        .get(index + 1)
        .and_then(|next| link(image, *next))
        .map(|next| next.source)
        .or_else(|| (index + 1 == route.len()).then_some(terminal))
}

/// A generator can precede validation of its target host's receiver table. Index the
/// first record in table order even for malformed, duplicated or unsorted flow IDs.
fn first_receiver<'a, T>(
    by_target: &mut BTreeMap<u32, HashMap<crate::FlowId, &'a T>>,
    target_slot: u32,
    records: &'a [T],
    id: crate::FlowId,
    flow_of: impl Fn(&T) -> crate::FlowId,
) -> Option<&'a T> {
    match records {
        [] => None,
        [only] => (flow_of(only) == id).then_some(only),
        _ => by_target
            .entry(target_slot)
            .or_insert_with(|| {
                let mut first = HashMap::with_capacity(records.len());
                for record in records {
                    first.entry(flow_of(record)).or_insert(record);
                }
                first
            })
            .get(&id)
            .copied(),
    }
}

/// A resident emission belongs to its flow's source. An ACK can rearm
/// last_attempt without sending, even after its packet has been delivered.
fn validate_timeout_owners(
    image: &SimulationImage,
    index: &FlowIndex,
) -> Result<(), ValidationError> {
    let mut active_tcp_by_host = BTreeMap::new();
    for &(target, payload, deadline) in index.retransmission_timeouts.keys() {
        let foreign_flow = packet(image, payload)
            .and_then(|resident| flow(image, resident.flow))
            .filter(|flow| flow.source != target);
        if let Some(flow) = foreign_flow {
            let source = node(image, flow.source).expect("flow validation established source");
            let generator =
                ascending_generator(&image.host_states[source.state_slot as usize], flow.id);
            if generator.is_some_and(|g| {
                matches!(g.kind, FlowGeneratorKind::Roce(roce) if roce.pacing_timer_payload == payload)
                    || matches!(g.kind, FlowGeneratorKind::Swift(swift) if swift.pacing_timer_payload == payload)
                    || matches!(g.kind, FlowGeneratorKind::Hpcc(hpcc) if hpcc.pacing_timer_payload == payload)
                    || pending_emission_payload(g) == Some(payload)
            }) {
                return Err(foreign_timeout_token(payload, flow.id, flow.source, target));
            }
        }

        let Some(allocator) = payload.0.checked_rem(image.nodes.len() as u64).map(NodeId) else {
            continue;
        };
        if allocator == target {
            continue;
        }
        let owner = &image.nodes[allocator.0 as usize];
        if owner.kind != NodeKind::Host {
            continue;
        }
        // Only a timeout stored away from its allocating host needs this index. Build each
        // such host once, including when a checkpoint contains many harmless stale attempts.
        let (active, rearm) = active_tcp_by_host.entry(allocator).or_insert_with(|| {
            let mut active = HashMap::new();
            let mut rearm = HashMap::new();
            for g in &image.host_states[owner.state_slot as usize].generators {
                let FlowGeneratorKind::Tcp(tcp) = &g.kind else {
                    continue;
                };
                let Some(timer) = tcp.active_timer else {
                    continue;
                };
                active.insert((timer.attempt, timer.deadline_ns), g.flow);
                // With one byte left in flight, any advancing ACK retires
                // the attempt. A new send or retransmit gets a fresh ID.
                if tcp.bytes_in_flight > 1 {
                    rearm.insert(tcp.last_attempt, g.flow);
                }
            }
            (active, rearm)
        });
        if let Some(&flow) = active.get(&(payload, deadline)) {
            return Err(foreign_timeout_token(payload, flow, allocator, target));
        }
        // An advancing ACK uses a bounded RTT estimate. Accept imported timeouts outside the
        // interval in which rearming this attempt could claim them.
        let Some(&flow) = rearm.get(&payload) else {
            continue;
        };
        if index
            .first_admissible_event_time_ns
            .is_some_and(|first| deadline.saturating_sub(first) >= crate::tcp::MIN_RTO_NS)
            && deadline.saturating_sub(image.stop_time_ns) <= crate::tcp::MAX_RTO_NS
        {
            return Err(ValidationError::new(format!(
                "foreign timeout overlaps a possible TCP rearm for flow {flow:?}, payload {payload:?}"
            )));
        }
    }
    Ok(())
}

/// Returns whether any PacketArrival lacks a generator. Check its capacity later,
/// in the original refusal order, without rebuilding the owner set for generated traffic.
fn validate_generators(
    image: &SimulationImage,
    flow_index: &FlowIndex,
) -> Result<bool, ValidationError> {
    let mut arrival_counts = BTreeMap::<(NodeId, PayloadId, u64), usize>::new();
    let mut pacing_counts = BTreeMap::<(NodeId, PayloadId, u64), usize>::new();
    let mut claimed_ticks = 0;
    for event in image
        .initial_events
        .iter()
        .filter(|event| event.kind == EventKind::PacketArrival)
    {
        *arrival_counts
            .entry((event.target, event.payload, event.key.time_ns))
            .or_default() += 1;
    }
    for event in image
        .initial_events
        .iter()
        .filter(|event| event.kind == EventKind::PacingTimer)
    {
        *pacing_counts
            .entry((event.target, event.payload, event.key.time_ns))
            .or_default() += 1;
    }
    // Each flow's one generator (a second is refused below): its owner, emission status, payload
    // and time, and transport. The receiver checks read the transport here rather than rescanning
    // every host's generators per receiver.
    let mut owners = BTreeMap::<
        crate::FlowId,
        (NodeId, GeneratorStatus, PayloadId, u64, GeneratorTransport),
    >::new();
    let mut receiver_owners = BTreeMap::<crate::FlowId, NodeId>::new();
    let mut dcqcn_receiver_owners = BTreeMap::<crate::FlowId, NodeId>::new();
    let mut roce_receiver_owners = BTreeMap::<crate::FlowId, NodeId>::new();
    let mut roce_selective_sender_owners = BTreeMap::<crate::FlowId, NodeId>::new();
    let mut roce_selective_receiver_owners = BTreeMap::<crate::FlowId, NodeId>::new();
    let mut swift_receiver_owners = BTreeMap::<crate::FlowId, NodeId>::new();
    let mut tcp_receivers = BTreeMap::new();
    let mut dcqcn_receivers = BTreeMap::new();
    let mut collective_positions = BTreeMap::<CollectivePosition, crate::FlowId>::new();
    let mut tcp_attempt_owners = BTreeMap::new();
    let mut compute_positions = BTreeMap::<(u64, u32), crate::FlowId>::new();
    for owner in image
        .nodes
        .iter()
        .filter(|node| node.kind == NodeKind::Host)
    {
        let state = &image.host_states[owner.state_slot as usize];
        let mut previous_receiver = None;
        for receiver in &state.tcp_receivers {
            if previous_receiver.is_some_and(|flow| flow >= receiver.flow) {
                return Err(ValidationError::new(format!(
                    "host node {:?} has duplicate receiver state or non-increasing TCP receiver flow {:?}",
                    owner.id, receiver.flow
                )));
            }
            previous_receiver = Some(receiver.flow);
            let receiver_flow = flow(image, receiver.flow).ok_or_else(|| {
                ValidationError::new(format!(
                    "host node {:?} TCP receiver references unknown flow {:?}",
                    owner.id, receiver.flow
                ))
            })?;
            if receiver_flow.target != owner.id {
                return Err(ValidationError::new(format!(
                    "host node {:?} owns TCP receiver for flow {:?}, but the flow target is {:?}",
                    owner.id, receiver.flow, receiver_flow.target
                )));
            }
            if receiver.ack_size_bytes == 0 {
                return Err(ValidationError::new(format!(
                    "flow {:?} TCP receiver ACK size must be positive",
                    receiver.flow
                )));
            }
            if receiver_owners.insert(receiver.flow, owner.id).is_some() {
                return Err(ValidationError::new(format!(
                    "flow {:?} has duplicate receiver state",
                    receiver.flow
                )));
            }
        }
        if let Some(receivers) = &state.dcqcn_receivers {
            if receivers.is_empty() {
                return Err(ValidationError::new(format!(
                    "host node {:?} holds an empty DCQCN receiver table; a host without DCQCN receivers holds none",
                    owner.id
                )));
            }
        }
        let mut previous_dcqcn_receiver = None;
        for receiver in state.dcqcn_receivers_slice() {
            if previous_dcqcn_receiver.is_some_and(|flow| flow >= receiver.flow) {
                return Err(ValidationError::new(format!(
                    "host node {:?} has duplicate or non-increasing DCQCN receiver flow {:?}",
                    owner.id, receiver.flow
                )));
            }
            previous_dcqcn_receiver = Some(receiver.flow);
            let receiver_flow = flow(image, receiver.flow).ok_or_else(|| {
                ValidationError::new(format!(
                    "host node {:?} DCQCN receiver references unknown flow {:?}",
                    owner.id, receiver.flow
                ))
            })?;
            if receiver.cnp_size_bytes != 64 {
                return Err(ValidationError::new(format!(
                    "flow {:?} DCQCN receiver requires a 64-byte CNP",
                    receiver.flow
                )));
            }
            if receiver_flow.target != owner.id
                || dcqcn_receiver_owners
                    .insert(receiver.flow, owner.id)
                    .is_some()
            {
                return Err(ValidationError::new(format!(
                    "host node {:?} owns inconsistent DCQCN receiver state for flow {:?}",
                    owner.id, receiver.flow
                )));
            }
        }
        if let Some(receivers) = &state.roce_receivers {
            if receivers.is_empty() {
                return Err(ValidationError::new(format!(
                    "host node {:?} holds an empty RoCE receiver table; a host without RoCE receivers holds none",
                    owner.id
                )));
            }
            let mut previous_roce_receiver = None;
            for receiver in receivers.iter() {
                let receiver_flow = receiver.flow;
                if previous_roce_receiver.is_some_and(|flow| flow >= receiver_flow) {
                    return Err(ValidationError::new(format!(
                        "host node {:?} has duplicate or non-increasing RoCE receiver flow {receiver_flow:?}",
                        owner.id
                    )));
                }
                previous_roce_receiver = Some(receiver_flow);
                let target = flow(image, receiver_flow).map(|flow| flow.target);
                if target != Some(owner.id)
                    || roce_receiver_owners
                        .insert(receiver_flow, owner.id)
                        .is_some()
                {
                    return Err(ValidationError::new(format!(
                        "host node {:?} owns inconsistent RoCE receiver state for flow {receiver_flow:?}",
                        owner.id
                    )));
                }
            }
        }
        if let Some(selective) = &state.roce_selective {
            if selective.senders.is_empty() && selective.receivers.is_empty() {
                return Err(ValidationError::new(format!(
                    "host node {:?} holds an empty selective RoCE table; a host without selective RoCE state holds none",
                    owner.id
                )));
            }
            let mut previous_sender = None;
            for sender in selective.senders.iter() {
                let sender_flow = sender.flow;
                if previous_sender.is_some_and(|f| f >= sender_flow) {
                    return Err(ValidationError::new(format!(
                        "host node {:?} has duplicate or non-increasing selective RoCE sender flow {sender_flow:?}",
                        owner.id
                    )));
                }
                previous_sender = Some(sender_flow);
                let source = flow(image, sender_flow).map(|f| f.source);
                if source != Some(owner.id)
                    || roce_selective_sender_owners
                        .insert(sender_flow, owner.id)
                        .is_some()
                {
                    return Err(ValidationError::new(format!(
                        "host node {:?} owns inconsistent selective RoCE sender state for flow {sender_flow:?}",
                        owner.id
                    )));
                }
            }
            let mut previous_receiver = None;
            for receiver in selective.receivers.iter() {
                let receiver_flow = receiver.flow;
                if previous_receiver.is_some_and(|f| f >= receiver_flow) {
                    return Err(ValidationError::new(format!(
                        "host node {:?} has duplicate or non-increasing selective RoCE receiver flow {receiver_flow:?}",
                        owner.id
                    )));
                }
                previous_receiver = Some(receiver_flow);
                let target = flow(image, receiver_flow).map(|f| f.target);
                if target != Some(owner.id)
                    || roce_receiver_owners.contains_key(&receiver_flow)
                    || roce_selective_receiver_owners
                        .insert(receiver_flow, owner.id)
                        .is_some()
                {
                    return Err(ValidationError::new(format!(
                        "host node {:?} owns inconsistent selective RoCE receiver state for flow {receiver_flow:?}",
                        owner.id
                    )));
                }
            }
        }
        if let Some(swift) = &state.swift_receivers {
            if swift.receivers.is_empty() {
                return Err(ValidationError::new(format!(
                    "host node {:?} holds an empty Swift receiver table; a host without Swift receivers holds none",
                    owner.id
                )));
            }
            let mut previous_swift_receiver = None;
            for receiver in swift.receivers.iter() {
                let receiver_flow = receiver.flow;
                if previous_swift_receiver.is_some_and(|flow| flow >= receiver_flow) {
                    return Err(ValidationError::new(format!(
                        "host node {:?} has duplicate or non-increasing Swift receiver flow {receiver_flow:?}",
                        owner.id
                    )));
                }
                previous_swift_receiver = Some(receiver_flow);
                let target = flow(image, receiver_flow).map(|flow| flow.target);
                if target != Some(owner.id)
                    || roce_receiver_owners.contains_key(&receiver_flow)
                    || roce_selective_receiver_owners.contains_key(&receiver_flow)
                    || swift_receiver_owners
                        .insert(receiver_flow, owner.id)
                        .is_some()
                {
                    return Err(ValidationError::new(format!(
                        "host node {:?} owns inconsistent Swift receiver state for flow {receiver_flow:?}",
                        owner.id
                    )));
                }
                claimed_ticks += usize::from(receiver.drain_armed);
            }
        }
        let mut previous = None;
        for (index, generator) in staged_generators(state).enumerate() {
            if previous.is_some_and(|flow| flow >= generator.flow) {
                return Err(ValidationError::new(format!(
                    "host node {:?} generator {index} flow {:?} does not advance previous flow {:?}",
                    owner.id,
                    generator.flow,
                    previous.expect("checked Some")
                )));
            }
            previous = Some(generator.flow);
            let flow = flow(image, generator.flow).ok_or_else(|| {
                ValidationError::new(format!(
                    "host node {:?} generator {index} references unknown flow {:?}",
                    owner.id, generator.flow
                ))
            })?;
            if flow.source != owner.id {
                return Err(ValidationError::new(format!(
                    "host node {:?} owns generator for flow {:?}, but the flow source is {:?}",
                    owner.id, flow.id, flow.source
                )));
            }
            if let Some((first, ..)) = owners.insert(
                flow.id,
                (
                    owner.id,
                    generator.next_emission.status,
                    generator.next_emission.payload,
                    generator.next_emission.departure_time_ns,
                    GeneratorTransport::of(generator.kind),
                ),
            ) {
                return Err(ValidationError::new(format!(
                    "flow {:?} generator is owned by both node {first:?} and node {:?}",
                    flow.id, owner.id
                )));
            }

            if let Some(stage) = generator.stage {
                validate_collective_stage(
                    image,
                    flow_index,
                    state,
                    flow,
                    generator,
                    *stage,
                    &pacing_counts,
                    &mut collective_positions,
                    &mut compute_positions,
                )?;
                if is_compute_generator(generator) || is_notify_generator(generator) {
                    // `validate_compute_stage` and `validate_notify_timer` own every invariant of
                    // a timer-only stage.
                    claimed_ticks +=
                        usize::from(generator.next_emission.status == GeneratorStatus::Scheduled);
                    continue;
                }
            }

            if let FlowGeneratorKind::Tcp(tcp) = generator.kind {
                if tcp.total_bytes == 0 || tcp.mss_bytes == 0 || tcp.ack_size_bytes == 0 {
                    return Err(ValidationError::new(format!(
                        "flow {:?} TCP total_bytes, mss_bytes, and ack_size_bytes must be positive",
                        flow.id
                    )));
                }
                if tcp.rto_ns == 0 || tcp.active_timer.is_some_and(|timer| timer.rto_ns == 0) {
                    return Err(ValidationError::new(format!(
                        "flow {:?} TCP retransmission timeout must be positive",
                        flow.id
                    )));
                }
                if !tcp::dctcp(&tcp, flow.dctcp) {
                    return Err(ValidationError::new(format!(
                        "flow {:?} has mismatched DCTCP endpoints or an invalid DCTCP observation window",
                        flow.id
                    )));
                }
                let control_mss_bytes = congestion_control_mss_bytes(tcp.control);
                if tcp.mss_bytes != control_mss_bytes {
                    return Err(ValidationError::new(format!(
                        "flow {:?} TCP generator MSS {} does not match {} controller MSS {}",
                        flow.id,
                        tcp.mss_bytes,
                        tcp.control.label(),
                        control_mss_bytes
                    )));
                }
                let remaining = remaining_generator_packets(generator)?;
                if !tcp::consistent(&tcp, &generator.feedback) {
                    return Err(ValidationError::new(format!(
                        "flow {:?} TCP acknowledgment, flight, and feedback byte state is inconsistent",
                        flow.id
                    )));
                }
                // Partial-ACK recovery may request a retransmission at the new cumulative ACK.
                // Keeping both recovery bounds inside the sent prefix guarantees that the
                // normalized ledger below contains that sequence whenever it is referenced.
                if tcp.control.phase() == crate::TcpPhase::FastRecovery
                    && (tcp.recovery_high_sequence > tcp.next_sequence
                        || tcp.control.recovery_high_sequence() > tcp.next_sequence)
                {
                    return Err(ValidationError::new(format!(
                        "flow {:?} TCP recovery can retransmit beyond next sequence {}",
                        flow.id, tcp.next_sequence
                    )));
                }
                // The fixed-point profile bounds both device intermediates and
                // the W_est + 1 controller tag in the existing generator row.
                if let crate::TcpCongestionControl::Cubic(c) = tcp.control {
                    use crate::tcp::{CUBIC_MAX_WINDOW_SCALED as MAX, CUBIC_WINDOW_SCALE as S};
                    if !(S..=MAX).contains(&c.cwnd_scaled)
                        || c.ssthresh_scaled > MAX
                        || c.w_est_scaled > MAX
                        || c.w_max_scaled > MAX
                        || c.w_last_max_scaled > MAX
                    {
                        return Err(ValidationError::new(format!(
                            "flow {:?} CUBIC window outside the fixed-point domain",
                            flow.id
                        )));
                    }
                }
                match generator.next_emission.status {
                    GeneratorStatus::Scheduled if remaining == 0 => {
                        return Err(ValidationError::new(format!(
                            "flow {:?} has a scheduled emission after its TCP generator finished",
                            flow.id
                        )));
                    }
                    GeneratorStatus::Scheduled if tcp.active_timer.is_some() => {
                        return Err(ValidationError::new(format!(
                            "flow {:?} TCP generator is Scheduled with an active retransmission timer",
                            flow.id
                        )));
                    }
                    GeneratorStatus::Finished
                        if remaining != 0
                            || tcp.highest_ack != tcp.total_bytes
                            || tcp.bytes_in_flight != 0 =>
                    {
                        return Err(ValidationError::new(format!(
                            "flow {:?} TCP generator is Finished before all bytes are acknowledged",
                            flow.id
                        )));
                    }
                    GeneratorStatus::Finished if tcp.active_timer.is_some() => {
                        return Err(ValidationError::new(format!(
                            "flow {:?} TCP generator is Finished with an active retransmission timer",
                            flow.id
                        )));
                    }
                    GeneratorStatus::Stopped => {
                        return Err(ValidationError::new(format!(
                            "flow {:?} TCP generator cannot use the open-loop Stopped state",
                            flow.id
                        )));
                    }
                    GeneratorStatus::Blocked
                        if generator.stage.is_some_and(|stage| !stage.activated) =>
                    {
                        tcp::unreleased(generator.generator, &tcp, flow_index.preloaded_tcp_acks(flow.id))
                            .map_err(|error| match error {
                                tcp::StageRefusal::SendingState => ValidationError::new(format!(
                                    "flow {:?} TCP collective stage is dependency-blocked after sending state changed", flow.id
                                )),
                                tcp::StageRefusal::PendingAck => ValidationError::new(format!(
                                    "flow {:?} unreleased TCP stage has a pending ACK", flow.id
                                )),
                            })?;
                    }
                    GeneratorStatus::Blocked => {
                        validate_blocked_tcp_timer(image, flow_index, owner.id, flow.id, tcp)?;
                        let timer = tcp
                            .active_timer
                            .expect("blocked timer validation established an active timer");
                        // A QP owns its permanent token. Its validator requires
                        // any timeout using that token to be its one armed RTO.
                        let active_packet = packet(image, timer.attempt);
                        if let Some(token) = active_packet.filter(|packet| {
                            matches!(
                                packet.kind,
                                PacketKind::RocePacingTimer
                                    | PacketKind::SwiftPacingTimer
                                    | PacketKind::HpccPacingTimer
                            )
                        }) {
                            return Err(ValidationError::new(format!(
                                "TCP and RoCE flows {:?} and {:?} share an active timeout at node {:?}, payload {:?}, deadline {}",
                                flow.id, token.flow, owner.id, timer.attempt, timer.deadline_ns
                            )));
                        }
                        // Both IDs were allocated by this source. An ACK can
                        // rearm from last_attempt without sending, even if the
                        // packet is gone. Reserve each ID across deadlines.
                        let mut claim = |attempt: PayloadId, deadline: Option<u64>| {
                            if let Some((first_flow, first_deadline)) =
                                tcp_attempt_owners.insert(attempt, (flow.id, deadline))
                            {
                                if deadline.is_some() && deadline == first_deadline {
                                    return Err(ValidationError::new(format!(
                                        "flows {first_flow:?} and {:?} TCP active retransmission timers share event identity at node {:?}, payload {:?}, deadline {}",
                                        flow.id, owner.id, timer.attempt, timer.deadline_ns
                                    )));
                                }
                                return Err(ValidationError::new(format!(
                                    "flow {:?} TCP attempt is reserved by another flow {first_flow:?}, payload {attempt:?}",
                                    flow.id
                                )));
                            }
                            Ok(())
                        };
                        claim(timer.attempt, Some(timer.deadline_ns))?;
                        if tcp.last_attempt != timer.attempt {
                            claim(tcp.last_attempt, None)?;
                        }
                        let last_packet = if tcp.last_attempt == timer.attempt {
                            active_packet
                        } else {
                            packet(image, tcp.last_attempt)
                        };
                        if let Some(other) = last_packet.filter(|p| p.flow != flow.id) {
                            return Err(ValidationError::new(format!(
                                "flow {:?} TCP last attempt belongs to another flow {:?}, payload {:?}",
                                flow.id, other.flow, other.id
                            )));
                        }
                        if let Some(other) = active_packet.filter(|p| p.flow != flow.id) {
                            return Err(ValidationError::new(format!(
                                "flow {:?} TCP active attempt belongs to another flow {:?}, payload {:?}",
                                flow.id, other.flow, other.id
                            )));
                        }
                    }
                    GeneratorStatus::Scheduled | GeneratorStatus::Finished => {}
                }
                if flow.reverse_route.is_empty() {
                    return Err(ValidationError::new(format!(
                        "flow {:?} TCP generator requires a reverse ACK route",
                        flow.id
                    )));
                }
                let target = node(image, flow.target).expect("flow validation established target");
                let receiver = first_receiver(
                    &mut tcp_receivers,
                    target.state_slot,
                    &image.host_states[target.state_slot as usize].tcp_receivers,
                    flow.id,
                    |receiver| receiver.flow,
                )
                .ok_or_else(|| {
                    ValidationError::new(format!(
                        "flow {:?} TCP generator has no receiver state at target node {:?}",
                        flow.id, flow.target
                    ))
                })?;
                validate_tcp_sequences(image, flow_index, generator, &tcp, receiver)?;
                validate_tcp_timer_capacity(image, flow_index, generator, tcp)?;
                if receiver.ack_size_bytes != tcp.ack_size_bytes {
                    return Err(ValidationError::new(format!(
                        "flow {:?} TCP receiver ACK size {} does not match generator ACK size {}",
                        flow.id, receiver.ack_size_bytes, tcp.ack_size_bytes
                    )));
                }
                if generator.next_emission.status == GeneratorStatus::Scheduled {
                    let packet =
                        packet(image, generator.next_emission.payload).ok_or_else(|| {
                            ValidationError::new(format!(
                                "flow {:?} scheduled emission references unknown packet {:?}",
                                flow.id, generator.next_emission.payload
                            ))
                        })?;
                    let PacketKind::TcpData(header) = packet.kind else {
                        return Err(ValidationError::new(format!(
                            "flow {:?} scheduled packet {:?} is {:?}, expected TcpData",
                            flow.id, packet.id, packet.kind
                        )));
                    };
                    if packet.flow != flow.id {
                        return Err(ValidationError::new(format!(
                            "flow {:?} scheduled TCP packet {:?} belongs to flow {:?}",
                            flow.id, packet.id, packet.flow
                        )));
                    }
                    if header.sequence != tcp.next_sequence
                        || header.sent_time_ns != generator.next_emission.departure_time_ns
                        || header.retransmission
                    {
                        return Err(ValidationError::new(format!(
                            "flow {:?} scheduled TCP packet {:?} metadata does not match generator state",
                            flow.id, packet.id
                        )));
                    }
                    if packet.size_bytes != tcp.mss_bytes.min(tcp.total_bytes - tcp.next_sequence) {
                        return Err(ValidationError::new(format!(
                            "flow {:?} scheduled TCP packet {:?} has invalid segment size {}",
                            flow.id, packet.id, packet.size_bytes
                        )));
                    }
                    let matching_events = arrival_counts
                        .get(&(
                            owner.id,
                            packet.id,
                            generator.next_emission.departure_time_ns,
                        ))
                        .copied()
                        .unwrap_or(0);
                    if matching_events != 1 {
                        return Err(ValidationError::new(format!(
                            "flow {:?} scheduled emission has {matching_events} matching PacketArrival events; expected 1",
                            flow.id
                        )));
                    }
                    validate_scheduled_payload_sequence(
                        image,
                        owner,
                        state,
                        packet.id,
                        flow.id,
                        generator.packets_emitted,
                    )?;
                }
                continue;
            }

            if let FlowGeneratorKind::Rate(rate) = generator.kind {
                let active = source::rate(
                    generator.generator,
                    rate,
                    image.stop_time_ns,
                    |payload| packet(image, payload).copied(),
                    |payload, deadline| {
                        pacing_counts
                            .get(&(owner.id, payload, deadline))
                            .copied()
                            .unwrap_or(0)
                    },
                )
                .map_err(|refusal| ValidationError::new(refusal.message(flow.id)))?;
                if active {
                    claimed_ticks += 1;
                    validate_scheduled_payload_sequence(
                        image,
                        owner,
                        state,
                        generator.next_emission.payload,
                        flow.id,
                        generator.packets_emitted,
                    )?;
                }
                continue;
            }

            if let FlowGeneratorKind::Dcqcn(dcqcn) = generator.kind {
                let active = dcqcn::sender(
                    generator.generator,
                    dcqcn,
                    image.stop_time_ns,
                    |payload| packet(image, payload).copied(),
                    |payload, deadline| {
                        pacing_counts
                            .get(&(owner.id, payload, deadline))
                            .copied()
                            .unwrap_or(0)
                    },
                )
                .map_err(|refusal| ValidationError::new(refusal.message(flow.id)))?;
                if active {
                    claimed_ticks += 1;
                }
                if flow.reverse_route.is_empty() {
                    return Err(ValidationError::new(format!(
                        "flow {:?} DCQCN requires a reverse CNP route",
                        flow.id
                    )));
                }
                let target = node(image, flow.target).expect("flow validation established target");
                first_receiver(
                    &mut dcqcn_receivers,
                    target.state_slot,
                    image.host_states[target.state_slot as usize].dcqcn_receivers_slice(),
                    flow.id,
                    |receiver| receiver.flow,
                )
                .ok_or_else(|| {
                    ValidationError::new(format!(
                        "flow {:?} DCQCN has no receiver state at target {:?}",
                        flow.id, flow.target
                    ))
                })?;
                if dcqcn.cnp_size_bytes != 64 {
                    return Err(ValidationError::new(format!(
                        "flow {:?} DCQCN sender requires a 64-byte CNP",
                        flow.id
                    )));
                }
                continue;
            }

            if let FlowGeneratorKind::Roce(roce) = generator.kind {
                validate_roce_generator(
                    image,
                    flow_index,
                    owner.id,
                    generator,
                    flow,
                    roce,
                    &pacing_counts,
                )?;
                // A finished QP can still have an armed tick. A parked one retains
                // its descriptor even though no tick is pending.
                claimed_ticks += usize::from(roce.pacer_armed);
                continue;
            }

            if let FlowGeneratorKind::Swift(swift) = generator.kind {
                validate_swift_generator(
                    image,
                    flow_index,
                    owner.id,
                    generator,
                    flow,
                    swift,
                    &pacing_counts,
                )?;
                claimed_ticks += usize::from(swift.pacer_armed);
                continue;
            }

            if let FlowGeneratorKind::Hpcc(hpcc_gen) = generator.kind {
                validate_hpcc_generator(
                    image,
                    flow_index,
                    owner.id,
                    generator,
                    flow,
                    hpcc_gen,
                    &pacing_counts,
                )?;
                claimed_ticks += usize::from(hpcc_gen.pacer_armed);
                continue;
            }

            let FlowGeneratorKind::Constant(constant) = generator.kind else {
                unreachable!("non-constant generators continue above")
            };
            let refuse =
                |refusal: source::SourceRefusal| ValidationError::new(refusal.message(flow.id));
            source::constant_shape(constant).map_err(refuse)?;
            let remaining = remaining_generator_packets(generator)?;
            let scheduled = source::constant_emission(
                generator.generator,
                constant,
                remaining,
                image.stop_time_ns,
                |payload| packet(image, payload).copied(),
                |payload, departure| {
                    arrival_counts
                        .get(&(owner.id, payload, departure))
                        .copied()
                        .unwrap_or(0)
                },
            )
            .map_err(refuse)?;
            if scheduled {
                validate_scheduled_payload_sequence(
                    image,
                    owner,
                    state,
                    generator.next_emission.payload,
                    flow.id,
                    generator.packets_emitted,
                )?;
            }
        }
    }
    // Each collective stage inserted its position above. An orphaned seeded table
    // still needs checking even when no stage names a collective.
    if !collective_positions.is_empty() || !image.seeded_all_to_alls.is_empty() {
        validate_collective_partitions(
            image,
            flow_index,
            &collective_positions,
            &compute_positions,
        )?;
    }
    validate_stage_streams(image)?;
    for (receiver_flow, receiver_owner) in receiver_owners {
        match owners.get(&receiver_flow) {
            None => {
                return Err(ValidationError::new(format!(
                    "host node {receiver_owner:?} owns TCP receiver state for flow {receiver_flow:?}, but the flow has no generator"
                )));
            }
            Some((.., transport)) if *transport != GeneratorTransport::Tcp => {
                return Err(ValidationError::new(format!(
                    "host node {receiver_owner:?} owns TCP receiver state for flow {receiver_flow:?}, but the flow generator is not TCP"
                )));
            }
            Some(_) => {}
        }
    }
    for (receiver_flow, receiver_owner) in dcqcn_receiver_owners {
        let is_dcqcn = owners
            .get(&receiver_flow)
            .is_some_and(|(.., transport)| *transport == GeneratorTransport::Dcqcn);
        if !is_dcqcn {
            return Err(ValidationError::new(format!(
                "host node {receiver_owner:?} owns DCQCN receiver state for flow {receiver_flow:?}, but the flow generator is not DCQCN"
            )));
        }
    }
    for (receiver_flow, receiver_owner) in roce_receiver_owners {
        let is_roce = owners
            .get(&receiver_flow)
            .is_some_and(|(.., transport)| *transport == GeneratorTransport::Roce);
        if !is_roce || roce_selective_sender_owners.contains_key(&receiver_flow) {
            return Err(ValidationError::new(format!(
                "host node {receiver_owner:?} owns RoCE receiver state for flow {receiver_flow:?}, but the flow generator is not a Go-Back-N RoCE queue pair"
            )));
        }
    }
    for (sender_flow, sender_owner) in &roce_selective_sender_owners {
        let is_roce = owners
            .get(sender_flow)
            .is_some_and(|(.., transport)| *transport == GeneratorTransport::Roce);
        if !is_roce {
            return Err(ValidationError::new(format!(
                "host node {sender_owner:?} owns selective RoCE sender state for flow {sender_flow:?}, but the flow generator is not a RoCE queue pair"
            )));
        }
    }
    for (receiver_flow, receiver_owner) in roce_selective_receiver_owners {
        let is_roce = owners
            .get(&receiver_flow)
            .is_some_and(|(.., transport)| *transport == GeneratorTransport::Roce);
        if !is_roce || !roce_selective_sender_owners.contains_key(&receiver_flow) {
            return Err(ValidationError::new(format!(
                "host node {receiver_owner:?} owns selective RoCE receiver state for flow {receiver_flow:?}, but the flow generator is not a selective RoCE queue pair"
            )));
        }
    }
    for (receiver_flow, receiver_owner) in swift_receiver_owners {
        let is_swift = owners
            .get(&receiver_flow)
            .is_some_and(|(.., transport)| *transport == GeneratorTransport::Swift);
        if !is_swift {
            return Err(ValidationError::new(format!(
                "host node {receiver_owner:?} owns Swift receiver state for flow {receiver_flow:?}, but the flow generator is not a Swift queue pair"
            )));
        }
    }
    // Each claim above verified exactly one (host, payload, deadline) and
    // the token's flow and role. A packet has one flow and each flow one
    // generator, so claims are distinct. Any remaining key is unowned.
    if claimed_ticks != pacing_counts.len() {
        return Err(ValidationError::new(
            "PacingTimer has no matching generator",
        ));
    }
    validate_roce_packets(image)?;
    for packet in &image.initial_packets {
        match packet.kind {
            PacketKind::TcpData(_) | PacketKind::TcpAck(_) => {
                if !owners
                    .get(&packet.flow)
                    .is_some_and(|(.., transport)| *transport == GeneratorTransport::Tcp)
                {
                    return Err(ValidationError::new(format!(
                        "TCP packet {:?} for flow {:?} requires a TCP generator",
                        packet.id, packet.flow
                    )));
                }
            }
            PacketKind::Data => {
                let protocol = match owners.get(&packet.flow) {
                    Some((.., GeneratorTransport::Tcp)) => "TCP",
                    Some((.., GeneratorTransport::Roce)) => "RoCE",
                    Some((.., GeneratorTransport::Swift)) => "Swift",
                    _ => continue,
                };
                return Err(ValidationError::new(format!(
                    "packet {:?} is generic Data on a {protocol} flow {:?}",
                    packet.id, packet.flow
                )));
            }
            PacketKind::StageNotify => {
                // Only the one emission checked by validate_notify_timer may
                // credit this stage, either still scheduled or in flight.
                if !flow_index.has_stage_generators()
                    || !flow_index
                        .generator_for_flow(image, packet.flow)
                        .is_some_and(|g| {
                            is_notify_generator(g)
                                && g.next_emission.payload == packet.id
                                && matches!(
                                    g.next_emission.status,
                                    GeneratorStatus::Scheduled | GeneratorStatus::Finished
                                )
                        })
                {
                    return Err(ValidationError::new(format!(
                        "flow {:?} StageNotify has no matching emission for payload {:?}",
                        packet.flow, packet.id
                    )));
                }
            }
            _ => {}
        }
    }
    let mut has_preloaded_arrivals = false;
    for event in image
        .initial_events
        .iter()
        .filter(|event| event.kind == EventKind::PacketArrival)
    {
        let Some(packet) = packet(image, event.payload) else {
            continue;
        };
        if let Some((owner, status, payload, time_ns, _)) = owners.get(&packet.flow) {
            let expected = *status == GeneratorStatus::Scheduled
                && *owner == event.target
                && *payload == event.payload
                && *time_ns == event.key.time_ns;
            if !expected {
                return Err(ValidationError::new(format!(
                    "flow {:?} generator has an unexpected PacketArrival for payload {:?} at node {:?} time {}",
                    packet.flow, event.payload, event.target, event.key.time_ns
                )));
            }
        } else {
            has_preloaded_arrivals = true;
        }
    }
    Ok(has_preloaded_arrivals)
}

#[derive(Clone)]
struct CollectivePartitionState {
    shape: partitions::Shape,
    /// Stages per channel.
    stages_by_channel: BTreeMap<u32, u64>,
    /// One ring under `EqualRemainderLast`: each owner's chunk and its propagation count.
    bounds_by_owner: BTreeMap<u32, (u64, u64)>,
    copies_by_owner: BTreeMap<u32, u64>,
    /// Every other policy: the chunk bytes of each stage.
    chunk_sizes: BTreeSet<u64>,
}

impl partitions::Tally for CollectivePartitionState {
    fn stage(&mut self, channel: u32) {
        *self.stages_by_channel.entry(channel).or_default() += 1;
    }

    fn size(&mut self, bytes: u64) {
        self.chunk_sizes.insert(bytes);
    }

    fn bounds(&self, owner: u32) -> Option<(u64, u64)> {
        self.bounds_by_owner.get(&owner).copied()
    }

    fn propagate(&mut self, owner: u32, bounds: (u64, u64)) -> bool {
        self.bounds_by_owner.insert(owner, bounds);
        let copies = self.copies_by_owner.entry(owner).or_default();
        match copies.checked_add(1) {
            Some(more) => {
                *copies = more;
                true
            }
            None => false,
        }
    }
}

impl partitions::Summary for CollectivePartitionState {
    fn channels(&self) -> u64 {
        self.stages_by_channel.len() as u64
    }

    fn contiguous(&self) -> bool {
        let channels = self.stages_by_channel.len() as u64;
        self.stages_by_channel
            .keys()
            .copied()
            .eq(0..u32::try_from(channels).unwrap_or(u32::MAX))
    }

    fn stages(&self) -> u64 {
        self.stages_by_channel.values().sum::<u64>()
    }

    fn every_channel(&self, count: u64) -> bool {
        self.stages_by_channel
            .values()
            .all(|&stages| stages == count)
    }

    fn every_size(&self, bytes: u64) -> bool {
        self.chunk_sizes.iter().all(|&size| size == bytes)
    }

    fn owners(&self) -> u64 {
        self.bounds_by_owner.len() as u64
    }

    fn copied(&self) -> u64 {
        self.copies_by_owner.len() as u64
    }

    fn every_copy(&self, copies: u64) -> bool {
        self.copies_by_owner.values().all(|&count| count == copies)
    }

    fn bounds_of(&self, owner: u32) -> Option<(u64, u64)> {
        self.bounds_by_owner.get(&owner).copied()
    }
}

/// The stage streams name existing stage groups, strictly ascending, each on a stream other than
/// 0 (stream 0 is the default and is never listed). Nothing to check, and nothing built, when the
/// list is empty.
fn validate_stage_streams(image: &SimulationImage) -> Result<(), ValidationError> {
    let streams = &image.stage_streams;
    if streams.is_empty() {
        return Ok(());
    }
    let mut operations = BTreeSet::new();
    for state in &image.host_states {
        for stage in state.stages.iter().flatten() {
            operations.insert(stages::operation(stage.role));
        }
    }
    let mut entries = streams.iter();
    if !stages::streams(|| {
        let entry = *entries.next()?;
        Some((entry, operations.contains(&entry.operation)))
    }) {
        return Err(ValidationError::new(
            "stage streams must name existing stage groups, ascending, on streams other than 0"
                .to_owned(),
        ));
    }
    Ok(())
}

/// Every collective's stages partition its declared total as its algorithm and policies say.
///
/// One ring under `EqualRemainderLast`: each owner's chunk is `EqualRemainderLast`
/// of the declared total and is propagated by `n - 1` stages per phase. Rings under `UniformFloor`
/// (one or several channels): every message is `floor(floor(S / n) / c)` bytes and each of the
/// `c` channels has `n (n - 1)` stages per phase. A uniform all-to-all has `n (n - 1)` messages of
/// `floor(S / n)`; a seeded one at most that many; a send/recv one message of `S`.
// Keep the algorithm-specific validators out of the ordinary generator path.
#[inline(never)]
fn validate_collective_partitions(
    image: &SimulationImage,
    index: &FlowIndex,
    positions: &BTreeMap<CollectivePosition, crate::FlowId>,
    computes: &BTreeMap<(u64, u32), crate::FlowId>,
) -> Result<(), ValidationError> {
    use crate::CollectiveChunkPolicy as Chunk;
    let mut collectives = BTreeMap::<u64, CollectivePartitionState>::new();
    // Canonical stage tables preserve generator order. No transport state is needed here.
    for record in image
        .host_states
        .iter()
        .flat_map(|h| h.stages.iter().flatten())
    {
        let crate::StageRole::Collective(stage) = &record.role else {
            continue;
        };
        let state =
            collectives
                .entry(stage.collective_id)
                .or_insert_with(|| CollectivePartitionState {
                    shape: partitions::Shape {
                        algorithm: stage.algorithm,
                        group_size: stage.group_size,
                        declared_total_bytes: stage.declared_total_bytes,
                        chunk_policy: stage.chunk_policy,
                        channel_policy: stage.channel_policy,
                    },
                    stages_by_channel: BTreeMap::new(),
                    bounds_by_owner: BTreeMap::new(),
                    copies_by_owner: BTreeMap::new(),
                    chunk_sizes: BTreeSet::new(),
                });
        let shape = state.shape;
        partitions::observe(&shape, stage, state).map_err(|refusal| {
            ValidationError::new(match refusal {
                partitions::Unrecorded::Metadata => format!(
                    "collective partition {} metadata is inconsistent across propagation stages",
                    stage.collective_id
                ),
                partitions::Unrecorded::Bounds(owner) => format!(
                    "collective partition {} owner {owner} has inconsistent bounds across propagation stages",
                    stage.collective_id
                ),
                partitions::Unrecorded::Copies => format!(
                    "collective partition {} propagation count exceeds u32",
                    stage.collective_id
                ),
            })
        })?;
    }

    let mut check_group_exits = false;
    let mut hierarchy_width = 0;
    let mut nvls_domain = None;
    for (collective_id, state) in &collectives {
        if state.shape.algorithm == crate::CollectiveAlgorithm::TreeAllReduce {
            check_group_exits = true;
            trees::check(image, index, positions, *collective_id, state)?;
            continue;
        }
        if state.shape.algorithm == crate::CollectiveAlgorithm::Broadcast {
            check_group_exits = true;
            broadcast::check(image, index, positions, *collective_id, state)?;
            continue;
        }
        if state.shape.algorithm == crate::CollectiveAlgorithm::NvlsAllReduce {
            check_group_exits = true;
            let domain = match nvls_domain {
                Some(domain) => domain,
                None => {
                    let domain = nvls::domain(image, index, &collectives, computes)?;
                    nvls_domain = Some(domain);
                    domain
                }
            };
            hierarchy_width = nvls::check(
                image,
                index,
                positions,
                computes,
                *collective_id,
                state,
                (hierarchy_width, domain),
            )?;
            continue;
        }
        if state.shape.algorithm == crate::CollectiveAlgorithm::HierarchicalAllReduce {
            check_group_exits = true;
            hierarchy_width = hierarchy::check(
                image,
                index,
                positions,
                *collective_id,
                state,
                hierarchy_width,
            )?;
            continue;
        }
        if crate::recursive::selected(state.shape.algorithm) {
            check_group_exits = true;
            recursive::check(image, index, positions, *collective_id, state)?;
            continue;
        }
        partitions::judge(&state.shape, state).map_err(|refusal| {
            ValidationError::new(match refusal {
                partitions::Unpartitioned::Pairs => format!(
                    "collective partition {collective_id} does not send each ordered pair its floor share"
                ),
                partitions::Unpartitioned::Message => format!(
                    "collective partition {collective_id} is not one message of its declared size"
                ),
                partitions::Unpartitioned::Channels => format!(
                    "collective partition {collective_id} does not send every channel its uniform-floor messages"
                ),
                partitions::Unpartitioned::Owners(copies) => format!(
                    "collective partition {collective_id} does not propagate every owner exactly {copies} times"
                ),
                partitions::Unpartitioned::Total(owner) => format!(
                    "collective partition {collective_id} does not match declared total {} under EqualRemainderLast at owner {owner}",
                    state.shape.declared_total_bytes
                ),
            })
        })?;
    }
    // The image names its seeded collectives, ascending by id. In a tree
    // image a matrix can have no remote pair and still pass on prerequisites.
    // Their pair sizes are the lowering's and LeanGuard re-derives them from the certificate; the
    // validator does not, as a matrix costs a draw per routed token copy.
    let table = &image.seeded_all_to_alls;
    if table
        .windows(2)
        .any(|pair| pair[0].collective_id >= pair[1].collective_id)
        || table
            .iter()
            .any(|entry| match collectives.get(&entry.collective_id) {
                Some(state) => state.shape.chunk_policy != Chunk::Seeded,
                None => {
                    !check_group_exits
                        || entry.matrix.experts == 0
                        || entry.matrix.topk > entry.matrix.experts
                        || entry
                            .matrix
                            .routed_bytes_per_source()
                            .is_none_or(|bytes| bytes == 0)
                }
            })
        || collectives.iter().any(|(collective_id, state)| {
            state.shape.chunk_policy == Chunk::Seeded
                && table
                    .binary_search_by_key(collective_id, |entry| entry.collective_id)
                    .is_err()
        })
    {
        return Err(ValidationError::new(
            "seeded all-to-all matrices must name exactly the image's seeded collectives, ascending"
                .to_owned(),
        ));
    }
    if check_group_exits {
        trees::exits(image, index, &collectives)?;
    }
    Ok(())
}

fn validate_preloaded_arrival_capacity(image: &SimulationImage) -> Result<(), ValidationError> {
    let generator_flows = image
        .host_states
        .iter()
        .flat_map(staged_generators)
        .map(|generator| generator.flow)
        .collect::<BTreeSet<_>>();
    let mut counts = BTreeMap::<crate::FlowId, usize>::new();
    for event in image
        .initial_events
        .iter()
        .filter(|event| event.kind == EventKind::PacketArrival)
    {
        let packet = packet(image, event.payload).expect("event validation established packet");
        if generator_flows.contains(&packet.flow) {
            continue;
        }
        let count = counts.entry(packet.flow).or_default();
        *count += 1;
        if *count > 1 {
            return Err(ValidationError::new(format!(
                "flow {:?} without a generator has {count} PacketArrival inputs; at most one preloaded input is supported",
                packet.flow
            )));
        }
    }
    Ok(())
}

// Check even duplicates that ledger seeding will trim or discard as acknowledged.
fn validate_tcp_sequences(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    generator: StagedGenerator<'_>,
    tcp: &crate::TcpGenerator,
    receiver: &crate::TcpReceiverState,
) -> Result<(), ValidationError> {
    tcp::receive_ranges(
        receiver.next_expected_sequence,
        &receiver.out_of_order,
        tcp.total_bytes,
    )
    .map_err(|refusal| match refusal {
        tcp::ReceiveRefusal::Frontier => ValidationError::new(format!(
            "flow {:?} TCP receive frontier exceeds total bytes",
            generator.flow
        )),
        tcp::ReceiveRefusal::Range { start, end, after } => ValidationError::new(format!(
            "flow {:?} has a noncanonical TCP receive range {start}..{end} after byte {after}",
            generator.flow
        )),
    })?;
    let mut packets = flow_index.packets_for_flow(image, generator.flow);
    tcp::sequences(tcp, generator.next_emission, || packets.next())
        .map_err(|refusal| match refusal {
            tcp::SequenceRefusal::BeyondTotal(id) => ValidationError::new(format!(
                "flow {:?} TCP data exceeds its byte sequence space at payload {:?}",
                generator.flow, id
            )),
            tcp::SequenceRefusal::Unsent(sequence) => ValidationError::new(format!(
                "flow {:?} TCP segment ledger has unexpected initial segment at sequence {} at or beyond next sequence {}",
                generator.flow, sequence, tcp.next_sequence
            )),
        })
}

fn validate_tcp_segment_ledger(image: &SimulationImage) -> Result<(), ValidationError> {
    let ledger = crate::tcp_ledger::seed_image(image).map_err(|conflict| {
        ValidationError::new(format!(
            "TCP flow {:?} sequence {} changed segment size from {} to {} bytes",
            conflict.flow,
            conflict.sequence,
            conflict.original_size_bytes,
            conflict.replacement_size_bytes
        ))
    })?;
    for generator in image.host_states.iter().flat_map(staged_generators) {
        let FlowGeneratorKind::Tcp(tcp) = generator.kind else {
            continue;
        };
        tcp::cover(&ledger, generator.flow, &tcp).map_err(|gap| match gap {
            tcp::LedgerGap::Missing(sequence) => incomplete_tcp_segment_ledger(
                generator.flow,
                tcp.highest_ack,
                tcp.next_sequence,
                sequence,
            ),
            tcp::LedgerGap::Overflow(sequence) => ValidationError::new(format!(
                "flow {:?} TCP segment at sequence {sequence} overflows the byte sequence domain",
                generator.flow
            )),
        })?;
    }
    Ok(())
}

fn incomplete_tcp_segment_ledger(
    flow: crate::FlowId,
    highest_ack: u64,
    next_sequence: u64,
    expected_sequence: u64,
) -> ValidationError {
    ValidationError::new(format!(
        "flow {flow:?} TCP segment ledger does not cover unacknowledged byte range {highest_ack}..{next_sequence}; expected segment at sequence {expected_sequence}"
    ))
}

/// A generator together with its stage record, borrowed from the host's stage table by position.
///
/// The validator asks about a generator's stage wherever it asked about the generator's former
/// `stage` field; this view carries both, and dereferences to the generator for everything else.
/// Validators take it by value, so it holds the record by reference: two pointers per copy.
#[derive(Clone, Copy)]
struct StagedGenerator<'a> {
    generator: &'a crate::FlowGeneratorState,
    stage: Option<&'a crate::CollectiveStage>,
}

impl std::ops::Deref for StagedGenerator<'_> {
    type Target = crate::FlowGeneratorState;

    fn deref(&self) -> &crate::FlowGeneratorState {
        self.generator
    }
}

/// The generator at `position` of `state`, with its stage record.
fn staged_generator(state: &crate::HostState, position: usize) -> StagedGenerator<'_> {
    StagedGenerator {
        generator: &state.generators[position],
        stage: state.stages.get(position).and_then(Option::as_ref),
    }
}

#[cfg(feature = "planner-test-hooks")]
std::thread_local! {
    /// Test-only: passes over a host's generator table ([`staged_generators`] calls) on
    /// this thread, so a test can pin validation's generator passes per host.
    static GENERATOR_PASSES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Test-only: this thread's passes over a host's generator table since the last call;
/// resets them to zero.
#[cfg(feature = "planner-test-hooks")]
#[doc(hidden)]
pub fn take_generator_passes_for_testing() -> usize {
    GENERATOR_PASSES.take()
}

/// `state`'s generators, scanned for one flow's generator: a pass over the host's generator
/// table, counted with [`staged_generators`]'s passes. Only `validate_flows` scans, and only on
/// a table that is not strictly ascending by flow, which `validate_generators` then rejects.
fn scan_generators(state: &crate::HostState) -> std::slice::Iter<'_, crate::FlowGeneratorState> {
    #[cfg(feature = "planner-test-hooks")]
    GENERATOR_PASSES.set(GENERATOR_PASSES.get() + 1);
    state.generators.iter()
}

/// Whether `state`'s generator table is strictly ascending by flow: a pass over the table, counted
/// with [`staged_generators`]'s passes.
fn generators_ascend(state: &crate::HostState) -> bool {
    #[cfg(feature = "planner-test-hooks")]
    GENERATOR_PASSES.set(GENERATOR_PASSES.get() + 1);
    state
        .generators
        .windows(2)
        .all(|pair| pair[0].flow < pair[1].flow)
}

/// After `validate_generators` establishes strictly ascending flow order, a binary search returns
/// the same generator as a scan. A scan for every lookup would cost quadratic time in the number of
/// queue pairs per host.
fn ascending_generator(
    state: &crate::HostState,
    flow: crate::FlowId,
) -> Option<&crate::FlowGeneratorState> {
    let index = state
        .generators
        .partition_point(|generator| generator.flow < flow);
    state
        .generators
        .get(index)
        .filter(|generator| generator.flow == flow)
}

/// The transport of a flow's generator, as `validate_generators` records it per flow.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum GeneratorTransport {
    Tcp,
    Dcqcn,
    Roce,
    Swift,
    Other,
}

impl GeneratorTransport {
    const fn of(kind: FlowGeneratorKind) -> Self {
        match kind {
            FlowGeneratorKind::Tcp(_) => Self::Tcp,
            FlowGeneratorKind::Dcqcn(_) => Self::Dcqcn,
            FlowGeneratorKind::Roce(_) | FlowGeneratorKind::Hpcc(_) => Self::Roce,
            FlowGeneratorKind::Swift(_) => Self::Swift,
            FlowGeneratorKind::Constant(_) | FlowGeneratorKind::Rate(_) => Self::Other,
        }
    }
}

/// `state`'s generators in table order, each with its stage record.
///
/// Each generator pairs with the stage table's entry at its position, or with `None` past the
/// table's end, exactly as [`staged_generator`] reads it, whatever the table's length. On a host
/// without stages the table is empty, every generator pairs with `None`, and no entry is read.
fn staged_generators(state: &crate::HostState) -> impl Iterator<Item = StagedGenerator<'_>> {
    #[cfg(feature = "planner-test-hooks")]
    GENERATOR_PASSES.set(GENERATOR_PASSES.get() + 1);
    let stages = state
        .stages
        .iter()
        .map(Option::as_ref)
        .chain(std::iter::repeat(None));
    state
        .generators
        .iter()
        .zip(stages)
        .map(|(generator, stage)| StagedGenerator { generator, stage })
}

fn is_compute_generator(generator: StagedGenerator<'_>) -> bool {
    generator
        .stage
        .is_some_and(|stage| matches!(stage.role, crate::StageRole::Compute(_)))
}

/// A stage notify: a collective stage whose transport is a constant timer generator.
/// Its timer names a `StageNotify` packet of the whole chunk, which then crosses out of band to
/// the target host on the pair's lane. TCP and RoCE stages carry their own generators.
fn is_notify_generator(generator: StagedGenerator<'_>) -> bool {
    matches!(generator.kind, FlowGeneratorKind::Constant(_))
        && generator
            .stage
            .is_some_and(|stage| matches!(stage.role, crate::StageRole::Collective(_)))
}

/// Collective identity of a stage, when the generator carries one.
fn collective_identity(generator: StagedGenerator<'_>) -> Option<crate::CollectiveStageIdentity> {
    match generator.stage?.role {
        crate::StageRole::Collective(identity) => Some(identity),
        crate::StageRole::Compute(_) => None,
    }
}

/// Dependency-structure invariants of one dependency-gated stage.
///
/// A collective stage's predecessors follow the ring recurrence of its declared algorithm. The
/// local predecessor is complete exactly when its generator has finished (TCP: all bytes
/// acknowledged). The inbound byte count equals this host's in-order TCP frontier for the inbound
/// flow, so the inbound flag is complete exactly when that frontier reaches the chunk.
#[allow(clippy::too_many_arguments)]
fn validate_collective_stage(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    state: &crate::HostState,
    flow: &crate::FlowDescriptor,
    generator: StagedGenerator<'_>,
    stage: crate::CollectiveStage,
    pacing_counts: &BTreeMap<(NodeId, PayloadId, u64), usize>,
    positions: &mut BTreeMap<CollectivePosition, crate::FlowId>,
    compute_positions: &mut BTreeMap<(u64, u32), crate::FlowId>,
) -> Result<(), ValidationError> {
    let dependencies = stage.dependencies;
    let collective = match stage.role {
        crate::StageRole::Collective(collective) => collective,
        crate::StageRole::Compute(compute) => {
            return validate_compute_stage(
                image,
                flow_index,
                state,
                flow,
                generator,
                compute,
                stage,
                pacing_counts,
                compute_positions,
            );
        }
    };
    let transport_bytes = match generator.kind {
        FlowGeneratorKind::Tcp(tcp) => tcp.total_bytes,
        FlowGeneratorKind::Roce(roce) => roce.pacer.total_bytes,
        FlowGeneratorKind::Hpcc(hpcc_gen) => hpcc_gen.pacer.total_bytes,
        FlowGeneratorKind::Constant(constant) => {
            validate_notify_timer(image, flow_index, flow, generator, constant, stage)?;
            constant.packet_size_bytes
        }
        _ => {
            return Err(ValidationError::new(format!(
                "flow {:?} collective stage record requires a TCP, RoCE or stage-notify generator",
                flow.id
            )));
        }
    };
    let position = (
        collective.collective_id,
        collective.phase,
        collective.channel,
        collective.rank,
        collective.step,
    );
    if let Some(previous_flow) = positions.insert(position, flow.id) {
        return Err(ValidationError::new(format!(
            "flow {:?} has duplicate collective stage position ({}, {:?}, {}, {}, {}), already owned by flow {:?}",
            flow.id,
            collective.collective_id,
            collective.phase,
            collective.channel,
            collective.rank,
            collective.step,
            previous_flow
        )));
    }
    use crate::{
        CollectiveAlgorithm as Algorithm, CollectiveChannelPolicy as Channels,
        CollectiveChunkPolicy as Chunk, CollectivePhase as Phase,
    };
    let ring = is_ring_algorithm(collective.algorithm);
    let consistent = match collective.algorithm {
        Algorithm::RingAllReduce => {
            matches!(collective.phase, Phase::ReduceScatter | Phase::AllGather)
        }
        Algorithm::RecursiveAllReduce
        | Algorithm::RecursiveReduceScatter
        | Algorithm::RecursiveAllGather => recursive::policy(&collective),
        Algorithm::Broadcast => broadcast::policy(&collective),
        Algorithm::NvlsAllReduce => nvls::policy(&collective),
        Algorithm::HierarchicalAllReduce => hierarchy::policy(&collective),
        Algorithm::TreeAllReduce => {
            matches!(collective.phase, Phase::Reduce | Phase::Broadcast)
                && collective.channel_policy == Channels::Tree
                && collective.chunk_policy == Chunk::EqualRemainderLast
        }
        Algorithm::AllGather => collective.phase == Phase::AllGather,
        Algorithm::ReduceScatter => collective.phase == Phase::ReduceScatter,
        Algorithm::AllToAll => {
            collective.phase == Phase::AllToAll
                && collective.channel_policy == Channels::AllPairs
                && matches!(collective.chunk_policy, Chunk::UniformFloor | Chunk::Seeded)
        }
        Algorithm::SendRecv => {
            collective.phase == Phase::SendRecv
                && collective.channel_policy == Channels::Pair
                && collective.chunk_policy == Chunk::EqualRemainderLast
                && collective.group_size == 2
                && collective.rank == 0
                && collective.step == 1
        }
    } && (!ring
        || match collective.channel_policy {
            Channels::RingNext => {
                collective.channel == 0
                    && matches!(
                        collective.chunk_policy,
                        Chunk::EqualRemainderLast | Chunk::UniformFloor
                    )
            }
            Channels::Channels => collective.chunk_policy == Chunk::UniformFloor,
            Channels::AllPairs
            | Channels::Pair
            | Channels::Tree
            | Channels::Recursive
            | Channels::Hierarchy
            | Channels::Nvls
            | Channels::Broadcast => false,
        })
        && (ring
            || collective.channel == 0
            || matches!(
                collective.algorithm,
                Algorithm::TreeAllReduce
                    | Algorithm::HierarchicalAllReduce
                    | Algorithm::Broadcast
                    | Algorithm::NvlsAllReduce
            ));
    if !consistent {
        return Err(ValidationError::new(format!(
            "flow {:?} collective policy or phase is inconsistent with its algorithm",
            flow.id
        )));
    }
    if collective.group_size < 2
        || collective.rank >= collective.group_size
        || collective.step == 0
        || collective.step >= collective.group_size
        || collective.declared_total_bytes == 0
        || collective.chunk_bytes == 0
    {
        return Err(ValidationError::new(format!(
            "flow {:?} collective dimensions and chunk must be in range",
            flow.id
        )));
    }
    collective
        .chunk_offset_bytes
        .checked_add(collective.chunk_bytes)
        .ok_or_else(|| {
            ValidationError::new(format!(
                "flow {:?} collective chunk endpoint exceeds u64",
                flow.id
            ))
        })?;
    if transport_bytes != collective.chunk_bytes {
        return Err(ValidationError::new(format!(
            "flow {:?} collective stage carries {} bytes for a {}-byte chunk",
            flow.id, transport_bytes, collective.chunk_bytes
        )));
    }
    let inline = validate_stage_dependencies(image, flow_index, state, flow, stage)?;

    if collective.algorithm == Algorithm::NvlsAllReduce {
        return if collective.phase == Phase::Reduce {
            validate_entry_predecessors(image, flow_index, flow, dependencies, inline)
        } else {
            // Check the private timer with the rest of the head's stripe.
            Ok(())
        };
    }
    if collective.algorithm == Algorithm::Broadcast {
        return if broadcast::entry(&collective) {
            validate_entry_predecessors(image, flow_index, flow, dependencies, inline)
        } else {
            // Check the relay against the complete ordered path.
            Ok(())
        };
    }
    if collective.algorithm == Algorithm::HierarchicalAllReduce {
        return if hierarchy::entry(&collective) {
            validate_entry_predecessors(image, flow_index, flow, dependencies, inline)
        } else {
            // The prior ring and its source depend on the admitted dimensions.
            Ok(())
        };
    }
    if crate::recursive::selected(collective.algorithm) {
        return if recursive::entry(&collective) {
            validate_entry_predecessors(image, flow_index, flow, dependencies, inline)
        } else {
            // Check the prior exchange after establishing the admitted depth.
            Ok(())
        };
    }
    // The tree check needs every channel's positions to recover the node layout.
    if collective.algorithm == Algorithm::TreeAllReduce {
        return Ok(());
    }
    // A root is step one of a ring's first phase, every all-to-all pair, or the send: it follows
    // the groups the collective follows.
    let first_phase = collective.algorithm != Algorithm::RingAllReduce
        || collective.phase == Phase::ReduceScatter;
    if !ring || collective.step == 1 && first_phase {
        return validate_entry_predecessors(image, flow_index, flow, dependencies, inline);
    }
    let final_step = collective.group_size - 1;
    let (phase, step) = if collective.step > 1 {
        (collective.phase, collective.step - 1)
    } else {
        (Phase::ReduceScatter, final_step)
    };
    let expected_local = flow_index
        .collective_stage(
            image,
            (
                collective.collective_id,
                phase,
                collective.channel,
                collective.rank,
                step,
            ),
        )
        .map(|candidate| candidate.flow);
    let recurrence_error = || {
        ValidationError::new(format!(
            "flow {:?} collective predecessor identities do not match the declared algorithm recurrence",
            flow.id
        ))
    };
    if expected_local.is_none() || dependencies.local.one() != expected_local {
        return Err(recurrence_error());
    }
    let local = inline
        .local
        .expect("an inline local predecessor was validated");
    let inbound = inline
        .inbound
        .and_then(|candidate| collective_identity(candidate).map(|stage| (candidate, stage)))
        .ok_or_else(recurrence_error)?;
    // The inbound predecessor is the same channel's step before, on the rank before this one: on
    // one ring (`RingNext`) exactly `rank - 1`; on a channel, whichever rank the channel orders
    // there, whose flow delivers to this host (checked with the dependencies).
    let previous_rank = previous_rank(collective.rank, collective.group_size);
    if inbound.1.collective_id != collective.collective_id
        || inbound.1.phase != phase
        || inbound.1.channel != collective.channel
        || inbound.1.step != step
        || inbound.1.rank == collective.rank
        || collective.channel_policy == Channels::RingNext && inbound.1.rank != previous_rank
    {
        return Err(recurrence_error());
    }
    if inbound.1.chunk_bytes != collective.chunk_bytes
        || inbound.1.chunk_offset_bytes != collective.chunk_offset_bytes
    {
        return Err(ValidationError::new(format!(
            "flow {:?} collective inbound predecessor does not deliver the declared chunk to its source",
            flow.id
        )));
    }
    // One collective, one fabric transport: its fabric stages share one traffic key. A stage
    // notify (a same-server message) may sit next to any of them.
    let fabric_mismatch = |other: StagedGenerator<'_>| {
        !is_notify_generator(other)
            && !is_notify_generator(generator)
            && std::mem::discriminant(&other.kind) != std::mem::discriminant(&generator.kind)
    };
    if fabric_mismatch(inbound.0) || fabric_mismatch(local) {
        return Err(ValidationError::new(format!(
            "flow {:?} collective predecessors use another transport",
            flow.id
        )));
    }
    Ok(())
}

/// Whether `algorithm` runs on rings.
const fn is_ring_algorithm(algorithm: crate::CollectiveAlgorithm) -> bool {
    matches!(
        algorithm,
        crate::CollectiveAlgorithm::RingAllReduce
            | crate::CollectiveAlgorithm::AllGather
            | crate::CollectiveAlgorithm::ReduceScatter
    )
}

/// Bytes delivered by a stage. TCP and RoCE deliver their flow total and a stage notify delivers
/// its chunk. Other generators return `None`.
fn delivered_total_bytes(generator: StagedGenerator<'_>) -> Option<u64> {
    match generator.kind {
        FlowGeneratorKind::Tcp(tcp) => Some(tcp.total_bytes),
        FlowGeneratorKind::Roce(roce) => Some(roce.pacer.total_bytes),
        FlowGeneratorKind::Hpcc(hpcc_gen) => Some(hpcc_gen.pacer.total_bytes),
        FlowGeneratorKind::Constant(constant) if is_notify_generator(generator) => {
            Some(constant.packet_size_bytes)
        }
        _ => None,
    }
}

/// Dependency invariants every dependency-gated stage shares, whatever its role.
///
/// The predecessor lists are canonical: a join names at least two flows, in a run of
/// `stage_joins`, strictly ascending. Every local predecessor is a stage sourced at this host, and
/// the stage counts exactly those that have finished. Every inbound predecessor is a transport
/// stage whose flow targets this host; the stage requires their summed totals and has received
/// exactly the sum of this host's in-order frontiers of them. The release flag is the
/// prerequisites' conjunction.
fn validate_stage_dependencies<'a>(
    image: &'a SimulationImage,
    flow_index: &FlowIndex,
    state: &crate::HostState,
    flow: &crate::FlowDescriptor,
    stage: crate::CollectiveStage,
) -> Result<InlinePredecessors<'a>, ValidationError> {
    let dependencies = stage.dependencies;
    for predecessors in [dependencies.local, dependencies.inbound] {
        if let crate::StagePredecessors::Join { count, .. } = predecessors {
            let run = predecessors.join_run(&image.stage_joins);
            if !stages::join(count, run.len(), run.is_sorted_by(|a, b| a < b)) {
                return Err(ValidationError::new(format!(
                    "flow {:?} stage join is not a strictly ascending run of at least two stage_joins entries",
                    flow.id
                )));
            }
        }
    }
    let mut inline = InlinePredecessors::default();
    let invalid = |fault| {
        use stages::Fault::*;
        ValidationError::new(match fault {
            Local(id) => format!(
                "flow {:?} local predecessor {id:?} is not a stage on its host",
                flow.id
            ),
            Completed(n) => format!(
                "flow {:?} stage local completion count {} disagrees with predecessor state ({n} finished)",
                flow.id, dependencies.local_completed
            ),
            Inbound(id) => format!(
                "flow {:?} inbound predecessor {id:?} is not a collective stage delivering to its host",
                flow.id
            ),
            Transport(id) => format!(
                "flow {:?} inbound predecessor {id:?} is not a TCP, RoCE or stage-notify stage",
                flow.id
            ),
            Receiver(id) => format!(
                "flow {:?} inbound predecessor {id:?} has no receiver on its host",
                flow.id
            ),
            RequirementOverflow => {
                format!("flow {:?} inbound byte requirement exceeds u64", flow.id)
            }
            FrontierOverflow => format!("flow {:?} inbound byte count exceeds u64", flow.id),
            Requirement(required) => format!(
                "flow {:?} stage inbound requirement {} is not its predecessors' {required} bytes",
                flow.id, dependencies.inbound_predecessor_bytes
            ),
            Frontier(frontiers) => format!(
                "flow {:?} stage inbound bytes {} disagree with the in-order frontiers {frontiers} of its inbound predecessors",
                flow.id, dependencies.inbound_bytes_received
            ),
            Release => format!(
                "flow {:?} stage release flag disagrees with its prerequisites",
                flow.id
            ),
        })
    };
    let mut local = dependencies.local.iter(&image.stage_joins);
    stages::locals(flow.id, flow.source, dependencies.local_completed, || {
        let id = local.next()?;
        let candidate = flow_index.generator_for_flow(image, id);
        if dependencies.local.one().is_some() {
            inline.local = candidate;
        }
        Some((
            id,
            candidate.map(|candidate| stages::Local {
                flow: candidate.flow,
                source: flow_source(image, candidate.flow),
                stage: candidate.stage.is_some(),
                finished: candidate.next_emission.status == GeneratorStatus::Finished,
            }),
        ))
    })
    .map_err(invalid)?;
    let mut inbound = dependencies.inbound.iter(&image.stage_joins);
    stages::inbound(flow.source, stage, || {
        let id = inbound.next()?;
        let candidate = flow_index.generator_for_flow(image, id);
        if dependencies.inbound.one().is_some() {
            inline.inbound = candidate;
        }
        Some((
            id,
            candidate.map(|p| stages::Inbound {
                target: self::flow(image, p.flow).map(|f| f.target),
                collective: collective_identity(p).is_some(),
                total: delivered_total_bytes(p),
                frontier: inbound_frontier(image, state, p),
            }),
        ))
    })
    .map_err(invalid)?;
    Ok(inline)
}

/// The generators of a stage's inline (single) local and inbound predecessors, as
/// [`validate_stage_dependencies`] found them.
#[derive(Clone, Copy, Default)]
struct InlinePredecessors<'a> {
    local: Option<StagedGenerator<'a>>,
    inbound: Option<StagedGenerator<'a>>,
}

/// The source of flow `id`. `validate_flow_ids` has established `flows[i].id == i` with unique
/// identifiers before any stage is validated, so the dense lookup finds exactly the descriptor
/// the linear `find(|flow| flow.id == id)` found.
fn flow_source(image: &SimulationImage, id: crate::FlowId) -> Option<NodeId> {
    flow(image, id).map(|flow| flow.source)
}

/// The in-order frontier this host's receiver holds for the inbound predecessor `predecessor`:
/// TCP's next expected sequence, or a RoCE queue pair's Go-back-N expected PSN.
fn host_inbound_frontier(
    state: &crate::HostState,
    predecessor: &crate::FlowGeneratorState,
) -> Option<u64> {
    match predecessor.kind {
        FlowGeneratorKind::Roce(_) | FlowGeneratorKind::Hpcc(_) => state
            .roce_receivers
            .as_deref()
            .and_then(|receivers| {
                receivers
                    .binary_search_by_key(&predecessor.flow, |receiver| receiver.flow)
                    .ok()
                    .map(|index| receivers[index].expected_psn)
            })
            .or_else(|| {
                state
                    .selective_receiver(predecessor.flow)
                    .map(|receiver| receiver.expected_psn)
            }),
        _ => host_tcp_receiver(state, predecessor.flow)
            .map(|receiver| receiver.next_expected_sequence),
    }
}

/// The bytes this host holds of the inbound predecessor `predecessor`: its receiver's in-order
/// frontier, or, for a stage notify, the whole chunk once the notify has arrived (its
/// timer fired and its packet is no longer resident) and zero before.
fn inbound_frontier(
    image: &SimulationImage,
    state: &crate::HostState,
    predecessor: StagedGenerator<'_>,
) -> Option<u64> {
    if let (true, FlowGeneratorKind::Constant(constant)) =
        (is_notify_generator(predecessor), predecessor.kind)
    {
        let emission = predecessor.next_emission;
        let delivered = emission.status == GeneratorStatus::Finished
            && packet(image, emission.payload)
                .is_none_or(|resident| resident.flow != predecessor.flow);
        return Some(if delivered {
            constant.packet_size_bytes
        } else {
            0
        });
    }
    host_inbound_frontier(state, predecessor.generator)
}

/// A blocked timer has no due time yet. Its progress record still needs the
/// full delay when a predecessor releases it, even past the simulation stop.
fn notify_duration_fits(lead: u64, lane: u64) -> bool {
    lead != 0 && lead.checked_add(lane).is_some()
}

/// Generator and timer invariants of a stage notify.
///
/// The generator is a constant timer of the stage's chunk: `interval_ns` is the sender's lead (at
/// least one nanosecond), `first_departure_ns` the latency of its host pair's lane (which the
/// notify crosses after the lead), `packet_size_bytes` and the byte termination the chunk.
/// Unreleased, it is `Blocked`; released at instant `t` (its collective's start for a root, its
/// prerequisites' completion otherwise), its timer is due at `t + lead`, so a released notify's
/// due time cannot precede its lead. Lowering checks the sum. The image omits `t`, so validation
/// checks the lower bound. A released notify names one `PacingTimer` at the source
/// (`Scheduled`), or its due time passes the stop (`Stopped`); fired, it is
/// `Finished` with one packet of the chunk emitted, and the notify is either in flight (resident,
/// with one `RemoteArrival` at the target) or delivered (no longer resident).
fn validate_notify_timer(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    flow: &crate::FlowDescriptor,
    generator: StagedGenerator<'_>,
    constant: crate::ConstantGenerator,
    stage: crate::CollectiveStage,
) -> Result<(), ValidationError> {
    let crate::StageRole::Collective(collective) = stage.role else {
        unreachable!("a stage notify carries a collective stage");
    };
    let chunk = collective.chunk_bytes;
    let emission = generator.next_emission;
    let fired = emission.status == GeneratorStatus::Finished;
    if flow_index.notify_lane(flow.source, flow.target) != Some(constant.first_departure_ns)
        || !notify_duration_fits(constant.interval_ns, constant.first_departure_ns)
        || constant.packet_size_bytes != chunk
        || constant.termination != GeneratorTermination::Bytes(chunk)
        || (generator.packets_emitted, generator.bytes_emitted)
            != if fired { (1, chunk) } else { (0, 0) }
    {
        return Err(ValidationError::new(format!(
            "flow {:?} stage notify requires a constant timer of its chunk",
            flow.id
        )));
    }
    if emission.status != GeneratorStatus::Blocked
        && emission.departure_time_ns < constant.interval_ns
    {
        return Err(ValidationError::new(format!(
            "flow {:?} stage notify timer at {} ns is earlier than its {} ns lead after any release",
            flow.id, emission.departure_time_ns, constant.interval_ns
        )));
    }
    let notify = |payload: PayloadId| {
        packet(image, payload).filter(|resident| {
            resident.flow == flow.id
                && resident.size_bytes == chunk
                && resident.kind == PacketKind::StageNotify
                && !resident.ecn_marked
        })
    };
    let events = |kind: crate::EventKind, target: NodeId, payload: PayloadId, time: Option<u64>| {
        flow_index.notify_event_count(payload, kind, target, time)
    };
    let consistent = match emission.status {
        GeneratorStatus::Blocked => {
            !stage.activated && emission.departure_time_ns == 0 && emission.payload == PayloadId(0)
        }
        GeneratorStatus::Stopped => {
            stage.activated && emission.departure_time_ns > image.stop_time_ns
        }
        GeneratorStatus::Scheduled => {
            stage.activated
                && emission.departure_time_ns <= image.stop_time_ns
                && notify(emission.payload).is_some()
                && events(
                    crate::EventKind::PacingTimer,
                    flow.source,
                    emission.payload,
                    Some(emission.departure_time_ns),
                ) == 1
                && events(
                    crate::EventKind::RemoteArrival,
                    flow.target,
                    emission.payload,
                    None,
                ) == 0
        }
        GeneratorStatus::Finished => {
            stage.activated
                && match packet(image, emission.payload).filter(|resident| resident.flow == flow.id)
                {
                    None => true,
                    Some(_) => {
                        let arrival = emission
                            .departure_time_ns
                            .checked_add(constant.first_departure_ns);
                        if !arrival.is_some_and(|time| {
                            events(
                                EventKind::RemoteArrival,
                                flow.target,
                                emission.payload,
                                Some(time),
                            ) == 1
                        }) {
                            return Err(ValidationError::new(format!(
                                "flow {:?} notify arrival does not match its lane delay",
                                flow.id
                            )));
                        }
                        notify(emission.payload).is_some()
                    }
                }
        }
    };
    if !consistent {
        return Err(ValidationError::new(format!(
            "flow {:?} stage notify state {:?} is inconsistent with its release",
            flow.id, emission.status
        )));
    }
    Ok(())
}

/// The host's TCP receiver for `id`.
///
/// `validate_generators` checks a host's `tcp_receivers` strictly ascending by flow before it
/// validates any stage on that host, so the binary search finds the one receiver the linear
/// `find(|receiver| receiver.flow == id)` found.
fn host_tcp_receiver(
    state: &crate::HostState,
    id: crate::FlowId,
) -> Option<&crate::TcpReceiverState> {
    state
        .tcp_receivers
        .binary_search_by_key(&id, |receiver| receiver.flow)
        .ok()
        .map(|index| &state.tcp_receivers[index])
}

/// Invariants of one compute (delay-only) stage.
///
/// The generator is a zero-byte constant timer whose interval is the compute duration. Its
/// predecessors are the stages at its host of the groups it follows
/// (`validate_entry_predecessors`). A released
/// stage is timed (`Scheduled` with its token and one `PacingTimer`), beyond the stop (`Stopped`),
/// or complete (`Finished`).
#[allow(clippy::too_many_arguments)]
fn validate_compute_stage(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    state: &crate::HostState,
    flow: &crate::FlowDescriptor,
    generator: StagedGenerator<'_>,
    compute: crate::ComputeStage,
    stage: crate::CollectiveStage,
    pacing_counts: &BTreeMap<(NodeId, PayloadId, u64), usize>,
    positions: &mut BTreeMap<(u64, u32), crate::FlowId>,
) -> Result<(), ValidationError> {
    let dependencies = stage.dependencies;
    let FlowGeneratorKind::Constant(constant) = generator.kind else {
        return Err(ValidationError::new(format!(
            "flow {:?} compute stage requires a zero-byte constant timer generator",
            flow.id
        )));
    };
    if constant.packet_size_bytes != 0
        || constant.termination != GeneratorTermination::Bytes(0)
        || constant.first_departure_ns != 0
        || constant.interval_ns != compute.duration_ns
        || compute.duration_ns == 0
        || generator.packets_emitted != 0
        || generator.bytes_emitted != 0
    {
        return Err(ValidationError::new(format!(
            "flow {:?} compute stage requires a zero-byte constant timer generator",
            flow.id
        )));
    }
    if compute.rank >= compute.group_size {
        return Err(ValidationError::new(format!(
            "flow {:?} compute stage rank {} is outside group size {}",
            flow.id, compute.rank, compute.group_size
        )));
    }
    if let Some(previous) = positions.insert((compute.compute_id, compute.rank), flow.id) {
        return Err(ValidationError::new(format!(
            "flow {:?} has duplicate compute stage position ({}, {}), already owned by flow {previous:?}",
            flow.id, compute.compute_id, compute.rank
        )));
    }

    let inline = validate_stage_dependencies(image, flow_index, state, flow, stage)?;
    validate_entry_predecessors(image, flow_index, flow, dependencies, inline)?;
    let emission = generator.next_emission;
    let consistent = match emission.status {
        GeneratorStatus::Blocked => {
            !stage.activated && emission.departure_time_ns == 0 && emission.payload == PayloadId(0)
        }
        GeneratorStatus::Stopped => {
            stage.activated && emission.departure_time_ns > image.stop_time_ns
        }
        GeneratorStatus::Finished => stage.activated,
        GeneratorStatus::Scheduled => {
            if emission.departure_time_ns < compute.duration_ns {
                return Err(ValidationError::new(format!(
                    "flow {:?} compute deadline precedes its duration",
                    flow.id
                )));
            }
            stage.activated
                && emission.departure_time_ns <= image.stop_time_ns
                && packet(image, emission.payload).is_some_and(|token| {
                    token.flow == flow.id
                        && token.size_bytes == 0
                        && token.kind == PacketKind::Data
                        && !token.ecn_marked
                })
                && pacing_counts.get(&(flow.source, emission.payload, emission.departure_time_ns))
                    == Some(&1)
        }
    };
    if !consistent {
        return Err(ValidationError::new(format!(
            "flow {:?} compute timer state {:?} is inconsistent with its release",
            flow.id, emission.status
        )));
    }
    Ok(())
}

/// Whether `stage` completes its collective at a rank (`collective_completion` in the lowering):
/// The final exchange of a ring, hierarchy or recursive group, any broadcast hop, all-to-all pair or send/recv.
/// Trees use the separate receipt and exit checks to distinguish their two directions.
const fn is_completion_stage(stage: crate::CollectiveStageIdentity) -> bool {
    match stage.algorithm {
        crate::CollectiveAlgorithm::HierarchicalAllReduce => hierarchy::complete(&stage),
        crate::CollectiveAlgorithm::NvlsAllReduce => {
            matches!(stage.phase, crate::CollectivePhase::Broadcast)
        }
        crate::CollectiveAlgorithm::RecursiveAllReduce
        | crate::CollectiveAlgorithm::RecursiveReduceScatter
        | crate::CollectiveAlgorithm::RecursiveAllGather => recursive::complete(&stage),
        crate::CollectiveAlgorithm::AllToAll
        | crate::CollectiveAlgorithm::SendRecv
        | crate::CollectiveAlgorithm::Broadcast
        | crate::CollectiveAlgorithm::TreeAllReduce => true,
        crate::CollectiveAlgorithm::ReduceScatter => {
            matches!(stage.phase, crate::CollectivePhase::ReduceScatter)
                && matches!(stage.step.checked_add(1), Some(next) if next == stage.group_size)
        }
        _ => {
            matches!(stage.phase, crate::CollectivePhase::AllGather)
                && matches!(stage.step.checked_add(1), Some(next) if next == stage.group_size)
        }
    }
}

/// The rank before `rank` on a ring of `group_size` ranks in rank order, without overflow on any
/// metadata (an out-of-range rank is refused elsewhere).
const fn previous_rank(rank: u32, group_size: u32) -> u32 {
    if rank == 0 {
        group_size.saturating_sub(1)
    } else {
        rank - 1
    }
}

/// The shape of the predecessors of a stage that follows stage groups (a compute stage, or a
/// collective's root): it waits, at its host, for the groups it follows there (host-matched
/// `after`). Each local predecessor is a compute stage on its host, or a
/// completion stage of a collective there (`validate_stage_dependencies` pins the host); each
/// inbound predecessor is a completion stage of a collective delivering here that also has a
/// local completion stage here when it is a ring, at the collective's rank `r` here, and on one
/// ring (`RingNext`) it is rank `r - 1`'s. A send/recv's receiver waits for the send alone, and an
/// all-to-all rank that sends nothing for the messages delivered to it and its release (the
/// all-to-all's gate stages here, all local).
fn validate_entry_predecessors(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    flow: &crate::FlowDescriptor,
    dependencies: crate::StageDependencies,
    inline: InlinePredecessors<'_>,
) -> Result<(), ValidationError> {
    let shape_error = || {
        ValidationError::new(format!(
            "flow {:?} entry predecessors are neither compute stages nor a collective's completion stages at its host",
            flow.id
        ))
    };
    let role_of = |candidate: Option<StagedGenerator<'_>>, id| {
        candidate
            .or_else(|| flow_index.generator_for_flow(image, id))
            .and_then(|candidate| candidate.stage)
            .map(|stage| stage.role)
    };
    // The collective this local predecessor completes here, with its rank here, if it is a
    // collective stage.
    let local_collective = |id| -> Result<Option<(u64, u32)>, ValidationError> {
        match role_of(inline.local, id).ok_or_else(shape_error)? {
            crate::StageRole::Compute(_) => Ok(None),
            crate::StageRole::Collective(stage) if is_completion_stage(stage) => {
                Ok(Some((stage.collective_id, stage.rank)))
            }
            crate::StageRole::Collective(_) => Err(shape_error()),
        }
    };
    for id in dependencies.local.iter(&image.stage_joins) {
        local_collective(id)?;
    }
    for id in dependencies.inbound.iter(&image.stage_joins) {
        let Some(crate::StageRole::Collective(inbound)) = role_of(inline.inbound, id) else {
            return Err(shape_error());
        };
        if inbound.phase == crate::CollectivePhase::Reduce {
            // The only reduction input at an entry is a contribution to
            // this group's private timer. Check its slot at partition time.
            if inbound.algorithm == crate::CollectiveAlgorithm::NvlsAllReduce
                && matches!(role_of(None,flow.id), Some(crate::StageRole::Compute(c))
                    if nvls::owner(c.compute_id)==Some(inbound.collective_id))
            {
                continue;
            }
            return Err(shape_error());
        }
        if !is_completion_stage(inbound) {
            return Err(shape_error());
        }
        // A send/recv's receiver waits for the send alone, and an all-to-all rank that sends
        // nothing for the messages delivered to it (and its release); a ring it follows also
        // completes here locally, at its rank here.
        if is_ring_algorithm(inbound.algorithm) {
            let mut rank_here = None;
            for local in dependencies.local.iter(&image.stage_joins) {
                if let Some((collective, rank)) = local_collective(local)? {
                    if collective == inbound.collective_id {
                        rank_here = Some(rank);
                        break;
                    }
                }
            }
            let Some(rank_here) = rank_here else {
                return Err(shape_error());
            };
            if inbound.channel_policy == crate::CollectiveChannelPolicy::RingNext
                && inbound.rank != previous_rank(rank_here, inbound.group_size)
            {
                return Err(shape_error());
            }
        }
    }
    Ok(())
}

fn validate_blocked_tcp_timer(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    owner: NodeId,
    flow: crate::FlowId,
    tcp: crate::TcpGenerator,
) -> Result<(), ValidationError> {
    let timer = tcp.active_timer.ok_or_else(|| {
        ValidationError::new(format!(
            "flow {flow:?} TCP generator is Blocked without an active retransmission timer"
        ))
    })?;
    if tcp.bytes_in_flight == 0 {
        return Err(ValidationError::new(format!(
            "flow {flow:?} TCP generator is Blocked without unacknowledged data"
        )));
    }
    if timer.sequence != tcp.highest_ack || timer.generation != tcp.timer_generation {
        return Err(ValidationError::new(format!(
            "flow {flow:?} TCP active retransmission timer is inconsistent with sender state"
        )));
    }
    // The timer attempt identifies its pending event. It can legitimately precede last_attempt:
    // later duplicate ACKs may fill the window without replacing the oldest active timer.
    let state_slot = node(image, owner)
        .expect("generator validation established owner")
        .state_slot as usize;
    let next_payload_seq = image.host_states[state_slot].next_payload_seq;
    let node_count = u64::try_from(image.nodes.len()).unwrap_or(u64::MAX);
    let allocated = |attempt: PayloadId| {
        attempt.0.checked_sub(owner.0).is_some_and(|offset| {
            node_count != 0 && offset % node_count == 0 && offset / node_count < next_payload_seq
        })
    };
    if !allocated(timer.attempt) {
        return Err(ValidationError::new(format!(
            "flow {flow:?} TCP active retransmission timer attempt {:?} was not allocated by source node {owner:?}",
            timer.attempt
        )));
    }
    if tcp.last_attempt != timer.attempt && !allocated(tcp.last_attempt) {
        return Err(ValidationError::new(format!(
            "flow {flow:?} TCP last attempt was not allocated by source node {owner:?}, payload {:?}",
            tcp.last_attempt
        )));
    }
    let matching_events =
        flow_index.retransmission_timeout_events(owner, timer.attempt, timer.deadline_ns);
    // Timeout events do not encode a generation. When an ACK replaces a timer with the same
    // attempt and deadline, the first indistinguishable event consumes the current timer and the
    // remaining events are stale runtime no-ops. The state-generation check above identifies the
    // live generation, so validation only needs one event with its executable identity.
    if matching_events == 0 {
        return Err(ValidationError::new(format!(
            "flow {flow:?} TCP active retransmission timer has {matching_events} matching events; expected 1"
        )));
    }
    Ok(())
}

fn validate_scheduled_payload_sequence(
    image: &SimulationImage,
    owner: &NodeDescriptor,
    state: &crate::HostState,
    payload: PayloadId,
    flow: crate::FlowId,
    packets_emitted: u64,
) -> Result<(), ValidationError> {
    let node_count = u64::try_from(image.nodes.len()).unwrap_or(u64::MAX);
    let offset = payload.0.checked_sub(owner.id.0).ok_or_else(|| {
        ValidationError::new(format!(
            "flow {flow:?} scheduled payload {payload:?} is not allocated by source node {:?}",
            owner.id
        ))
    })?;
    if node_count == 0 || offset % node_count != 0 {
        return Err(ValidationError::new(format!(
            "flow {flow:?} scheduled payload {payload:?} is not allocated by source node {:?}",
            owner.id
        )));
    }
    let sequence = offset / node_count;
    if sequence >= state.next_payload_seq {
        return Err(ValidationError::new(format!(
            "flow {flow:?} scheduled payload {payload:?} sequence {sequence} is not below node {:?} next payload sequence {}",
            owner.id, state.next_payload_seq
        )));
    }
    if sequence < packets_emitted {
        return Err(ValidationError::new(format!(
            "flow {flow:?} scheduled payload {payload:?} sequence {sequence} was already consumed; generator has emitted {packets_emitted} packets"
        )));
    }
    Ok(())
}

struct DerivedChannelDelays {
    possible: BTreeMap<(LinkId, NodeId), u64>,
    required: BTreeSet<(LinkId, NodeId)>,
}

fn insert_derived_delay(
    delays: &mut BTreeMap<(LinkId, NodeId), u64>,
    route: (LinkId, NodeId),
    delay: u64,
) {
    delays
        .entry(route)
        .and_modify(|minimum| *minimum = (*minimum).min(delay))
        .or_insert(delay);
}

fn validate_packets_and_derive_delays(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    resident_packets: &[&crate::PacketDescriptor],
) -> Result<DerivedChannelDelays, ValidationError> {
    // A CE packet already admitted into the image can still create its CNP after the source has
    // finished producing data.  Its reverse path is therefore live independently of generator
    // status, just as an in-flight TCP data packet keeps its ACK path live.
    let live_dcqcn_cnp_flows = live_cnp_flows(image, flow_index, resident_packets);
    let mut possible = BTreeMap::<(LinkId, NodeId), u64>::new();
    let mut required = BTreeSet::<(LinkId, NodeId)>::new();
    for packet in &image.initial_packets {
        // Reuse the compute check's sender for tokens and feedback. Without
        // stages the flow index has no generator table, so look up only the
        // packet kinds that still need one.
        let indexed = if flow_index.has_stage_generators() {
            flow_index.generator_for_flow(image, packet.flow)
        } else {
            None
        };
        if indexed.is_some_and(is_compute_generator) {
            // A compute timer token names its timer event; it is never enqueued or transmitted.
            if packet.size_bytes != 0 || packet.kind != PacketKind::Data || packet.ecn_marked {
                return Err(ValidationError::new(format!(
                    "compute timer token {:?} must be a zero-byte NotECT data token",
                    packet.id
                )));
            }
            continue;
        }
        if packet.size_bytes == 0 && !packet.kind.is_timer_token() {
            return Err(ValidationError::new(format!(
                "packet {:?} has zero size, which cannot certify positive serialization",
                packet.id
            )));
        }
        let flow = flow(image, packet.flow).ok_or_else(|| {
            ValidationError::new(format!(
                "packet {:?} references unknown flow {:?}",
                packet.id, packet.flow
            ))
        })?;
        if packet.ecn_marked
            && !packet.kind.is_data()
            && !(flow.dctcp && matches!(packet.kind, PacketKind::TcpAck(_)))
        {
            return Err(ValidationError::new(format!(
                "packet {:?} has an ECN mark on non-data kind {:?}; control and feedback are NotECT",
                packet.id, packet.kind
            )));
        }
        let sender = || {
            if let Some(sender) = indexed {
                return Some(sender.generator);
            }
            let source =
                node(image, flow.source).expect("flow validation established the source node");
            ascending_generator(&image.host_states[source.state_slot as usize], flow.id)
        };
        if packet.kind.is_timer_token() {
            let owns_token = match packet.kind {
                PacketKind::RocePacingTimer => sender().is_some_and(|generator| {
                    matches!(generator.kind, FlowGeneratorKind::Roce(roce) if roce.pacing_timer_payload == packet.id)
                }),
                PacketKind::SwiftPacingTimer => sender().is_some_and(|generator| {
                    matches!(generator.kind, FlowGeneratorKind::Swift(swift) if swift.pacing_timer_payload == packet.id)
                }),
                PacketKind::HpccPacingTimer => sender().is_some_and(|generator| {
                    matches!(generator.kind, FlowGeneratorKind::Hpcc(hpcc) if hpcc.pacing_timer_payload == packet.id)
                }),
                PacketKind::SwiftDrainTimer => swift_receiver(image, flow)
                    .is_some_and(|receiver| receiver.drain_timer_payload == packet.id),
                _ => false,
            };
            if packet.size_bytes != 0 || !owns_token {
                return Err(ValidationError::new(format!(
                    "timer token {:?} must be zero-byte NotECT state owned by its queue pair",
                    packet.id
                )));
            }
            continue;
        }
        if matches!(packet.kind, PacketKind::DcqcnCnp(_)) {
            let is_dcqcn = sender()
                .is_some_and(|generator| matches!(generator.kind, FlowGeneratorKind::Dcqcn(_)));
            // A queue pair echoes ECN on its ACKs and never sends a CNP.
            if packet.size_bytes != 64 || !is_dcqcn {
                return Err(ValidationError::new(format!(
                    "DCQCN CNP packet {:?} must be an exact 64-byte NotECT frame bound to an unreliable DCQCN generator",
                    packet.id
                )));
            }
        }
        if control::frame(packet).map_err(|error| match error {
            control::FrameError::Size => ValidationError::new(format!(
                "PFC packet {:?} has size {}, expected exactly 64 bytes",
                packet.id, packet.size_bytes
            )),
            control::FrameError::Priority(priority) => ValidationError::new(format!(
                "PFC packet {:?} priority {} is outside 0..=7",
                packet.id, priority
            )),
        })? {
            continue;
        }
        if let PacketKind::CreditReturn(header) = packet.kind {
            credit::frame(packet.size_bytes, header).map_err(|error| {
                ValidationError::new(match error {
                    credit::FrameError::Size => format!(
                        "credit-return packet {:?} has size {}, expected exactly {} bytes",
                        packet.id,
                        packet.size_bytes,
                        crate::CREDIT_RETURN_FRAME_BYTES
                    ),
                    credit::FrameError::Empty => format!(
                        "credit-return packet {:?} must return at least one credit unit",
                        packet.id
                    ),
                })
            })?;
            continue;
        }
        // validate_generators already bound TCP and RoCE replies to their
        // senders. CNPs were checked above. Generic feedback still needs an owner.
        if packet.kind == PacketKind::Feedback && sender().is_none() {
            return Err(ValidationError::new(format!(
                "feedback packet {:?} for flow {:?} has no generator at source node {:?}",
                packet.id, flow.id, flow.source
            )));
        }
        // Even a zero-frontier NACK can arm an unreleased stage's pacer.
        if packet.kind.is_feedback()
            && indexed.is_some_and(|sender| {
                sender.stage.is_some_and(|stage| !stage.activated)
                    && matches!(
                        sender.kind,
                        FlowGeneratorKind::Roce(_) | FlowGeneratorKind::Hpcc(_)
                    )
            })
        {
            return Err(ValidationError::new(format!(
                "feedback packet {:?} targets unreleased RoCE stage of flow {:?}",
                packet.id, flow.id
            )));
        }
        let mut cumulative_delay = 0_u64;
        let sprayed_path = spray::live_sprayed_data_path(image, packet);
        let route: &[LinkId] = match &sprayed_path {
            Some(decoded) => &decoded.links[..decoded.len as usize],
            None => packet_route(flow, packet.kind),
        };
        // Liveness belongs to the packet. Every hop requires the same answer.
        let live = !route.is_empty() && flow_index.live_payloads(image).contains(&packet.id);
        let terminal = packet_terminal(flow, packet.kind);
        for (index, link_id) in route.iter().enumerate() {
            let link = link(image, *link_id).expect("validated flow route names an existing link");
            let delay = link.delay_ns(packet.size_bytes).map_err(|error| {
                ValidationError::new(format!(
                    "link {:?} delay overflows for packet {:?}: {error}",
                    link.id, packet.id
                ))
            })?;
            cumulative_delay = cumulative_delay.checked_add(delay).ok_or_else(|| {
                ValidationError::new(format!(
                    "packet {:?} cumulative minimum route delay overflows at link {:?}",
                    packet.id, link.id
                ))
            })?;
            let route = (
                link.id,
                route_target(image, route, index, terminal)
                    .expect("validated route has a direct target"),
            );
            insert_derived_delay(&mut possible, route, delay);
            if live {
                required.insert(route);
            }
        }
    }
    for state in &image.host_states {
        for generator in staged_generators(state) {
            let flow = flow(image, generator.flow).expect("generator validation established flow");
            let generator_can_emit = matches!(
                generator.next_emission.status,
                GeneratorStatus::Scheduled | GeneratorStatus::Blocked
            );
            let (packet_size_bytes, route, terminal) = match generator.kind {
                FlowGeneratorKind::Constant(constant) => (
                    constant.packet_size_bytes,
                    flow.route.as_slice(),
                    flow.target,
                ),
                FlowGeneratorKind::Tcp(tcp) => {
                    let ack_can_be_emitted =
                        generator_can_emit || live_tcp_data(image, flow_index, flow.id);
                    for (index, link_id) in flow.reverse_route.iter().enumerate() {
                        let link = link(image, *link_id)
                            .expect("validated reverse route names an existing link");
                        let delay = link.delay_ns(tcp.ack_size_bytes).map_err(|error| {
                            ValidationError::new(format!(
                                "link {:?} delay overflows for flow {:?} TCP ACK: {error}",
                                link.id, flow.id
                            ))
                        })?;
                        let route = (
                            link.id,
                            route_target(image, &flow.reverse_route, index, flow.source)
                                .expect("validated reverse route has a direct target"),
                        );
                        insert_derived_delay(&mut possible, route, delay);
                        if ack_can_be_emitted {
                            required.insert(route);
                        }
                    }
                    // TCP may emit a short final or congestion-window-limited segment.  A
                    // single byte is therefore the conservative lower bound for every future
                    // forward transmission on this route.
                    (1, flow.route.as_slice(), flow.target)
                }
                FlowGeneratorKind::Rate(rate) => {
                    let remaining = rate.total_bytes.saturating_sub(generator.bytes_emitted);
                    let tail = remaining % rate.packet_size_bytes;
                    let minimum = if remaining == 0 || tail == 0 {
                        rate.packet_size_bytes
                    } else {
                        tail
                    };
                    (minimum, flow.route.as_slice(), flow.target)
                }
                FlowGeneratorKind::Dcqcn(dcqcn) => {
                    let cnp_can_be_emitted =
                        generator_can_emit || live_dcqcn_cnp_flows.contains(&flow.id);
                    for (index, link_id) in flow.reverse_route.iter().enumerate() {
                        let link = link(image, *link_id)
                            .expect("validated reverse route names an existing link");
                        let delay = link.delay_ns(dcqcn.cnp_size_bytes).map_err(|error| {
                            ValidationError::new(format!(
                                "link {:?} delay overflows for flow {:?} DCQCN CNP: {error}",
                                link.id, flow.id
                            ))
                        })?;
                        let route = (
                            link.id,
                            route_target(image, &flow.reverse_route, index, flow.source)
                                .expect("validated reverse route has a direct target"),
                        );
                        insert_derived_delay(&mut possible, route, delay);
                        if cnp_can_be_emitted {
                            required.insert(route);
                        }
                    }
                    (
                        {
                            let remaining = dcqcn
                                .rate
                                .total_bytes
                                .saturating_sub(generator.bytes_emitted);
                            let tail = remaining % dcqcn.rate.packet_size_bytes;
                            if remaining == 0 || tail == 0 {
                                dcqcn.rate.packet_size_bytes
                            } else {
                                tail
                            }
                        },
                        flow.route.as_slice(),
                        flow.target,
                    )
                }
                FlowGeneratorKind::Roce(roce) => {
                    let feedback_can_be_emitted = generator_can_emit
                        || roce.snd_una < generator.bytes_emitted
                        || resident_roce_data(image, flow_index, flow.id);
                    let feedback_size = roce_feedback_max_bytes(image, flow);
                    for (index, link_id) in flow.reverse_route.iter().enumerate() {
                        let link = link(image, *link_id)
                            .expect("validated reverse route names an existing link");
                        let route = (
                            link.id,
                            route_target(image, &flow.reverse_route, index, flow.source)
                                .expect("validated reverse route has a direct target"),
                        );
                        let delay = link.delay_ns(feedback_size).map_err(|error| {
                            ValidationError::new(format!(
                                "link {:?} delay overflows for flow {:?} RoCE feedback: {error}",
                                link.id, flow.id
                            ))
                        })?;
                        insert_derived_delay(&mut possible, route, delay);
                        if feedback_can_be_emitted {
                            required.insert(route);
                        }
                    }
                    (
                        roce_future_data_min_bytes(roce),
                        flow.route.as_slice(),
                        flow.target,
                    )
                }
                FlowGeneratorKind::Swift(swift) => {
                    let feedback_can_be_emitted = generator_can_emit
                        || swift.snd_una < generator.bytes_emitted
                        || resident_roce_data(image, flow_index, flow.id);
                    let feedback_size = roce_feedback_max_bytes(image, flow);
                    for (index, link_id) in flow.reverse_route.iter().enumerate() {
                        let link = link(image, *link_id)
                            .expect("validated reverse route names an existing link");
                        let route = (
                            link.id,
                            route_target(image, &flow.reverse_route, index, flow.source)
                                .expect("validated reverse route has a direct target"),
                        );
                        let delay = link.delay_ns(feedback_size).map_err(|error| {
                            ValidationError::new(format!(
                                "link {:?} delay overflows for flow {:?} Swift feedback: {error}",
                                link.id, flow.id
                            ))
                        })?;
                        insert_derived_delay(&mut possible, route, delay);
                        if feedback_can_be_emitted {
                            required.insert(route);
                        }
                    }
                    (
                        swift_future_data_min_bytes(swift),
                        flow.route.as_slice(),
                        flow.target,
                    )
                }
                FlowGeneratorKind::Hpcc(hpcc_gen) => {
                    let feedback_can_be_emitted = generator_can_emit
                        || hpcc_gen.snd_una < generator.bytes_emitted
                        || resident_roce_data(image, flow_index, flow.id);
                    let feedback_size = roce_feedback_max_bytes(image, flow);
                    for (index, link_id) in flow.reverse_route.iter().enumerate() {
                        let link = link(image, *link_id)
                            .expect("validated reverse route names an existing link");
                        let route = (
                            link.id,
                            route_target(image, &flow.reverse_route, index, flow.source)
                                .expect("validated reverse route has a direct target"),
                        );
                        let delay = link.delay_ns(feedback_size).map_err(|error| {
                            ValidationError::new(format!(
                                "link {:?} delay overflows for flow {:?} HPCC feedback: {error}",
                                link.id, flow.id
                            ))
                        })?;
                        insert_derived_delay(&mut possible, route, delay);
                        if feedback_can_be_emitted {
                            required.insert(route);
                        }
                    }
                    (
                        hpcc_future_data_min_bytes(hpcc_gen),
                        flow.route.as_slice(),
                        flow.target,
                    )
                }
            };
            if image.spray.is_some() {
                let mut hop_err = None;
                spray::for_each_forward_hop(image, flow, |link_id, target| {
                    if hop_err.is_some() {
                        return;
                    }
                    let link =
                        link(image, link_id).expect("validated spray route names an existing link");
                    match link.delay_ns(packet_size_bytes) {
                        Ok(delay) => {
                            let route = (link.id, target);
                            insert_derived_delay(&mut possible, route, delay);
                            if generator_can_emit {
                                required.insert(route);
                            }
                        }
                        Err(error) => {
                            hop_err = Some(ValidationError::new(format!(
                                "link {:?} delay overflows for flow {:?} generator: {error}",
                                link.id, flow.id
                            )));
                        }
                    }
                });
                if let Some(error) = hop_err {
                    return Err(error);
                }
            } else {
                for (index, link_id) in route.iter().enumerate() {
                    let link =
                        link(image, *link_id).expect("validated flow route names an existing link");
                    let delay = link.delay_ns(packet_size_bytes).map_err(|error| {
                        ValidationError::new(format!(
                            "link {:?} delay overflows for flow {:?} generator: {error}",
                            link.id, flow.id
                        ))
                    })?;
                    let route = (
                        link.id,
                        route_target(image, route, index, terminal)
                            .expect("validated route has a direct target"),
                    );
                    insert_derived_delay(&mut possible, route, delay);
                    if generator_can_emit {
                        required.insert(route);
                    }
                }
            }
        }
    }
    Ok(DerivedChannelDelays { possible, required })
}

fn validate_owned_service_state(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    backend: Backend,
) -> Result<(), ValidationError> {
    let pending_event_frontier = image
        .initial_events
        .iter()
        .map(|event| event.key.time_ns)
        .min();
    for owner in image
        .nodes
        .iter()
        .filter(|node| node.kind == NodeKind::Host)
    {
        let state = &image.host_states[owner.state_slot as usize];
        let egress = link(image, state.egress_link).ok_or_else(|| {
            ValidationError::new(format!(
                "host node {:?} references unknown egress link {:?}",
                owner.id, state.egress_link
            ))
        })?;
        if egress.source != owner.id {
            return Err(ValidationError::new(format!(
                "host node {:?} egress link {:?} starts at node {:?}",
                owner.id, egress.id, egress.source
            )));
        }
        validate_payload_egress(
            image,
            owner.id,
            state.egress_link,
            "host queue",
            state.queue.iter().copied(),
        )?;
        if let Some(payload) = state.in_service {
            validate_payload_egress(
                image,
                owner.id,
                state.egress_link,
                "host in-service slot",
                [payload],
            )?;
        }
        if state.in_service.is_some() && state.tx_ready_pending {
            return Err(ValidationError::new(format!(
                "host node {:?} cannot be in service and have TxReady pending",
                owner.id
            )));
        }
        if state.tx_ready_pending && state.queue.is_empty() {
            return Err(ValidationError::new(format!(
                "host node {:?} has TxReady pending with an empty queue",
                owner.id
            )));
        }
        // With host-link PFC, a packet whose class is paused at the host's egress waits for its
        // RESUME, which schedules the service.
        // Without host-link PFC this is today's emptiness test: no per-packet work.
        let has_eligible_packet = match state.pfc.as_deref() {
            None => !state.queue.is_empty(),
            Some(pfc) if pfc.has_credit() => {
                let credit = pfc
                    .credit_state()
                    .copied()
                    .expect("credit host has credit state");
                credit::ready(credit, state.queue.front().copied(), |id| {
                    packet(image, id).map(|p| p.size_bytes)
                })
            }
            Some(pfc) if pfc.is_pfc() => pfc::ready::eligible(
                state.queue.as_slices(),
                Some(&pfc.paused_by_controller),
                BTreeSet::is_empty,
                |id| {
                    let packet = packet(image, id)?;
                    Some((flow(image, packet.flow)?, packet))
                },
            ),
            Some(_) => !state.queue.is_empty(),
        };
        if pfc::ready::missing(
            has_eligible_packet,
            state.in_service,
            state.tx_ready_pending,
        ) {
            return Err(ValidationError::new(format!(
                "host node {:?} has queued packets but neither active service nor TxReady pending",
                owner.id
            )));
        }
    }

    let mut switch_egress_owners = BTreeMap::new();
    for owner in image
        .nodes
        .iter()
        .filter(|node| node.kind == NodeKind::Switch)
    {
        let state = &image.switch_states[owner.state_slot as usize];
        if state.queues.len() > 1 {
            return Err(ValidationError::new(format!(
                "switch node {:?} owns {} egress queues; a switch LP may own at most one",
                owner.id,
                state.queues.len()
            )));
        }
        let mut egresses = BTreeSet::new();
        for (queue_index, queue) in state.queues.iter().enumerate() {
            if queue.drop_mark == crate::DropMarkPolicy::TailDrop {
                if let Some(limit) = backend.capacity_limit() {
                    if queue.queue_capacity_packets > limit {
                        return Err(ValidationError::new(format!(
                            "switch node {:?} queue {queue_index} capacity {} exceeds backend {backend} limit {limit}",
                            owner.id, queue.queue_capacity_packets
                        )));
                    }
                }
                if queue.queue_capacity_packets != 0
                    && queue.queue.len() as u64 > queue.queue_capacity_packets
                {
                    return Err(ValidationError::new(format!(
                        "switch node {:?} queue {queue_index} contains {} packets, exceeding capacity {}",
                        owner.id,
                        queue.queue.len(),
                        queue.queue_capacity_packets
                    )));
                }
            }
            let Some(egress_id) = queue.egress_link else {
                return Err(ValidationError::new(format!(
                    "switch node {:?} queue {queue_index} has no egress link",
                    owner.id
                )));
            };
            if !egresses.insert(egress_id) {
                return Err(ValidationError::new(format!(
                    "switch node {:?} has duplicate queues for egress link {egress_id:?}",
                    owner.id
                )));
            }
            if let Some(first_owner) = switch_egress_owners.insert(egress_id, owner.id) {
                return Err(ValidationError::new(format!(
                    "switch nodes {first_owner:?} and {:?} both own egress link {egress_id:?}",
                    owner.id
                )));
            }
            let egress = link(image, egress_id).ok_or_else(|| {
                ValidationError::new(format!(
                    "switch node {:?} queue {queue_index} references unknown egress link {egress_id:?}",
                    owner.id
                ))
            })?;
            if egress.source != owner.id {
                return Err(ValidationError::new(format!(
                    "switch node {:?} queue {queue_index} egress link {egress_id:?} starts at node {:?}",
                    owner.id, egress.source
                )));
            }
            validate_payload_egress(
                image,
                owner.id,
                egress_id,
                "switch queue",
                queue.queue.iter().copied(),
            )?;
            if let Some(payload) = queue.in_service {
                validate_payload_egress(
                    image,
                    owner.id,
                    egress_id,
                    "switch in-service slot",
                    [payload],
                )?;
            }
            validate_scheduler_state(
                image,
                flow_index,
                owner.id,
                queue_index,
                queue,
                pending_event_frontier,
            )?;
            if queue.in_service.is_some() && queue.tx_ready_pending {
                return Err(ValidationError::new(format!(
                    "switch node {:?} queue {queue_index} cannot be in service and have TxReady pending",
                    owner.id
                )));
            }
            if queue.tx_ready_pending && queue.queue.is_empty() {
                return Err(ValidationError::new(format!(
                    "switch node {:?} queue {queue_index} has TxReady pending with an empty queue",
                    owner.id
                )));
            }
            let has_eligible_packet = if let Some(credit) = queue.credit_state() {
                // Zero quantum is invalid, but the grant check comes later.
                if let Some(egress) = credit.egress.filter(|e| e.unit_bytes == 0) {
                    !queue.queue.is_empty() && egress.available_credits != 0
                } else {
                    let read = |id| {
                        *packet(image, id)
                            .expect("owned-state validation established queue payloads")
                    };
                    crate::scalar::credit::next(
                        queue.queue.front().copied(),
                        credit.egress,
                        &queue.scheduler,
                        |id| Ok(read(id)),
                        || {
                            let packets = queue.queue.iter().copied().map(read).collect::<Vec<_>>();
                            let mut candidate = queue.scheduler.clone();
                            Ok(crate::scalar::scheduler_select_position(
                                &mut candidate,
                                &packets,
                                owner.id,
                            )?
                            .map(|(position, _)| packets[position]))
                        },
                    )
                    .is_ok_and(|winner| winner.is_some())
                }
            } else {
                pfc::ready::eligible(
                    queue.queue.as_slices(),
                    queue.pfc_state().map(|pfc| &pfc.paused_by_controller),
                    BTreeSet::is_empty,
                    |id| {
                        let packet = packet(image, id)
                            .expect("owned-state validation established queue payloads");
                        let flow =
                            flow(image, packet.flow).expect("packet validation established flow");
                        Some((flow, packet))
                    },
                )
            };
            if pfc::ready::missing(
                has_eligible_packet,
                queue.in_service,
                queue.tx_ready_pending,
            ) {
                return Err(ValidationError::new(format!(
                    "switch node {:?} queue {queue_index} has eligible packets but neither active service nor TxReady pending",
                    owner.id
                )));
            }
        }
    }

    for link_id in possible_emission_links(image) {
        let link = link(image, link_id).expect("route validation established the link");
        let source = node(image, link.source).expect("link validation established the source");
        match source.kind {
            NodeKind::Host => {
                let state = &image.host_states[source.state_slot as usize];
                if state.egress_link != link_id {
                    return Err(ValidationError::new(format!(
                        "host node {:?} can emit over route link {link_id:?}, but owns egress link {:?}",
                        source.id, state.egress_link
                    )));
                }
            }
            NodeKind::Switch => {
                let state = &image.switch_states[source.state_slot as usize];
                if !state
                    .queues
                    .iter()
                    .any(|queue| queue.egress_link == Some(link_id))
                {
                    return Err(ValidationError::new(format!(
                        "switch node {:?} can emit over route link {link_id:?}, but owns no matching queue",
                        source.id
                    )));
                }
            }
        }
    }
    Ok(())
}

fn route_outgoing_index(
    image: &SimulationImage,
    route: &[LinkId],
    source: NodeId,
) -> Option<usize> {
    route.iter().position(|link_id| {
        link(image, *link_id).is_some_and(|route_link| route_link.source == source)
    })
}

/// The packet reserved for a scheduled emission, including a tick waiting on pacing credit.
fn pending_emission_payload(generator: &crate::FlowGeneratorState) -> Option<PayloadId> {
    let status = generator.next_emission.status;
    (status == GeneratorStatus::Scheduled
        || status == GeneratorStatus::Blocked
            && matches!(
                generator.kind,
                FlowGeneratorKind::Rate(_) | FlowGeneratorKind::Dcqcn(_)
            ))
    .then_some(generator.next_emission.payload)
}

fn executable_resident_packets<'a>(
    image: &'a SimulationImage,
    flow_index: &FlowIndex,
) -> Vec<&'a crate::PacketDescriptor> {
    let scheduled_payloads = image
        .host_states
        .iter()
        .flat_map(staged_generators)
        .filter_map(|generator| pending_emission_payload(&generator))
        .collect::<BTreeSet<_>>();
    let mut residents = Vec::new();
    inventory::executable_resident_packets(
        &image.initial_packets,
        |id| scheduled_payloads.contains(&id),
        |id| flow_index.live_payloads(image).contains(&id),
        &mut |i| residents.push(&image.initial_packets[i]),
    );
    residents
}

struct ResidentImage<'a> {
    image: &'a SimulationImage,
    index: &'a FlowIndex,
}

impl inventory::Image for ResidentImage<'_> {
    type Queue = crate::SwitchQueueState;

    fn flow(&self, id: crate::FlowId) -> Option<&FlowDescriptor> {
        flow(self.image, id)
    }

    fn generator(&self, source: NodeId, id: crate::FlowId) -> Option<&crate::FlowGeneratorState> {
        let host = node(self.image, source)?;
        ascending_generator(&self.image.host_states[host.state_slot as usize], id)
    }

    fn queues(&self, id: LinkId) -> Option<&[Self::Queue]> {
        let owner = node(self.image, link(self.image, id)?.source)?;
        if owner.kind != NodeKind::Switch {
            return None;
        }
        Some(&self.image.switch_states[owner.state_slot as usize].queues)
    }

    fn policy(queue: &Self::Queue) -> (Option<LinkId>, crate::DropMarkPolicy) {
        (queue.egress_link, queue.drop_mark)
    }

    fn first_selection(&self, id: PayloadId) -> usize {
        self.index.position(self.image, id).first_selection
    }
}

fn live_cnp_flows(
    image: &SimulationImage,
    index: &FlowIndex,
    packets: &[&crate::PacketDescriptor],
) -> BTreeSet<crate::FlowId> {
    let mut live = BTreeSet::new();
    inventory::live_dcqcn_cnp_flows(
        &ResidentImage { image, index },
        packets.len(),
        |i| packets[i],
        &mut |id| {
            live.insert(id);
        },
    );
    live
}

/// The earliest route hop allowed by any placement of this payload. Before ownership and
/// event validation, even inconsistent placements must contribute to the same bounds.
#[derive(Clone, Copy)]
struct PacketPosition {
    first_crossing: usize,
    first_selection: usize,
}

impl Default for PacketPosition {
    fn default() -> Self {
        Self {
            first_crossing: usize::MAX,
            first_selection: usize::MAX,
        }
    }
}

impl PacketPosition {
    fn can_cross(self, index: usize) -> bool {
        // A resident with no known position keeps the conservative PFC bound.
        self.first_crossing == usize::MAX || self.first_crossing <= index
    }
}

#[derive(Clone, Copy)]
enum Placement {
    Waiting,
    InService,
    RemoteArrival(crate::Event),
}

/// Reduce every queue slot and pending event once. Both former existential scans are suffix
/// tests on the route, so taking each minimum includes all owners and transmission siblings.
fn packet_positions(image: &SimulationImage) -> HashMap<PayloadId, PacketPosition> {
    let mut positions = HashMap::<PayloadId, PacketPosition>::new();
    visit_packet_placements(image, |id, owner, placement| {
        let Some(packet) = packet(image, id) else {
            return;
        };
        if matches!(
            packet.kind,
            PacketKind::Pfc(_) | PacketKind::CreditReturn(_)
        ) {
            return;
        }
        let Some(flow) = flow(image, packet.flow) else {
            return;
        };
        let decoded = spray::live_sprayed_data_path(image, packet);
        let route = match &decoded {
            Some(path) => &path.links[..path.len as usize],
            None => packet_route(flow, packet.kind),
        };
        let outgoing = route_outgoing_index(image, route, owner);
        let crossing = match placement {
            // PFC still counts the incoming transmission; scheduler selection is at the target.
            Placement::RemoteArrival(event) => routed_arrival_link(image, event, packet)
                .and_then(|incoming| route.iter().position(|link| *link == incoming)),
            Placement::Waiting | Placement::InService => outgoing,
        };
        let position = positions.entry(id).or_default();
        if let Some(index) = crossing {
            position.first_crossing = position.first_crossing.min(index);
        }
        if let Some(index) = outgoing {
            // An in-service packet has already passed selection on its current hop.
            let first = index + usize::from(matches!(placement, Placement::InService));
            position.first_selection = position.first_selection.min(first);
        }
    });
    positions
}

fn visit_packet_placements(
    image: &SimulationImage,
    mut record: impl FnMut(PayloadId, NodeId, Placement),
) {
    for owner in &image.nodes {
        let mut queue_positions = |queue: &VecDeque<PayloadId>, in_service| {
            for &payload in queue {
                record(payload, owner.id, Placement::Waiting);
            }
            if let Some(payload) = in_service {
                record(payload, owner.id, Placement::InService);
            }
        };
        match owner.kind {
            NodeKind::Host => {
                let state = &image.host_states[owner.state_slot as usize];
                queue_positions(&state.queue, state.in_service);
            }
            NodeKind::Switch => {
                for queue in &image.switch_states[owner.state_slot as usize].queues {
                    queue_positions(&queue.queue, queue.in_service);
                }
            }
        }
    }
    for &event in &image.initial_events {
        let placement = match event.kind {
            EventKind::PacketArrival | EventKind::TxReady => Placement::Waiting,
            EventKind::TxComplete => Placement::InService,
            EventKind::RemoteArrival => Placement::RemoteArrival(event),
            EventKind::PacingTimer | EventKind::RetransmissionTimeout => continue,
        };
        record(event.payload, event.target, placement);
    }
}

// A late duplicate still triggers an ACK. A descriptor kept only for the
// segment ledger cannot reach the receiver.
fn live_tcp_data(image: &SimulationImage, index: &FlowIndex, flow: crate::FlowId) -> bool {
    index.packets_for_flow(image, flow).any(|packet| {
        matches!(packet.kind, PacketKind::TcpData(_))
            && index.live_payloads(image).contains(&packet.id)
    })
}

fn tcp_future_data_max_frame(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    generator: &crate::FlowGeneratorState,
    tcp: crate::TcpGenerator,
) -> u64 {
    let mut packets = flow_index.packets_for_flow(image, generator.flow);
    tcp_ledger_limit(generator.next_emission.status, tcp, || packets.next())
}

/// Unacknowledged suffixes remain eligible for retransmission.
fn tcp_ledger_limit<'a>(
    status: GeneratorStatus,
    tcp: crate::TcpGenerator,
    mut packets: impl FnMut() -> Option<&'a crate::PacketDescriptor>,
) -> u64 {
    if matches!(status, GeneratorStatus::Finished | GeneratorStatus::Stopped) {
        return 0;
    }
    let mut maximum = tcp.mss_bytes.min(tcp.total_bytes - tcp.next_sequence);
    while let Some(packet) = packets() {
        if let PacketKind::TcpData(header) = packet.kind {
            if let Some(end) = header.sequence.checked_add(packet.size_bytes) {
                if header.sequence < tcp.next_sequence && end > tcp.highest_ack {
                    let suffix = end - header.sequence.max(tcp.highest_ack);
                    maximum = maximum.max(suffix);
                }
            }
        }
    }
    maximum
}

/// Residents supply an infallible bound. Generator bounds are evaluated on demand, in the
/// original host/generator order, when the validator reaches this egress and class.
#[derive(Default)]
struct DrrClass {
    resident_max: u64,
    generators: Vec<DrrContribution>,
}

struct DrrContribution {
    generator_index: usize,
    feedback: bool,
}

struct DrrGenerator {
    host_slot: usize,
    position: usize,
    frames: OnceCell<Result<(u64, u64), ValidationError>>,
}

#[derive(Default)]
struct DrrFrameBounds {
    egresses: HashMap<LinkId, Vec<DrrClass>>,
    generators: Vec<DrrGenerator>,
}

impl DrrFrameBounds {
    fn class_mut(&mut self, egress: LinkId, flow: crate::FlowId) -> Option<&mut DrrClass> {
        let classes = self.egresses.get_mut(&egress)?;
        let class = (flow.0 % classes.len() as u64) as usize;
        Some(&mut classes[class])
    }

    fn maximum_frame(
        &self,
        image: &SimulationImage,
        flow_index: &FlowIndex,
        class: &DrrClass,
    ) -> Result<u64, ValidationError> {
        let mut maximum = class.resident_max;
        for contribution in &class.generators {
            let source = &self.generators[contribution.generator_index];
            let &(data, feedback) = source
                .frames
                .get_or_init(|| {
                    let generator =
                        staged_generator(&image.host_states[source.host_slot], source.position);
                    let flow = flow(image, generator.flow).expect("validated generator flow");
                    drr_generator_frames(image, flow_index, flow, generator)
                })
                .as_ref()
                .map_err(Clone::clone)?;
            maximum = maximum.max(if contribution.feedback {
                feedback
            } else {
                data
            });
        }
        Ok(maximum)
    }
}

fn drr_generator_frames(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    flow: &FlowDescriptor,
    generator: StagedGenerator<'_>,
) -> Result<(u64, u64), ValidationError> {
    if let FlowGeneratorKind::Tcp(tcp) = generator.kind {
        let data = tcp_future_data_max_frame(image, flow_index, generator.generator, tcp);
        let ack = if data != 0 || tcp.bytes_in_flight != 0 {
            tcp.ack_size_bytes
        } else {
            0
        };
        return Ok((data, ack));
    }
    let active = executable_generator_packets(image, flow_index, generator)? != 0;
    let (data, feedback) = match generator.kind {
        FlowGeneratorKind::Constant(constant) => (constant.packet_size_bytes, 0),
        FlowGeneratorKind::Rate(rate) => (
            rate.packet_size_bytes
                .min(rate.total_bytes - generator.bytes_emitted),
            0,
        ),
        FlowGeneratorKind::Dcqcn(dcqcn) => (
            dcqcn
                .rate
                .packet_size_bytes
                .min(dcqcn.rate.total_bytes - generator.bytes_emitted),
            if active { dcqcn.cnp_size_bytes } else { 0 },
        ),
        FlowGeneratorKind::Roce(roce) => (
            roce_future_data_max_bytes(roce),
            if active
                || roce.snd_una < generator.bytes_emitted
                || resident_roce_data(image, flow_index, flow.id)
            {
                roce_feedback_max_bytes(image, flow)
            } else {
                0
            },
        ),
        FlowGeneratorKind::Swift(swift) => (
            swift_future_data_max_bytes(swift),
            if active
                || swift.snd_una < generator.bytes_emitted
                || resident_roce_data(image, flow_index, flow.id)
            {
                roce_feedback_max_bytes(image, flow)
            } else {
                0
            },
        ),
        FlowGeneratorKind::Hpcc(hpcc_gen) => (
            hpcc_future_data_max_bytes(hpcc_gen),
            if active
                || hpcc_gen.snd_una < generator.bytes_emitted
                || resident_roce_data(image, flow_index, flow.id)
            {
                roce_feedback_max_bytes(image, flow)
            } else {
                0
            },
        ),
        FlowGeneratorKind::Tcp(_) => unreachable!("TCP bounds use the segment ledger"),
    };
    Ok((if active { data } else { 0 }, feedback))
}

/// For one flow and direction, the largest resident frame first eligible at each hop.
struct DrrRoute<'a> {
    links: &'a [LinkId],
    outgoing: HashMap<NodeId, usize>,
    at_hop: Vec<u64>,
}

fn index_drr_residents(image: &SimulationImage, bounds: &mut DrrFrameBounds) {
    let mut routes = HashMap::new();
    visit_packet_placements(image, |id, owner, placement| {
        let Some(packet) = packet(image, id) else {
            return;
        };
        if matches!(
            packet.kind,
            PacketKind::Pfc(_) | PacketKind::CreditReturn(_)
        ) {
            return;
        }
        let flow = flow(image, packet.flow).expect("validated packet flow");
        if let Some(decoded) = spray::live_sprayed_data_path(image, packet) {
            let links = &decoded.links[..decoded.len as usize];
            if let Some(hop) = links
                .iter()
                .position(|id| image.links[id.0 as usize].source == owner)
            {
                let first = hop + usize::from(matches!(placement, Placement::InService));
                for &link_id in &links[first..] {
                    if let Some(class) = bounds.class_mut(link_id, flow.id) {
                        class.resident_max = class.resident_max.max(packet.size_bytes);
                    }
                }
            }
            return;
        }
        let links = packet_route(flow, packet.kind);
        if links.is_empty() {
            return;
        }
        let Some(route) = routes
            .entry((flow.id, packet.kind.is_data()))
            .or_insert_with(|| {
                // Cache disjoint routes too, so later placements need no further scan.
                if !links.iter().any(|link| bounds.egresses.contains_key(link)) {
                    return None;
                }
                // Validated routes visit each physical node at most once.
                let outgoing = links
                    .iter()
                    .enumerate()
                    .map(|(hop, id)| (image.links[id.0 as usize].source, hop))
                    .collect();
                Some(DrrRoute {
                    links,
                    outgoing,
                    at_hop: vec![0; links.len()],
                })
            })
        else {
            return;
        };
        if let Some(&hop) = route.outgoing.get(&owner) {
            let first = hop + usize::from(matches!(placement, Placement::InService));
            if let Some(maximum) = route.at_hop.get_mut(first) {
                *maximum = (*maximum).max(packet.size_bytes);
            }
        }
    });
    // A packet can have multiple initial placements. From its earliest eligible hop onward
    // its size is already in the prefix maximum, so later placements cannot change the bound.
    for ((flow, _), route) in routes {
        let Some(route) = route else { continue };
        let mut maximum = 0;
        for (&egress, bytes) in route.links.iter().zip(route.at_hop) {
            maximum = maximum.max(bytes);
            if let Some(class) = bounds.class_mut(egress, flow) {
                class.resident_max = class.resident_max.max(maximum);
            }
        }
    }
}

fn drr_frame_bounds(image: &SimulationImage) -> DrrFrameBounds {
    let mut bounds = DrrFrameBounds::default();
    for node in image
        .nodes
        .iter()
        .filter(|node| node.kind == NodeKind::Switch)
    {
        for queue in &image.switch_states[node.state_slot as usize].queues {
            let (Some(egress), SchedulerKind::DeficitRoundRobin(state)) =
                (queue.egress_link, &queue.scheduler)
            else {
                continue;
            };
            if !state.quanta_bytes.is_empty() {
                // Duplicate egresses are rejected before their scheduler is checked. Use the
                // first owner's class count, in the same node order as the structural checks.
                bounds.egresses.entry(egress).or_insert_with(|| {
                    (0..state.quanta_bytes.len())
                        .map(|_| DrrClass::default())
                        .collect()
                });
            }
        }
    }
    index_drr_residents(image, &mut bounds);
    for (host_slot, state) in image.host_states.iter().enumerate() {
        for (position, generator) in staged_generators(state).enumerate() {
            let flow = flow(image, generator.flow).expect("validated generator flow");
            let reverse: &[LinkId] = match generator.kind {
                FlowGeneratorKind::Constant(_) | FlowGeneratorKind::Rate(_) => &[],
                _ => &flow.reverse_route,
            };
            let generator_index = bounds.generators.len();
            let mut contributes = false;
            spray::for_each_forward_link(image, flow, |egress| {
                if let Some(class) = bounds.class_mut(egress, flow.id) {
                    class.generators.push(DrrContribution {
                        generator_index,
                        feedback: false,
                    });
                    contributes = true;
                }
            });
            for &egress in reverse {
                if let Some(class) = bounds.class_mut(egress, flow.id) {
                    class.generators.push(DrrContribution {
                        generator_index,
                        feedback: true,
                    });
                    contributes = true;
                }
            }
            if contributes {
                bounds.generators.push(DrrGenerator {
                    host_slot,
                    position,
                    frames: OnceCell::new(),
                });
            }
        }
    }
    bounds
}

fn validate_scheduler_state(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    owner: NodeId,
    queue_index: usize,
    queue: &crate::SwitchQueueState,
    pending_event_frontier: Option<u64>,
) -> Result<(), ValidationError> {
    validate_drop_mark_policy(image, owner, queue_index, queue)?;
    match &queue.scheduler {
        SchedulerKind::Fifo => Ok(()),
        SchedulerKind::StaticPriority { priorities } => {
            let mut waiting = queue.queue.iter();
            sp::ordered(priorities, || {
                let id = *waiting.next()?;
                let entry = packet(image, id)
                    .expect("packet and flow validation precede scheduler-state validation");
                Some((id, entry.flow))
            })
            .map_err(|error| match error {
                sp::OrderError::Empty => ValidationError::new(format!(
                    "switch node {owner:?} queue {queue_index} SP priorities must contain at least one class"
                )),
                sp::OrderError::Inversion(payload) => ValidationError::new(format!(
                    "switch node {owner:?} queue {queue_index} SP waiting queue is not ordered by descending priority at packet {payload:?}"
                )),
            })
        }
        SchedulerKind::WeightedFairQueue(state) => {
            if state.weights.is_empty() {
                return Err(ValidationError::new(format!(
                    "switch node {owner:?} queue {queue_index} WFQ weights must contain at least one class"
                )));
            }
            if let Some(class) = state.weights.iter().position(|weight| *weight == 0) {
                return Err(ValidationError::new(format!(
                    "switch node {owner:?} queue {queue_index} WFQ weight for class {class} must be positive"
                )));
            }
            if state.finish_times.len() != state.weights.len()
                || state.active_packets.len() != state.weights.len()
            {
                return Err(ValidationError::new(format!(
                    "switch node {owner:?} queue {queue_index} WFQ class-state lengths must equal its {} weights",
                    state.weights.len()
                )));
            }
            if state.virtual_time.denom() == &BigUint::from(0_u8) {
                return Err(ValidationError::new(format!(
                    "switch node {owner:?} queue {queue_index} WFQ virtual time has a zero denominator"
                )));
            }
            for (class, finish) in state.finish_times.iter().enumerate() {
                if finish.denom() == &BigUint::from(0_u8) {
                    return Err(ValidationError::new(format!(
                        "switch node {owner:?} queue {queue_index} WFQ finish state for class {class} has a zero denominator"
                    )));
                }
            }
            for (payload, finish) in &state.packet_finish_times {
                if finish.denom() == &BigUint::from(0_u8) {
                    return Err(ValidationError::new(format!(
                        "switch node {owner:?} queue {queue_index} WFQ finish tag for packet {payload:?} has a zero denominator"
                    )));
                }
            }
            if let Some(frontier) =
                pending_event_frontier.filter(|frontier| state.last_updated_ns > *frontier)
            {
                return Err(ValidationError::new(format!(
                    "switch node {owner:?} queue {queue_index} WFQ last update time {} exceeds pending event frontier {frontier}",
                    state.last_updated_ns
                )));
            }

            let active = queue
                .queue
                .iter()
                .copied()
                .chain(queue.in_service)
                .collect::<BTreeSet<_>>();
            let tagged = state
                .packet_finish_times
                .keys()
                .copied()
                .collect::<BTreeSet<_>>();
            if active != tagged {
                return Err(ValidationError::new(format!(
                    "switch node {owner:?} queue {queue_index} WFQ finish tags must name exactly the waiting plus in-service packets"
                )));
            }

            let mut expected_active = vec![0_u64; state.weights.len()];
            for payload in queue.queue.iter().copied().chain(queue.in_service) {
                let class = scheduler_class(image, payload, state.weights.len())
                    .expect("packet and flow validation precede scheduler-state validation");
                expected_active[class] = expected_active[class].checked_add(1).ok_or_else(|| {
                    ValidationError::new(format!(
                        "switch node {owner:?} queue {queue_index} WFQ active count overflows for class {class}"
                    ))
                })?;
            }
            if state.active_packets != expected_active {
                return Err(ValidationError::new(format!(
                    "switch node {owner:?} queue {queue_index} WFQ active counts {:?} do not match queued plus in-service counts {expected_active:?}",
                    state.active_packets
                )));
            }
            if state.active_packets.iter().all(|active| *active == 0)
                && state.virtual_time.numer() != &BigUint::from(0_u8)
            {
                return Err(ValidationError::new(format!(
                    "switch node {owner:?} queue {queue_index} idle WFQ virtual time must be zero"
                )));
            }

            let service = queue.in_service.map(|payload| {
                let class = scheduler_class(image, payload, state.weights.len())
                    .expect("packet and flow validation precede scheduler-state validation");
                (payload, class, &state.packet_finish_times[&payload])
            });
            let priority = |id| {
                let packet = packet(image, id).expect("validated queue payload");
                flow(image, packet.flow)
                    .expect("validated flow")
                    .packet_priority(packet.kind)
            };
            let mut check_order = service;
            let mut previous = None;
            // PFC queues close their history against the enabled priorities in validate_pfc.
            let mut maximum_waiting_finish = queue
                .pfc_state()
                .is_none()
                .then(|| vec![None; state.weights.len()]);
            for payload in &queue.queue {
                let finish = &state.packet_finish_times[payload];
                let class = scheduler_class(image, *payload, state.weights.len())
                    .expect("packet and flow validation precede scheduler-state validation");
                if finish.numer() == &BigUint::from(0_u8) {
                    return Err(ValidationError::new(format!(
                        "switch node {owner:?} queue {queue_index} WFQ finish tag for waiting packet {payload:?} must be positive"
                    )));
                }
                if finish > &state.finish_times[class] {
                    return Err(ValidationError::new(format!(
                        "switch node {owner:?} queue {queue_index} WFQ packet {payload:?} finish tag exceeds class {class} finish state"
                    )));
                }
                if previous.is_some_and(|previous: &crate::ExactRational| previous > finish) {
                    return Err(ValidationError::new(format!(
                        "switch node {owner:?} queue {queue_index} WFQ waiting queue is not ordered by nondecreasing exact finish tag at packet {payload:?}"
                    )));
                }
                // A later tag may already have departed at a different priority.
                // Within one class and eligibility group, the first waiter must
                // still follow the packet in service. The rest are ordered above.
                if let Some((serving, _, tag)) = check_order.filter(|&(id, c, _)| {
                    c == class
                        && (queue.pfc_state().is_none() || priority(id) == priority(*payload))
                }) {
                    if tag >= finish {
                        let reason = if queue.pfc_state().is_some() {
                            "cannot bypass its own PFC priority"
                        } else {
                            "must precede its first waiting packet"
                        };
                        return Err(ValidationError::new(format!(
                            "switch node {owner:?} queue {queue_index} WFQ in-service packet {serving:?} {reason} in class {class}"
                        )));
                    }
                    check_order = None;
                }
                if let Some(maxima) = &mut maximum_waiting_finish {
                    maxima[class] = Some(finish);
                }
                previous = Some(finish);
            }
            if let Some((payload, class, in_service_finish)) = service {
                if in_service_finish.numer() == &BigUint::from(0_u8) {
                    return Err(ValidationError::new(format!(
                        "switch node {owner:?} queue {queue_index} WFQ finish tag for in-service packet {payload:?} must be positive"
                    )));
                }
                if in_service_finish > &state.finish_times[class] {
                    return Err(ValidationError::new(format!(
                        "switch node {owner:?} queue {queue_index} WFQ in-service packet {payload:?} finish tag exceeds class {class} finish state"
                    )));
                }
                if maximum_waiting_finish
                    .as_ref()
                    .is_some_and(|maxima| maxima[class].is_none())
                    && in_service_finish != &state.finish_times[class]
                {
                    return Err(ValidationError::new(format!(
                        "switch node {owner:?} queue {queue_index} WFQ finish state for class {class} does not equal its in-service packet {payload:?} tag"
                    )));
                }
            }
            if let Some(maxima) = maximum_waiting_finish {
                for (class, maximum) in maxima.into_iter().enumerate() {
                    if maximum.is_some_and(|tag| tag != &state.finish_times[class]) {
                        return Err(ValidationError::new(format!(
                            "switch node {owner:?} queue {queue_index} WFQ finish state for class {class} does not equal its maximum waiting tag"
                        )));
                    }
                }
            }
            Ok(())
        }
        SchedulerKind::DeficitRoundRobin(state) => {
            if state.quanta_bytes.is_empty()
                || state.quanta_bytes.contains(&0)
                || state.deficits_bytes.len() != state.quanta_bytes.len()
                || usize::try_from(state.current_class)
                    .ok()
                    .is_none_or(|class| class >= state.quanta_bytes.len())
            {
                return Err(ValidationError::new(format!(
                    "switch node {owner:?} queue {queue_index} DRR requires positive quanta, matching deficits, and an in-range current class"
                )));
            }
            let egress = queue
                .egress_link
                .expect("owned service validation established the egress");
            let bounds = flow_index
                .drr_frames
                .get_or_init(|| drr_frame_bounds(image));
            // Only an imported visit can carry credit. The head that earned
            // the last grant is either still waiting (possibly paused) or
            // already debited, leaving less than a quantum. Drain leaves zero.
            let mut waiting = Vec::new();
            if state.deficits_bytes.iter().any(|&credit| credit != 0) {
                waiting.resize(state.quanta_bytes.len(), 0);
                for &id in &queue.queue {
                    let packet = packet(image, id).expect("validated queue payload");
                    let class = (packet.flow.0 % waiting.len() as u64) as usize;
                    waiting[class] = waiting[class].max(packet.size_bytes);
                }
            }
            for (class, (&quantum, frame)) in state
                .quanta_bytes
                .iter()
                .zip(&bounds.egresses[&egress])
                .enumerate()
            {
                let maximum_frame = bounds.maximum_frame(image, flow_index, frame)?;
                // Immediately before every refill D < head size, including
                // the last refill of a run of analytically skipped rounds.
                if maximum_frame != 0 && quantum.checked_add(maximum_frame - 1).is_none() {
                    return Err(ValidationError::new(format!(
                        "switch node {owner:?} queue {queue_index} DRR class {class} cannot accumulate enough deficit for a {maximum_frame}-byte packet without overflowing"
                    )));
                }
                let credit = state.deficits_bytes[class];
                if credit != 0
                    && (waiting[class] == 0 || credit.saturating_sub(quantum) >= waiting[class])
                {
                    return Err(ValidationError::new(format!(
                        "switch node {owner:?} queue {queue_index} DRR class {class} deficit {credit} exceeds the grant for its waiting backlog"
                    )));
                }
            }
            Ok(())
        }
        SchedulerKind::WeightedRoundRobin(state) => {
            if state.weights.is_empty()
                || state.weights.contains(&0)
                || state.packets_sent_in_round.len() != state.weights.len()
                || state
                    .packets_sent_in_round
                    .iter()
                    .zip(&state.weights)
                    .any(|(sent, weight)| sent > weight)
                || usize::try_from(state.current_class)
                    .ok()
                    .is_none_or(|class| class >= state.weights.len())
            {
                return Err(ValidationError::new(format!(
                    "switch node {owner:?} queue {queue_index} WRR requires positive weights, matching bounded counters, and an in-range current class"
                )));
            }
            Ok(())
        }
    }
}

fn validate_drop_mark_policy(
    image: &SimulationImage,
    owner: NodeId,
    queue_index: usize,
    queue: &crate::SwitchQueueState,
) -> Result<(), ValidationError> {
    let queued_bytes = queue.queue.iter().try_fold(0_u64, |total, payload| {
        let size = packet(image, *payload)
            .expect("packet validation precedes drop/mark validation")
            .size_bytes;
        total.checked_add(size).ok_or_else(|| {
            ValidationError::new(format!(
                "switch node {owner:?} queue {queue_index} byte depth exceeds u64"
            ))
        })
    })?;
    match queue.drop_mark {
        crate::DropMarkPolicy::TailDrop => Ok(()),
        crate::DropMarkPolicy::EcnRamp(policy) => {
            crate::ecn_ramp::ecn_ramp_policy_check(&policy).map_err(|reason| {
                ValidationError::new(format!(
                    "switch node {owner:?} queue {queue_index} ECN ramp {reason}"
                ))
            })?;
            if queued_bytes > policy.capacity_bytes {
                return Err(ValidationError::new(format!(
                    "switch node {owner:?} queue {queue_index} ECN ramp depth {queued_bytes} exceeds its byte capacity {}",
                    policy.capacity_bytes
                )));
            }
            Ok(())
        }
    }
}

/// A class's latest assigned tag may be in service ahead of older, paused packets,
/// or already gone. RESUME can have taken effect since the bypass. Check the enabled
/// priorities, not just the current pause bits. Return only gaps needing a departed tag.
fn wfq_bypassed_priorities(
    image: &SimulationImage,
    switch: &crate::SwitchState,
    queue: &crate::SwitchQueueState,
    wfq: &crate::WfqSchedulerState,
    link: LinkId,
    controlled: &BTreeSet<(LinkId, u8)>,
) -> Result<Option<Vec<u8>>, ValidationError> {
    wfq::bypassed_priorities::<crate::scalar::wfq::Exact>(
        wfq,
        queue.in_service,
        queue.queue.as_slices(),
        |id| {
            let p = *packet(image, id).expect("validated queue payload");
            let priority = flow(image, p.flow)
                .expect("validated flow")
                .packet_priority(p.kind);
            (p, priority)
        },
        |priority| controlled.contains(&(link, priority)),
        switch.departed_packets,
    )
    .map_err(|reason| match reason {
        wfq::BypassRefusal::Uncontrolled(class) => ValidationError::new(format!(
            "link {link:?} WFQ class {class} cannot bypass an uncontrolled priority"
        )),
        wfq::BypassRefusal::Departures(departed) => ValidationError::new(format!(
            "link {link:?} WFQ history requires at least {departed} prior departures"
        )),
    })
}

fn scheduler_class(
    image: &SimulationImage,
    payload: PayloadId,
    class_count: usize,
) -> Option<usize> {
    let packet = packet(image, payload)?;
    let class_count = u64::try_from(class_count).ok()?;
    usize::try_from(packet.flow.0 % class_count).ok()
}

fn validate_payload_egress(
    image: &SimulationImage,
    owner: NodeId,
    expected_egress: LinkId,
    location: &str,
    payloads: impl IntoIterator<Item = PayloadId>,
) -> Result<(), ValidationError> {
    for payload in payloads {
        let packet = packet(image, payload).ok_or_else(|| {
            ValidationError::new(format!(
                "node {owner:?} {location} references unknown packet {payload:?}"
            ))
        })?;
        let flow = flow(image, packet.flow).expect("packet validation established the flow");
        let actual_egress = packet_egress_at(image, flow, packet, owner);
        if actual_egress != Some(expected_egress) {
            return Err(ValidationError::new(format!(
                "node {owner:?} {location} contains packet {payload:?} for egress {actual_egress:?}, expected {expected_egress:?}"
            )));
        }
    }
    Ok(())
}

// Delivery or drop can exhaust the only packet on either route. The
// checkpoint still carries its channels. Index declared endpoints only
// on a miss in the packet/generator delay table.
fn declared_channel_routes(image: &SimulationImage) -> BTreeSet<(LinkId, NodeId)> {
    let mut routes = BTreeSet::new();
    for flow in &image.flows {
        spray::for_each_forward_hop(image, flow, |link, target| {
            routes.insert((link, target));
        });
        for (index, &link) in flow.reverse_route.iter().enumerate() {
            let target = route_target(image, &flow.reverse_route, index, flow.source)
                .expect("validated route has a direct target");
            routes.insert((link, target));
        }
    }
    routes
}

fn validate_channels(
    image: &SimulationImage,
    backend: Backend,
    derived_delays: &DerivedChannelDelays,
    pfc_channels: &BTreeSet<usize>,
) -> Result<(), ValidationError> {
    let mut channels_by_route = BTreeMap::<(LinkId, NodeId), usize>::new();
    let mut declared_routes = None;
    for (index, channel) in image.channels.iter().enumerate() {
        let link = link(image, channel.link).ok_or_else(|| {
            ValidationError::new(format!(
                "channel {index} references unknown link {:?}",
                channel.link
            ))
        })?;
        if !pfc_channels.contains(&index) && channel.source != link.source {
            return Err(ValidationError::new(format!(
                "channel {index} source {:?} does not match physical link {:?} source {:?}",
                channel.source, link.id, link.source,
            )));
        }
        let target = node(image, channel.target).ok_or_else(|| {
            ValidationError::new(format!(
                "channel {index} names unknown target node {:?}",
                channel.target
            ))
        })?;
        if resolve_transition(target.kind, EventKind::RemoteArrival).is_none() {
            return Err(ValidationError::new(format!(
                "channel {index} targets {:?} node {:?}, which cannot receive RemoteArrival",
                target.kind, target.id
            )));
        }
        if channel.event_kind != EventKind::RemoteArrival {
            return Err(ValidationError::new(format!(
                "channel {index} declares unsupported {:?}; packet links emit RemoteArrival",
                channel.event_kind
            )));
        }
        if pfc_channels.contains(&index) {
            continue;
        }
        if let Some(first) = channels_by_route.insert((channel.link, channel.target), index) {
            return Err(ValidationError::new(format!(
                "channel {index} duplicates channel {first} for link {:?} to node {:?}",
                channel.link, channel.target,
            )));
        }
        let route = (channel.link, channel.target);
        let derived = derived_delays.possible.get(&route).copied();
        if derived.is_none()
            && !declared_routes
                .get_or_insert_with(|| declared_channel_routes(image))
                .contains(&route)
        {
            return Err(ValidationError::new(format!(
                "channel {index} references link {:?} to node {:?}, which has no possible route-selected packet emission",
                channel.link, channel.target,
            )));
        };
        if backend.is_parallel() && channel.min_delay_ns == 0 {
            return Err(ValidationError::new(format!(
                "parallel backend {backend} channel {index} has zero min_delay_ns"
            )));
        }
        // Only routes with a resident packet or a generator have a
        // serialization bound. Never relax that bound on a shared route.
        if let Some(derived) = derived.filter(|&bound| channel.min_delay_ns > bound) {
            return Err(ValidationError::new(format!(
                "channel {index} declares min_delay_ns {}, exceeding derived bound {derived} for link {:?}",
                channel.min_delay_ns, channel.link
            )));
        }
    }

    for &(link_id, target) in &derived_delays.required {
        if !channels_by_route.contains_key(&(link_id, target)) {
            let link = link(image, link_id).expect("derived delay names a validated link");
            return Err(ValidationError::new(format!(
                "link {:?} can emit RemoteArrival from node {:?} to node {:?}, but no channel is declared",
                link.id, link.source, target,
            )));
        }
    }
    Ok(())
}

/// The host-to-host lanes of stage notifies, as channel indices.
///
/// A stage notify's lane is the channel from its source host to its target host on a link that
/// joins exactly those hosts: one per host pair, with event kind `RemoteArrival`, a positive
/// latency, and a link no routed packet crosses (so out-of-band delivery is all it carries). An
/// image without stage notifies has no lanes, whatever host-to-host links it declares.
fn validate_notify_lanes(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    derived_delays: &DerivedChannelDelays,
) -> Result<BTreeSet<usize>, ValidationError> {
    let mut lanes = BTreeSet::new();
    if !flow_index.has_stage_generators() {
        return Ok(lanes);
    }
    let mut candidates = BTreeMap::<(NodeId, NodeId), Vec<usize>>::new();
    for flow in &image.flows {
        if flow_index.is_notify_flow(image, flow.id) {
            candidates.entry((flow.source, flow.target)).or_default();
        }
    }
    if candidates.is_empty() {
        return Ok(lanes);
    }
    for (index, channel) in image.channels.iter().enumerate() {
        let Some(link) = link(image, channel.link) else {
            continue;
        };
        if let Some(found) = candidates.get_mut(&(link.source, link.target)) {
            if channel.source == link.source && channel.target == link.target {
                found.push(index);
            }
        }
    }
    for ((source, target), found) in candidates {
        let [index] = found[..] else {
            return Err(ValidationError::new(format!(
                "stage notifies from {source:?} to {target:?} need exactly one lane, found {}",
                found.len()
            )));
        };
        let channel = image.channels[index];
        if channel.event_kind != EventKind::RemoteArrival
            || channel.min_delay_ns == 0
            || derived_delays
                .possible
                .contains_key(&(channel.link, channel.target))
        {
            return Err(ValidationError::new(format!(
                "channel {index} is not a stage-notify lane: it must deliver RemoteArrival after a \
                 positive latency on a link no routed packet crosses"
            )));
        }
        lanes.insert(index);
    }
    Ok(lanes)
}

fn foreign_timeout_token(
    payload: PayloadId,
    flow: crate::FlowId,
    owner: NodeId,
    target: NodeId,
) -> ValidationError {
    ValidationError {
        detail: ValidationDetail::Execution(Box::new(
            crate::ExecutionError::TimeoutOwnerMismatch {
                payload,
                flow,
                owner,
                target,
            },
        )),
    }
}

fn validate_events(
    image: &SimulationImage,
    out_of_band_channels: &BTreeSet<usize>,
    lane_channels: &BTreeSet<usize>,
    pfc_ingresses: &PfcIngresses<'_>,
    credit: &CreditValidation<'_>,
) -> Result<(PfcActions, CreditInFlight), ValidationError> {
    let mut actions = PfcActions::new();
    let mut credit_inflight = CreditInFlight::default();
    let declared_route_channels = image
        .channels
        .iter()
        .enumerate()
        .filter(|(index, _)| !out_of_band_channels.contains(index))
        .map(|(_, channel)| {
            (
                channel.source,
                channel.target,
                channel.event_kind,
                channel.link,
            )
        })
        .collect::<BTreeSet<_>>();
    let mut semantic_events = BTreeSet::new();
    structure::initial_events(
        &image.nodes,
        &image.initial_events,
        &mut |index, event, origin, target| -> Result<(), ValidationError> {
            if event.kind == EventKind::RetransmissionTimeout {
                if origin.id != target.id || target.kind != NodeKind::Host {
                    return Err(ValidationError::new(format!(
                        "RetransmissionTimeout event {index} must be owned by one host node"
                    )));
                }
                return Ok(());
            }

            let packet = packet(image, event.payload).ok_or_else(|| {
                ValidationError::new(format!(
                    "initial event {index} references unknown packet {:?}",
                    event.payload
                ))
            })?;
            let flow = flow(image, packet.flow).expect("packet validation established the flow");
            if !semantic_events.insert((event.payload, event.kind, event.target)) {
                return Err(ValidationError::new(format!(
                    "initial event {index} duplicates {:?} for payload {:?} at node {:?}",
                    event.kind, event.payload, event.target
                )));
            }

            match event.kind {
                EventKind::PacketArrival => {
                    if !packet.kind.is_data() || event.target != flow.source {
                        return Err(ValidationError::new(format!(
                            "PacketArrival event {index} for payload {:?} targets node {:?}, but flow {:?} is sourced by node {:?}",
                            event.payload, event.target, flow.id, flow.source
                        )));
                    }
                    if origin.id != event.target {
                        return Err(ValidationError::new(format!(
                            "PacketArrival event {index} origin {:?} must equal its owner node {:?}",
                            origin.id, event.target
                        )));
                    }
                    validate_remaining_route_time(
                        image,
                        flow,
                        packet,
                        event.key.time_ns,
                        event.target,
                        index,
                    )?;
                }
                EventKind::TxReady | EventKind::TxComplete => {
                    // A reverse control lane delivers a single RemoteArrival.
                    // The tagged flow's reverse route cannot reserve port time.
                    if packet.kind.is_control_frame() {
                        return Err(ValidationError::new(format!(
                            "{:?} event {index} cannot serve a control frame {:?}",
                            event.kind, event.payload
                        )));
                    }
                    if origin.id != event.target {
                        return Err(ValidationError::new(format!(
                            "{:?} event {index} origin {:?} must equal target owner {:?}",
                            event.kind, origin.id, event.target
                        )));
                    }
                    if packet_egress_at(image, flow, packet, event.target).is_none() {
                        return Err(ValidationError::new(format!(
                            "{:?} event {index} targets node {:?}, which does not own service for payload {:?}",
                            event.kind, event.target, event.payload
                        )));
                    }
                }
                EventKind::RemoteArrival => {
                    if packet.kind == PacketKind::StageNotify {
                        // A stage notify crosses its host pair's lane, source to target.
                        let on_lane = lane_channels.iter().any(|channel_index| {
                            let channel = &image.channels[*channel_index];
                            channel.source == origin.id && channel.target == event.target
                        });
                        if !on_lane || origin.id != flow.source || event.target != flow.target {
                            return Err(ValidationError::new(format!(
                                "stage notify RemoteArrival event {index} from {:?} to {:?} is not on its flow's lane",
                                origin.id, event.target
                            )));
                        }
                    } else if let PacketKind::Pfc(header) = packet.kind {
                        control::record(
                            *event,
                            header,
                            |owner, target, link| pfc_ingresses.get(&(owner, target, link)).copied(),
                            &mut actions,
                        ).map_err(|error| match error {
                            control::ImportError::Undeclared => ValidationError::new(format!(
                                "PFC RemoteArrival event {index} from {:?} to {:?} has no declared control lane for link {:?}",
                                origin.id, event.target, header.controlled_link
                            )),
                            control::ImportError::Disabled(channel_index) => ValidationError::new(format!(
                                "PFC RemoteArrival event {index} uses disabled priority {} on control lane {channel_index}",
                                header.priority
                            )),
                        })?;
                    } else if let PacketKind::CreditReturn(header) = packet.kind {
                        if !credit::returned(
                            origin.id,
                            event.target,
                            header,
                            |from, to, link| {
                                credit
                                    .ingresses
                                    .get(&(from, to, link))
                                    .map(|i| i.control_channel_index)
                            },
                            credit_inflight
                                .return_units_by_link
                                .entry(header.controlled_link)
                                .or_default(),
                            &mut |index| {
                                *credit_inflight
                                    .imported_returns_by_channel
                                    .entry(index)
                                    .or_default() += 1
                            },
                        ) {
                            return Err(ValidationError::new(format!(
                                "credit-return RemoteArrival event {index} from {:?} to {:?} has no declared control lane for link {:?}",
                                origin.id, event.target, header.controlled_link
                            )));
                        }
                    } else {
                        let decoded = spray::live_sprayed_data_path(image, packet);
                        let route = match &decoded {
                            Some(path) => &path.links[..path.len as usize],
                            None => packet_route(flow, packet.kind),
                        };
                        if !route.iter().any(|link_id| {
                            declared_route_channels.contains(&(
                                origin.id,
                                event.target,
                                EventKind::RemoteArrival,
                                *link_id,
                            ))
                        }) {
                            return Err(ValidationError::new(format!(
                                "RemoteArrival event {index} from {:?} to {:?} has no declared route channel for payload {:?}",
                                origin.id, event.target, event.payload
                            )));
                        }
                        if !credit.egresses.is_empty() && target.kind == NodeKind::Switch {
                            if let Some(incoming) = routed_arrival_link(image, *event, packet) {
                                if let Some(&egress) = credit.egresses.get(&incoming) {
                                    credit::sent(
                                        egress,
                                        packet.size_bytes,
                                        credit_inflight
                                            .data_units_by_link
                                            .entry(incoming)
                                            .or_default(),
                                    );
                                }
                            }
                        }
                        validate_remaining_route_time(
                            image,
                            flow,
                            packet,
                            event.key.time_ns,
                            event.target,
                            index,
                        )?;
                    }
                }
                EventKind::PacingTimer => {
                    let expected_owner = if packet.kind == PacketKind::SwiftDrainTimer {
                        flow.target
                    } else {
                        flow.source
                    };
                    if origin.id != event.target || event.target != expected_owner {
                        return Err(ValidationError::new(format!(
                            "PacingTimer event {index} for payload {:?} must be owned by host {:?}",
                            event.payload, expected_owner
                        )));
                    }
                    if !packet.kind.is_data()
                        && !packet.kind.is_timer_token()
                        && packet.kind != PacketKind::StageNotify
                    {
                        return Err(ValidationError::new(format!(
                            "PacingTimer event {index} references non-data payload {:?}",
                            event.payload
                        )));
                    }
                }
                EventKind::RetransmissionTimeout => unreachable!("handled before packet lookup"),
            }
            Ok(())
        },
    )
    .map_err(|refusal| match refusal {
        structure::EventRefusal::Header(refusal) => {
            refusal.report(&image.nodes, &image.initial_events)
        }
        structure::EventRefusal::Body(error) => error,
    })?;
    Ok((actions, credit_inflight))
}

fn validate_remaining_route_time(
    image: &SimulationImage,
    flow: &FlowDescriptor,
    packet: &crate::PacketDescriptor,
    start_time_ns: u64,
    start_node: NodeId,
    event_index: usize,
) -> Result<(), ValidationError> {
    let terminal = packet_terminal(flow, packet.kind);
    if start_node == terminal {
        return Ok(());
    }
    let decoded = spray::live_sprayed_data_path(image, packet);
    let route = match &decoded {
        Some(path) => &path.links[..path.len as usize],
        None => packet_route(flow, packet.kind),
    };
    let mut remaining_delay = 0_u64;
    let mut started = false;
    for link_id in route {
        let link = link(image, *link_id).expect("flow validation established the route link");
        if link.source == start_node {
            started = true;
        }
        if started {
            let delay = link
                .delay_ns(packet.size_bytes)
                .expect("packet/link delay validation already succeeded");
            remaining_delay = remaining_delay
                .checked_add(delay)
                .expect("cumulative packet route validation already succeeded");
        }
    }
    if !started {
        return Err(ValidationError::new(format!(
            "initial event {event_index} starts payload {:?} at node {start_node:?}, which is not on flow {:?}",
            packet.id, flow.id
        )));
    }
    start_time_ns
        .checked_add(remaining_delay)
        .ok_or_else(|| {
            ValidationError::new(format!(
                "initial event {event_index} time {start_time_ns} plus remaining route delay {remaining_delay} overflows for payload {:?} at node {start_node:?}",
                packet.id
            ))
        })?;
    Ok(())
}

// The two pacers use identical byte bookkeeping but report distinct refusals.
fn pacing_error(generator: StagedGenerator<'_>, error: source::SourceRefusal) -> ValidationError {
    use source::SourceRefusal;
    let flow = generator.flow;
    if matches!(generator.kind, FlowGeneratorKind::Dcqcn(_)) {
        match error {
            SourceRefusal::RateBytesState(total) => {
                return ValidationError::new(format!(
                    "flow {flow:?} DCQCN emitted byte state exceeds total bytes {total}"
                ));
            }
            SourceRefusal::RateBookkeepingWidth => {
                return ValidationError::new(format!(
                    "flow {flow:?} DCQCN byte bookkeeping exceeds u128"
                ));
            }
            SourceRefusal::RateBookkeeping(actual, expected) => {
                return ValidationError::new(format!(
                    "flow {flow:?} DCQCN records {actual} emitted bytes, expected {expected}"
                ));
            }
            _ => {}
        }
    }
    ValidationError::new(error.message(flow))
}

fn pacing_count(
    generator: StagedGenerator<'_>,
    result: Result<Option<u64>, source::SourceRefusal>,
) -> Result<u64, ValidationError> {
    result
        .map_err(|error| pacing_error(generator, error))?
        .ok_or_else(|| {
            ValidationError::new(format!(
                "flow {:?} executable rate packet count exceeds u64",
                generator.flow
            ))
        })
}

fn fastest_rate(generator: StagedGenerator<'_>) -> crate::RateGenerator {
    match generator.kind {
        FlowGeneratorKind::Rate(rate) => rate,
        FlowGeneratorKind::Dcqcn(ref dcqcn) => pacing::fastest(dcqcn),
        _ => unreachable!("only rate-paced generators have pacing state"),
    }
}

/// The device planner has no event index. Allow the entire grid for parked senders
/// there, and use the tighter checkpoint bound below for validation.
pub(crate) fn roce_grid_ticks(
    stop: u64,
    generator: &crate::FlowGeneratorState,
    roce: &crate::RoceGenerator,
) -> u128 {
    let start = if roce.pacer_armed {
        generator.next_emission.departure_time_ns
    } else if generator.next_emission.status == GeneratorStatus::Blocked {
        roce.pacer.first_pacing_time_ns
    } else {
        return 0;
    };
    ticks_from(start, stop, roce.pacer.pacing_interval_ns)
}

pub(crate) fn hpcc_grid_ticks(
    stop: u64,
    generator: &crate::FlowGeneratorState,
    hpcc: &crate::HpccGenerator,
) -> u128 {
    let start = if hpcc.pacer_armed {
        generator.next_emission.departure_time_ns
    } else if generator.next_emission.status == GeneratorStatus::Blocked {
        hpcc.pacer.first_pacing_time_ns
    } else {
        return 0;
    };
    ticks_from(start, stop, hpcc.pacer.pacing_interval_ns)
}

/// The inclusive unit grid from zero through MAX has 2^64 points.
pub(crate) fn ticks_from(start: u64, stop: u64, interval: u64) -> u128 {
    if start > stop || interval == 0 {
        return 0;
    }
    u128::from((stop - start) / interval) + 1
}

/// Crediting ticks are at least one interval apart and each sends at most one packet.
/// A parked sender cannot spend time preceding the first event in this checkpoint.
fn remaining_roce_ticks(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    generator: StagedGenerator<'_>,
    roce: crate::RoceGenerator,
) -> Result<u64, ValidationError> {
    qp::opportunities(
        generator.generator,
        &roce,
        generator.stage.is_some_and(|stage| !stage.activated),
        image.stop_time_ns,
        flow_index.first_admissible_event_time_ns,
    )
    .map_err(|error| ValidationError::new(error.message(&generator, &roce)))
}

/// Extra pacing ticks beyond [`roce_grid_ticks`] before the stop time. Feedback that reopens a
/// window after the parked pacer's floor can cause an immediate tick off the old grid. The ACK or
/// NACK then anchors the new grid.
///
/// Every tick but such a restart lies at least one interval after the tick before it, so at most
/// [`roce_grid_ticks`] of them remain. Each restart follows the window-blocked tick that parked
/// the pacer: a future grid tick, the park the pair is in now, or a restarted tick that found the
/// window still closed. Such a tick was restarted by an ACK that moved `snd_una` by at least a
/// packet (a NACK's restart rewinds `next_psn` to `snd_una`, which opens the window), so there are
/// at most as many as unacknowledged packets. None without a window, or with no tick left.
pub(crate) fn roce_restart_ticks(roce: crate::RoceGenerator, grid_ticks: u64) -> u64 {
    if roce.window_bytes == 0 || grid_ticks == 0 {
        return 0;
    }
    let unacknowledged = roce
        .pacer
        .total_bytes
        .saturating_sub(roce.snd_una)
        .div_ceil(roce.pacer.mtu_bytes.max(1));
    grid_ticks
        .saturating_add(unacknowledged)
        .saturating_add(u64::from(roce.window_parked))
}

/// Retransmission-timeout installations a RoCE queue pair can still make until the stop time.
///
/// A timeout is installed when a send makes data outstanding (at most one per pacing tick), when
/// an ACK or NACK advances or rewinds the pair (including already resident replies),
/// and when a timeout fires and re-arms (at most one per `rto_ns` until
/// the stop time). With the timeout off there are none.
fn roce_timer_installations(
    stop: u64,
    first: Option<u64>,
    rto_ns: u64,
    armed_deadline: Option<u64>,
    pacing_ticks: u64,
    feedback_packets: u64,
) -> Option<u64> {
    if rto_ns == 0 || (armed_deadline.is_none() && pacing_ticks == 0) {
        return Some(0);
    }
    let Some(first) = first else {
        return Some(0);
    };
    // An unarmed pair can start its timer chain immediately. Once armed, that
    // installation has been issued. Only the actual deadline can fire before
    // first + RTO, even if feedback replaces a distant imported deadline.
    // Every subsequent firing needs a full RTO after the preceding one.
    let start = match armed_deadline {
        None => first,
        Some(deadline) => deadline.min(first.saturating_add(rto_ns)),
    };
    let timers = ticks_from(start, stop, rto_ns);
    let total = u128::from(pacing_ticks) + u128::from(feedback_packets) + timers;
    if total > u128::from(u64::MAX) {
        None
    } else {
        Some(total as u64)
    }
}

/// The RoCE receiver of `flow`, held by the flow's target host in canonical `FlowId` order.
fn roce_receiver<'a>(
    image: &'a SimulationImage,
    flow: &FlowDescriptor,
) -> Option<&'a crate::RoceReceiverState> {
    let target = node(image, flow.target)?;
    if target.kind != NodeKind::Host {
        return None;
    }
    let receivers = image
        .host_states
        .get(target.state_slot as usize)?
        .roce_receivers
        .as_deref()?;
    receivers
        .binary_search_by_key(&flow.id, |receiver| receiver.flow)
        .ok()
        .map(|index| &receivers[index])
}

/// The selective RoCE receiver of `flow`, held by the flow's target host in canonical `FlowId` order.
fn roce_selective_receiver<'a>(
    image: &'a SimulationImage,
    flow: &FlowDescriptor,
) -> Option<&'a crate::RoceSelectiveReceiverState> {
    let target = node(image, flow.target)?;
    if target.kind != NodeKind::Host {
        return None;
    }
    image
        .host_states
        .get(target.state_slot as usize)?
        .selective_receiver(flow.id)
}

/// The Swift receiver of `flow`, held by the flow's target host in canonical `FlowId` order.
fn swift_receiver<'a>(
    image: &'a SimulationImage,
    flow: &FlowDescriptor,
) -> Option<&'a crate::SwiftReceiverState> {
    let target = node(image, flow.target)?;
    if target.kind != NodeKind::Host {
        return None;
    }
    let swift = image
        .host_states
        .get(target.state_slot as usize)?
        .swift_receivers
        .as_deref()?;
    swift
        .receivers
        .binary_search_by_key(&flow.id, |receiver| receiver.flow)
        .ok()
        .map(|index| &swift.receivers[index])
}

// A completed sender can still have retransmissions on the wire. Their
// ACKs need the same reverse channels, DRR allowance and PFC headroom.
fn resident_roce_data(image: &SimulationImage, index: &FlowIndex, flow: crate::FlowId) -> bool {
    index.packets_for_flow(image, flow).any(|packet| {
        matches!(
            packet.kind,
            PacketKind::RoceData(_) | PacketKind::SwiftData(_) | PacketKind::HpccData(_)
        )
    })
}

/// The largest feedback packet of a RoCE or Swift flow: an ACK or NACK (no CNP).
fn roce_feedback_max_bytes(image: &SimulationImage, flow: &FlowDescriptor) -> u64 {
    roce_receiver(image, flow)
        .map(|receiver| receiver.ack_size_bytes)
        .or_else(|| roce_selective_receiver(image, flow).map(|receiver| receiver.ack_size_bytes))
        .or_else(|| swift_receiver(image, flow).map(|receiver| receiver.ack_size_bytes))
        .unwrap_or(0)
}

fn swift_future_data_max_bytes(swift: crate::SwiftGenerator) -> u64 {
    swift
        .mtu_bytes
        .min(swift.total_bytes.saturating_sub(swift.snd_una))
}

fn swift_future_data_min_bytes(swift: crate::SwiftGenerator) -> u64 {
    let tail = swift.total_bytes % swift.mtu_bytes.max(1);
    if tail == 0 { swift.mtu_bytes } else { tail }
}

/// Conservative upper bound on the data packets a Swift sender can still emit through `stop_time_ns`.
fn swift_attempt_upper_bound(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    generator: StagedGenerator<'_>,
    swift: crate::SwiftGenerator,
) -> Result<u64, ValidationError> {
    if matches!(
        generator.next_emission.status,
        GeneratorStatus::Finished | GeneratorStatus::Stopped
    ) || swift.snd_una >= swift.total_bytes
    {
        return Ok(0);
    }
    let Some(first) = flow_index.first_admissible_event_time_ns else {
        return Ok(0);
    };
    let fresh = swift
        .total_bytes
        .saturating_sub(swift.snd_una)
        .div_ceil(swift.mtu_bytes.max(1));
    let total_packets = swift.total_bytes.div_ceil(swift.mtu_bytes.max(1));
    let max_flight = swift.max_cwnd_packets.min(total_packets);
    let flow = flow(image, generator.flow).expect("generator validation established flow");
    let ack_size = swift_receiver(image, flow).map_or(64, |r| r.ack_size_bytes);
    let rev_ser_ns = flow
        .reverse_route
        .last()
        .and_then(|&id| link(image, id))
        .and_then(|l| crate::serialization_time_ns(ack_size, l.rate_bps).ok())
        .unwrap_or(1)
        .max(1);
    let span = image.stop_time_ns.saturating_sub(first);
    let preloaded_fb = flow_index
        .packets_for_flow(image, generator.flow)
        .filter(|p| {
            matches!(
                p.kind,
                PacketKind::SwiftAck(_)
                    | PacketKind::SwiftNack(_)
                    | PacketKind::SwiftResourceNack(_)
            )
        })
        .count() as u128;
    let fb_triggers = preloaded_fb + u128::from(span / rev_ser_ns) + 1;
    let rto_triggers = if swift.min_rto_ns == 0 {
        0_u128
    } else {
        ticks_from(first, image.stop_time_ns, swift.min_rto_ns)
    };
    let total = u128::from(fresh) + u128::from(max_flight) * (fb_triggers + rto_triggers);
    u64::try_from(total).map_err(|_| {
        ValidationError::new(format!(
            "flow {:?} Swift finite-run attempt bound exceeds u64",
            generator.flow
        ))
    })
}

fn hpcc_future_data_max_bytes(sender: crate::HpccGenerator) -> u64 {
    let payload = sender
        .pacer
        .mtu_bytes
        .min(sender.pacer.total_bytes.saturating_sub(sender.snd_una));
    payload.saturating_add(sender.int_wire_bytes)
}

fn hpcc_future_data_min_bytes(sender: crate::HpccGenerator) -> u64 {
    let tail = sender.pacer.total_bytes % sender.pacer.mtu_bytes.max(1);
    let payload = if tail == 0 {
        sender.pacer.mtu_bytes
    } else {
        tail
    };
    payload.saturating_add(sender.int_wire_bytes)
}

fn remaining_hpcc_ticks(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    generator: StagedGenerator<'_>,
    sender: crate::HpccGenerator,
) -> Result<u64, ValidationError> {
    let gated = generator.stage.is_some_and(|stage| !stage.activated);
    let stop = image.stop_time_ns;
    let slots = if sender.pacer_armed || generator.next_emission.status != GeneratorStatus::Blocked
    {
        let start = if sender.pacer_armed {
            generator.next_emission.departure_time_ns
        } else if generator.next_emission.status == GeneratorStatus::Blocked {
            sender.pacer.first_pacing_time_ns
        } else {
            return Ok(0);
        };
        ticks_from(start, stop, sender.pacer.pacing_interval_ns)
    } else {
        let Some(first) = flow_index.first_admissible_event_time_ns else {
            return Ok(0);
        };
        let start = if gated
            || sender.window_parked && first >= generator.next_emission.departure_time_ns
        {
            first
        } else {
            let Some(next) = crate::scalar::hpcc::restart_time_ns(&sender, first) else {
                return Ok(0);
            };
            next
        };
        ticks_from(start, stop, sender.pacer.pacing_interval_ns)
    };
    u64::try_from(slots).map_err(|_| {
        ValidationError::new(format!(
            "flow {:?} HPCC pacing tick bound exceeds u64",
            generator.flow
        ))
    })
}

fn hpcc_restart_ticks(sender: crate::HpccGenerator, grid_ticks: u64) -> u64 {
    if grid_ticks == 0 {
        return 0;
    }
    let unacknowledged = sender
        .pacer
        .total_bytes
        .saturating_sub(sender.snd_una)
        .div_ceil(sender.pacer.mtu_bytes.max(1));
    grid_ticks
        .saturating_add(unacknowledged)
        .saturating_add(u64::from(sender.window_parked))
}

#[allow(clippy::too_many_arguments)]
fn validate_hpcc_generator(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    owner: NodeId,
    generator: StagedGenerator<'_>,
    flow: &FlowDescriptor,
    sender: crate::HpccGenerator,
    pacing_counts: &BTreeMap<(NodeId, PayloadId, u64), usize>,
) -> Result<(), ValidationError> {
    let invalid = |what: &str| ValidationError::new(format!("flow {:?} HPCC {what}", flow.id));
    if flow.route.len() < 2 || flow.reverse_route.len() < 2 {
        return Err(invalid(
            "requires at least one switch hop on both forward and reverse routes",
        ));
    }
    let hops = flow.route.len() - 1;
    let receiver = roce_receiver(image, flow)
        .ok_or_else(|| invalid("has no RoCE receiver state at its target host"))?;
    if let Some(reason) = hpcc::validate_config(
        sender.config,
        hops as u64,
        sender.pacer.mtu_bytes,
        sender.pacer.total_bytes,
        sender.rto_ns,
        receiver.ack_every_packets,
        sender.pacer.pacing_interval_ns,
        sender.int_wire_bytes,
    ) {
        return Err(invalid(reason));
    }
    if let Some(reason) = hpcc::validate_receiver(receiver, &sender) {
        return Err(invalid(reason));
    }
    let source_node = node(image, owner).expect("generator validation established owner");
    let host = &image.host_states[source_node.state_slot as usize];
    let hpcc_state = host
        .hpcc_state()
        .ok_or_else(|| invalid("sender host is missing HostHpccState"))?;
    let hist_idx = crate::hpcc::history_index(&hpcc_state.histories, flow.id)
        .ok_or_else(|| invalid("sender host is missing HpccSenderHistory for this flow"))?;
    let history = &hpcc_state.histories[hist_idx].entries;
    if let Some(reason) =
        hpcc::validate_generator_state(generator.generator, &sender, hops, history)
    {
        return Err(invalid(reason));
    }
    let token = sender.pacing_timer_payload;
    let Some(token_packet) = packet(image, token) else {
        return Err(invalid("is missing its HpccPacingTimer token packet"));
    };
    if token_packet.flow != flow.id
        || token_packet.size_bytes != 0
        || token_packet.ecn_marked
        || token_packet.kind != PacketKind::HpccPacingTimer
    {
        return Err(invalid("has an invalid HpccPacingTimer token packet"));
    }
    let total_ticks = pending_ticks_with_payload(pacing_counts, owner, token);
    let gated = generator.stage.is_some_and(|stage| !stage.activated);
    if gated {
        if sender.pacer_armed || sender.window_parked || total_ticks != 0 {
            return Err(invalid(
                "unreleased stage cannot have armed or pending ticks",
            ));
        }
    } else if sender.pacer_armed {
        let at_time = pacing_counts
            .get(&(owner, token, generator.next_emission.departure_time_ns))
            .copied()
            .unwrap_or(0);
        if at_time != 1 || total_ticks != 1 {
            return Err(invalid(
                "armed pacer must have exactly one pending PacingTimer at departure_time_ns",
            ));
        }
    } else if total_ticks != 0 {
        return Err(invalid(
            "unarmed pacer cannot have pending PacingTimer events",
        ));
    }
    let total_timeouts = flow_index.retransmission_timeout_events_with_payload(owner, token);
    if sender.rto_ns != 0 && sender.snd_una < generator.bytes_emitted {
        let at_deadline =
            flow_index.retransmission_timeout_events(owner, token, sender.rto_deadline_ns);
        if at_deadline != 1 || total_timeouts != 1 {
            return Err(invalid(
                "outstanding bytes with rto_ns > 0 require exactly one RetransmissionTimeout at rto_deadline_ns",
            ));
        }
    } else if total_timeouts != 0 {
        return Err(invalid(
            "unexpected RetransmissionTimeout for HPCC flow without armed RTO",
        ));
    }
    // Check credit-quanta overflow across the remaining pacing ticks.
    let ticks = remaining_hpcc_ticks(image, flow_index, generator, sender)?;
    let tick_credit =
        u128::from(sender.config.max_rate_bps) * u128::from(sender.pacer.pacing_interval_ns);
    if tick_credit
        .checked_mul(u128::from(ticks))
        .and_then(|total| total.checked_add(sender.pacer.credit_quanta))
        .is_none()
    {
        return Err(invalid("credit_quanta overflows u128 over remaining ticks"));
    }
    Ok(())
}

/// Validate all HPCC sender histories, switch INT state, HPCC packet descriptors, and exact
/// live-INT ownership conservation across every host and switch in the image.
fn validate_hpcc_state(
    image: &SimulationImage,
    _flow_index: &FlowIndex,
) -> Result<(), ValidationError> {
    let any_hpcc = image.host_states.iter().any(|h| {
        h.hpcc_state().is_some()
            || h.generators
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
    if !any_hpcc {
        return Ok(());
    }
    if image.has_selective_roce() {
        return Err(ValidationError::new(
            "an image cannot combine HPCC with selective RoCE recovery",
        ));
    }
    if crate::scalar::image_has_swift(image) {
        return Err(ValidationError::new(
            "an image cannot combine HPCC with Swift",
        ));
    }

    // 1. Validate every host's HostHpccState sorting and history membership.
    let mut hpcc_flows = BTreeMap::<crate::FlowId, (crate::HpccGenerator, usize)>::new();
    for owner in image.nodes.iter().filter(|n| n.kind == NodeKind::Host) {
        let host = &image.host_states[owner.state_slot as usize];
        let mut local_hpcc_flows = BTreeSet::new();
        for g in &host.generators {
            if let FlowGeneratorKind::Hpcc(sender) = g.kind {
                let f = flow(image, g.flow).expect("validated flow");
                let hops = f.route.len().saturating_sub(1);
                hpcc_flows.insert(g.flow, (sender, hops));
                local_hpcc_flows.insert(g.flow);
            }
        }
        if let Some(hpcc_state) = host.hpcc_state() {
            if !hpcc::histories_are_sorted(&hpcc_state.histories) {
                return Err(ValidationError::new(format!(
                    "host {:?} HPCC histories are not sorted strictly ascending by FlowId",
                    owner.id
                )));
            }
            if !hpcc::live_int_is_sorted(&hpcc_state.live_int) {
                return Err(ValidationError::new(format!(
                    "host {:?} HPCC live_int is not sorted strictly ascending by PayloadId",
                    owner.id
                )));
            }
            if hpcc_state.histories.len() != local_hpcc_flows.len() {
                return Err(ValidationError::new(format!(
                    "host {:?} HPCC history count {} disagrees with HPCC generator count {}",
                    owner.id,
                    hpcc_state.histories.len(),
                    local_hpcc_flows.len()
                )));
            }
            for hist in &hpcc_state.histories {
                if !local_hpcc_flows.contains(&hist.flow) {
                    return Err(ValidationError::new(format!(
                        "host {:?} carries HPCC history for non-local flow {:?}",
                        owner.id, hist.flow
                    )));
                }
                for entry in &hist.entries {
                    if link(image, entry.link_id).is_none() {
                        return Err(ValidationError::new(format!(
                            "host {:?} HPCC history for flow {:?} references unknown link {:?}",
                            owner.id, hist.flow, entry.link_id
                        )));
                    }
                }
            }
        }
    }

    // 2. Validate every switch queue's SwitchIntState sorting.
    for owner in image.nodes.iter().filter(|n| n.kind == NodeKind::Switch) {
        for (q_idx, queue) in image.switch_states[owner.state_slot as usize]
            .queues
            .iter()
            .enumerate()
        {
            if let Some(int) = queue.int_state() {
                if !hpcc::live_int_is_sorted(&int.live_int) {
                    return Err(ValidationError::new(format!(
                        "switch {:?} queue {q_idx} HPCC live_int is not sorted strictly ascending by PayloadId",
                        owner.id
                    )));
                }
            }
        }
    }

    // 3. Verify route coverage: participating hosts have HostHpccState and forward/reverse
    // switch egresses have SwitchIntState (with stamps == true on every forward switch hop).
    for &flow_id in hpcc_flows.keys() {
        let f = flow(image, flow_id).expect("validated flow");
        let src = node(image, f.source).expect("validated source");
        let dst = node(image, f.target).expect("validated target");
        if image.host_states[src.state_slot as usize]
            .hpcc_state()
            .is_none()
        {
            return Err(ValidationError::new(format!(
                "HPCC flow {:?} source host {:?} is missing HostHpccState",
                flow_id, f.source
            )));
        }
        if image.host_states[dst.state_slot as usize]
            .hpcc_state()
            .is_none()
        {
            return Err(ValidationError::new(format!(
                "HPCC flow {:?} target host {:?} is missing HostHpccState",
                flow_id, f.target
            )));
        }
        for &link_id in f.route.iter().skip(1) {
            let l = link(image, link_id).expect("validated link");
            let sw = node(image, l.source).expect("validated switch");
            let int = image.switch_states[sw.state_slot as usize]
                .queues
                .iter()
                .find(|q| q.egress_link == Some(link_id))
                .and_then(|q| q.int_state());
            if !int.is_some_and(|s| s.stamps) {
                return Err(ValidationError::new(format!(
                    "HPCC forward switch {:?} egress {:?} must carry stamping SwitchIntState",
                    sw.id, link_id
                )));
            }
        }
        for &link_id in f.reverse_route.iter().skip(1) {
            let l = link(image, link_id).expect("validated link");
            let sw = node(image, l.source).expect("validated switch");
            let int = image.switch_states[sw.state_slot as usize]
                .queues
                .iter()
                .find(|q| q.egress_link == Some(link_id))
                .and_then(|q| q.int_state());
            if int.is_none() {
                return Err(ValidationError::new(format!(
                    "HPCC reverse switch {:?} egress {:?} must carry SwitchIntState",
                    sw.id, link_id
                )));
            }
        }
    }

    // 4. Validate every resident HPCC packet descriptor.
    for p in &image.initial_packets {
        match p.kind {
            PacketKind::HpccData(header) => {
                let &(sender, _) = hpcc_flows.get(&p.flow).ok_or_else(|| {
                    ValidationError::new(format!(
                        "HpccData packet {:?} belongs to non-HPCC flow {:?}",
                        p.id, p.flow
                    ))
                })?;
                let payload = u64::from(header.payload_bytes);
                let expected_payload = crate::hpcc::packet_payload_bytes(
                    sender.pacer.mtu_bytes,
                    sender.pacer.total_bytes,
                    header.psn,
                );
                if payload == 0
                    || header.psn >= sender.pacer.total_bytes
                    || !header.psn.is_multiple_of(sender.pacer.mtu_bytes)
                    || payload != expected_payload
                    || payload.checked_add(sender.int_wire_bytes) != Some(p.size_bytes)
                {
                    return Err(ValidationError::new(format!(
                        "HpccData packet {:?} of flow {:?} violates PSN/wire-size invariants",
                        p.id, p.flow
                    )));
                }
            }
            PacketKind::HpccAck(header) | PacketKind::HpccNack(header) => {
                let &(sender, _) = hpcc_flows.get(&p.flow).ok_or_else(|| {
                    ValidationError::new(format!(
                        "HPCC feedback packet {:?} belongs to non-HPCC flow {:?}",
                        p.id, p.flow
                    ))
                })?;
                let f = flow(image, p.flow).expect("validated flow");
                let receiver = roce_receiver(image, f).ok_or_else(|| {
                    ValidationError::new(format!("HPCC feedback packet {:?} has no receiver", p.id))
                })?;
                if header.acknowledgment > receiver.expected_psn
                    || p.size_bytes != receiver.ack_size_bytes
                    || u64::from(header.acknowledged_bytes) > sender.pacer.mtu_bytes
                {
                    return Err(ValidationError::new(format!(
                        "HPCC feedback packet {:?} of flow {:?} violates frontier/wire-size invariants",
                        p.id, p.flow
                    )));
                }
            }
            PacketKind::HpccPacingTimer => {
                let &(sender, _) = hpcc_flows.get(&p.flow).ok_or_else(|| {
                    ValidationError::new(format!(
                        "HpccPacingTimer packet {:?} belongs to non-HPCC flow {:?}",
                        p.id, p.flow
                    ))
                })?;
                if p.id != sender.pacing_timer_payload || p.size_bytes != 0 {
                    return Err(ValidationError::new(format!(
                        "HpccPacingTimer packet {:?} does not match flow {:?} token",
                        p.id, p.flow
                    )));
                }
            }
            _ => {}
        }
    }

    // 5. Verify exact live-INT ownership conservation across all hosts and switches.
    let mut expected_host_int = BTreeMap::<(NodeId, PayloadId), usize>::new();
    let mut expected_switch_int = BTreeMap::<(NodeId, usize, PayloadId), usize>::new();

    let forward_switch_hop = |f: &FlowDescriptor, sw_node: NodeId| -> Option<usize> {
        f.route.iter().enumerate().skip(1).find_map(|(idx, &lid)| {
            link(image, lid).and_then(|l| (l.source == sw_node).then_some(idx))
        })
    };

    for event in &image.initial_events {
        if event.kind != EventKind::RemoteArrival {
            continue;
        }
        let Some(p) = packet(image, event.payload) else {
            continue;
        };
        let Some(&(_, hops)) = hpcc_flows.get(&p.flow) else {
            continue;
        };
        let f = flow(image, p.flow).expect("validated flow");
        let target = node(image, event.target).expect("validated target");
        match (p.kind, target.kind) {
            (PacketKind::HpccData(_), NodeKind::Host) => {
                expected_host_int.insert((target.id, p.id), hops);
            }
            (PacketKind::HpccData(_), NodeKind::Switch) => {
                if let Some(hop_idx) = forward_switch_hop(f, target.id) {
                    if hop_idx >= 2 {
                        let egress = f.route[hop_idx];
                        let q_slot = image.switch_states[target.state_slot as usize]
                            .queues
                            .iter()
                            .position(|q| q.egress_link == Some(egress))
                            .expect("validated switch queue");
                        expected_switch_int.insert((target.id, q_slot, p.id), hop_idx - 1);
                    }
                }
            }
            (PacketKind::HpccAck(_) | PacketKind::HpccNack(_), NodeKind::Host) => {
                expected_host_int.insert((target.id, p.id), hops);
            }
            (PacketKind::HpccAck(_) | PacketKind::HpccNack(_), NodeKind::Switch) => {
                let egress = flow_egress_at(image, f, p.kind, target.id);
                let q_slot = image.switch_states[target.state_slot as usize]
                    .queues
                    .iter()
                    .position(|q| q.egress_link == egress)
                    .expect("validated reverse switch queue");
                expected_switch_int.insert((target.id, q_slot, p.id), hops);
            }
            _ => {}
        }
    }

    for owner in image.nodes.iter().filter(|n| n.kind == NodeKind::Host) {
        let host = &image.host_states[owner.state_slot as usize];
        for &pid in &host.queue {
            let p = packet(image, pid).expect("validated queued packet");
            if matches!(p.kind, PacketKind::HpccAck(_) | PacketKind::HpccNack(_)) {
                let &(_, hops) = hpcc_flows.get(&p.flow).expect("validated HPCC flow");
                expected_host_int.insert((owner.id, pid), hops);
            }
        }
    }

    for owner in image.nodes.iter().filter(|n| n.kind == NodeKind::Switch) {
        for (q_slot, queue) in image.switch_states[owner.state_slot as usize]
            .queues
            .iter()
            .enumerate()
        {
            for &pid in &queue.queue {
                let p = packet(image, pid).expect("validated queued packet");
                let Some(&(_, hops)) = hpcc_flows.get(&p.flow) else {
                    continue;
                };
                let f = flow(image, p.flow).expect("validated flow");
                match p.kind {
                    PacketKind::HpccData(_) => {
                        if let Some(hop_idx) = forward_switch_hop(f, owner.id) {
                            if hop_idx >= 2 {
                                expected_switch_int.insert((owner.id, q_slot, pid), hop_idx - 1);
                            }
                        }
                    }
                    PacketKind::HpccAck(_) | PacketKind::HpccNack(_) => {
                        expected_switch_int.insert((owner.id, q_slot, pid), hops);
                    }
                    _ => {}
                }
            }
        }
    }

    for owner in image.nodes.iter().filter(|n| n.kind == NodeKind::Host) {
        let host = &image.host_states[owner.state_slot as usize];
        let actual = host
            .hpcc_state()
            .map(|h| h.live_int.as_slice())
            .unwrap_or(&[]);
        let expected_for_host: Vec<(PayloadId, usize)> = expected_host_int
            .range((owner.id, PayloadId(0))..=(owner.id, PayloadId(u64::MAX)))
            .map(|(&(_, pid), &h)| (pid, h))
            .collect();
        if actual.len() != expected_for_host.len()
            || !expected_for_host
                .iter()
                .all(|&(pid, h)| hpcc::live_int_matches(actual, pid, h))
        {
            return Err(ValidationError::new(format!(
                "host {:?} HPCC live_int does not match live packets at this host",
                owner.id
            )));
        }
    }

    for owner in image.nodes.iter().filter(|n| n.kind == NodeKind::Switch) {
        for (q_slot, queue) in image.switch_states[owner.state_slot as usize]
            .queues
            .iter()
            .enumerate()
        {
            let actual = queue
                .int_state()
                .map(|i| i.live_int.as_slice())
                .unwrap_or(&[]);
            let expected_for_q: Vec<(PayloadId, usize)> = expected_switch_int
                .range((owner.id, q_slot, PayloadId(0))..=(owner.id, q_slot, PayloadId(u64::MAX)))
                .map(|(&(_, _, pid), &h)| (pid, h))
                .collect();
            if actual.len() != expected_for_q.len()
                || !expected_for_q
                    .iter()
                    .all(|&(pid, h)| hpcc::live_int_matches(actual, pid, h))
            {
                return Err(ValidationError::new(format!(
                    "switch {:?} queue {q_slot} HPCC live_int does not match live packets at this queue",
                    owner.id
                )));
            }
        }
    }

    Ok(())
}

/// The largest data packet a RoCE queue pair can still send: a retransmission may resend any
/// packet from its cumulative acknowledgment on.
fn roce_future_data_max_bytes(roce: crate::RoceGenerator) -> u64 {
    roce.pacer
        .mtu_bytes
        .min(roce.pacer.total_bytes.saturating_sub(roce.snd_una))
}

/// The smallest data packet a RoCE queue pair can still send: a full MTU, or the short last one.
fn roce_future_data_min_bytes(roce: crate::RoceGenerator) -> u64 {
    let tail = roce.pacer.total_bytes % roce.pacer.mtu_bytes.max(1);
    if tail == 0 {
        roce.pacer.mtu_bytes
    } else {
        tail
    }
}

/// Bounds the reachable simulation time, and returns the future-work reservation it derives.
///
/// The reservation is a pure function of the image and is consumed again by `validate_counters`,
/// `validate_origin_sequences` and `validate_payload_sequences`; it is derived here, at its first
/// consumer, so that a rejection raised while deriving it keeps this validator's identity.
fn validate_global_time_capacity(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    resident_packets: &[&crate::PacketDescriptor],
) -> Result<FutureWork, ValidationError> {
    let mut service_bound = 0_u64;
    let mut timer_bound = 0_u64;
    for &packet in resident_packets {
        let flow = flow(image, packet.flow).expect("packet validation established the flow");
        // A packet whose only placement is an arrival at its destination
        // has no link service left, even at the inclusive endpoint.
        let position = flow_index.position(image, packet.id);
        if position.first_crossing != usize::MAX && position.first_selection == usize::MAX {
            continue;
        }
        let decoded = spray::live_sprayed_data_path(image, packet);
        let route = match &decoded {
            Some(path) => &path.links[..path.len as usize],
            None => packet_route(flow, packet.kind),
        };
        for link_id in route {
            let link = link(image, *link_id).expect("flow validation established the route link");
            let delay = link
                .delay_ns(packet.size_bytes)
                .expect("packet/link delay validation already succeeded");
            service_bound = service_bound.checked_add(delay).ok_or_else(|| {
                ValidationError::new(format!(
                    "conservative service-time bound overflows while adding packet {:?} on link {:?}",
                    packet.id, link.id
                ))
            })?;
        }
    }
    for generator in image.host_states.iter().flat_map(staged_generators) {
        let flow = flow(image, generator.flow).expect("generator validation established the flow");
        let remaining = executable_generator_packets(image, flow_index, generator)?;
        // A timer already in the FEL contributes its absolute time below.
        // Reserve one further interval for any live generator. Backoff and
        // learned TCP timeouts share the protocol cap, but an imported
        // initial RTO can be larger.
        if flow_index.first_admissible_event_time_ns.is_some()
            && matches!(
                generator.next_emission.status,
                GeneratorStatus::Scheduled | GeneratorStatus::Blocked
            )
        {
            timer_bound = timer_bound.max(match generator.kind {
                FlowGeneratorKind::Tcp(tcp) => tcp.rto_ns.max(crate::tcp::MAX_RTO_NS),
                FlowGeneratorKind::Roce(roce) => roce.rto_ns.max(roce.pacer.pacing_interval_ns),
                FlowGeneratorKind::Swift(swift) => swift.rto_ns.max(swift.inter_packet_gap_ns),
                FlowGeneratorKind::Hpcc(hpcc_gen) => {
                    hpcc_gen.rto_ns.max(hpcc_gen.pacer.pacing_interval_ns)
                }
                FlowGeneratorKind::Rate(rate) => rate.pacing_interval_ns,
                FlowGeneratorKind::Dcqcn(dcqcn) => dcqcn.rate.pacing_interval_ns,
                // A staged timer waits for compute or notification service.
                // Notifications store the lane delay in first_departure_ns.
                FlowGeneratorKind::Constant(c) if generator.stage.is_some() => {
                    c.interval_ns.max(c.first_departure_ns)
                }
                // A finite constant source need not compute an unused successor.
                FlowGeneratorKind::Constant(c) if remaining > 1 => c.interval_ns,
                FlowGeneratorKind::Constant(_) => 0,
            });
        }
        if remaining == 0 {
            continue;
        }
        let maximum_packet_size_bytes = match generator.kind {
            FlowGeneratorKind::Constant(constant) => constant.packet_size_bytes,
            FlowGeneratorKind::Tcp(tcp) => {
                tcp_future_data_max_frame(image, flow_index, generator.generator, tcp)
            }
            FlowGeneratorKind::Rate(rate) => rate
                .packet_size_bytes
                .min(rate.total_bytes - generator.bytes_emitted),
            FlowGeneratorKind::Dcqcn(dcqcn) => dcqcn
                .rate
                .packet_size_bytes
                .min(dcqcn.rate.total_bytes - generator.bytes_emitted),
            FlowGeneratorKind::Roce(roce) => roce_future_data_max_bytes(roce),
            FlowGeneratorKind::Swift(swift) => swift_future_data_max_bytes(swift),
            FlowGeneratorKind::Hpcc(hpcc_gen) => hpcc_future_data_max_bytes(hpcc_gen),
        };
        let mut link_err = None;
        spray::for_each_forward_link(image, flow, |link_id| {
            if link_err.is_some() {
                return;
            }
            let link = link(image, link_id).expect("flow validation established the route link");
            let delay = match link.delay_ns(maximum_packet_size_bytes) {
                Ok(delay) => delay,
                Err(error) => {
                    link_err = Some(ValidationError::new(format!(
                        "link {:?} delay overflows for flow {:?} generator packet size {maximum_packet_size_bytes}: {error}",
                        link.id, flow.id
                    )));
                    return;
                }
            };
            let Some(flow_delay) = delay.checked_mul(remaining) else {
                link_err = Some(ValidationError::new(format!(
                    "conservative service-time bound overflows for flow {:?} generator on link {:?}",
                    flow.id, link.id
                )));
                return;
            };
            let Some(next_bound) = service_bound.checked_add(flow_delay) else {
                link_err = Some(ValidationError::new(format!(
                    "conservative service-time bound overflows for flow {:?} generator on link {:?}",
                    flow.id, link.id
                )));
                return;
            };
            service_bound = next_bound;
        });
        if let Some(error) = link_err {
            return Err(error);
        }
    }
    let work = future_work(image, flow_index, resident_packets)?;
    for generator in image.host_states.iter().flat_map(staged_generators) {
        let flow = flow(image, generator.flow).expect("generator validation established the flow");
        // Resident replies were charged above. Each resident or future data packet
        // can generate at most one new reply, including on a marked queue pair.
        let feedback_size_bytes = match generator.kind {
            FlowGeneratorKind::Dcqcn(dcqcn) => dcqcn.cnp_size_bytes,
            FlowGeneratorKind::Roce(_)
            | FlowGeneratorKind::Swift(_)
            | FlowGeneratorKind::Hpcc(_) => roce_feedback_max_bytes(image, flow),
            _ => continue,
        };
        let replies = work.data_by_flow[flow.id.0 as usize];
        for link_id in &flow.reverse_route {
            let link = link(image, *link_id).expect("flow validation established the route link");
            let delay = link
                .delay_ns(feedback_size_bytes)
                .expect("feedback/link delay validation already succeeded");
            let flow_delay = delay.checked_mul(replies).ok_or_else(|| {
                ValidationError::new(format!(
                    "feedback reverse-route time bound overflows for flow {:?} on link {:?}",
                    flow.id, link.id
                ))
            })?;
            service_bound = service_bound.checked_add(flow_delay).ok_or_else(|| {
                ValidationError::new(format!(
                    "feedback reverse-route time bound overflows while adding flow {:?} on link {:?}",
                    flow.id, link.id
                ))
            })?;
        }
    }
    reserve::time(
        &image.channels,
        &work.pfc_by_channel,
        &image.initial_events,
        image.stop_time_ns,
        service_bound,
        timer_bound,
    )
    .map_err(|error| match error {
        reserve::TimeError::Lane(channel_index, frames) => ValidationError::new(format!(
            "PFC reverse-lane time bound overflows for channel {channel_index} with {frames} frames"
        )),
        reserve::TimeError::Total(channel_index) => ValidationError::new(format!(
            "PFC reverse-lane time bound overflows while adding channel {channel_index}"
        )),
        reserve::TimeError::Horizon(latest, service_bound) => {
            let service = if work.pfc_by_channel.iter().any(|lane| lane.frames != 0) {
                "service including PFC"
            } else {
                "service"
            };
            ValidationError::new(format!(
                "time {latest} plus conservative service and timer horizon ({service_bound} ns {service}, {timer_bound} ns timers) exceeds u64"
            ))
        }
    })?;
    Ok(work)
}

fn validate_service_event_consistency(image: &SimulationImage) -> Result<(), ValidationError> {
    let mut service_events = BTreeMap::<(NodeId, Option<LinkId>), ServiceEvents>::new();
    for event in &image.initial_events {
        if !matches!(event.kind, EventKind::TxReady | EventKind::TxComplete) {
            continue;
        }
        let owner = node(image, event.target).expect("event validation established the target");
        let egress = match owner.kind {
            NodeKind::Host => None,
            NodeKind::Switch => Some(
                event_egress(image, event)
                    .expect("event validation established switch egress ownership"),
            ),
        };
        let events = service_events.entry((owner.id, egress)).or_default();
        match event.kind {
            EventKind::TxReady => events.ready_count += 1,
            EventKind::TxComplete => events.completions.push(event.payload),
            EventKind::PacketArrival
            | EventKind::RemoteArrival
            | EventKind::PacingTimer
            | EventKind::RetransmissionTimeout => unreachable!(),
        }
    }

    for owner in image
        .nodes
        .iter()
        .filter(|node| node.kind == NodeKind::Host)
    {
        let state = &image.host_states[owner.state_slot as usize];
        let events = service_events.get(&(owner.id, None));
        let ready_count = events.map_or(0, |events| events.ready_count);
        let completions = events.map_or(&[][..], |events| events.completions.as_slice());
        validate_ready_flag(owner.id, None, state.tx_ready_pending, ready_count)?;
        validate_completion_state(owner.id, None, state.in_service, completions)?;
    }

    for owner in image
        .nodes
        .iter()
        .filter(|node| node.kind == NodeKind::Switch)
    {
        let state = &image.switch_states[owner.state_slot as usize];
        for queue in &state.queues {
            let egress = queue
                .egress_link
                .expect("owned service-state validation requires an egress");
            let events = service_events.get(&(owner.id, Some(egress)));
            let ready_count = events.map_or(0, |events| events.ready_count);
            let completions = events.map_or(&[][..], |events| events.completions.as_slice());
            validate_ready_flag(owner.id, Some(egress), queue.tx_ready_pending, ready_count)?;
            validate_completion_state(owner.id, Some(egress), queue.in_service, completions)?;
        }
    }
    validate_unique_mutable_payloads(image)
}

#[derive(Default)]
struct ServiceEvents {
    ready_count: usize,
    completions: Vec<PayloadId>,
}

fn validate_ready_flag(
    owner: NodeId,
    egress: Option<LinkId>,
    pending: bool,
    ready_count: usize,
) -> Result<(), ValidationError> {
    if ready_count > 1 {
        return Err(ValidationError::new(format!(
            "node {owner:?} egress {egress:?} has {ready_count} TxReady events; at most one is allowed"
        )));
    }
    if pending != (ready_count == 1) {
        return Err(ValidationError::new(format!(
            "node {owner:?} egress {egress:?} TxReady flag is {pending}, but matching event count is {ready_count}"
        )));
    }
    Ok(())
}

fn validate_completion_state(
    owner: NodeId,
    egress: Option<LinkId>,
    in_service: Option<PayloadId>,
    completions: &[PayloadId],
) -> Result<(), ValidationError> {
    match in_service {
        Some(payload) if completions == [payload] => Ok(()),
        None if completions.is_empty() => Ok(()),
        _ => Err(ValidationError::new(format!(
            "node {owner:?} egress {egress:?} in-service payload is {in_service:?}, but matching TxComplete payloads are {:?}",
            completions
        ))),
    }
}

fn validate_unique_mutable_payloads(image: &SimulationImage) -> Result<(), ValidationError> {
    let mut owners = BTreeMap::new();
    for node in &image.nodes {
        match node.kind {
            NodeKind::Host => {
                let state = &image.host_states[node.state_slot as usize];
                record_mutable_payloads(
                    &mut owners,
                    node.id,
                    None,
                    &state.queue,
                    state.in_service,
                )?;
            }
            NodeKind::Switch => {
                let state = &image.switch_states[node.state_slot as usize];
                for (queue_index, queue) in state.queues.iter().enumerate() {
                    record_mutable_payloads(
                        &mut owners,
                        node.id,
                        Some(queue_index),
                        &queue.queue,
                        queue.in_service,
                    )?;
                }
            }
        }
    }
    // A transmission creates TxComplete and RemoteArrival together, but
    // a waiting packet cannot already be in flight.
    for event in &image.initial_events {
        match event.kind {
            EventKind::PacketArrival | EventKind::PacingTimer => {
                if let Some(location) = owners.get(&event.payload) {
                    return Err(ValidationError::new(format!(
                        "payload {:?} is both a {:?} input and mutable state at {location}",
                        event.payload, event.kind
                    )));
                }
            }
            EventKind::RemoteArrival => {
                if let Some(location) = owners.get(&event.payload).filter(|owner| owner.waiting) {
                    return Err(ValidationError::new(format!(
                        "payload {:?} is both queued and in flight at {location}",
                        event.payload
                    )));
                }
            }
            _ => {}
        }
    }
    Ok(())
}

fn validate_initial_payload_positions(
    image: &SimulationImage,
    pfc_ingresses: &PfcIngresses<'_>,
    credit: &CreditValidation<'_>,
) -> Result<(), ValidationError> {
    let mut events_by_payload = BTreeMap::<PayloadId, Vec<(usize, crate::Event)>>::new();
    for (index, event) in image.initial_events.iter().copied().enumerate() {
        // Service wakeups are local to the issuing instant. Fresh images
        // never seed them and a checkpoint drains all events at that time.
        if event.kind == EventKind::TxReady {
            return Err(ValidationError::new(format!(
                "image contains a pending TxReady at initial event {index} on {:?}",
                event.target
            )));
        }
        events_by_payload
            .entry(event.payload)
            .or_default()
            .push((index, event));
    }

    for (payload, events) in events_by_payload {
        let packet_arrival = events
            .iter()
            .find(|(_, event)| event.kind == EventKind::PacketArrival);
        if let Some(packet_arrival) = packet_arrival {
            if let Some(other) = events
                .iter()
                .find(|(_, event)| event.kind != EventKind::PacketArrival)
            {
                return incompatible_initial_positions(
                    image,
                    pfc_ingresses,
                    credit,
                    payload,
                    *packet_arrival,
                    *other,
                );
            }
        }

        // A QP's pacer and retransmission timeout share a permanent token.
        // An unissued packet cannot simultaneously travel on a link.
        if events.len() > 1
            && events
                .iter()
                .any(|(_, event)| event.kind == EventKind::PacingTimer)
            && events.iter().any(|(_, event)| {
                !matches!(
                    event.kind,
                    EventKind::PacingTimer | EventKind::RetransmissionTimeout
                )
            })
        {
            return Err(ValidationError::new(format!(
                "PacingTimer payload {payload:?} also has a live packet placement"
            )));
        }

        let completions = events
            .iter()
            .filter(|(_, event)| event.kind == EventKind::TxComplete)
            .collect::<Vec<_>>();
        if completions.len() > 1 {
            return incompatible_initial_positions(
                image,
                pfc_ingresses,
                credit,
                payload,
                *completions[0],
                *completions[1],
            );
        }

        let remote_arrivals = events
            .iter()
            .filter(|(_, event)| event.kind == EventKind::RemoteArrival)
            .collect::<Vec<_>>();
        if remote_arrivals.len() > 1 {
            return incompatible_initial_positions(
                image,
                pfc_ingresses,
                credit,
                payload,
                *remote_arrivals[0],
                *remote_arrivals[1],
            );
        }

        // TCP sends always emit both siblings. Without the arrival there
        // is no delivery to retire the wire copy (including its CE mark).
        if !completions.is_empty()
            && remote_arrivals.is_empty()
            && packet(image, payload).is_some_and(|p| matches!(p.kind, PacketKind::TcpData(_)))
        {
            return Err(ValidationError::new(format!(
                "payload {payload:?} TCP data completion has no RemoteArrival"
            )));
        }

        if let (Some(completion), Some(remote_arrival)) =
            (completions.first(), remote_arrivals.first())
        {
            let completion = **completion;
            let remote_arrival = **remote_arrival;
            if !same_transmission_siblings(image, completion.1, remote_arrival.1) {
                return incompatible_initial_positions(
                    image,
                    pfc_ingresses,
                    credit,
                    payload,
                    completion,
                    remote_arrival,
                );
            }
        }
    }
    Ok(())
}

fn same_transmission_siblings(
    image: &SimulationImage,
    completion: crate::Event,
    remote_arrival: crate::Event,
) -> bool {
    let Some(egress) = event_egress(image, &completion).and_then(|link_id| link(image, link_id))
    else {
        return false;
    };
    let Some(remote_target) = packet_remote_target_after_link(image, completion.payload, egress.id)
    else {
        return false;
    };
    completion.target == remote_arrival.key.origin_node
        && remote_arrival.target == remote_target
        && completion.key.time_ns.checked_add(egress.propagation_ns)
            == Some(remote_arrival.key.time_ns)
        && completion.key.origin_seq.checked_add(1) == Some(remote_arrival.key.origin_seq)
}

fn incompatible_initial_positions(
    image: &SimulationImage,
    pfc_ingresses: &PfcIngresses<'_>,
    credit: &CreditValidation<'_>,
    payload: PayloadId,
    first: (usize, crate::Event),
    second: (usize, crate::Event),
) -> Result<(), ValidationError> {
    Err(ValidationError::new(format!(
        "payload {payload:?} has causally incompatible initial positions: {} and {}",
        describe_initial_position(image, pfc_ingresses, credit, first.0, first.1),
        describe_initial_position(image, pfc_ingresses, credit, second.0, second.1)
    )))
}

fn describe_initial_position(
    image: &SimulationImage,
    pfc_ingresses: &PfcIngresses<'_>,
    credit: &CreditValidation<'_>,
    index: usize,
    event: crate::Event,
) -> String {
    match event.kind {
        EventKind::PacketArrival => {
            format!("PacketArrival event {index} at node {:?}", event.target)
        }
        EventKind::TxReady => format!("TxReady event {index} at node {:?}", event.target),
        EventKind::TxComplete => {
            format!("TxComplete event {index} at node {:?}", event.target)
        }
        EventKind::RemoteArrival => {
            let packet =
                packet(image, event.payload).expect("event validation established the payload");
            let link = if let PacketKind::Pfc(header) = packet.kind {
                let ingress =
                    pfc_ingresses[&(event.key.origin_node, event.target, header.controlled_link)];
                image.channels[ingress.control_channel_index as usize].link
            } else if let PacketKind::CreditReturn(header) = packet.kind {
                let ingress = credit.ingresses
                    [&(event.key.origin_node, event.target, header.controlled_link)];
                image.channels[ingress.control_channel_index as usize].link
            } else {
                routed_arrival_link(image, event, packet)
                    .expect("event validation established the route channel")
            };
            format!(
                "RemoteArrival event {index} on link {link:?} from {:?} to {:?}",
                event.key.origin_node, event.target
            )
        }
        EventKind::RetransmissionTimeout => {
            format!(
                "RetransmissionTimeout event {index} at node {:?}",
                event.target
            )
        }
        EventKind::PacingTimer => {
            format!("PacingTimer event {index} at node {:?}", event.target)
        }
    }
}

fn routed_arrival_link(
    image: &SimulationImage,
    event: crate::Event,
    packet: &crate::PacketDescriptor,
) -> Option<LinkId> {
    let flow = flow(image, packet.flow)?;
    let decoded = spray::live_sprayed_data_path(image, packet);
    let route = match &decoded {
        Some(path) => &path.links[..path.len as usize],
        None => packet_route(flow, packet.kind),
    };
    let terminal = packet_terminal(flow, packet.kind);
    route
        .iter()
        .copied()
        .enumerate()
        .find_map(|(index, link_id)| {
            let route_link = link(image, link_id)?;
            (route_link.source == event.key.origin_node
                && route_target(image, route, index, terminal) == Some(event.target))
            .then_some(link_id)
        })
}

#[derive(Clone, Copy)]
struct MutableLocation {
    node: NodeId,
    queue: Option<usize>,
    waiting: bool,
}

impl fmt::Display for MutableLocation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.queue {
            Some(queue) => write!(f, "switch {:?} queue {queue}", self.node),
            None => write!(f, "host {:?}", self.node),
        }
    }
}

fn record_mutable_payloads(
    owners: &mut BTreeMap<PayloadId, MutableLocation>,
    node: NodeId,
    queue: Option<usize>,
    waiting: &VecDeque<PayloadId>,
    in_service: Option<PayloadId>,
) -> Result<(), ValidationError> {
    for payload in waiting.iter().copied().chain(in_service) {
        let location = MutableLocation {
            node,
            queue,
            waiting: in_service != Some(payload),
        };
        if let Some(first) = owners.insert(payload, location) {
            return Err(ValidationError::new(format!(
                "payload {payload:?} has duplicate mutable ownership at {first} and {location}"
            )));
        }
    }
    Ok(())
}

#[derive(Clone, Default, Eq, PartialEq)]
struct ControlWork {
    frames: u64,
    /// Priorities that could generate a PAUSE or RESUME on this lane.
    active: [bool; 8],
}

struct FutureWork {
    data_by_flow: Vec<u64>,
    feedback_by_flow: Vec<u64>,
    pfc_by_node: Vec<u64>,
    pfc_by_channel: Vec<ControlWork>,
}

/// The flows whose route (data) or reverse route (feedback) enters each PFC controller through
/// its controlled link, by monitor `(controlled link, controller)`, each list in flow order: one
/// pass over the routes instead of one pass over every flow per monitor.
fn pfc_entering_flows(
    image: &SimulationImage,
) -> BTreeMap<(LinkId, NodeId), (Vec<usize>, Vec<usize>)> {
    let mut entering = BTreeMap::<(LinkId, NodeId), (Vec<usize>, Vec<usize>)>::new();
    for owner in image
        .nodes
        .iter()
        .filter(|node| node.kind == NodeKind::Switch)
    {
        for queue in &image.switch_states[owner.state_slot as usize].queues {
            if let Some(pfc) = queue.pfc_state() {
                for ingress in &pfc.ingresses {
                    entering
                        .entry((ingress.controlled_link, owner.id))
                        .or_default();
                }
            } else if let Some(credit) = queue.credit_state() {
                for ingress in &credit.ingresses {
                    entering
                        .entry((ingress.controlled_link, owner.id))
                        .or_default();
                }
            }
        }
    }
    for (index, flow) in image.flows.iter().enumerate() {
        spray::for_each_forward_hop(image, flow, |link_id, target| {
            if let Some(lists) = entering.get_mut(&(link_id, target)) {
                if lists.0.last() != Some(&index) {
                    lists.0.push(index);
                }
            }
        });
        for pair in flow.reverse_route.windows(2) {
            let Some(lists) =
                link(image, pair[1]).and_then(|next| entering.get_mut(&(pair[0], next.source)))
            else {
                continue;
            };
            if lists.1.last() != Some(&index) {
                lists.1.push(index);
            }
        }
    }
    entering
}

fn future_work(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    resident_packets: &[&crate::PacketDescriptor],
) -> Result<FutureWork, ValidationError> {
    let mut data_by_flow = vec![0_u64; image.flows.len()];
    let mut feedback_by_flow = vec![0_u64; image.flows.len()];
    inventory::resident_counts(
        resident_packets.len(),
        |i| resident_packets[i],
        &mut data_by_flow,
        &mut feedback_by_flow,
    )?;
    for generator in image.host_states.iter().flat_map(staged_generators) {
        match generator.kind {
            FlowGeneratorKind::Constant(_) => add_packet_count(
                &mut data_by_flow[generator.flow.0 as usize],
                executable_generator_packets(image, flow_index, generator)?,
            )?,
            FlowGeneratorKind::Tcp(_) => {
                let preloaded_data = data_by_flow[generator.flow.0 as usize];
                let attempts = tcp_attempt_upper_bound(image, flow_index, generator)?;
                add_packet_count(&mut data_by_flow[generator.flow.0 as usize], attempts)?;
                add_packet_count(
                    &mut feedback_by_flow[generator.flow.0 as usize],
                    preloaded_data,
                )?;
                add_packet_count(&mut feedback_by_flow[generator.flow.0 as usize], attempts)?;
            }
            FlowGeneratorKind::Rate(_) => add_packet_count(
                &mut data_by_flow[generator.flow.0 as usize],
                executable_generator_packets(image, flow_index, generator)?,
            )?,
            FlowGeneratorKind::Dcqcn(_)
            | FlowGeneratorKind::Roce(_)
            | FlowGeneratorKind::Swift(_)
            | FlowGeneratorKind::Hpcc(_) => {
                // Unreliable DCQCN may send a CNP. RoCE, Swift and HPCC may send an ACK or NACK.
                // Each has at most one reply per data arrival.
                let count = executable_generator_packets(image, flow_index, generator)?;
                inventory::replies(
                    generator.flow,
                    count,
                    &mut data_by_flow,
                    &mut feedback_by_flow,
                )?;
            }
        }
    }
    // Grouped after the counting loop above so that a resident whose flow is outside the dense
    // table still reaches that loop's direct index first, exactly as before.
    let resident_groups = ResidentFlowGroups::build(image, resident_packets);
    // Built at the first PFC monitor, so an image without one never builds it.
    let mut entering = None;
    let mut pfc_by_node = vec![0_u64; image.nodes.len()];
    let mut pfc_by_channel = vec![ControlWork::default(); image.channels.len()];
    for owner in image
        .nodes
        .iter()
        .filter(|node| node.kind == NodeKind::Switch)
    {
        for ingress in image.switch_states[owner.state_slot as usize]
            .queues
            .iter()
            .flat_map(|queue| queue.pfc_state().into_iter().flat_map(|pfc| &pfc.ingresses))
        {
            let (data_flows, feedback_flows) = entering
                .get_or_insert_with(|| pfc_entering_flows(image))
                .get(&(ingress.controlled_link, owner.id))
                .map_or((&[][..], &[][..]), |(data, feedback)| {
                    (data.as_slice(), feedback.as_slice())
                });
            if image.spray.is_some() {
                let lane = &mut pfc_by_channel[ingress.control_channel_index as usize];
                pfc::forecast::work(
                    ingress,
                    &mut pfc_by_node[owner.id.0 as usize],
                    lane,
                    (&[], feedback_flows),
                    |index| {
                        (
                            &image.flows[index],
                            data_by_flow[index],
                            feedback_by_flow[index],
                        )
                    },
                    |id| {
                        let mut group = resident_groups.group(image, resident_packets, id);
                        move || group.next()
                    },
                    |id| flow_index.position(image, id),
                )?;
                for &index in data_flows {
                    let class = usize::from(image.flows[index].priority);
                    if ingress.xoff_threshold_bytes[class] != 0 && data_by_flow[index] != 0 {
                        lane.active[class] = true;
                        let extra = data_by_flow[index]
                            .checked_mul(2)
                            .ok_or(CountError::Frames)?;
                        add_packet_count(&mut pfc_by_node[owner.id.0 as usize], extra)?;
                        add_packet_count(&mut lane.frames, extra)?;
                    }
                }
            } else {
                pfc::forecast::work(
                    ingress,
                    &mut pfc_by_node[owner.id.0 as usize],
                    &mut pfc_by_channel[ingress.control_channel_index as usize],
                    (data_flows, feedback_flows),
                    |index| {
                        (
                            &image.flows[index],
                            data_by_flow[index],
                            feedback_by_flow[index],
                        )
                    },
                    |id| {
                        let mut group = resident_groups.group(image, resident_packets, id);
                        move || group.next()
                    },
                    |id| flow_index.position(image, id),
                )?;
            }
        }
        for ingress in image.switch_states[owner.state_slot as usize]
            .queues
            .iter()
            .flat_map(|queue| {
                queue
                    .credit_state()
                    .into_iter()
                    .flat_map(|credit| &credit.ingresses)
            })
        {
            let (data_flows, feedback_flows) = entering
                .get_or_insert_with(|| pfc_entering_flows(image))
                .get(&(ingress.controlled_link, owner.id))
                .map_or((&[][..], &[][..]), |(data, feedback)| {
                    (data.as_slice(), feedback.as_slice())
                });
            let mut controller_frames = if image.spray.is_some() {
                let mut frames = credit::work(
                    ingress,
                    (&[], feedback_flows),
                    |index| {
                        (
                            &image.flows[index],
                            data_by_flow[index],
                            feedback_by_flow[index],
                        )
                    },
                    |id| {
                        let mut group = resident_groups.group(image, resident_packets, id);
                        move || group.next()
                    },
                    |id| flow_index.position(image, id),
                )?;
                for &index in data_flows {
                    add_packet_count(&mut frames, data_by_flow[index])?;
                }
                frames
            } else {
                credit::work(
                    ingress,
                    (data_flows, feedback_flows),
                    |index| {
                        (
                            &image.flows[index],
                            data_by_flow[index],
                            feedback_by_flow[index],
                        )
                    },
                    |id| {
                        let mut group = resident_groups.group(image, resident_packets, id);
                        move || group.next()
                    },
                    |id| flow_index.position(image, id),
                )?
            };
            let _ = &mut controller_frames;
            add_packet_count(&mut pfc_by_node[owner.id.0 as usize], controller_frames)?;
            add_packet_count(
                &mut pfc_by_channel[ingress.control_channel_index as usize].frames,
                controller_frames,
            )?;
        }
    }
    Ok(FutureWork {
        data_by_flow,
        feedback_by_flow,
        pfc_by_node,
        pfc_by_channel,
    })
}

fn validate_counters(image: &SimulationImage, work: &FutureWork) -> Result<(), ValidationError> {
    let mut sourced_by_node = vec![0_u64; image.nodes.len()];
    let mut departed_by_node = vec![0_u64; image.nodes.len()];
    let mut received_by_node = vec![0_u64; image.nodes.len()];
    let mut traversing_by_node = vec![0_u64; image.nodes.len()];
    for (flow, (data_count, feedback_count)) in image
        .flows
        .iter()
        .zip(work.data_by_flow.iter().zip(work.feedback_by_flow.iter()))
    {
        add_packet_count(&mut sourced_by_node[flow.source.0 as usize], *data_count)?;
        add_packet_count(
            &mut sourced_by_node[flow.target.0 as usize],
            *feedback_count,
        )?;
        add_packet_count(&mut received_by_node[flow.target.0 as usize], *data_count)?;
        add_packet_count(
            &mut received_by_node[flow.source.0 as usize],
            *feedback_count,
        )?;
        let mut charge_data_err = None;
        spray::for_each_forward_link(image, flow, |link_id| {
            if charge_data_err.is_some() {
                return;
            }
            let route_link = link(image, link_id).expect("flow validation established the link");
            if let Err(err) = add_packet_count(
                &mut departed_by_node[route_link.source.0 as usize],
                *data_count,
            ) {
                charge_data_err = Some(err);
                return;
            }
            if let Err(err) = add_packet_count(
                &mut traversing_by_node[route_link.source.0 as usize],
                *data_count,
            ) {
                charge_data_err = Some(err);
            }
        });
        if let Some(err) = charge_data_err {
            return Err(err.into());
        }
        for link_id in packet_route(flow, PacketKind::Feedback) {
            let route_link = link(image, *link_id).expect("flow validation established the link");
            add_packet_count(
                &mut departed_by_node[route_link.source.0 as usize],
                *feedback_count,
            )?;
            add_packet_count(
                &mut traversing_by_node[route_link.source.0 as usize],
                *feedback_count,
            )?;
        }
    }

    for owner in &image.nodes {
        match owner.kind {
            NodeKind::Host => {
                let state = &image.host_states[owner.state_slot as usize];
                let sourced = sourced_by_node[owner.id.0 as usize];
                let received = received_by_node[owner.id.0 as usize];
                check_counter(owner.id, "sourced_packets", state.sourced_packets, sourced)?;
                check_counter(
                    owner.id,
                    "departed_packets",
                    state.departed_packets,
                    departed_by_node[owner.id.0 as usize],
                )?;
                check_counter(
                    owner.id,
                    "received_packets",
                    state.received_packets,
                    received,
                )?;
                for generator in staged_generators(state) {
                    let pending = work.feedback_by_flow[generator.flow.0 as usize];
                    if generator.feedback.arrivals.checked_add(pending).is_none() {
                        return Err(ValidationError::new(format!(
                            "node {:?} flow {:?} generator feedback arrivals {} overflows with {pending} pending feedback arrivals",
                            owner.id, generator.flow, generator.feedback.arrivals
                        )));
                    }
                }
            }
            NodeKind::Switch => {
                let state = &image.switch_states[owner.state_slot as usize];
                let traversing = traversing_by_node[owner.id.0 as usize];
                check_counter(
                    owner.id,
                    "arrived_packets",
                    state.arrived_packets,
                    traversing,
                )?;
                check_counter(
                    owner.id,
                    "dropped_packets",
                    state.dropped_packets,
                    traversing,
                )?;
                check_counter(
                    owner.id,
                    "departed_packets",
                    state.departed_packets,
                    traversing,
                )?;
            }
        }
    }
    Ok(())
}

/// Future timer events (and token payloads) of a compute stage: one while it waits for release,
/// none once its timer exists or it has finished. `None` for every other generator.
fn compute_future_timers(generator: StagedGenerator<'_>) -> Option<u64> {
    is_compute_generator(generator)
        .then(|| u64::from(generator.next_emission.status == GeneratorStatus::Blocked))
}

fn remaining_generator_packets(generator: StagedGenerator<'_>) -> Result<u64, ValidationError> {
    if is_compute_generator(generator) {
        // A compute stage sends no data packets.
        return Ok(0);
    }
    if let FlowGeneratorKind::Rate(rate)
    | FlowGeneratorKind::Dcqcn(crate::DcqcnGenerator { rate, .. }) = generator.kind
    {
        return source::rate_remaining(generator.generator, rate)
            .map_err(|error| pacing_error(generator, error));
    }
    if let FlowGeneratorKind::Roce(roce) = generator.kind {
        return qp::remaining(generator.generator, &roce)
            .map_err(|error| ValidationError::new(error.message(&generator, &roce)));
    }
    if let FlowGeneratorKind::Swift(swift) = generator.kind {
        return Ok(swift
            .total_bytes
            .saturating_sub(generator.bytes_emitted)
            .div_ceil(swift.mtu_bytes.max(1)));
    }
    if let FlowGeneratorKind::Hpcc(hpcc_gen) = generator.kind {
        return Ok(hpcc_gen
            .pacer
            .total_bytes
            .saturating_sub(hpcc_gen.snd_una)
            .div_ceil(hpcc_gen.pacer.mtu_bytes.max(1)));
    }
    let FlowGeneratorKind::Constant(constant) = generator.kind else {
        let FlowGeneratorKind::Tcp(tcp) = generator.kind else {
            unreachable!("rate, DCQCN, RoCE and collective generators return above")
        };
        if generator.bytes_emitted > tcp.total_bytes || tcp.next_sequence > tcp.total_bytes {
            return Err(ValidationError::new(format!(
                "flow {:?} TCP emitted byte state exceeds total bytes {}",
                generator.flow, tcp.total_bytes
            )));
        }
        if generator.bytes_emitted != tcp.next_sequence {
            return Err(ValidationError::new(format!(
                "flow {:?} TCP emitted bytes {} do not match next sequence {}",
                generator.flow, generator.bytes_emitted, tcp.next_sequence
            )));
        }
        return Ok(tcp::remaining(
            tcp.total_bytes,
            tcp.next_sequence,
            tcp.mss_bytes,
        ));
    };
    source::constant_remaining(generator.generator, constant)
        .map_err(|refusal| ValidationError::new(refusal.message(generator.flow)))
}

fn executable_generator_packets(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    generator: StagedGenerator<'_>,
) -> Result<u64, ValidationError> {
    if matches!(
        generator.kind,
        FlowGeneratorKind::Rate(_) | FlowGeneratorKind::Dcqcn(_)
    ) && matches!(
        generator.next_emission.status,
        GeneratorStatus::Scheduled | GeneratorStatus::Blocked
    ) {
        return pacing_count(
            generator,
            pacing::executable_rate_packets::<BigUint>(
                generator.generator,
                fastest_rate(generator),
                image.stop_time_ns,
                is_compute_generator(generator),
            ),
        );
    }
    if let FlowGeneratorKind::Roce(roce) = generator.kind {
        remaining_generator_packets(generator)?;
        return remaining_roce_ticks(image, flow_index, generator, roce);
    }
    if let FlowGeneratorKind::Swift(swift) = generator.kind {
        return swift_attempt_upper_bound(image, flow_index, generator, swift);
    }
    if let FlowGeneratorKind::Hpcc(hpcc_gen) = generator.kind {
        remaining_generator_packets(generator)?;
        return remaining_hpcc_ticks(image, flow_index, generator, hpcc_gen);
    }
    match generator.next_emission.status {
        GeneratorStatus::Scheduled => remaining_generator_packets(generator),
        GeneratorStatus::Blocked if matches!(generator.kind, FlowGeneratorKind::Tcp(_)) => {
            remaining_generator_packets(generator)
        }
        GeneratorStatus::Blocked | GeneratorStatus::Finished | GeneratorStatus::Stopped => Ok(0),
    }
}

/// From the earliest pending event through the inclusive stop, the serialized
/// return link allows one runtime ACK per instant. An advancing ACK cancels
/// the active timeout. Only additional imported triggers need extra slots.
fn tcp_trigger_upper_bound(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    generator: StagedGenerator<'_>,
) -> Option<u64> {
    tcp::triggers(
        image.stop_time_ns,
        flow_index.first_admissible_event_time_ns,
        generator.generator,
        |flow| flow_index.preloaded_tcp_acks(flow),
    )
}

fn validate_tcp_timer_capacity(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    generator: StagedGenerator<'_>,
    tcp: crate::TcpGenerator,
) -> Result<(), ValidationError> {
    tcp::capacity(
        &tcp,
        generator.next_emission,
        image.stop_time_ns,
        tcp_trigger_upper_bound(image, flow_index, generator),
    ).map_err(|refusal| match refusal {
        tcp::TimerRefusal::Installations => ValidationError::new(format!(
            "flow {:?} TCP finite-run timer installation bound exceeds u64",
            generator.flow
        )),
        tcp::TimerRefusal::Generation(installations) => ValidationError::new(format!(
            "flow {:?} TCP timer generation {} overflows with remaining upper bound {installations}",
            generator.flow, tcp.timer_generation
        )),
    })
}

/// Conservative finite-run bound used only to reserve counters and node-strided PayloadIds.
///
/// Each send-plan trigger can add one congestion-window-limited fragment
/// and one retransmission on top of the nominal fresh segments.
fn tcp_attempt_upper_bound(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    generator: StagedGenerator<'_>,
) -> Result<u64, ValidationError> {
    if matches!(
        generator.next_emission.status,
        GeneratorStatus::Finished | GeneratorStatus::Stopped
    ) {
        return Ok(0);
    }
    let FlowGeneratorKind::Tcp(tcp) = generator.kind else {
        return executable_generator_packets(image, flow_index, generator);
    };
    if tcp.highest_ack >= tcp.total_bytes {
        return Ok(0);
    }
    let remaining = remaining_generator_packets(generator)?;
    tcp::attempt_bound(
        remaining,
        tcp_trigger_upper_bound(image, flow_index, generator),
    )
    .ok_or_else(|| {
        ValidationError::new(format!(
            "flow {:?} TCP finite-run attempt bound exceeds u64",
            generator.flow
        ))
    })
}

enum CountError {
    Packets,
    Frames,
}

impl From<CountError> for ValidationError {
    fn from(error: CountError) -> Self {
        Self::new(match error {
            CountError::Packets => "packet count exceeds the u64 counter domain",
            CountError::Frames => "PFC control-frame bound exceeds u64",
        })
    }
}

fn add_packet_count(total: &mut u64, count: u64) -> Result<(), CountError> {
    *total = total.checked_add(count).ok_or(CountError::Packets)?;
    Ok(())
}

fn check_counter(
    node: NodeId,
    name: &str,
    current: u64,
    remaining_upper_bound: u64,
) -> Result<(), ValidationError> {
    current.checked_add(remaining_upper_bound).ok_or_else(|| {
        ValidationError::new(format!(
            "node {node:?} counter {name} value {current} overflows with remaining upper bound {remaining_upper_bound}"
        ))
    })?;
    Ok(())
}

/// Per target host, count imported RESUMEs plus the frames that can race a
/// runtime RESUME, and the largest single control lane's share of those frames.
fn host_pfc_wakeup_bounds(
    image: &SimulationImage,
    work: &FutureWork,
    actions: &PfcActions,
) -> Vec<(u128, u128)> {
    let mut bounds = vec![(0_u128, 0_u128); image.nodes.len()];
    let history =
        (!actions.is_empty()).then_some(|lane, priority| control::history(actions, lane, priority));
    reserve::wakes(
        &image.nodes,
        &image.channels,
        &work.pfc_by_channel,
        history,
        &mut bounds,
    );
    bounds
}

fn validate_origin_sequences(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    work: &FutureWork,
    actions: &PfcActions,
    credit_inflight: &CreditInFlight,
) -> Result<(), ValidationError> {
    let mut maximum = BTreeMap::<NodeId, u64>::new();
    for event in &image.initial_events {
        maximum
            .entry(event.key.origin_node)
            .and_modify(|value| *value = (*value).max(event.key.origin_seq))
            .or_insert(event.key.origin_seq);
    }
    let mut transmissions_by_node = vec![0_u128; image.nodes.len()];
    let mut emissions_by_node = vec![0_u128; image.nodes.len()];
    let mut pfc_wakeups = None;
    for (flow, (data_count, feedback_count)) in image
        .flows
        .iter()
        .zip(work.data_by_flow.iter().zip(work.feedback_by_flow.iter()))
    {
        spray::for_each_forward_link(image, flow, |link_id| {
            let route_link = link(image, link_id).expect("flow validation established the link");
            transmissions_by_node[route_link.source.0 as usize] += u128::from(*data_count);
        });
        for link_id in packet_route(flow, PacketKind::Feedback) {
            let route_link = link(image, *link_id).expect("flow validation established the link");
            transmissions_by_node[route_link.source.0 as usize] += u128::from(*feedback_count);
        }
    }
    for owner in image
        .nodes
        .iter()
        .filter(|node| node.kind == NodeKind::Host)
    {
        let state = &image.host_states[owner.state_slot as usize];
        let mut paced = reserve::Roce::default();
        for generator in staged_generators(state) {
            let emissions = match generator.kind {
                FlowGeneratorKind::Constant(_) if is_compute_generator(generator) => {
                    compute_future_timers(generator).unwrap_or(0)
                }
                FlowGeneratorKind::Constant(_) => {
                    let remaining = executable_generator_packets(image, flow_index, generator)?;
                    let scheduled =
                        u64::from(generator.next_emission.status == GeneratorStatus::Scheduled);
                    remaining.saturating_sub(scheduled)
                }
                FlowGeneratorKind::Tcp(_) => tcp_attempt_upper_bound(image, flow_index, generator)?,
                FlowGeneratorKind::Rate(rate) => {
                    let ticks = pacing::executable_rate_pacing_ticks::<BigUint>(
                        generator.generator,
                        rate,
                        image.stop_time_ns,
                        is_compute_generator(generator),
                    )
                    .map_err(|error| pacing_error(generator, error))?;
                    if ticks == BigUint::from(0_u8) {
                        0
                    } else {
                        u64::try_from(ticks - 1_u8).map_err(|_| {
                            ValidationError::new(format!(
                                "flow {:?} successor pacing-timer count exceeds u64",
                                generator.flow
                            ))
                        })?
                    }
                }
                FlowGeneratorKind::Dcqcn(sender) => {
                    let slowest = crate::RateGenerator {
                        rate_numerator_bits_per_second: sender.controller.config.minimum_rate_bps,
                        ..sender.rate
                    };
                    let pacing_ticks = pacing::executable_rate_pacing_ticks::<BigUint>(
                        generator.generator,
                        slowest,
                        image.stop_time_ns,
                        is_compute_generator(generator),
                    )
                    .map_err(|error| pacing_error(generator, error))?;
                    let pacing_successors = if pacing_ticks == BigUint::from(0_u8) {
                        0
                    } else {
                        u64::try_from(pacing_ticks - 1_u8).map_err(|_| {
                            ValidationError::new(format!(
                                "flow {:?} DCQCN successor pacing-timer count exceeds u64",
                                generator.flow
                            ))
                        })?
                    };
                    pacing_successors
                }
                FlowGeneratorKind::Roce(roce) => {
                    // Count each pacing tick, including off-grid restarts, and each timeout
                    // installation as one emitted event. This overcounts the already pending tick.
                    let pacing_ticks = remaining_roce_ticks(image, flow_index, generator, roce)?;
                    let slot = generator.flow.0 as usize;
                    paced.sender(work.data_by_flow[slot], pacing_ticks, roce.rto_ns);
                    let feedback_packets = work.feedback_by_flow[slot];
                    let selective_sender = state.selective_sender(generator.flow);
                    let armed_deadline = match selective_sender {
                        Some(sel) => {
                            (sel.active_timer_generation != 0).then_some(roce.rto_deadline_ns)
                        }
                        None => {
                            (roce.snd_una < generator.bytes_emitted).then_some(roce.rto_deadline_ns)
                        }
                    };
                    let timers = roce_timer_installations(
                        image.stop_time_ns,
                        flow_index.first_admissible_event_time_ns,
                        roce.rto_ns,
                        armed_deadline,
                        pacing_ticks,
                        feedback_packets,
                    )
                    .ok_or_else(|| {
                        ValidationError::new("RoCE timer installation bound exceeds u64")
                    })?;
                    if let Some(sel) = selective_sender {
                        if sel
                            .timer_generation
                            .checked_add(timers.saturating_add(1))
                            .is_none()
                        {
                            return Err(ValidationError::new(format!(
                                "flow {:?} selective RoCE timer generation overflows u64",
                                generator.flow
                            )));
                        }
                    }
                    let restarts = if selective_sender.is_some() {
                        let unacknowledged = roce
                            .pacer
                            .total_bytes
                            .saturating_sub(roce.snd_una)
                            .div_ceil(roce.pacer.mtu_bytes.max(1));
                        if pacing_ticks == 0 {
                            0
                        } else {
                            pacing_ticks
                                .saturating_add(unacknowledged)
                                .saturating_add(u64::from(roce.window_parked))
                        }
                    } else {
                        roce_restart_ticks(roce, pacing_ticks)
                    };
                    pacing_ticks
                        .checked_add(timers)
                        .and_then(|events| events.checked_add(restarts))
                        .ok_or_else(|| {
                            ValidationError::new(format!(
                                "flow {:?} RoCE timer event count exceeds u64",
                                generator.flow
                            ))
                        })?
                }
                FlowGeneratorKind::Swift(swift) => {
                    let sends = swift_attempt_upper_bound(image, flow_index, generator, swift)?;
                    let slot = generator.flow.0 as usize;
                    let feedback_packets = work.feedback_by_flow[slot];
                    let rto_installs = roce_timer_installations(
                        image.stop_time_ns,
                        flow_index.first_admissible_event_time_ns,
                        swift.min_rto_ns,
                        (swift.rto_ns > 0 && swift.snd_una < generator.bytes_emitted)
                            .then_some(swift.rto_deadline_ns),
                        sends,
                        feedback_packets,
                    )
                    .ok_or_else(|| {
                        ValidationError::new("Swift timer installation bound exceeds u64")
                    })?;
                    let pace_events = sends
                        .checked_add(feedback_packets)
                        .and_then(|events| events.checked_add(rto_installs))
                        .and_then(|events| events.checked_add(1))
                        .ok_or_else(|| {
                            ValidationError::new(format!(
                                "flow {:?} Swift pacing event count exceeds u64",
                                generator.flow
                            ))
                        })?;
                    pace_events.checked_add(rto_installs).ok_or_else(|| {
                        ValidationError::new(format!(
                            "flow {:?} Swift timer event count exceeds u64",
                            generator.flow
                        ))
                    })?
                }
                FlowGeneratorKind::Hpcc(hpcc_gen) => {
                    let pacing_ticks =
                        remaining_hpcc_ticks(image, flow_index, generator, hpcc_gen)?;
                    let slot = generator.flow.0 as usize;
                    paced.sender(work.data_by_flow[slot], pacing_ticks, hpcc_gen.rto_ns);
                    let feedback_packets = work.feedback_by_flow[slot];
                    let timers = roce_timer_installations(
                        image.stop_time_ns,
                        flow_index.first_admissible_event_time_ns,
                        hpcc_gen.rto_ns,
                        (hpcc_gen.snd_una < generator.bytes_emitted)
                            .then_some(hpcc_gen.rto_deadline_ns),
                        pacing_ticks,
                        feedback_packets,
                    )
                    .ok_or_else(|| {
                        ValidationError::new("HPCC timer installation bound exceeds u64")
                    })?;
                    let restarts = hpcc_restart_ticks(hpcc_gen, pacing_ticks);
                    pacing_ticks
                        .checked_add(timers)
                        .and_then(|events| events.checked_add(restarts))
                        .ok_or_else(|| {
                            ValidationError::new(format!(
                                "flow {:?} HPCC timer event count exceeds u64",
                                generator.flow
                            ))
                        })?
                }
            };
            emissions_by_node[owner.id.0 as usize] += u128::from(emissions);
        }
        if let Some(swift) = state.swift_receivers.as_deref() {
            for receiver in swift.receivers.iter() {
                let arrivals = work.data_by_flow[receiver.flow.0 as usize];
                emissions_by_node[owner.id.0 as usize] +=
                    u128::from(arrivals) + u128::from(receiver.used_packets);
            }
        }
        // The route pass charges every resident packet at its source. Count the
        // entire host queue conservatively when other traffic shares it.
        let slot = owner.id.0 as usize;
        let queued = state.queue.len() as u128;
        if state.credit_state().is_some() {
            // On a credit-controlled host, an enqueue while credit-parked can schedule a
            // same-instant `TxReady` that parks without transmitting, and each imported
            // `CreditReturn` on a reverse channel can wake a parked queue.
            emissions_by_node[slot] += credit::host_events(
                owner.id,
                &image.channels,
                transmissions_by_node[slot],
                |lane| {
                    credit_inflight
                        .imported_returns_by_channel
                        .get(&lane)
                        .copied()
                        .unwrap_or(0)
                },
            );
        } else if state.pfc_state().is_some() {
            let mut receivers = state
                .roce_receivers
                .as_deref()
                .unwrap_or_default()
                .iter()
                .map(|r| r.flow)
                .chain(
                    state
                        .roce_selective
                        .as_deref()
                        .into_iter()
                        .flat_map(|s| s.receivers.iter().map(|r| r.flow)),
                );
            reserve::host(
                paced,
                || {
                    receivers.next().map(|flow| {
                        let i = flow.0 as usize;
                        (work.data_by_flow[i], work.feedback_by_flow[i])
                    })
                },
                queued,
                &mut transmissions_by_node[slot],
                &mut emissions_by_node[slot],
                || {
                    pfc_wakeups.get_or_insert_with(|| host_pfc_wakeup_bounds(image, work, actions))
                        [slot]
                },
            );
        } else if paced.resident != 0 {
            let local = queued + u128::from(state.in_service.is_some());
            transmissions_by_node[slot] -= paced.resident.saturating_sub(local);
        }
    }
    let node_count = u64::try_from(image.nodes.len()).unwrap_or(u64::MAX);
    let owned_sequences = payload_sequences_by_owner(image);
    for node in &image.nodes {
        let next = match node.kind {
            NodeKind::Host => image.host_states[node.state_slot as usize].next_origin_seq,
            NodeKind::Switch => image.switch_states[node.state_slot as usize].next_origin_seq,
        };
        let slot = node.id.0 as usize;
        reserve::origin(
            node,
            node_count,
            next,
            maximum.get(&node.id).copied(),
            &owned_sequences[slot],
            (transmissions_by_node[slot], emissions_by_node[slot]),
            work.pfc_by_node[slot],
        ).map_err(|error| match error {
            reserve::OriginError::Existing(existing) => ValidationError::new(format!(
                "node {:?} next origin sequence {next} does not advance existing sequence {existing}",
                node.id
            )),
            reserve::OriginError::Occupied(sequence) => ValidationError::new(format!(
                "switch node {:?} PFC payload sequence {sequence} is not below next origin sequence {next}",
                node.id
            )),
            reserve::OriginError::Events => ValidationError::new(format!(
                "node {:?} generated-event count exceeds u64", node.id
            )),
            reserve::OriginError::Sequence => ValidationError::new(format!(
                "switch node {:?} PFC payload sequence reservation exceeds u64", node.id
            )),
            reserve::OriginError::Identity(last_sequence) => ValidationError::new(format!(
                "switch node {:?} PFC payload identity space overflows by sequence {last_sequence}",
                node.id
            )),
            reserve::OriginError::Cursor(generated) => ValidationError::new(format!(
                "node {:?} origin sequence space overflows while reserving {generated} generated events",
                node.id
            )),
        })?;
    }
    Ok(())
}

fn validate_payload_sequences(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    work: &FutureWork,
) -> Result<(), ValidationError> {
    let node_count = u64::try_from(image.nodes.len()).unwrap_or(u64::MAX);
    let mut payload_sequences_by_owner = vec![Vec::<(u64, PayloadId)>::new(); image.nodes.len()];
    if node_count != 0 {
        for packet in &image.initial_packets {
            let flow = flow(image, packet.flow).expect("packet validation established the flow");
            let (owner, sequence) = reserve::owner(packet, flow, node_count, |id| {
                flow_index
                    .pfc_arrival_origins
                    .get(&id)
                    .copied()
                    .unwrap_or_default()
            })
            .map_err(|error| match error {
                reserve::OwnerError::Control(control_origin) => {
                    let label = match packet.kind {
                        PacketKind::Pfc(_) => "PFC",
                        PacketKind::CreditReturn(_) => "credit-return",
                        _ => unreachable!(),
                    };
                    ValidationError::new(format!(
                        "{label} packet {:?} is not allocated by its control-lane origin {:?}",
                        packet.id, control_origin
                    ))
                }
                reserve::OwnerError::Data => ValidationError::new(format!(
                    "data packet {:?} for flow {:?} is not allocated by source node {:?}",
                    packet.id, packet.flow, flow.source
                )),
                reserve::OwnerError::Feedback => ValidationError::new(format!(
                    "feedback packet {:?} for flow {:?} is not allocated by target node {:?}",
                    packet.id, packet.flow, flow.target
                )),
            })?;
            if let Some(payloads) = payload_sequences_by_owner.get_mut(owner as usize) {
                payloads.push((sequence, packet.id));
            }
        }
        // A packetless imported timeout may refer to a retired identity,
        // but cannot occupy a slot the host may allocate during this run.
        for &(_, payload, _) in flow_index.retransmission_timeouts.keys() {
            let owner = (payload.0 % node_count) as usize;
            let node = &image.nodes[owner];
            let sequence = payload.0 / node_count;
            if node.kind == NodeKind::Host
                && sequence >= image.host_states[node.state_slot as usize].next_payload_seq
            {
                payload_sequences_by_owner[owner].push((sequence, payload));
            }
        }
    }
    for owner in image
        .nodes
        .iter()
        .filter(|node| node.kind == NodeKind::Host)
    {
        let state = &image.host_states[owner.state_slot as usize];
        let mut allocations = 0_u64;
        let mut consumed_sequences = 0_u64;
        for generator in staged_generators(state) {
            if let Some(future_timers) = compute_future_timers(generator) {
                consumed_sequences = consumed_sequences
                    .checked_add(u64::from(
                        generator.next_emission.status == GeneratorStatus::Scheduled,
                    ))
                    .ok_or_else(|| {
                        ValidationError::new(format!(
                            "node {:?} consumed payload sequence count exceeds u64",
                            owner.id
                        ))
                    })?;
                allocations = allocations.checked_add(future_timers).ok_or_else(|| {
                    ValidationError::new(format!(
                        "node {:?} generated-packet count exceeds u64",
                        owner.id
                    ))
                })?;
                continue;
            }
            let remaining = match generator.kind {
                FlowGeneratorKind::Constant(_) => {
                    executable_generator_packets(image, flow_index, generator)?
                }
                FlowGeneratorKind::Tcp(_) => tcp_attempt_upper_bound(image, flow_index, generator)?,
                FlowGeneratorKind::Rate(_) | FlowGeneratorKind::Dcqcn(_) => pacing_count(
                    generator,
                    pacing::rate_payload_allocations::<BigUint>(
                        generator.generator,
                        fastest_rate(generator),
                        image.stop_time_ns,
                        is_compute_generator(generator),
                    ),
                )?,
                FlowGeneratorKind::Roce(_)
                | FlowGeneratorKind::Swift(_)
                | FlowGeneratorKind::Hpcc(_) => {
                    // Its pacing token was allocated at lowering; every data packet,
                    // retransmissions included, takes a fresh payload when it is sent.
                    consumed_sequences = consumed_sequences
                        .checked_add(generator.packets_emitted)
                        .and_then(|total| total.checked_add(1))
                        .ok_or_else(|| {
                            ValidationError::new(format!(
                                "node {:?} consumed payload sequence count exceeds u64",
                                owner.id
                            ))
                        })?;
                    allocations = allocations
                        .checked_add(executable_generator_packets(image, flow_index, generator)?)
                        .ok_or_else(|| {
                            ValidationError::new(format!(
                                "node {:?} generated-packet count exceeds u64",
                                owner.id
                            ))
                        })?;
                    continue;
                }
            };
            let already_scheduled = u64::from(
                generator.next_emission.status == GeneratorStatus::Scheduled
                    || matches!(
                        generator.kind,
                        FlowGeneratorKind::Rate(_) | FlowGeneratorKind::Dcqcn(_)
                    ) && generator.next_emission.status == GeneratorStatus::Blocked,
            );
            consumed_sequences = consumed_sequences
                .checked_add(generator.packets_emitted)
                .and_then(|total| total.checked_add(already_scheduled))
                .ok_or_else(|| {
                    ValidationError::new(format!(
                        "node {:?} consumed payload sequence count exceeds u64",
                        owner.id
                    ))
                })?;
            let required = if matches!(
                generator.kind,
                FlowGeneratorKind::Rate(_) | FlowGeneratorKind::Dcqcn(_)
            ) {
                remaining
            } else {
                remaining.checked_sub(already_scheduled).ok_or_else(|| {
                    ValidationError::new(format!(
                        "flow {:?} has a scheduled emission after its constant generator finished",
                        generator.flow
                    ))
                })?
            };
            allocations = allocations.checked_add(required).ok_or_else(|| {
                ValidationError::new(format!(
                    "node {:?} generated-packet count exceeds u64",
                    owner.id
                ))
            })?;
        }
        for receiver in &state.tcp_receivers {
            allocations = allocations
                .checked_add(work.data_by_flow[receiver.flow.0 as usize])
                .ok_or_else(|| {
                    ValidationError::new(format!(
                        "node {:?} generated TCP ACK count exceeds u64",
                        owner.id
                    ))
                })?;
        }
        allocations = inventory::cnp_allocations(
            allocations,
            state.dcqcn_receivers_slice(),
            &work.data_by_flow,
        )
        .ok_or_else(|| {
            ValidationError::new(format!(
                "node {:?} generated DCQCN CNP count exceeds u64",
                owner.id
            ))
        })?;
        for receiver in state.roce_receivers.iter().flatten() {
            // At most one ACK or NACK per data arrival (no CNP).
            let arrivals = work.data_by_flow[receiver.flow.0 as usize];
            allocations = allocations.checked_add(arrivals).ok_or_else(|| {
                ValidationError::new(format!(
                    "node {:?} generated RoCE feedback count exceeds u64",
                    owner.id
                ))
            })?;
        }
        if let Some(sel) = &state.roce_selective {
            for receiver in sel.receivers.iter() {
                let arrivals = work.data_by_flow[receiver.flow.0 as usize];
                allocations = allocations.checked_add(arrivals).ok_or_else(|| {
                    ValidationError::new(format!(
                        "node {:?} generated selective RoCE feedback count exceeds u64",
                        owner.id
                    ))
                })?;
            }
        }
        if let Some(swift) = state.swift_receivers.as_deref() {
            for receiver in swift.receivers.iter() {
                consumed_sequences = consumed_sequences.checked_add(1).ok_or_else(|| {
                    ValidationError::new(format!(
                        "node {:?} consumed payload sequence count exceeds u64",
                        owner.id
                    ))
                })?;
                let arrivals = work.data_by_flow[receiver.flow.0 as usize];
                allocations = allocations.checked_add(arrivals).ok_or_else(|| {
                    ValidationError::new(format!(
                        "node {:?} generated Swift feedback count exceeds u64",
                        owner.id
                    ))
                })?;
            }
        }
        reserve::payload(
            owner.id,
            node_count,
            state.next_payload_seq,
            consumed_sequences,
            allocations,
            &payload_sequences_by_owner[owner.id.0 as usize],
        ).map_err(|error| match error {
            reserve::PayloadError::Consumed => ValidationError::new(format!(
                "node {:?} next payload sequence {} is below generator allocation lower bound {consumed_sequences}",
                owner.id, state.next_payload_seq
            )),
            reserve::PayloadError::Reservation =>
                payload_reservation_error(owner.id, state.next_payload_seq, allocations),
            reserve::PayloadError::Collision(_, payload) if packet(image, payload).is_none() =>
                ValidationError::new(format!(
                    "node {:?} imported timeout overlaps a future payload {payload:?}", owner.id
                )),
            reserve::PayloadError::Collision(sequence, payload) =>
                ValidationError::new(format!(
                    "node {:?} future payload sequence {sequence} collides with initial packet {:?}",
                    owner.id, payload
                )),
        })?;
    }
    Ok(())
}

fn payload_reservation_error(
    node: NodeId,
    next_sequence: u64,
    allocations: u64,
) -> ValidationError {
    ValidationError::new(format!(
        "node {node:?} payload identity sequence {next_sequence} overflows while reserving {allocations} generated packets"
    ))
}

fn possible_emission_links(image: &SimulationImage) -> BTreeSet<LinkId> {
    let mut links = BTreeSet::new();
    for packet in image
        .initial_packets
        .iter()
        .filter(|packet| !packet.kind.is_control_frame())
    {
        if let Some(flow) = flow(image, packet.flow) {
            if let Some(decoded) = spray::live_sprayed_data_path(image, packet) {
                links.extend(decoded.links[..decoded.len as usize].iter().copied());
            } else if image.spray.is_some() && packet.kind.is_data() {
                spray::for_each_forward_link(image, flow, |link_id| {
                    links.insert(link_id);
                });
            } else {
                links.extend(packet_route(flow, packet.kind).iter().copied());
            }
        }
    }
    for generator in image.host_states.iter().flat_map(staged_generators) {
        if remaining_generator_packets(generator).is_ok_and(|count| count > 0) {
            if let Some(flow) = flow(image, generator.flow) {
                spray::for_each_forward_link(image, flow, |link_id| {
                    links.insert(link_id);
                });
            }
        }
    }
    links
}

fn flow_egress_at(
    image: &SimulationImage,
    flow: &FlowDescriptor,
    packet_kind: PacketKind,
    source: NodeId,
) -> Option<LinkId> {
    packet_route(flow, packet_kind)
        .iter()
        .copied()
        .find(|link_id| link(image, *link_id).is_some_and(|link| link.source == source))
}

fn packet_egress_at(
    image: &SimulationImage,
    flow: &FlowDescriptor,
    packet: &crate::PacketDescriptor,
    source: NodeId,
) -> Option<LinkId> {
    if let Some(decoded) = spray::live_sprayed_data_path(image, packet) {
        return decoded.links[..decoded.len as usize]
            .iter()
            .copied()
            .find(|link_id| link(image, *link_id).is_some_and(|link| link.source == source));
    }
    flow_egress_at(image, flow, packet.kind, source)
}

pub(crate) fn event_egress(image: &SimulationImage, event: &crate::Event) -> Option<LinkId> {
    let packet = packet(image, event.payload)?;
    let flow = flow(image, packet.flow)?;
    packet_egress_at(image, flow, packet, event.target)
}

fn packet_remote_target_after_link(
    image: &SimulationImage,
    payload: PayloadId,
    egress: LinkId,
) -> Option<NodeId> {
    packet_target_after_link(image, packet(image, payload)?, egress)
}

pub(crate) fn packet_target_after_link(
    image: &SimulationImage,
    packet: &crate::PacketDescriptor,
    egress: LinkId,
) -> Option<NodeId> {
    let flow = flow(image, packet.flow)?;
    let sprayed = spray::live_sprayed_data_path(image, packet);
    let route: &[LinkId] = match &sprayed {
        Some(decoded) => &decoded.links[..decoded.len as usize],
        None => packet_route(flow, packet.kind),
    };
    target_after_link_on(image, route, packet, egress)
}

/// The LP that receives `packet` after it leaves `egress` on `route`.
pub(crate) fn target_after_link_on(
    image: &SimulationImage,
    route: &[LinkId],
    packet: &crate::PacketDescriptor,
    egress: LinkId,
) -> Option<NodeId> {
    let terminal = packet_terminal(flow(image, packet.flow)?, packet.kind);
    let index = route.iter().position(|link_id| *link_id == egress)?;
    route_target(image, route, index, terminal)
}

pub(crate) fn packet_incoming_link_at(
    image: &SimulationImage,
    packet: &crate::PacketDescriptor,
    target: NodeId,
) -> Option<LinkId> {
    let flow = flow(image, packet.flow)?;
    let sprayed = spray::live_sprayed_data_path(image, packet);
    let route: &[LinkId] = match &sprayed {
        Some(decoded) => &decoded.links[..decoded.len as usize],
        None => packet_route(flow, packet.kind),
    };
    incoming_link_on(image, route, packet, target)
}

/// The link of `route` that delivers `packet` to `target`.
pub(crate) fn incoming_link_on(
    image: &SimulationImage,
    route: &[LinkId],
    packet: &crate::PacketDescriptor,
    target: NodeId,
) -> Option<LinkId> {
    let terminal = packet_terminal(flow(image, packet.flow)?, packet.kind);
    route
        .iter()
        .copied()
        .enumerate()
        .find_map(|(index, link_id)| {
            (route_target(image, route, index, terminal) == Some(target)).then_some(link_id)
        })
}

pub(crate) fn packet_route(flow: &FlowDescriptor, packet_kind: PacketKind) -> &[LinkId] {
    match packet_kind {
        PacketKind::Data
        | PacketKind::TcpData(_)
        | PacketKind::RoceData(_)
        | PacketKind::SwiftData(_)
        | PacketKind::HpccData(_) => &flow.route,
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
        | PacketKind::HpccNack(_) => &flow.reverse_route,
        PacketKind::RocePacingTimer
        | PacketKind::StageNotify
        | PacketKind::SwiftPacingTimer
        | PacketKind::SwiftDrainTimer
        | PacketKind::HpccPacingTimer => &[],
    }
}

fn packet_terminal(flow: &FlowDescriptor, packet_kind: PacketKind) -> NodeId {
    match packet_kind {
        PacketKind::Data
        | PacketKind::TcpData(_)
        | PacketKind::RoceData(_)
        | PacketKind::HpccData(_)
        | PacketKind::SwiftData(_)
        | PacketKind::StageNotify
        | PacketKind::SwiftDrainTimer => flow.target,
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
        | PacketKind::RocePacingTimer
        | PacketKind::SwiftPacingTimer
        | PacketKind::HpccAck(_)
        | PacketKind::HpccNack(_)
        | PacketKind::HpccPacingTimer => flow.source,
    }
}

fn node(image: &SimulationImage, id: NodeId) -> Option<&NodeDescriptor> {
    image
        .nodes
        .get(usize::try_from(id.0).ok()?)
        .filter(|node| node.id == id)
}

fn link(image: &SimulationImage, id: LinkId) -> Option<&LinkDescriptor> {
    image
        .links
        .get(usize::try_from(id.0).ok()?)
        .filter(|link| link.id == id)
}

fn flow(image: &SimulationImage, id: crate::FlowId) -> Option<&FlowDescriptor> {
    image
        .flows
        .get(usize::try_from(id.0).ok()?)
        .filter(|flow| flow.id == id)
}

/// Look up a sender in the completed host table. A partition has no
/// host state for a sender owned by another slice.
pub(crate) fn tcp_sender_mss<'a>(
    image: &SimulationImage,
    id: crate::FlowId,
    host: impl Fn(usize) -> Option<&'a crate::HostState>,
) -> Option<u64> {
    let source = node(image, flow(image, id)?.source)?;
    let state = host(source.state_slot as usize)?;
    match ascending_generator(state, id)?.kind {
        FlowGeneratorKind::Tcp(tcp) => Some(tcp.mss_bytes),
        _ => None,
    }
}

pub(crate) fn packet(image: &SimulationImage, id: PayloadId) -> Option<&crate::PacketDescriptor> {
    image
        .initial_packets
        .binary_search_by_key(&id, |packet| packet.id)
        .ok()
        .map(|index| &image.initial_packets[index])
}

/// Reference scans for checking the flow index.
///
/// Every function below is the exact expression the flow-indexed path replaced. They are
/// compiled only for the test-hook surface and exist so that
/// [`assert_validate_flow_index_equivalent_for_testing`] can prove, on real images, that an
/// indexed walk visits the same elements in the same order and folds to the same values as the
/// linear filter it replaced.
#[cfg(feature = "planner-test-hooks")]
mod legacy_scans {
    use super::{
        EventKind, FlowIndex, GeneratorStatus, PacketKind, PayloadId, SimulationImage,
        StagedGenerator, flow, packet, staged_generators,
    };

    pub(super) fn is_preloaded_tcp_ack_arrival(
        image: &SimulationImage,
        event: &crate::Event,
        generator_flow: crate::FlowId,
    ) -> bool {
        let Some(flow) = flow(image, generator_flow) else {
            return false;
        };
        event.kind == EventKind::RemoteArrival
            && event.target == flow.source
            && packet(image, event.payload).is_some_and(|packet| {
                packet.flow == generator_flow && matches!(packet.kind, PacketKind::TcpAck(_))
            })
    }

    /// `validate.rs:5691` before the fix — the generator-invariant admissible-time minimum.
    pub(super) fn first_admissible_event_time_ns(image: &SimulationImage) -> Option<u64> {
        image
            .initial_events
            .iter()
            .map(|event| event.key.time_ns)
            .filter(|time_ns| *time_ns <= image.stop_time_ns)
            .min()
    }

    /// `validate.rs:5701` before the fix — preloaded ACK arrivals inside the run horizon.
    pub(super) fn preloaded_ack_events_within_stop_time(
        image: &SimulationImage,
        generator_flow: crate::FlowId,
    ) -> usize {
        image
            .initial_events
            .iter()
            .filter(|event| {
                event.key.time_ns <= image.stop_time_ns
                    && is_preloaded_tcp_ack_arrival(image, event, generator_flow)
            })
            .count()
    }

    /// `validate.rs:5778` before the fix — every preloaded ACK arrival of the flow.
    pub(super) fn preloaded_ack_events(
        image: &SimulationImage,
        generator_flow: crate::FlowId,
    ) -> usize {
        image
            .initial_events
            .iter()
            .filter(|event| is_preloaded_tcp_ack_arrival(image, event, generator_flow))
            .count()
    }

    /// `validate.rs:2381` and `validate.rs:3341` before the fix — the flow's initial packets.
    pub(super) fn packets_for_flow(
        image: &SimulationImage,
        generator_flow: crate::FlowId,
    ) -> Vec<PayloadId> {
        image
            .initial_packets
            .iter()
            .filter(|packet| packet.flow == generator_flow)
            .map(|packet| packet.id)
            .collect()
    }

    /// `validate.rs:3338` before the fix — the retransmission half of the future frame bound.
    pub(super) fn tcp_future_data_max_frame(
        image: &SimulationImage,
        generator: StagedGenerator<'_>,
        tcp: crate::TcpGenerator,
    ) -> u64 {
        if matches!(
            generator.next_emission.status,
            GeneratorStatus::Finished | GeneratorStatus::Stopped
        ) {
            return 0;
        }
        let fresh = tcp.mss_bytes.min(tcp.total_bytes - tcp.next_sequence);
        let retransmission = image
            .initial_packets
            .iter()
            .filter(|packet| packet.flow == generator.flow)
            .filter_map(|packet| {
                let PacketKind::TcpData(header) = packet.kind else {
                    return None;
                };
                let end = header.sequence.checked_add(packet.size_bytes)?;
                (header.sequence < tcp.next_sequence && end > tcp.highest_ack)
                    .then(|| end - header.sequence.max(tcp.highest_ack))
            })
            .max()
            .unwrap_or(0);
        fresh.max(retransmission)
    }

    /// Reference scan for the first generator whose flow is `id`, in `host_states` then
    /// `generators` order. Flow, initial-packet and stage-predecessor lookups must agree with this
    /// scan.
    pub(super) fn generator_for_flow(
        image: &SimulationImage,
        id: crate::FlowId,
    ) -> Option<StagedGenerator<'_>> {
        image
            .host_states
            .iter()
            .flat_map(staged_generators)
            .find(|generator| generator.flow == id)
    }

    /// Reference scan for the first generator at collective `position`, in `host_states` then
    /// `generators` order.
    pub(super) fn collective_stage(
        image: &SimulationImage,
        position: super::CollectivePosition,
    ) -> Option<StagedGenerator<'_>> {
        let (collective_id, phase, channel, rank, step) = position;
        image
            .host_states
            .iter()
            .flat_map(staged_generators)
            .find(|candidate| {
                super::collective_identity(*candidate).is_some_and(|stage| {
                    stage.collective_id == collective_id
                        && stage.phase == phase
                        && stage.channel == channel
                        && stage.rank == rank
                        && stage.step == step
                })
            })
    }

    /// `validate.rs:5316` and `validate.rs:5337` before the fix — the flow's executable residents.
    ///
    /// The two sites differ only in the data/feedback lane filter they apply afterwards, which is
    /// unchanged; what the grouping replaced is the `packet.flow == flow.id` clause.
    pub(super) fn resident_packets_for_flow(
        residents: &[&crate::PacketDescriptor],
        generator_flow: crate::FlowId,
    ) -> Vec<PayloadId> {
        residents
            .iter()
            .filter(|packet| packet.flow == generator_flow)
            .map(|packet| packet.id)
            .collect()
    }

    /// `validate.rs:2653` before the fix — one full event rescan per Blocked TCP generator.
    pub(super) fn matching_retransmission_timeout_events(
        image: &SimulationImage,
        owner: crate::NodeId,
        attempt: PayloadId,
        deadline_ns: u64,
    ) -> usize {
        image
            .initial_events
            .iter()
            .filter(|event| {
                event.kind == EventKind::RetransmissionTimeout
                    && event.target == owner
                    && event.payload == attempt
                    && event.key.time_ns == deadline_ns
            })
            .count()
    }

    /// `validate.rs:5946` before the fix — one full packet rescan per switch LP.
    pub(super) fn owned_payload_sequences(
        image: &SimulationImage,
        node: &crate::NodeDescriptor,
    ) -> Vec<u64> {
        let node_count = image.nodes.len() as u64;
        let mut sequences = Vec::new();
        for packet in &image.initial_packets {
            if node_count != 0 && packet.id.0 % node_count == node.id.0 {
                sequences.push(packet.id.0 / node_count);
            }
        }
        sequences
    }

    /// `validate.rs:4527` and `validate.rs:5190` before the fix — two independent derivations.
    ///
    /// The fix keeps only the first. That is sound exactly when the derivation is a pure function
    /// of the image, which is what this compares: two derivations must agree on the reservation,
    /// or agree on rejecting the image with the same diagnostic.
    pub(super) fn future_work_is_stable(
        image: &SimulationImage,
        flow_index: &FlowIndex,
    ) -> Result<(), String> {
        let derive = || {
            let residents = super::executable_resident_packets(image, flow_index);
            super::future_work(image, flow_index, &residents)
        };
        let first = derive();
        let second = derive();
        match (first, second) {
            (Ok(left), Ok(right)) => {
                let matches = left.data_by_flow == right.data_by_flow
                    && left.feedback_by_flow == right.feedback_by_flow
                    && left.pfc_by_node == right.pfc_by_node
                    && left.pfc_by_channel == right.pfc_by_channel;
                if matches {
                    Ok(())
                } else {
                    Err("future work reservations differ across two derivations".to_string())
                }
            }
            (Err(left), Err(right)) if left.to_string() == right.to_string() => Ok(()),
            (left, right) => Err(format!(
                "future work derivations disagree: {} then {}",
                if left.is_ok() { "accepted" } else { "rejected" },
                if right.is_ok() {
                    "accepted"
                } else {
                    "rejected"
                }
            )),
        }
    }
}

/// Whether [`FlowIndex::build`] built the generator lookups (`generator_for_flow`,
/// `collective_stage`) for `image`.
///
/// Only stage validation asks those questions, so an image without a stage generator should not
/// pay for them.
#[cfg(feature = "planner-test-hooks")]
#[doc(hidden)]
pub fn validate_flow_index_builds_stage_lookups_for_testing(image: &SimulationImage) -> bool {
    FlowIndex::build(image).has_stage_generators()
}

/// Compares [`FlowIndex::generator_for_flow`] with the scan it replaced. Unlike the full
/// [`assert_validate_flow_index_equivalent_for_testing`], it reads nothing but the generator
/// tables, so it can be pointed at images the validator rejects: duplicate generators for one
/// flow, and generators naming flows outside the dense table.
#[cfg(feature = "planner-test-hooks")]
#[doc(hidden)]
pub fn assert_validate_generator_index_equivalent_for_testing(
    image: &SimulationImage,
) -> Result<(), String> {
    let flow_index = FlowIndex::build(image);
    // The generator lookup must return the very generator the scan found (pointer identity, not
    // value equality), for every dense flow and for every identifier outside the dense table that
    // a generator or a stage dependency names: those are the only queries that reach the
    // unindexed fallback.
    let mut generator_queries = image
        .flows
        .iter()
        .map(|descriptor| descriptor.id)
        .collect::<Vec<_>>();
    for generator in image.host_states.iter().flat_map(staged_generators) {
        generator_queries.push(generator.flow);
        if let Some(stage) = generator.stage {
            generator_queries.extend(stage.dependencies.local.iter(&image.stage_joins));
            generator_queries.extend(stage.dependencies.inbound.iter(&image.stage_joins));
        }
    }
    for packet in &image.initial_packets {
        generator_queries.push(packet.flow);
    }
    generator_queries.sort_unstable();
    generator_queries.dedup();
    for id in generator_queries {
        let indexed = flow_index.generator_for_flow(image, id);
        let scanned = legacy_scans::generator_for_flow(image, id);
        let same = match (indexed, scanned) {
            (Some(indexed), Some(scanned)) => std::ptr::eq(indexed.generator, scanned.generator),
            (None, None) => true,
            _ => false,
        };
        if !same {
            return Err(format!(
                "flow {id:?} indexed generator {:?} differs from the scanned generator {:?}",
                indexed.map(|generator| generator.flow),
                scanned.map(|generator| generator.flow)
            ));
        }
        // `is_compute_flow` answers `false` without a lookup when the image has no stage.
        let indexed_compute = flow_index.is_compute_flow(image, id);
        let scanned_compute = scanned.is_some_and(is_compute_generator);
        if indexed_compute != scanned_compute {
            return Err(format!(
                "flow {id:?} indexed compute answer {indexed_compute} differs from the scanned \
                 answer {scanned_compute}"
            ));
        }
    }

    // Every stage's own position, and one perturbed component each: an index keyed more coarsely
    // than the scan's four-way match answers a perturbed key with a stage, while the scan answers
    // `None` or a different stage.
    let mut positions = Vec::new();
    for generator in image.host_states.iter().flat_map(staged_generators) {
        let Some(stage) = collective_identity(generator) else {
            continue;
        };
        let other_phase = match stage.phase {
            crate::CollectivePhase::ReduceScatter => crate::CollectivePhase::AllGather,
            _ => crate::CollectivePhase::ReduceScatter,
        };
        let (id, phase, channel, rank, step) = (
            stage.collective_id,
            stage.phase,
            stage.channel,
            stage.rank,
            stage.step,
        );
        positions.extend([
            (id, phase, channel, rank, step),
            (id.wrapping_add(1), phase, channel, rank, step),
            (id, other_phase, channel, rank, step),
            (id, phase, channel.wrapping_add(1), rank, step),
            (id, phase, channel, rank.wrapping_add(1), step),
            (id, phase, channel, rank, step.wrapping_sub(1)),
        ]);
    }
    positions.sort_unstable();
    positions.dedup();
    for position in positions {
        let indexed = flow_index.collective_stage(image, position);
        let scanned = legacy_scans::collective_stage(image, position);
        let same = match (indexed, scanned) {
            (Some(indexed), Some(scanned)) => std::ptr::eq(indexed.generator, scanned.generator),
            (None, None) => true,
            _ => false,
        };
        if !same {
            return Err(format!(
                "collective position {position:?} indexed stage {:?} differs from the scanned stage {:?}",
                indexed.map(|generator| generator.flow),
                scanned.map(|generator| generator.flow)
            ));
        }
    }
    Ok(())
}

/// Proves that the flow-indexed validator answers every per-generator query exactly as the
/// pre-index linear scans did, on `image`.
///
/// Compare the exact sequence of elements where a diagnostic names the first offender, and the
/// folded values elsewhere. Return the first disagreement so the caller can name the fixture.
#[cfg(feature = "planner-test-hooks")]
#[doc(hidden)]
pub fn assert_validate_flow_index_equivalent_for_testing(
    image: &SimulationImage,
) -> Result<(), String> {
    let flow_index = FlowIndex::build(image);

    if flow_index.first_admissible_event_time_ns
        != legacy_scans::first_admissible_event_time_ns(image)
    {
        return Err(format!(
            "hoisted first admissible event time {:?} differs from the scanned minimum {:?}",
            flow_index.first_admissible_event_time_ns,
            legacy_scans::first_admissible_event_time_ns(image)
        ));
    }

    // Every flow, not only the generator-owning ones: the grouping must partition the table.
    let mut indexed_total = 0_usize;
    for descriptor in &image.flows {
        let indexed = flow_index
            .packets_for_flow(image, descriptor.id)
            .map(|packet| packet.id)
            .collect::<Vec<_>>();
        let scanned = legacy_scans::packets_for_flow(image, descriptor.id);
        if indexed != scanned {
            return Err(format!(
                "flow {:?} indexed packet walk {indexed:?} differs from the scanned walk {scanned:?}",
                descriptor.id
            ));
        }
        indexed_total += indexed.len();
    }
    let flow_resolved = image
        .initial_packets
        .iter()
        .filter(|packet| dense_flow_slot(image, packet.flow).is_some())
        .count();
    if indexed_total != flow_resolved {
        return Err(format!(
            "flow-keyed packet groups cover {indexed_total} packets, but {flow_resolved} resolve to a flow"
        ));
    }

    // `future_work`'s PFC reservation groups the *derived* resident table, so it is compared the
    // same way: element sequence per flow, plus the partition property.
    let residents = executable_resident_packets(image, &flow_index);
    let resident_groups = ResidentFlowGroups::build(image, &residents);
    let mut grouped_residents = 0_usize;
    for descriptor in &image.flows {
        let indexed = resident_groups
            .group(image, &residents, descriptor.id)
            .map(|packet| packet.id)
            .collect::<Vec<_>>();
        let scanned = legacy_scans::resident_packets_for_flow(&residents, descriptor.id);
        if indexed != scanned {
            return Err(format!(
                "flow {:?} indexed resident walk {indexed:?} differs from the scanned walk {scanned:?}",
                descriptor.id
            ));
        }
        grouped_residents += indexed.len();
    }
    let resident_resolved = residents
        .iter()
        .filter(|packet| dense_flow_slot(image, packet.flow).is_some())
        .count();
    if grouped_residents != resident_resolved {
        return Err(format!(
            "flow-keyed resident groups cover {grouped_residents} packets, but {resident_resolved} resolve to a flow"
        ));
    }

    // Every identifier that labels a packet but resolves to no dense slot. No query derived from
    // `image.flows` can reach one, so without this loop the unindexed fallbacks — the shared group
    // plus its equality filter — would never be evaluated by the gate at all.
    let mut unindexed_queries = image
        .initial_packets
        .iter()
        .map(|packet| packet.flow)
        .filter(|id| dense_flow_slot(image, *id).is_none())
        .collect::<Vec<_>>();
    unindexed_queries.sort_unstable();
    unindexed_queries.dedup();
    for id in unindexed_queries {
        let indexed = flow_index
            .packets_for_flow(image, id)
            .map(|packet| packet.id)
            .collect::<Vec<_>>();
        let scanned = legacy_scans::packets_for_flow(image, id);
        if indexed != scanned {
            return Err(format!(
                "unindexed flow {id:?} indexed packet walk {indexed:?} differs from the scanned walk {scanned:?}"
            ));
        }
        let indexed_residents = resident_groups
            .group(image, &residents, id)
            .map(|packet| packet.id)
            .collect::<Vec<_>>();
        let scanned_residents = legacy_scans::resident_packets_for_flow(&residents, id);
        if indexed_residents != scanned_residents {
            return Err(format!(
                "unindexed flow {id:?} indexed resident walk {indexed_residents:?} differs from the scanned walk {scanned_residents:?}"
            ));
        }
    }

    for generator in image.host_states.iter().flat_map(staged_generators) {
        let acks = flow_index.preloaded_tcp_acks(generator.flow);
        let scanned_total = legacy_scans::preloaded_ack_events(image, generator.flow) as u64;
        let scanned_within =
            legacy_scans::preloaded_ack_events_within_stop_time(image, generator.flow) as u64;
        if acks.total != scanned_total || acks.within_stop_time != scanned_within {
            return Err(format!(
                "flow {:?} indexed preloaded ACK counts ({}, {}) differ from the scanned counts ({scanned_total}, {scanned_within})",
                generator.flow, acks.total, acks.within_stop_time
            ));
        }
        // `validate_global_time_capacity` reaches the future-frame bound only for a generator
        // with executable packets left, and the helper's arithmetic assumes that guard. The
        // comparison keeps it so that the gate evaluates the helper exactly where the validator
        // does, on images whose generators have already retired included.
        let executable = executable_generator_packets(image, &flow_index, generator).unwrap_or(0);
        if let (FlowGeneratorKind::Tcp(tcp), true) = (generator.kind, executable != 0) {
            let indexed = tcp_future_data_max_frame(image, &flow_index, generator.generator, tcp);
            let scanned = legacy_scans::tcp_future_data_max_frame(image, generator, tcp);
            if indexed != scanned {
                return Err(format!(
                    "flow {:?} indexed future data frame {indexed} differs from the scanned frame {scanned}",
                    generator.flow
                ));
            }
        }
    }

    assert_validate_generator_index_equivalent_for_testing(image)?;

    // The timeout buckets must partition exactly the timeout events, the same way the flow-keyed
    // packet groups must partition the resolvable packets. Without this an index that admitted
    // events of other kinds would agree at every key the corpus happens to query.
    let indexed_timeout_total = flow_index.retransmission_timeouts.values().sum::<u64>();
    let scanned_timeout_total = image
        .initial_events
        .iter()
        .filter(|event| event.kind == EventKind::RetransmissionTimeout)
        .count() as u64;
    if indexed_timeout_total != scanned_timeout_total {
        return Err(format!(
            "timeout-identity buckets cover {indexed_timeout_total} events, but {scanned_timeout_total} are retransmission timeouts"
        ));
    }

    // The timeout-event count is keyed by a timer's executable identity, so it is compared where
    // the validator asks for it: at every TCP generator that owns an active timer, on the host
    // node that owns the generator. Three neighbouring keys are probed as well, so an index keyed
    // more coarsely than the scan's four-way match cannot agree with it.
    for owner in image
        .nodes
        .iter()
        .filter(|node| node.kind == NodeKind::Host)
    {
        let Some(state) = image.host_states.get(owner.state_slot as usize) else {
            continue;
        };
        for generator in staged_generators(state) {
            let FlowGeneratorKind::Tcp(tcp) = generator.kind else {
                continue;
            };
            let Some(timer) = tcp.active_timer else {
                continue;
            };
            let attempt = timer.attempt;
            let deadline = timer.deadline_ns;
            let probes = [
                (owner.id, attempt, deadline),
                // One perturbed component each: an index keyed more coarsely than the scan's
                // four-way match answers a perturbed key with the unperturbed key's count, while
                // the scan answers 0.
                (NodeId(owner.id.0.wrapping_add(1)), attempt, deadline),
                (owner.id, PayloadId(attempt.0.wrapping_add(1)), deadline),
                (owner.id, attempt, deadline.wrapping_add(1)),
            ];
            for (node_id, payload, deadline_ns) in probes {
                let indexed =
                    flow_index.retransmission_timeout_events(node_id, payload, deadline_ns);
                let scanned = legacy_scans::matching_retransmission_timeout_events(
                    image,
                    node_id,
                    payload,
                    deadline_ns,
                ) as u64;
                if indexed != scanned {
                    return Err(format!(
                        "node {node_id:?} payload {payload:?} deadline {deadline_ns} has {indexed} indexed timeout events but {scanned} scanned ones"
                    ));
                }
            }
        }
    }

    let owned_sequences = payload_sequences_by_owner(image);
    for node in &image.nodes {
        let scanned = legacy_scans::owned_payload_sequences(image, node);
        // `.get` rather than indexing: the gate must report a mismatch, never panic, if it is
        // ever pointed at an image whose node identifiers are not dense.
        let bucketed = owned_sequences.get(node.id.0 as usize);
        if bucketed != Some(&scanned) {
            return Err(format!(
                "node {:?} bucketed payload sequences {bucketed:?} differ from the scanned sequences {scanned:?}",
                node.id
            ));
        }
    }

    legacy_scans::future_work_is_stable(image, &flow_index)?;

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::StagedGenerator;

    // Data and feedback per flow, PFC per node and per channel. A separate CNP
    // vector would duplicate the data count and cost eight bytes per flow.
    #[test]
    fn future_work_fits_four_tables() {
        assert!(size_of::<super::FutureWork>() <= 4 * size_of::<Vec<u64>>());
    }

    /// Validation copies this view for every generator, even in images without stages. Borrowing
    /// the stage record keeps it to two pointers. The optional reference uses the null pointer
    /// niche.
    #[cfg(target_pointer_width = "64")]
    #[test]
    fn staged_generator_view_is_two_pointers() {
        const TWO_POINTERS: usize = 2 * std::mem::size_of::<usize>();
        let size = std::mem::size_of::<StagedGenerator<'static>>();
        assert!(
            size <= TWO_POINTERS,
            "StagedGenerator is {size} B, above {TWO_POINTERS} B: borrow the stage record from \
             the host's stage table instead of copying it"
        );
    }

    #[test]
    fn possible_emission_links_excludes_control_frames() {
        let image = crate::SimulationImage {
            stop_time_ns: 1_000,
            nodes: Vec::new(),
            host_states: Vec::new(),
            switch_states: Vec::new(),
            flows: vec![crate::FlowDescriptor {
                id: crate::FlowId(0),
                source: crate::NodeId(0),
                target: crate::NodeId(1),
                priority: 0,
                feedback_priority: 0,
                dctcp: false,
                route: vec![crate::LinkId(0)],
                reverse_route: vec![crate::LinkId(1)],
            }],
            initial_packets: vec![
                crate::PacketDescriptor {
                    id: crate::PayloadId(0),
                    flow: crate::FlowId(0),
                    size_bytes: 64,
                    ecn_marked: false,
                    kind: crate::PacketKind::Pfc(crate::PfcHeader {
                        controlled_link: crate::LinkId(0),
                        priority: 0,
                        pause: true,
                    }),
                },
                crate::PacketDescriptor {
                    id: crate::PayloadId(1),
                    flow: crate::FlowId(0),
                    size_bytes: crate::CREDIT_RETURN_FRAME_BYTES,
                    ecn_marked: false,
                    kind: crate::PacketKind::CreditReturn(crate::CreditReturnHeader {
                        controlled_link: crate::LinkId(0),
                        credits: 1,
                    }),
                },
            ],
            links: Vec::new(),
            channels: Vec::new(),
            initial_events: Vec::new(),
            seed: 0,
            stage_joins: Vec::new(),
            seeded_all_to_alls: Vec::new(),
            stage_streams: Box::default(),
            spray: None,
        };
        assert!(
            super::possible_emission_links(&image).is_empty(),
            "neither PFC nor CreditReturn control frames may appear in possible_emission_links"
        );
    }
}
