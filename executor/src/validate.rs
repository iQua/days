//! Load-time validation for backend-neutral simulation images.

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::error::Error;
use std::fmt;

use num_bigint::BigUint;

use crate::{
    EventKind, FlowDescriptor, FlowGeneratorKind, GeneratorStatus, GeneratorTermination,
    LinkDescriptor, LinkId, NodeDescriptor, NodeId, NodeKind, PacketKind, PayloadId, SchedulerKind,
    SimulationImage, event_phase, resolve_transition,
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
    let completion = event.key.time_ns.saturating_sub(egress.propagation_ns);
    if completion <= image.initial_events[0].key.time_ns {
        return true;
    }
    let Some(origin_seq) = event.key.origin_seq.checked_sub(1) else {
        return false;
    };
    let key = crate::EventKey {
        time_ns: completion,
        phase: event_phase(EventKind::TxComplete),
        origin_node: event.key.origin_node,
        origin_seq,
    };
    image
        .initial_events
        .binary_search_by_key(&key, |e| e.key)
        .is_ok_and(|index| {
            let sibling = image.initial_events[index];
            sibling.kind == EventKind::TxComplete && sibling.payload == event.payload
        })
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
    /// Origin of the sole RemoteArrival for a PFC packet; a present None means multiple arrivals.
    pfc_arrival_origins: HashMap<PayloadId, Option<NodeId>>,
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
        let mut pfc_arrival_origins = HashMap::new();
        let mut retransmission_timeouts = BTreeMap::new();
        let mut first_admissible_event_time_ns: Option<u64> = None;
        for event in &image.initial_events {
            let admissible = event.key.time_ns <= image.stop_time_ns;
            if admissible {
                first_admissible_event_time_ns = Some(
                    first_admissible_event_time_ns.map_or(event.key.time_ns, |earliest| {
                        earliest.min(event.key.time_ns)
                    }),
                );
            }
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
                    .and_modify(|origin| *origin = None)
                    .or_insert(Some(event.key.origin_node));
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
            counts.total += 1;
            if admissible {
                counts.within_stop_time += 1;
                let time = event.key.time_ns;
                if (counts.serialized == 0 || counts.last_serialized_ns != time)
                    && serialized_tcp_ack(image, event, &image.flows[slot])
                {
                    counts.serialized += 1;
                    counts.last_serialized_ns = time;
                }
            }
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
    validate_generators(image, &flow_index)?;
    validate_backend_capabilities(image, backend)?;
    let derived_delays = validate_packets_and_derive_delays(image, &flow_index)?;
    validate_tcp_segment_ledger(image)?;
    validate_owned_service_state(image, &flow_index, backend)?;
    let (mut out_of_band_channels, pfc_ingresses, credit_ingresses) =
        validate_pfc(image, &flow_index)?;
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
    let future_work = validate_global_time_capacity(image, &flow_index)?;
    validate_service_event_consistency(image)?;
    validate_counters(image, &future_work)?;
    validate_origin_sequences(image, &flow_index, &future_work, &actions, &credit_inflight)?;
    validate_payload_sequences(image, &flow_index, &future_work)?;
    validate_preloaded_arrival_capacity(image)?;
    validate_initial_payload_positions(image, &pfc_ingresses, &credit_ingresses)?;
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
        crate::TcpCongestionControl::Reno(state) => state.mss_bytes,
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
    for (slot, state) in image.host_states.iter().enumerate() {
        if state.stages_are_canonical() {
            continue;
        }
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
    let count = image.nodes.len() as u64;
    for (index, node) in image.nodes.iter().enumerate() {
        // Every earlier descriptor passed all three checks, so its ID equals its position: the IDs
        // seen so far are exactly 0..index, and this one repeats one of them iff it is below
        // `index`.
        if node.id.0 < index as u64 {
            return Err(ValidationError::new(format!(
                "duplicate node ID {:?} at descriptor {index}",
                node.id
            )));
        }
        if node.id.0 >= count {
            return Err(ValidationError::new(format!(
                "node ID {:?} at descriptor {index} is outside dense range 0..{count}",
                node.id
            )));
        }
        if node.id.0 != index as u64 {
            return Err(ValidationError::new(format!(
                "node ID {:?} at descriptor {index} does not match dense table index {index}",
                node.id
            )));
        }
    }
    Ok(())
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
        // ACK or NACK); a TCP ACK rides the data class. The source walk runs only for such flows.
        if flow.feedback_priority != flow.priority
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
                        matches!(
                            generator.kind,
                            FlowGeneratorKind::Dcqcn(_) | FlowGeneratorKind::Roce(_)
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
    links: &BTreeSet<LinkId>,
) -> Result<BTreeMap<LinkId, [u64; 8]>, ValidationError> {
    let mut maxima = links
        .iter()
        .map(|&link| (link, [0_u64; 8]))
        .collect::<BTreeMap<_, _>>();
    let resident_packets = executable_resident_packets(image, flow_index);
    let live_dcqcn_cnp_flows = resident_packets
        .iter()
        .filter(|packet| dcqcn_data_can_still_emit_cnp(image, flow_index, packet))
        .map(|packet| packet.flow)
        .collect::<BTreeSet<_>>();
    for packet in resident_packets {
        let flow = flow(image, packet.flow).expect("packet validation established the flow");
        let route = packet_route(flow, packet.kind);
        for (index, &link) in route.iter().enumerate() {
            if route[..index].contains(&link) {
                continue;
            }
            let Some(maximum) = maxima.get_mut(&link) else {
                continue;
            };
            if flow_index.position(image, packet.id).can_cross(index) {
                let priority = usize::from(flow.packet_priority(packet.kind));
                maximum[priority] = maximum[priority].max(packet.size_bytes);
            }
        }
    }
    for generator in image.host_states.iter().flat_map(staged_generators) {
        let executable = executable_generator_packets(image, flow_index, generator)? != 0;
        let flow = flow(image, generator.flow).expect("generator validation established the flow");
        let priority = usize::from(flow.priority);
        let feedback_priority = usize::from(flow.feedback_priority);
        if executable {
            let size = match generator.kind {
                FlowGeneratorKind::Constant(constant) => constant.packet_size_bytes,
                FlowGeneratorKind::Tcp(tcp) => tcp.mss_bytes,
                FlowGeneratorKind::Rate(rate) => rate
                    .packet_size_bytes
                    .min(rate.total_bytes - generator.bytes_emitted),
                FlowGeneratorKind::Dcqcn(dcqcn) => dcqcn
                    .rate
                    .packet_size_bytes
                    .min(dcqcn.rate.total_bytes - generator.bytes_emitted),
                FlowGeneratorKind::Roce(roce) => roce_future_data_max_bytes(roce),
            };
            for (index, link) in flow.route.iter().enumerate() {
                if flow.route[..index].contains(link) {
                    continue;
                }
                if let Some(maximum) = maxima.get_mut(link) {
                    maximum[priority] = maximum[priority].max(size);
                }
            }
        }
        let feedback = match generator.kind {
            FlowGeneratorKind::Tcp(tcp) => {
                (executable || tcp.bytes_in_flight != 0).then_some(tcp.ack_size_bytes)
            }
            FlowGeneratorKind::Dcqcn(dcqcn) => (executable
                || live_dcqcn_cnp_flows.contains(&flow.id))
            .then_some(dcqcn.cnp_size_bytes),
            FlowGeneratorKind::Roce(roce) => (executable
                || roce.snd_una < generator.bytes_emitted
                || resident_roce_data(image, flow_index, flow.id))
            .then(|| roce_feedback_max_bytes(image, flow)),
            FlowGeneratorKind::Constant(_) | FlowGeneratorKind::Rate(_) => None,
        };
        if let Some(size) = feedback {
            for (index, link) in flow.reverse_route.iter().enumerate() {
                if flow.reverse_route[..index].contains(link) {
                    continue;
                }
                if let Some(maximum) = maxima.get_mut(link) {
                    maximum[feedback_priority] = maximum[feedback_priority].max(size);
                }
            }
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
type PfcActions = HashMap<(u32, u8), Vec<bool>>;

fn validate_pfc<'image>(
    image: &'image SimulationImage,
    flow_index: &FlowIndex,
) -> Result<
    (
        BTreeSet<usize>,
        PfcIngresses<'image>,
        CreditValidation<'image>,
    ),
    ValidationError,
> {
    if crate::device_pfc::image_has_credit(image) {
        let (lanes, credit) = validate_credit(image, flow_index)?;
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
                let controlled = link(image, ingress.controlled_link).ok_or_else(|| {
                ValidationError::new(format!(
                    "switch node {:?} queue {queue_index} PFC ingress references unknown controlled link {:?}",
                    owner.id, ingress.controlled_link
                ))
            })?;
                if physical_location(image, controlled.target) != physical_location(image, owner.id)
                {
                    return Err(ValidationError::new(format!(
                        "switch node {:?} queue {queue_index} PFC ingress controls link {:?}, which terminates at a different physical switch",
                        owner.id, controlled.id
                    )));
                }
                let controlled_owner = node(image, controlled.source)
                    .expect("link validation established the controlled-link source");
                if !controller_monitors.insert((controlled.id, owner.id)) {
                    return Err(ValidationError::new(format!(
                        "duplicate PFC controller {:?} for controlled link {:?}; one controller LP may own only one ingress monitor per controlled link",
                        owner.id, controlled.id
                    )));
                }
                match controlled_owner.kind {
                    NodeKind::Switch => {
                        let controlled_queue = image.switch_states
                            [controlled_owner.state_slot as usize]
                            .queues
                            .iter()
                            .find(|queue| queue.egress_link == Some(controlled.id));
                        if controlled_queue.is_none_or(|queue| queue.pfc_state().is_none()) {
                            return Err(ValidationError::new(format!(
                                "PFC controlled upstream queue at switch {:?} for link {:?} must own controller-scoped PFC state",
                                controlled.source, controlled.id
                            )));
                        }
                    }
                    // Host-link PFC: the switch pauses the host's NIC.
                    NodeKind::Host => {
                        let host = &image.host_states[controlled_owner.state_slot as usize];
                        if host.egress_link != controlled.id || host.pfc_state().is_none() {
                            return Err(ValidationError::new(format!(
                                "PFC controlled upstream host {:?} for link {:?} must own host egress PFC state for that egress link",
                                controlled.source, controlled.id
                            )));
                        }
                    }
                }
                let channel_index = ingress.control_channel_index as usize;
                let channel = image.channels.get(channel_index).ok_or_else(|| {
                ValidationError::new(format!(
                    "switch node {:?} queue {queue_index} PFC ingress references unknown control channel {channel_index}",
                    owner.id
                ))
            })?;
                if !control_lanes.insert(channel_index) {
                    return Err(ValidationError::new(format!(
                        "PFC control channel {channel_index} is referenced by more than one ingress monitor"
                    )));
                }
                let reverse = link(image, channel.link).ok_or_else(|| {
                    ValidationError::new(format!(
                        "PFC control channel {channel_index} references unknown reverse link {:?}",
                        channel.link
                    ))
                })?;
                if channel.event_kind != EventKind::RemoteArrival
                    || channel.source != owner.id
                    || channel.target != controlled.source
                {
                    return Err(ValidationError::new(format!(
                        "PFC control channel {channel_index} must be RemoteArrival from downstream LP {:?} to controlled-link owner {:?}",
                        owner.id, controlled.source
                    )));
                }
                // Event validation needs the reverse lookup only for in-flight control frames.
                if !flow_index.pfc_arrival_origins.is_empty() {
                    ingresses.insert((owner.id, controlled.source, controlled.id), ingress);
                }
                if physical_location(image, reverse.source) != physical_location(image, owner.id)
                    || physical_location(image, reverse.target)
                        != physical_location(image, controlled.source)
                {
                    return Err(ValidationError::new(format!(
                        "PFC control channel {channel_index} reverse link {:?} does not connect the downstream and upstream physical switches",
                        reverse.id
                    )));
                }
                let reverse_delay = reverse.delay_ns(64).map_err(|error| {
                    ValidationError::new(format!(
                        "PFC control channel {channel_index} 64-byte delay overflows: {error}"
                    ))
                })?;
                if channel.min_delay_ns != reverse_delay {
                    return Err(ValidationError::new(format!(
                        "PFC control channel {channel_index} min_delay_ns {} must equal exact 64-byte reverse-link delay {reverse_delay}",
                        channel.min_delay_ns
                    )));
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
                        &controlled_links,
                    )?);
                }
                let reachable_frame_bytes = frame_bounds
                    .as_ref()
                    .and_then(|bounds| bounds.get(&controlled.id))
                    .copied()
                    .expect("every controlled link has a frame bound");

                let line_bytes = pfc_line_rate_bytes(
                    controlled.rate_bps,
                    controlled.propagation_ns,
                    reverse_delay,
                )
                .map_err(ValidationError::new)?;
                let mut derived_occupancy = [0_u64; 8];
                for payload in &queue.queue {
                    let packet = packet(image, *payload)
                        .expect("owned-state validation established queue payloads");
                    if packet_incoming_link_at(image, packet, owner.id)
                        == Some(ingress.controlled_link)
                    {
                        let priority = usize::from(
                            flow(image, packet.flow)
                                .expect("packet validation established flow")
                                .packet_priority(packet.kind),
                        );
                        if ingress.xoff_threshold_bytes[priority] == 0 {
                            continue;
                        }
                        derived_occupancy[priority] = derived_occupancy[priority]
                        .checked_add(packet.size_bytes)
                        .ok_or_else(|| {
                            ValidationError::new(format!(
                                "switch node {:?} queue {queue_index} PFC derived occupancy overflows",
                                owner.id
                            ))
                        })?;
                    }
                }
                if ingress.occupancy_bytes != derived_occupancy {
                    return Err(ValidationError::new(format!(
                        "switch node {:?} queue {queue_index} PFC occupancy {:?} does not equal derived waiting bytes {:?}",
                        owner.id, ingress.occupancy_bytes, derived_occupancy
                    )));
                }
                for (priority, &reachable_frame) in reachable_frame_bytes.iter().enumerate() {
                    let xoff = ingress.xoff_threshold_bytes[priority];
                    let xon = ingress.xon_threshold_bytes[priority];
                    let occupancy = ingress.occupancy_bytes[priority];
                    let capacity = ingress.buffer_capacity_bytes[priority];
                    let maximum_frame = ingress.max_frame_bytes[priority];
                    if xoff == 0 {
                        if xon != 0
                            || capacity != 0
                            || occupancy != 0
                            || ingress.pause_asserted[priority]
                            || maximum_frame != 0
                        {
                            return Err(ValidationError::new(format!(
                                "switch node {:?} queue {queue_index} disabled PFC priority {priority} must have zero XON, capacity, occupancy, maximum frame, and pause state",
                                owner.id
                            )));
                        }
                        continue;
                    }
                    controlled_priorities.insert((controlled.id, priority as u8));
                    controllers_by_link_priority
                        .entry(controlled.id)
                        .or_default()[priority]
                        .insert(owner.id);
                    if maximum_frame < reachable_frame {
                        return Err(ValidationError::new(format!(
                            "switch node {:?} queue {queue_index} PFC priority {priority} maximum frame bound {maximum_frame} is below reachable frame size {reachable_frame} on controlled link {:?}",
                            owner.id, controlled.id
                        )));
                    }
                    if capacity == 0 || xon >= xoff || xoff > capacity {
                        return Err(ValidationError::new(format!(
                            "switch node {:?} queue {queue_index} PFC priority {priority} requires XON < XOFF <= capacity, got {xon} < {xoff} <= {}",
                            owner.id, capacity
                        )));
                    }
                    if occupancy > capacity {
                        return Err(ValidationError::new(format!(
                            "switch node {:?} queue {queue_index} PFC priority {priority} occupancy {occupancy} exceeds capacity {}",
                            owner.id, capacity
                        )));
                    }
                    if ingress.pause_asserted[priority] && occupancy <= xon {
                        return Err(ValidationError::new(format!(
                            "switch node {:?} queue {queue_index} PFC priority {priority} is asserted at occupancy {occupancy}, which is at or below XON {xon}",
                            owner.id
                        )));
                    }
                    if !ingress.pause_asserted[priority] && occupancy >= xoff {
                        return Err(ValidationError::new(format!(
                            "switch node {:?} queue {queue_index} PFC priority {priority} is unasserted at occupancy {occupancy}, at or above XOFF {xoff}",
                            owner.id
                        )));
                    }
                    let available = u128::from(capacity - xoff);
                    let required_headroom = pfc_required_headroom_bytes(maximum_frame, line_bytes)
                        .map_err(ValidationError::new)?;
                    if available < required_headroom {
                        return Err(ValidationError::new(format!(
                            "switch node {:?} queue {queue_index} PFC priority {priority} has {available} bytes of headroom, below derived requirement {required_headroom}",
                            owner.id
                        )));
                    }
                }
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
            for priority in 0..8 {
                let unexpected = pfc.paused_by_controller[priority]
                    .iter()
                    .find(|controller| {
                        !expected.is_some_and(|sets| sets[priority].contains(controller))
                    });
                if let Some(controller) = unexpected {
                    return Err(ValidationError::new(format!(
                        "switch node {:?} queue {queue_index} PFC priority {priority} has pause state for undeclared controller {:?}",
                        owner.id, controller
                    )));
                }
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
            for (route, priorities) in [
                (&flow.route, data),
                (&flow.reverse_route, data | (1 << flow.feedback_priority)),
            ] {
                for link in route {
                    if let Some(masks) = missing_tags.get_mut(link) {
                        let class = (flow.id.0 % masks.len() as u64) as usize;
                        if priorities & !masks[class] != 0 {
                            masks[class] = 0;
                        }
                    }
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
        for priority in 0..8 {
            if let Some(controller) = pfc.paused_by_controller[priority]
                .iter()
                .find(|controller| {
                    !expected.is_some_and(|sets| sets[priority].contains(controller))
                })
            {
                return Err(ValidationError::new(format!(
                    "host node {:?} PFC priority {priority} has pause state for undeclared controller {:?}",
                    owner.id, controller
                )));
            }
        }
        let parked = expected_pause_parked(image, state, pfc);
        if pfc.pause_parked != parked {
            return Err(ValidationError::new(format!(
                "host node {:?} PFC parked list {:?} differs from its paused, parked, restartable queue pairs {:?}",
                owner.id, pfc.pause_parked, parked
            )));
        }
    }

    validate_pfc_deadlock_scope(image, &controlled_priorities)?;

    for packet in image
        .initial_packets
        .iter()
        .filter(|packet| matches!(packet.kind, PacketKind::Pfc(_)))
    {
        if !matches!(
            flow_index.pfc_arrival_origins.get(&packet.id),
            Some(Some(_))
        ) {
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
                    if !pfc.has_credit()
                        || pfc
                            .paused_by_controller
                            .iter()
                            .any(|controllers| !controllers.is_empty())
                    {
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
            let mut total_credit_packets: u128 = 0;
            let mut total_credit_bytes: u128 = 0;
            for ingress in &credit.ingresses {
                let controlled = link(image, ingress.controlled_link).ok_or_else(|| {
                    ValidationError::new(format!(
                        "switch node {:?} queue {queue_index} credit ingress references unknown controlled link {:?}",
                        owner.id, ingress.controlled_link
                    ))
                })?;
                if physical_location(image, controlled.target) != physical_location(image, owner.id)
                {
                    return Err(ValidationError::new(format!(
                        "switch node {:?} queue {queue_index} credit ingress controls link {:?}, which terminates at a different physical switch",
                        owner.id, controlled.id
                    )));
                }
                if !controller_monitors.insert((controlled.id, owner.id)) {
                    return Err(ValidationError::new(format!(
                        "duplicate credit ingress tracker at {:?} for controlled link {:?}",
                        owner.id, controlled.id
                    )));
                }
                if ingress.unit_bytes == 0 || ingress.coalesce_units == 0 {
                    return Err(ValidationError::new(format!(
                        "switch node {:?} queue {queue_index} credit ingress for link {:?} requires positive unit_bytes and coalesce_units",
                        owner.id, controlled.id
                    )));
                }
                let controlled_owner = node(image, controlled.source)
                    .expect("link validation established the controlled-link source");
                let upstream_egress = match controlled_owner.kind {
                    NodeKind::Switch => image.switch_states[controlled_owner.state_slot as usize]
                        .queues
                        .iter()
                        .find(|queue| queue.egress_link == Some(controlled.id))
                        .and_then(|queue| queue.credit_state())
                        .and_then(|credit| credit.egress),
                    NodeKind::Host => {
                        let host = &image.host_states[controlled_owner.state_slot as usize];
                        (host.egress_link == controlled.id)
                            .then(|| {
                                host.pfc
                                    .as_deref()
                                    .and_then(|pfc| pfc.credit.as_deref().copied())
                            })
                            .flatten()
                    }
                }
                .ok_or_else(|| {
                    ValidationError::new(format!(
                        "credited link {:?} upstream LP {:?} must own egress credit state for that link",
                        controlled.id, controlled.source
                    ))
                })?;
                if upstream_egress.initial_credits == 0
                    || upstream_egress.unit_bytes != ingress.unit_bytes
                    || upstream_egress.available_credits > upstream_egress.initial_credits
                {
                    return Err(ValidationError::new(format!(
                        "credited link {:?} upstream credit state {:?} is inconsistent with downstream ingress unit_bytes {}",
                        controlled.id, upstream_egress, ingress.unit_bytes
                    )));
                }
                if ingress.coalesce_units > upstream_egress.initial_credits {
                    return Err(ValidationError::new(format!(
                        "switch node {:?} queue {queue_index} credit coalesce_units {} exceeds initial_credits {} for link {:?}",
                        owner.id,
                        ingress.coalesce_units,
                        upstream_egress.initial_credits,
                        controlled.id
                    )));
                }
                egresses.insert(controlled.id, upstream_egress);

                let channel_index = ingress.control_channel_index as usize;
                let channel = image.channels.get(channel_index).ok_or_else(|| {
                    ValidationError::new(format!(
                        "switch node {:?} queue {queue_index} credit ingress references unknown control channel {channel_index}",
                        owner.id
                    ))
                })?;
                if !control_lanes.insert(channel_index) {
                    return Err(ValidationError::new(format!(
                        "credit control channel {channel_index} is referenced by more than one ingress tracker"
                    )));
                }
                let reverse = link(image, channel.link).ok_or_else(|| {
                    ValidationError::new(format!(
                        "credit control channel {channel_index} references unknown reverse link {:?}",
                        channel.link
                    ))
                })?;
                if channel.event_kind != EventKind::RemoteArrival
                    || channel.source != owner.id
                    || channel.target != controlled.source
                {
                    return Err(ValidationError::new(format!(
                        "credit control channel {channel_index} must be RemoteArrival from downstream LP {:?} to controlled-link owner {:?}",
                        owner.id, controlled.source
                    )));
                }
                if physical_location(image, reverse.source) != physical_location(image, owner.id)
                    || physical_location(image, reverse.target)
                        != physical_location(image, controlled.source)
                {
                    return Err(ValidationError::new(format!(
                        "credit control channel {channel_index} reverse link {:?} does not connect downstream and upstream physical endpoints",
                        reverse.id
                    )));
                }
                let reverse_delay = reverse
                    .delay_ns(crate::CREDIT_RETURN_FRAME_BYTES)
                    .map_err(|error| {
                        ValidationError::new(format!(
                            "credit control channel {channel_index} {}-byte delay overflows: {error}",
                            crate::CREDIT_RETURN_FRAME_BYTES
                        ))
                    })?;
                if channel.min_delay_ns != reverse_delay {
                    return Err(ValidationError::new(format!(
                        "credit control channel {channel_index} min_delay_ns {} must equal exact {}-byte reverse-link delay {reverse_delay}",
                        channel.min_delay_ns,
                        crate::CREDIT_RETURN_FRAME_BYTES
                    )));
                }
                ingresses.insert((owner.id, controlled.source, controlled.id), ingress);

                let mut derived_occupancy = 0_u64;
                for payload in &queue.queue {
                    let packet = packet(image, *payload)
                        .expect("owned-state validation established queue payloads");
                    if packet_incoming_link_at(image, packet, owner.id)
                        == Some(ingress.controlled_link)
                    {
                        derived_occupancy = derived_occupancy
                            .checked_add(ingress.packet_units(packet.size_bytes))
                            .ok_or_else(|| {
                                ValidationError::new(format!(
                                    "switch node {:?} queue {queue_index} credit occupancy overflows",
                                    owner.id
                                ))
                            })?;
                    }
                }
                if ingress.occupancy_units != derived_occupancy {
                    return Err(ValidationError::new(format!(
                        "switch node {:?} queue {queue_index} credit occupancy {} does not equal derived waiting units {derived_occupancy} for link {:?}",
                        owner.id, ingress.occupancy_units, controlled.id
                    )));
                }
                if ingress.pending_return_units >= ingress.coalesce_units {
                    return Err(ValidationError::new(format!(
                        "switch node {:?} queue {queue_index} credit pending_return_units {} must be below coalesce_units {} for link {:?}",
                        owner.id,
                        ingress.pending_return_units,
                        ingress.coalesce_units,
                        controlled.id
                    )));
                }
                if ingress.occupancy_units == 0 && ingress.pending_return_units != 0 {
                    return Err(ValidationError::new(format!(
                        "switch node {:?} queue {queue_index} holds {} unreturned credit units for empty link {:?}",
                        owner.id, ingress.pending_return_units, controlled.id
                    )));
                }

                total_credit_packets = total_credit_packets
                    .saturating_add(u128::from(upstream_egress.initial_credits));
                total_credit_bytes = total_credit_bytes.saturating_add(
                    u128::from(upstream_egress.initial_credits)
                        .saturating_mul(u128::from(upstream_egress.unit_bytes)),
                );
            }
            if !credit.ingresses.is_empty() {
                match queue.drop_mark {
                    crate::DropMarkPolicy::TailDrop => {
                        if queue.queue_capacity_packets != 0
                            && u128::from(queue.queue_capacity_packets) < total_credit_packets
                        {
                            return Err(ValidationError::new(format!(
                                "switch node {:?} queue {queue_index} capacity {} packets is below sum of credited input pools ({total_credit_packets} units); credited switch queues must be lossless",
                                owner.id, queue.queue_capacity_packets
                            )));
                        }
                    }
                    crate::DropMarkPolicy::EcnRamp(policy) => {
                        if u128::from(policy.capacity_bytes) < total_credit_bytes {
                            return Err(ValidationError::new(format!(
                                "switch node {:?} queue {queue_index} ECN byte capacity {} is below sum of credited input pools ({total_credit_bytes} bytes); credited switch queues must be lossless",
                                owner.id, policy.capacity_bytes
                            )));
                        }
                    }
                }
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
                let Some(credit) = pfc.credit.as_deref().copied() else {
                    continue;
                };
                if !egresses.contains_key(&state.egress_link) {
                    return Err(ValidationError::new(format!(
                        "host node {:?} owns credit state for egress link {:?}, which has no downstream credit ingress tracker",
                        owner.id, state.egress_link
                    )));
                }
                if credit.initial_credits == 0
                    || credit.unit_bytes == 0
                    || credit.available_credits > credit.initial_credits
                {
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
                        if egress.initial_credits == 0
                            || egress.unit_bytes == 0
                            || egress.available_credits > egress.initial_credits
                        {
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
            ) {
                reverse_route_flows.insert(generator.flow);
            }
        }
        for receiver in &host.tcp_receivers {
            reverse_route_flows.insert(receiver.flow);
        }
        for receiver in &host.dcqcn_receivers {
            reverse_route_flows.insert(receiver.flow);
        }
        for receiver in host.roce_receivers.iter().flat_map(|rows| rows.iter()) {
            reverse_route_flows.insert(receiver.flow);
        }
    }
    for flow in &image.flows {
        let check_route = |route: &[LinkId]| -> Result<(), ValidationError> {
            for pair in route.windows(2) {
                let downstream = link(image, pair[1])
                    .expect("flow validation established route links")
                    .source;
                if (egresses.contains_key(&pair[0])
                    || credited_downstream_nodes.contains(&downstream))
                    && !controller_monitors.contains(&(pair[0], downstream))
                {
                    return Err(ValidationError::new(format!(
                        "flow {:?} crosses link {:?} into switch LP {downstream:?} without a matching credit ingress tracker",
                        flow.id, pair[0]
                    )));
                }
            }
            Ok(())
        };
        check_route(&flow.route)?;
        if reverse_route_flows.contains(&flow.id) {
            check_route(&flow.reverse_route)?;
        }
    }

    // Admission refusal 1: initial credits must be at least the largest reachable packet's units.
    let credited_links: BTreeSet<LinkId> = egresses.keys().copied().collect();
    let frame_bounds = derived_pfc_max_frame_bytes(image, flow_index, &credited_links)?;
    for (&controlled_link, &egress) in &egresses {
        let max_frame_bytes = frame_bounds
            .get(&controlled_link)
            .into_iter()
            .flatten()
            .copied()
            .max()
            .unwrap_or(0);
        let max_units = egress.packet_units(max_frame_bytes);
        if egress.initial_credits < max_units {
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
        if !matches!(
            flow_index.pfc_arrival_origins.get(&packet.id),
            Some(Some(_))
        ) {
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
    let mut edges = BTreeMap::<LinkId, BTreeSet<LinkId>>::new();
    let mut indegree = BTreeMap::<LinkId, usize>::new();
    for &vertex in credited {
        edges.entry(vertex).or_default();
        indegree.entry(vertex).or_default();
    }
    for flow in &image.flows {
        for route in [&flow.route, &flow.reverse_route] {
            for pair in route.windows(2) {
                let from = pair[0];
                let to = pair[1];
                if credited.contains(&from)
                    && credited.contains(&to)
                    && edges.entry(from).or_default().insert(to)
                {
                    *indegree.entry(to).or_default() += 1;
                }
            }
        }
    }
    let mut ready = indegree
        .iter()
        .filter_map(|(vertex, degree)| (*degree == 0).then_some(*vertex))
        .collect::<BTreeSet<_>>();
    let mut visited = 0_usize;
    while let Some(vertex) = ready.pop_first() {
        visited += 1;
        for target in edges.get(&vertex).into_iter().flatten() {
            let degree = indegree
                .get_mut(target)
                .expect("credit CDG contains every edge target");
            *degree -= 1;
            if *degree == 0 {
                ready.insert(*target);
            }
        }
    }
    if visited != indegree.len() {
        let cycle = indegree
            .iter()
            .filter_map(|(vertex, degree)| (*degree != 0).then_some(*vertex))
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
        *entry = entry
            .checked_add(u128::from(ingress.occupancy_units))
            .and_then(|v| v.checked_add(u128::from(ingress.pending_return_units)))
            .ok_or_else(|| {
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
        let total = avail
            .checked_add(data_in_flight)
            .and_then(|v| v.checked_add(downstream))
            .and_then(|v| v.checked_add(returns_in_flight))
            .ok_or_else(|| {
                ValidationError::new(format!(
                    "credit conservation sum overflows u128 for link {controlled_link:?}"
                ))
            })?;
        if total != u128::from(egress.initial_credits) {
            return Err(ValidationError::new(format!(
                "credited link {controlled_link:?} violates credit conservation: available ({avail}) + in_flight_data ({data_in_flight}) + downstream_occupied_and_pending ({downstream}) + in_flight_returns ({returns_in_flight}) = {total} != initial_credits ({})",
                egress.initial_credits
            )));
        }
    }
    Ok(())
}

/// Whether `priority` (or next packet under credit flow control) is blocked at host `owner`'s egress.
fn host_roce_pacer_blocked(
    image: &SimulationImage,
    owner: NodeId,
    priority: u8,
    roce: crate::RoceGenerator,
) -> bool {
    node(image, owner)
        .filter(|descriptor| descriptor.kind == NodeKind::Host)
        .and_then(|descriptor| {
            image.host_states[descriptor.state_slot as usize]
                .pfc
                .as_deref()
        })
        .is_some_and(|pfc| {
            if let Some(credit) = pfc.credit.as_deref().copied() {
                credit.available_credits
                    < credit.packet_units(crate::roce::packet_size(&roce, roce.next_psn))
            } else {
                pfc.is_paused(usize::from(priority))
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
    for (position, generator) in state.generators.iter().enumerate() {
        let FlowGeneratorKind::Roce(roce) = generator.kind else {
            continue;
        };
        // A collective stage not yet released has never ticked, so no pause parked it.
        if state.stage(position).is_some_and(|stage| !stage.activated) {
            continue;
        }
        let Some(flow) = flow(image, generator.flow) else {
            continue;
        };
        let class = usize::from(flow.priority);
        let blocked = if let Some(credit) = pfc.credit.as_deref().copied() {
            roce.next_psn < roce.pacer.total_bytes
                && credit.available_credits
                    < credit.packet_units(crate::roce::packet_size(&roce, roce.next_psn))
        } else {
            pfc.is_paused(class)
        };
        if blocked
            && !roce.pacer_armed
            && !roce.window_parked
            && generator.next_emission.status != GeneratorStatus::Stopped
            && roce.next_psn < roce.pacer.total_bytes
            && roce.snd_una < roce.pacer.total_bytes
        {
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

/// Before its prerequisites release a RoCE stage, the pair has sent and acknowledged nothing,
/// earned no credit and received no feedback. Its parked pacer holds the pacing token with zero
/// time anchors. The controller stays pristine until the first feedback. The caller has already
/// excluded pending events carrying the token.
fn validate_unreleased_roce_stage(
    generator: StagedGenerator<'_>,
    roce: crate::RoceGenerator,
) -> Result<(), &'static str> {
    let pristine_controller = crate::DcqcnController::pristine(roce.controller.config);
    if generator.packets_emitted != 0
        || generator.bytes_emitted != 0
        || generator.feedback.arrivals != 0
        || roce.next_psn != 0
        || roce.snd_una != 0
        || roce.rto_deadline_ns != 0
        || roce.pacer.credit_quanta != 0
        || roce.pacer_armed
        || roce.window_parked
        || generator.next_emission.status != GeneratorStatus::Blocked
        || generator.next_emission.departure_time_ns != 0
        || roce.pacer.first_pacing_time_ns != 0
        || roce.controller != pristine_controller
    {
        return Err("collective stage is dependency-blocked after its sending state changed");
    }
    Ok(())
}

/// Range checks of a Mellanox-form controller held in an image: `DcqcnController::
/// validate_state`, and both rates within `[dcqcn_rate_floor_bps(minimum), maximum]`, the range
/// the controller's transitions keep.
fn validate_dcqcn_controller_state(controller: crate::DcqcnController) -> Result<(), &'static str> {
    controller.validate_state()?;
    let floor = crate::dcqcn::dcqcn_rate_floor_bps(controller.config.minimum_rate_bps);
    let maximum = controller.config.maximum_rate_bps;
    if !(floor..=maximum).contains(&controller.current_rate_bps)
        || !(floor..=maximum).contains(&controller.target_rate_bps)
    {
        return Err("has a DCQCN rate outside the controller's reachable range");
    }
    Ok(())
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
    // An unreleased stage has zero anchors and no pending event. Release arms its pacer.
    let unreleased = generator.stage.is_some_and(|stage| !stage.activated);
    let controller = roce.controller;
    // Check the mode first so an invalid fixed-rate pair gets a specific diagnostic. Its controller
    // must remain at the configured rate and its window cannot vary.
    if roce.congestion_control == crate::RoceCongestionControl::None {
        if controller != crate::DcqcnController::fixed_rate(controller.config.initial_rate_bps) {
            return Err(invalid(
                "without congestion control holds a controller that is not the inert fixed-rate controller",
            ));
        }
        if roce.variable_window {
            return Err(invalid("without congestion control has a variable window"));
        }
    }
    controller
        .config
        .validate()
        .map_err(|error| invalid(&format!("has an invalid DCQCN configuration: {error}")))?;
    validate_dcqcn_controller_state(controller).map_err(invalid)?;
    let pacer = roce.pacer;
    if pacer.pacing_interval_ns == 0 || pacer.mtu_bytes == 0 || pacer.total_bytes == 0 {
        return Err(invalid("needs a positive pacing interval, MTU and total"));
    }
    // An ACK echoes its packet's size in 32 bits.
    if pacer.mtu_bytes > u64::from(u32::MAX) {
        return Err(invalid("needs an MTU of at most 4294967295 bytes"));
    }
    // Go-back-N ordering: acknowledged <= next to send <= high-water mark <= total, each a
    // packet boundary, so every packet is a pure function of its PSN.
    remaining_generator_packets(generator)?;
    let high_water = generator.bytes_emitted;
    let ordered = roce.snd_una <= roce.next_psn
        && roce.next_psn <= high_water
        && high_water <= pacer.total_bytes;
    let on_boundaries = [roce.snd_una, roce.next_psn, high_water]
        .into_iter()
        .all(|psn| roce_boundary(psn, pacer.mtu_bytes, pacer.total_bytes));
    if !ordered || !on_boundaries {
        return Err(invalid(&format!(
            "sequence state is inconsistent: snd_una {}, next_psn {}, bytes_emitted {high_water}, total {}",
            roce.snd_una, roce.next_psn, pacer.total_bytes
        )));
    }
    let outstanding = high_water - roce.snd_una;
    if generator.feedback.outstanding_bytes != outstanding
        || generator.feedback.unacknowledged_bytes != outstanding
    {
        return Err(invalid(
            "feedback mirrors disagree with its outstanding bytes",
        ));
    }
    let complete = roce.snd_una == pacer.total_bytes;
    let status = generator.next_emission.status;
    if (status == GeneratorStatus::Finished) != complete {
        return Err(invalid(&format!(
            "status {status:?} disagrees with completion (snd_una {} of {})",
            roce.snd_una, pacer.total_bytes
        )));
    }
    // A variable window needs a configured size. A pair parked by its window is blocked with
    // packets left to send and bytes in flight. The floor in `departure_time_ns` is the blocked
    // tick or the tick after a send that closed the window. Both lie on the pacing grid. Feedback
    // at or before the floor keeps the pair parked only if the window still binds, so `next_psn >
    // snd_una` throughout the park.
    if roce.variable_window && roce.window_bytes == 0 {
        return Err(invalid("has a variable window without a window"));
    }
    if roce.window_parked
        && (roce.window_bytes == 0
            || roce.pacer_armed
            || status != GeneratorStatus::Blocked
            || roce.next_psn >= pacer.total_bytes
            || roce.next_psn <= roce.snd_una)
    {
        return Err(invalid(
            "is window-parked without a window, a parked Blocked pacer, or bytes in flight",
        ));
    }
    // Token: a zero-byte pacing token of this flow, the generator's scheduled payload. The
    // controller owns no token and no event.
    let resident = packet(image, roce.pacing_timer_payload)
        .ok_or_else(|| invalid("names a missing timer token"))?;
    if resident.flow != flow.id
        || resident.kind != PacketKind::RocePacingTimer
        || resident.size_bytes != 0
        || resident.ecn_marked
    {
        return Err(invalid("timer token is inconsistent"));
    }
    if generator.next_emission.payload != roce.pacing_timer_payload {
        return Err(invalid("pacing token is not its scheduled payload"));
    }
    // Pacer: armed iff exactly one pending tick carries the pacing token at the scheduled
    // departure, on the grid; its status predicts that tick.
    let departure = generator.next_emission.departure_time_ns;
    let ticks_at_departure = pacing_counts
        .get(&(owner, roce.pacing_timer_payload, departure))
        .copied()
        .unwrap_or(0);
    let on_grid = departure >= pacer.first_pacing_time_ns
        && (departure - pacer.first_pacing_time_ns).is_multiple_of(pacer.pacing_interval_ns);
    if roce.pacer_armed {
        if ticks_at_departure != 1 || !on_grid {
            return Err(invalid("armed pacer has no pending on-grid tick"));
        }
        if !matches!(
            status,
            GeneratorStatus::Scheduled | GeneratorStatus::Blocked | GeneratorStatus::Finished
        ) {
            return Err(invalid("armed pacer has a stopped status"));
        }
        if roce.next_psn < pacer.total_bytes && !complete {
            let size = pacer.mtu_bytes.min(pacer.total_bytes - roce.next_psn);
            let credit = pacer
                .credit_quanta
                .checked_add(
                    u128::from(controller.current_rate_bps) * u128::from(pacer.pacing_interval_ns),
                )
                .ok_or_else(|| invalid("pacing credit exceeds u128"))?;
            let cost = u128::from(size) * 8 * 1_000_000_000;
            let expected = if credit >= cost && !crate::roce::window_bound(&roce) {
                GeneratorStatus::Scheduled
            } else {
                GeneratorStatus::Blocked
            };
            if status != expected {
                return Err(invalid("pacer status disagrees with its next-tick credit"));
            }
        }
    } else {
        // A parked pacer (pause-parked, waiting for feedback, or a gated stage) owns no tick at
        // any time: a stray one would run against a pacer that scheduled nothing.
        if pending_ticks_with_payload(pacing_counts, owner, roce.pacing_timer_payload) != 0 {
            return Err(invalid("parked pacer owns a pending tick"));
        }
        if status == GeneratorStatus::Scheduled {
            return Err(invalid("parked pacer is Scheduled"));
        }
        // A window-parked pacer's `departure_time_ns` is its floor, which
        // always lies on its pacing grid (a blocked tick's instant or a closing send's next tick).
        if roce.window_parked && !on_grid {
            return Err(invalid(
                "window-parked pacer floor is not on its pacing grid",
            ));
        }
        // After release, only a closed window, a PFC pause or insufficient link credits
        // can leave a pacer parked with packets to send. Before release it has yet to tick.
        if status == GeneratorStatus::Blocked
            && roce.next_psn < pacer.total_bytes
            && !unreleased
            && !roce.window_parked
            && !host_roce_pacer_blocked(image, owner, flow.priority, roce)
        {
            return Err(invalid("parked pacer has packets left to send"));
        }
    }
    if status == GeneratorStatus::Stopped && departure <= image.stop_time_ns {
        return Err(invalid("is Stopped at or before the stop time"));
    }
    // Credit capacity: every remaining tick at the maximum rate stays within u128 (checked
    // arithmetic: exact, and no heap allocation per queue pair).
    let ticks = remaining_roce_ticks(image, flow_index, generator, roce)?;
    u128::from(controller.config.maximum_rate_bps)
        .checked_mul(u128::from(pacer.pacing_interval_ns))
        .and_then(|tick| tick.checked_mul(u128::from(ticks)))
        .and_then(|credit| credit.checked_add(pacer.credit_quanta))
        .ok_or_else(|| invalid("pacing credit can exceed u128 before stop"))?;
    // Retransmission timeout: armed iff data is outstanding and the timeout is on; exactly one
    // pending timeout event carries the pacing token, at the deadline.
    let timer_events =
        flow_index.retransmission_timeout_events_with_payload(owner, roce.pacing_timer_payload);
    if roce.rto_ns == 0 || outstanding == 0 {
        if timer_events != 0 || roce.rto_deadline_ns != 0 {
            return Err(invalid("owns a retransmission timer while none is armed"));
        }
    } else if timer_events != 1
        || flow_index.retransmission_timeout_events(
            owner,
            roce.pacing_timer_payload,
            roce.rto_deadline_ns,
        ) != 1
    {
        return Err(invalid(
            "armed retransmission timer has no single pending event",
        ));
    }
    if unreleased {
        validate_unreleased_roce_stage(generator, roce).map_err(invalid)?;
    }
    if flow.reverse_route.is_empty() {
        return Err(invalid("requires a reverse feedback route"));
    }
    let receiver =
        roce_receiver(image, flow).ok_or_else(|| invalid("has no receiver at its target"))?;
    if receiver.total_bytes != pacer.total_bytes
        || receiver.ack_size_bytes == 0
        || receiver.ack_every_packets == 0
        || receiver.packets_since_ack >= receiver.ack_every_packets
        || !receiver.duplicate_ack && roce.rto_ns != 0
        || !roce_boundary(receiver.expected_psn, pacer.mtu_bytes, pacer.total_bytes)
        || receiver.expected_psn < roce.snd_una
        || receiver.expected_psn > high_water
        || receiver
            .last_nack
            .is_some_and(|mark| mark.expected_psn > receiver.expected_psn)
    {
        return Err(invalid("receiver state disagrees with its sender"));
    }
    if !crate::roce::can_reach_acks(&roce, receiver.ack_every_packets) {
        return Err(invalid(
            "cannot guarantee ACK progress with retransmit_timeout_ns = 0: increase window_bytes or reduce ack_every_packets",
        ));
    }
    Ok(())
}

/// Every resident RoCE packet belongs to a queue pair and matches its PSN arithmetic.
fn validate_roce_packets(image: &SimulationImage) -> Result<(), ValidationError> {
    for packet in &image.initial_packets {
        let (psn, ack) = match packet.kind {
            PacketKind::RoceData(header) => (Some(header.psn), None),
            PacketKind::RoceAck(header) | PacketKind::RoceNack(header) => {
                (None, Some(header.acknowledgment))
            }
            PacketKind::RocePacingTimer => (None, None),
            _ => continue,
        };
        let invalid = || {
            ValidationError::new(format!(
                "RoCE packet {:?} of flow {:?} is inconsistent with its queue pair",
                packet.id, packet.flow
            ))
        };
        let flow = flow(image, packet.flow).ok_or_else(invalid)?;
        let source = node(image, flow.source).ok_or_else(invalid)?;
        let (generator, roce) = image
            .host_states
            .get(source.state_slot as usize)
            .and_then(|state| ascending_generator(state, flow.id))
            .and_then(|generator| match generator.kind {
                FlowGeneratorKind::Roce(roce) => Some((generator, roce)),
                _ => None,
            })
            .ok_or_else(invalid)?;
        let pacer = roce.pacer;
        if let Some(psn) = psn {
            if !roce_boundary(psn, pacer.mtu_bytes, pacer.total_bytes)
                || psn >= generator.bytes_emitted
                || packet.size_bytes != pacer.mtu_bytes.min(pacer.total_bytes - psn)
            {
                return Err(invalid());
            }
        }
        if let Some(ack) = ack {
            let receiver = roce_receiver(image, flow).ok_or_else(invalid)?;
            if packet.size_bytes != receiver.ack_size_bytes {
                return Err(ValidationError::new(format!(
                    "RoCE reply {:?} of flow {:?} has size {}, expected receiver ack_size_bytes {}",
                    packet.id, packet.flow, packet.size_bytes, receiver.ack_size_bytes
                )));
            }
            if !roce_boundary(ack, pacer.mtu_bytes, pacer.total_bytes)
                || ack > receiver.expected_psn
            {
                return Err(invalid());
            }
        }
    }
    Ok(())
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
        for link in &flow.route {
            forward[link.0 as usize] = true;
        }
        // Generic feedback follows the reverse route but uses the data class.
        // Ordinary out-of-band control arrivals never enter the scheduler.
        let generic_from = flow_index
            .packets_for_flow(image, flow.id)
            .filter(|p| p.kind == PacketKind::Feedback)
            .map(|p| flow_index.position(image, p.id).first_selection)
            .min()
            .unwrap_or(usize::MAX);
        // Route validation establishes that all hops after the host are switch LPs.
        for (hop, &link) in flow.reverse_route.iter().enumerate().skip(1) {
            let source = image.links[link.0 as usize].source;
            let slot = image.nodes[source.0 as usize].state_slot;
            let Some(queue) = image.switch_states[slot as usize].queues.first() else {
                continue;
            };
            if queue.egress_link != Some(link)
                || queue.pfc_state().is_none()
                || !matches!(queue.scheduler, SchedulerKind::StaticPriority { .. })
            {
                continue;
            }
            let serving_data = queue
                .in_service
                .and_then(|id| packet(image, id))
                .is_some_and(|p| {
                    p.flow == flow.id && flow.packet_priority(p.kind) == flow.priority
                });
            if forward[link.0 as usize] || hop >= generic_from || serving_data {
                return Err(ValidationError::new(format!(
                    "flow {:?} has ambiguous SP PFC priority on reverse egress {link:?} (data {}, feedback {})",
                    flow.id, flow.priority, flow.feedback_priority
                )));
            }
        }
        for link in &flow.route {
            forward[link.0 as usize] = false;
        }
    }
    Ok(())
}

fn validate_pfc_deadlock_scope(
    image: &SimulationImage,
    controlled: &BTreeSet<(LinkId, u8)>,
) -> Result<(), ValidationError> {
    let mut edges = BTreeMap::<(LinkId, u8), BTreeSet<(LinkId, u8)>>::new();
    let mut indegree = BTreeMap::<(LinkId, u8), usize>::new();
    for vertex in controlled {
        edges.entry(*vertex).or_default();
        indegree.entry(*vertex).or_default();
    }
    for flow in &image.flows {
        // Data holds the flow's class along its route; receiver feedback holds the feedback class
        // along the reverse route.
        for (route, priority) in [
            (&flow.route, flow.priority),
            (&flow.reverse_route, flow.feedback_priority),
        ] {
            for pair in route.windows(2) {
                let from = (pair[0], priority);
                let to = (pair[1], priority);
                if controlled.contains(&from)
                    && controlled.contains(&to)
                    && edges.entry(from).or_default().insert(to)
                {
                    *indegree.entry(to).or_default() += 1;
                }
            }
        }
    }
    let mut ready = indegree
        .iter()
        .filter_map(|(vertex, degree)| (*degree == 0).then_some(*vertex))
        .collect::<BTreeSet<_>>();
    let mut visited = 0_usize;
    while let Some(vertex) = ready.pop_first() {
        visited += 1;
        for target in edges.get(&vertex).into_iter().flatten() {
            let degree = indegree
                .get_mut(target)
                .expect("PFC graph contains every edge target");
            *degree -= 1;
            if *degree == 0 {
                ready.insert(*target);
            }
        }
    }
    if visited != indegree.len() {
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
                let (upstream_queue_index, upstream_paused_sets) = match upstream.kind {
                    NodeKind::Switch => image.switch_states[upstream.state_slot as usize]
                        .queues
                        .iter()
                        .enumerate()
                        .find_map(|(queue_index, queue)| {
                            (queue.egress_link == Some(controlled.id))
                                .then_some((queue_index, queue.pfc_state()))
                        })
                        .and_then(|(queue_index, pfc)| {
                            pfc.map(|pfc| (queue_index, &pfc.paused_by_controller))
                        }),
                    // A host's egress is its queue 0.
                    NodeKind::Host => image.host_states[upstream.state_slot as usize]
                        .pfc_state()
                        .map(|pfc| (0, &pfc.paused_by_controller)),
                }
                .expect("PFC structural validation established upstream controller state");

                for priority in 0..8 {
                    if ingress.xoff_threshold_bytes[priority] == 0 {
                        continue;
                    }
                    let upstream_paused = upstream_paused_sets
                        .get(priority)
                        .is_some_and(|controllers| controllers.contains(&controller.id));
                    let asserted = ingress.pause_asserted[priority];
                    let pending = actions
                        .get(&(ingress.control_channel_index, priority as u8))
                        .map_or(&[][..], Vec::as_slice);
                    let reconciled = pending.last().copied().unwrap_or(upstream_paused);
                    if reconciled != asserted {
                        let pending = pending
                            .iter()
                            .map(|pause| if *pause { "pause" } else { "resume" })
                            .collect::<Vec<_>>();
                        return Err(ValidationError::new(format!(
                            "switch node {:?} queue {upstream_queue_index} PFC causal pause-state mismatch for controlled link {:?} priority {priority} and controller {:?} queue {controller_queue_index}: upstream paused={upstream_paused}, controller asserted={asserted}, in-flight actions={pending:?}",
                            upstream.id, controlled.id, controller.id
                        )));
                    }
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

fn validate_generators(
    image: &SimulationImage,
    flow_index: &FlowIndex,
) -> Result<(), ValidationError> {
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
        let mut previous_dcqcn_receiver = None;
        for receiver in &state.dcqcn_receivers {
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
                if tcp.highest_ack > tcp.next_sequence
                    || tcp.bytes_in_flight != tcp.next_sequence - tcp.highest_ack
                    || generator.feedback.outstanding_bytes != tcp.bytes_in_flight
                    || generator.feedback.unacknowledged_bytes != tcp.bytes_in_flight
                {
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
                        validate_unreleased_tcp_stage(flow.id, generator, tcp)?;
                    }
                    GeneratorStatus::Blocked => {
                        validate_blocked_tcp_timer(image, flow_index, owner.id, flow.id, tcp)?;
                        let timer = tcp
                            .active_timer
                            .expect("blocked timer validation established an active timer");
                        // A QP owns its permanent token. Its validator requires
                        // any timeout using that token to be its one armed RTO.
                        let active_packet = packet(image, timer.attempt);
                        if let Some(token) = active_packet
                            .filter(|packet| packet.kind == PacketKind::RocePacingTimer)
                        {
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
                if rate.pacing_interval_ns == 0
                    || rate.packet_size_bytes == 0
                    || rate.total_bytes == 0
                    || rate.rate_numerator_bits_per_second == 0
                    || rate.rate_denominator == 0
                {
                    return Err(ValidationError::new(format!(
                        "flow {:?} rate source requires positive pacing interval, packet size, total bytes, and rational rate",
                        flow.id
                    )));
                }
                if gcd_u64(rate.rate_numerator_bits_per_second, rate.rate_denominator) != 1 {
                    return Err(ValidationError::new(format!(
                        "flow {:?} rate source rational {}/{} is not canonical",
                        flow.id, rate.rate_numerator_bits_per_second, rate.rate_denominator
                    )));
                }
                if generator.bytes_emitted > rate.total_bytes {
                    return Err(ValidationError::new(format!(
                        "flow {:?} rate source emitted bytes {} exceed total bytes {}",
                        flow.id, generator.bytes_emitted, rate.total_bytes
                    )));
                }
                let scale = u128::from(rate.rate_denominator)
                    .checked_mul(1_000_000_000)
                    .ok_or_else(|| {
                        ValidationError::new(format!(
                            "flow {:?} rate source credit scale exceeds u128",
                            flow.id
                        ))
                    })?;
                let tick_credit = u128::from(rate.rate_numerator_bits_per_second)
                    .checked_mul(u128::from(rate.pacing_interval_ns))
                    .ok_or_else(|| {
                        ValidationError::new(format!(
                            "flow {:?} rate source tick credit exceeds u128",
                            flow.id
                        ))
                    })?;
                let full_packet_cost = u128::from(rate.packet_size_bytes)
                    .checked_mul(8)
                    .and_then(|bits| bits.checked_mul(scale))
                    .ok_or_else(|| {
                        ValidationError::new(format!(
                            "flow {:?} rate source packet credit cost exceeds u128",
                            flow.id
                        ))
                    })?;
                if tick_credit > full_packet_cost {
                    return Err(ValidationError::new(format!(
                        "flow {:?} rate source adds {tick_credit} credit quanta per tick, exceeding one full-packet cost {full_packet_cost}",
                        flow.id
                    )));
                }
                if full_packet_cost
                    .saturating_sub(1)
                    .checked_add(tick_credit)
                    .is_none()
                {
                    return Err(ValidationError::new(format!(
                        "flow {:?} rate source credit plus one tick can exceed u128",
                        flow.id
                    )));
                }
                let remaining_bytes = rate.total_bytes - generator.bytes_emitted;
                let active = matches!(
                    generator.next_emission.status,
                    GeneratorStatus::Scheduled | GeneratorStatus::Blocked
                );
                if active != (remaining_bytes != 0)
                    && generator.next_emission.status != GeneratorStatus::Stopped
                {
                    return Err(ValidationError::new(format!(
                        "flow {:?} rate source status {:?} is inconsistent with {remaining_bytes} remaining bytes",
                        flow.id, generator.next_emission.status
                    )));
                }
                if generator.next_emission.status == GeneratorStatus::Finished
                    && remaining_bytes != 0
                {
                    return Err(ValidationError::new(format!(
                        "flow {:?} rate source is Finished with {remaining_bytes} bytes remaining",
                        flow.id
                    )));
                }
                if active {
                    let packet =
                        packet(image, generator.next_emission.payload).ok_or_else(|| {
                            ValidationError::new(format!(
                                "flow {:?} rate source pacing timer references unknown packet {:?}",
                                flow.id, generator.next_emission.payload
                            ))
                        })?;
                    claimed_ticks += 1;
                    if packet.ecn_marked {
                        return Err(ValidationError::new(format!(
                            "flow {:?} unissued pacing token is ECN-marked",
                            flow.id
                        )));
                    }
                    let expected_size = rate.packet_size_bytes.min(remaining_bytes);
                    if packet.flow != flow.id
                        || packet.kind != PacketKind::Data
                        || packet.size_bytes != expected_size
                    {
                        return Err(ValidationError::new(format!(
                            "flow {:?} rate source pacing token {:?} does not match its next data packet",
                            flow.id, packet.id
                        )));
                    }
                    let packet_cost = u128::from(expected_size)
                        .checked_mul(8)
                        .and_then(|bits| bits.checked_mul(scale))
                        .ok_or_else(|| {
                            ValidationError::new(format!(
                                "flow {:?} rate source next-packet credit cost exceeds u128",
                                flow.id
                            ))
                        })?;
                    let next_credit =
                        rate.credit_quanta.checked_add(tick_credit).ok_or_else(|| {
                            ValidationError::new(format!(
                                "flow {:?} rate source next pacing credit exceeds u128",
                                flow.id
                            ))
                        })?;
                    let can_emit = next_credit >= packet_cost;
                    let expected_status = if can_emit {
                        GeneratorStatus::Scheduled
                    } else {
                        GeneratorStatus::Blocked
                    };
                    if generator.next_emission.status != expected_status {
                        return Err(ValidationError::new(format!(
                            "flow {:?} rate source timer status {:?} disagrees with next-tick credit (expected {:?})",
                            flow.id, generator.next_emission.status, expected_status
                        )));
                    }
                    let deadline = generator.next_emission.departure_time_ns;
                    if deadline < rate.first_pacing_time_ns
                        || (deadline - rate.first_pacing_time_ns) % rate.pacing_interval_ns != 0
                    {
                        return Err(ValidationError::new(format!(
                            "flow {:?} rate source pacing deadline {deadline} is off its interval grid",
                            flow.id
                        )));
                    }
                    let matches = pacing_counts
                        .get(&(owner.id, packet.id, deadline))
                        .copied()
                        .unwrap_or(0);
                    if matches != 1 {
                        return Err(ValidationError::new(format!(
                            "flow {:?} rate source has {matches} matching PacingTimer events; expected 1",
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
                } else if generator.next_emission.status == GeneratorStatus::Stopped
                    && generator.next_emission.departure_time_ns <= image.stop_time_ns
                {
                    return Err(ValidationError::new(format!(
                        "flow {:?} rate source is Stopped at {}, which is not beyond stop time {}",
                        flow.id, generator.next_emission.departure_time_ns, image.stop_time_ns
                    )));
                }
                continue;
            }

            if let FlowGeneratorKind::Dcqcn(dcqcn) = generator.kind {
                dcqcn.controller.config.validate().map_err(|error| {
                    ValidationError::new(format!(
                        "flow {:?} has invalid DCQCN configuration: {error}",
                        flow.id
                    ))
                })?;
                let rate = dcqcn.rate;
                if rate.pacing_interval_ns == 0
                    || rate.packet_size_bytes == 0
                    || rate.total_bytes == 0
                    || rate.rate_denominator != 1
                    || rate.rate_numerator_bits_per_second != dcqcn.controller.current_rate_bps
                {
                    return Err(ValidationError::new(format!(
                        "flow {:?} DCQCN rate, packet, CNP, or controller state is inconsistent",
                        flow.id
                    )));
                }
                validate_dcqcn_controller_state(dcqcn.controller).map_err(|what| {
                    ValidationError::new(format!("flow {:?} DCQCN {what}", flow.id))
                })?;
                if generator.bytes_emitted > rate.total_bytes {
                    return Err(ValidationError::new(format!(
                        "flow {:?} DCQCN emitted bytes {} exceed total bytes {}",
                        flow.id, generator.bytes_emitted, rate.total_bytes
                    )));
                }
                let scale = u128::from(rate.rate_denominator)
                    .checked_mul(1_000_000_000)
                    .ok_or_else(|| {
                        ValidationError::new(format!(
                            "flow {:?} DCQCN credit scale exceeds u128",
                            flow.id
                        ))
                    })?;
                let tick_credit = u128::from(dcqcn.controller.current_rate_bps)
                    .checked_mul(u128::from(rate.pacing_interval_ns))
                    .ok_or_else(|| {
                        ValidationError::new(format!(
                            "flow {:?} DCQCN tick credit exceeds u128",
                            flow.id
                        ))
                    })?;
                let remaining_ticks = if matches!(
                    generator.next_emission.status,
                    GeneratorStatus::Scheduled | GeneratorStatus::Blocked
                ) && generator.next_emission.departure_time_ns
                    <= image.stop_time_ns
                {
                    BigUint::from(
                        (image.stop_time_ns - generator.next_emission.departure_time_ns)
                            / rate.pacing_interval_ns,
                    ) + 1_u8
                } else {
                    BigUint::from(0_u8)
                };
                let maximum_future_credit = BigUint::from(rate.credit_quanta)
                    + BigUint::from(dcqcn.controller.config.maximum_rate_bps)
                        * BigUint::from(rate.pacing_interval_ns)
                        * remaining_ticks;
                if maximum_future_credit > BigUint::from(u128::MAX) {
                    return Err(ValidationError::new(format!(
                        "flow {:?} DCQCN pacing credit can exceed u128 before stop",
                        flow.id
                    )));
                }
                let remaining_bytes = rate.total_bytes - generator.bytes_emitted;
                let active = matches!(
                    generator.next_emission.status,
                    GeneratorStatus::Scheduled | GeneratorStatus::Blocked
                );
                if active != (remaining_bytes != 0)
                    && generator.next_emission.status != GeneratorStatus::Stopped
                {
                    return Err(ValidationError::new(format!(
                        "flow {:?} DCQCN status {:?} is inconsistent with {remaining_bytes} remaining bytes",
                        flow.id, generator.next_emission.status
                    )));
                }
                if generator.next_emission.status == GeneratorStatus::Finished
                    && remaining_bytes != 0
                {
                    return Err(ValidationError::new(format!(
                        "flow {:?} DCQCN is Finished with {remaining_bytes} bytes remaining",
                        flow.id
                    )));
                }
                if active {
                    let data = packet(image, generator.next_emission.payload).ok_or_else(|| {
                        ValidationError::new(format!(
                            "flow {:?} DCQCN pacing timer references unknown packet {:?}",
                            flow.id, generator.next_emission.payload
                        ))
                    })?;
                    claimed_ticks += 1;
                    if data.ecn_marked {
                        return Err(ValidationError::new(format!(
                            "flow {:?} unissued pacing token is ECN-marked",
                            flow.id
                        )));
                    }
                    let expected_size = rate.packet_size_bytes.min(remaining_bytes);
                    if data.flow != flow.id
                        || data.kind != PacketKind::Data
                        || data.size_bytes != expected_size
                    {
                        return Err(ValidationError::new(format!(
                            "flow {:?} DCQCN pacing token {:?} does not match its next data packet",
                            flow.id, data.id
                        )));
                    }
                    let packet_cost = u128::from(expected_size)
                        .checked_mul(8)
                        .and_then(|bits| bits.checked_mul(scale))
                        .ok_or_else(|| {
                            ValidationError::new(format!(
                                "flow {:?} DCQCN next-packet credit cost exceeds u128",
                                flow.id
                            ))
                        })?;
                    let can_emit = rate
                        .credit_quanta
                        .checked_add(tick_credit)
                        .is_some_and(|credit| credit >= packet_cost);
                    let expected_status = if can_emit {
                        GeneratorStatus::Scheduled
                    } else {
                        GeneratorStatus::Blocked
                    };
                    if generator.next_emission.status != expected_status {
                        return Err(ValidationError::new(format!(
                            "flow {:?} DCQCN timer status disagrees with next-tick credit",
                            flow.id
                        )));
                    }
                    let deadline = generator.next_emission.departure_time_ns;
                    if deadline < rate.first_pacing_time_ns
                        || (deadline - rate.first_pacing_time_ns) % rate.pacing_interval_ns != 0
                        || pacing_counts
                            .get(&(owner.id, data.id, deadline))
                            .copied()
                            .unwrap_or(0)
                            != 1
                    {
                        return Err(ValidationError::new(format!(
                            "flow {:?} DCQCN data pacing event is missing or off-grid",
                            flow.id
                        )));
                    }
                } else if generator.next_emission.status == GeneratorStatus::Stopped
                    && generator.next_emission.departure_time_ns <= image.stop_time_ns
                {
                    return Err(ValidationError::new(format!(
                        "flow {:?} DCQCN is Stopped at or before stop time",
                        flow.id
                    )));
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
                    &image.host_states[target.state_slot as usize].dcqcn_receivers,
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

            let FlowGeneratorKind::Constant(constant) = generator.kind else {
                unreachable!("non-constant generators continue above")
            };
            if constant.interval_ns == 0 {
                return Err(ValidationError::new(format!(
                    "flow {:?} constant generator interval must be positive",
                    flow.id
                )));
            }
            if constant.packet_size_bytes == 0 {
                return Err(ValidationError::new(format!(
                    "flow {:?} constant generator packet size must be positive",
                    flow.id
                )));
            }
            if let GeneratorTermination::DurationNs(duration_ns) = constant.termination {
                constant
                    .first_departure_ns
                    .checked_add(duration_ns)
                    .ok_or_else(|| {
                        ValidationError::new(format!(
                            "flow {:?} generator duration end time exceeds u64",
                            flow.id
                        ))
                    })?;
            }

            let remaining = remaining_generator_packets(generator)?;
            match generator.next_emission.status {
                GeneratorStatus::Scheduled if remaining == 0 => {
                    return Err(ValidationError::new(format!(
                        "flow {:?} has a scheduled emission after its constant generator finished",
                        flow.id
                    )));
                }
                GeneratorStatus::Finished if remaining != 0 => {
                    return Err(ValidationError::new(format!(
                        "flow {:?} generator is Finished with {remaining} packets remaining",
                        flow.id
                    )));
                }
                GeneratorStatus::Blocked if remaining == 0 => {
                    return Err(ValidationError::new(format!(
                        "flow {:?} generator is Blocked after its constant generator finished",
                        flow.id
                    )));
                }
                GeneratorStatus::Stopped if remaining == 0 => {
                    return Err(ValidationError::new(format!(
                        "flow {:?} generator is Stopped after its constant generator finished",
                        flow.id
                    )));
                }
                GeneratorStatus::Scheduled
                | GeneratorStatus::Blocked
                | GeneratorStatus::Finished
                | GeneratorStatus::Stopped => {}
            }

            if generator.next_emission.status == GeneratorStatus::Scheduled {
                let packet = packet(image, generator.next_emission.payload).ok_or_else(|| {
                    ValidationError::new(format!(
                        "flow {:?} scheduled emission references unknown packet {:?}",
                        flow.id, generator.next_emission.payload
                    ))
                })?;
                if packet.flow != flow.id {
                    return Err(ValidationError::new(format!(
                        "flow {:?} scheduled emission packet {:?} belongs to flow {:?}",
                        flow.id, packet.id, packet.flow
                    )));
                }
                if packet.kind != PacketKind::Data {
                    return Err(ValidationError::new(format!(
                        "flow {:?} scheduled packet {:?} is {:?}, expected Data",
                        flow.id, packet.id, packet.kind
                    )));
                }
                if packet.size_bytes != constant.packet_size_bytes {
                    return Err(ValidationError::new(format!(
                        "flow {:?} scheduled packet {:?} has size {}, expected {}",
                        flow.id, packet.id, packet.size_bytes, constant.packet_size_bytes
                    )));
                }
                let expected_departure = constant
                    .interval_ns
                    .checked_mul(generator.packets_emitted)
                    .and_then(|offset| constant.first_departure_ns.checked_add(offset))
                    .ok_or_else(|| {
                        ValidationError::new(format!(
                            "flow {:?} generator next departure time exceeds u64",
                            flow.id
                        ))
                    })?;
                if generator.next_emission.departure_time_ns != expected_departure {
                    return Err(ValidationError::new(format!(
                        "flow {:?} scheduled departure time {} does not match recurrence value {expected_departure}",
                        flow.id, generator.next_emission.departure_time_ns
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
            } else if generator.next_emission.status == GeneratorStatus::Stopped {
                let expected_departure = constant
                    .interval_ns
                    .checked_mul(generator.packets_emitted)
                    .and_then(|offset| constant.first_departure_ns.checked_add(offset))
                    .ok_or_else(|| {
                        ValidationError::new(format!(
                            "flow {:?} generator next departure time exceeds u64",
                            flow.id
                        ))
                    })?;
                if generator.next_emission.departure_time_ns != expected_departure {
                    return Err(ValidationError::new(format!(
                        "flow {:?} stopped departure time {} does not match recurrence value {expected_departure}",
                        flow.id, generator.next_emission.departure_time_ns
                    )));
                }
                if expected_departure <= image.stop_time_ns {
                    return Err(ValidationError::new(format!(
                        "flow {:?} generator is Stopped at {expected_departure}, which is not beyond stop time {}",
                        flow.id, image.stop_time_ns
                    )));
                }
            }
        }
    }
    validate_collective_partitions(image)?;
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
        if !is_roce {
            return Err(ValidationError::new(format!(
                "host node {receiver_owner:?} owns RoCE receiver state for flow {receiver_flow:?}, but the flow generator is not a RoCE queue pair"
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
        }
    }
    Ok(())
}

#[derive(Clone)]
struct CollectivePartitionState {
    algorithm: crate::CollectiveAlgorithm,
    group_size: u32,
    declared_total_bytes: u64,
    chunk_policy: crate::CollectiveChunkPolicy,
    channel_policy: crate::CollectiveChannelPolicy,
    /// Stages per channel.
    stages_by_channel: BTreeMap<u32, u64>,
    /// One ring under `EqualRemainderLast`: each owner's chunk and its propagation count.
    bounds_by_owner: BTreeMap<u32, (u64, u64)>,
    copies_by_owner: BTreeMap<u32, u64>,
    /// Every other policy: the chunk bytes of each stage.
    chunk_sizes: BTreeSet<u64>,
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
            operations.insert(match stage.role {
                crate::StageRole::Collective(identity) => {
                    crate::StageOperation::Collective(identity.collective_id)
                }
                crate::StageRole::Compute(compute) => {
                    crate::StageOperation::Compute(compute.compute_id)
                }
            });
        }
    }
    if streams
        .windows(2)
        .any(|pair| pair[0].operation >= pair[1].operation)
        || streams
            .iter()
            .any(|entry| entry.stream == 0 || !operations.contains(&entry.operation))
    {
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
fn validate_collective_partitions(image: &SimulationImage) -> Result<(), ValidationError> {
    use crate::{
        CollectiveAlgorithm as Algorithm, CollectiveChannelPolicy as Channels,
        CollectiveChunkPolicy as Chunk,
    };
    let mut collectives = BTreeMap::<u64, CollectivePartitionState>::new();
    for generator in image.host_states.iter().flat_map(staged_generators) {
        let Some(crate::CollectiveStage {
            role: crate::StageRole::Collective(stage),
            ..
        }) = generator.stage
        else {
            continue;
        };
        let state =
            collectives
                .entry(stage.collective_id)
                .or_insert_with(|| CollectivePartitionState {
                    algorithm: stage.algorithm,
                    group_size: stage.group_size,
                    declared_total_bytes: stage.declared_total_bytes,
                    chunk_policy: stage.chunk_policy,
                    channel_policy: stage.channel_policy,
                    stages_by_channel: BTreeMap::new(),
                    bounds_by_owner: BTreeMap::new(),
                    copies_by_owner: BTreeMap::new(),
                    chunk_sizes: BTreeSet::new(),
                });
        if state.algorithm != stage.algorithm
            || state.group_size != stage.group_size
            || state.declared_total_bytes != stage.declared_total_bytes
            || state.chunk_policy != stage.chunk_policy
            || state.channel_policy != stage.channel_policy
        {
            return Err(ValidationError::new(format!(
                "collective partition {} metadata is inconsistent across propagation stages",
                stage.collective_id
            )));
        }
        // One ring under `EqualRemainderLast` is checked by owner
        // below and allocates nothing more; the other forms are counted by channel and size.
        let one_ring = state.chunk_policy == Chunk::EqualRemainderLast
            && state.channel_policy == Channels::RingNext;
        if !one_ring {
            *state.stages_by_channel.entry(stage.channel).or_default() += 1;
            state.chunk_sizes.insert(stage.chunk_bytes);
            continue;
        }
        let group_size = u64::from(stage.group_size);
        let owner_offset = match (stage.algorithm, stage.phase) {
            (Algorithm::RingAllReduce, crate::CollectivePhase::AllGather) => 2,
            _ => 1,
        };
        let owner = (u64::from(stage.rank) + group_size - u64::from(stage.step) + owner_offset)
            % group_size;
        let owner = u32::try_from(owner).expect("collective owner is bounded by u32 group size");
        let bounds = (stage.chunk_offset_bytes, stage.chunk_bytes);
        if state
            .bounds_by_owner
            .get(&owner)
            .is_some_and(|expected| *expected != bounds)
        {
            return Err(ValidationError::new(format!(
                "collective partition {} owner {owner} has inconsistent bounds across propagation stages",
                stage.collective_id
            )));
        }
        state.bounds_by_owner.insert(owner, bounds);
        let copies = state.copies_by_owner.entry(owner).or_default();
        *copies = copies.checked_add(1).ok_or_else(|| {
            ValidationError::new(format!(
                "collective partition {} propagation count exceeds u32",
                stage.collective_id
            ))
        })?;
    }

    // The image names the matrix of exactly its seeded collectives, ascending by id.
    // Their pair sizes are the lowering's and LeanGuard re-derives them from the certificate; the
    // validator does not, as a matrix costs a draw per routed token copy.
    let table = &image.seeded_all_to_alls;
    if table
        .windows(2)
        .any(|pair| pair[0].collective_id >= pair[1].collective_id)
        || table.iter().any(|entry| {
            collectives
                .get(&entry.collective_id)
                .is_none_or(|state| state.chunk_policy != Chunk::Seeded)
        })
        || collectives.iter().any(|(collective_id, state)| {
            state.chunk_policy == Chunk::Seeded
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
    for (collective_id, state) in collectives {
        let n = u64::from(state.group_size);
        let phases = match state.algorithm {
            Algorithm::RingAllReduce => 2,
            _ => 1,
        };
        let channels = state.stages_by_channel.len() as u64;
        let contiguous = state
            .stages_by_channel
            .keys()
            .copied()
            .eq(0..u32::try_from(channels).unwrap_or(u32::MAX));
        let total = state.declared_total_bytes;
        let mismatch = |what: &str| {
            Err(ValidationError::new(format!(
                "collective partition {collective_id} {what}"
            )))
        };
        match (state.algorithm, state.chunk_policy, state.channel_policy) {
            (Algorithm::AllToAll, chunk, _) => {
                let stages = state.stages_by_channel.values().sum::<u64>();
                let uniform = chunk == Chunk::UniformFloor;
                if channels != 1
                    || stages > n * (n - 1)
                    || uniform
                        && (stages != n * (n - 1)
                            || state.chunk_sizes.iter().any(|&bytes| bytes != total / n))
                {
                    return mismatch("does not send each ordered pair its floor share");
                }
            }
            (Algorithm::SendRecv, ..) => {
                if state.stages_by_channel.values().sum::<u64>() != 1
                    || state.chunk_sizes.iter().any(|&bytes| bytes != total)
                {
                    return mismatch("is not one message of its declared size");
                }
            }
            (_, Chunk::UniformFloor, _) => {
                let bytes = total / n / channels.max(1);
                if !contiguous
                    || state.channel_policy == Channels::RingNext && channels != 1
                    || state
                        .stages_by_channel
                        .values()
                        .any(|&count| count != phases * n * (n - 1))
                    || state.chunk_sizes.iter().any(|&chunk| chunk != bytes)
                {
                    return mismatch("does not send every channel its uniform-floor messages");
                }
            }
            _ => {
                let expected_copies = phases * (n - 1);
                if state.bounds_by_owner.len() != state.group_size as usize
                    || state.copies_by_owner.len() != state.group_size as usize
                    || state
                        .copies_by_owner
                        .values()
                        .any(|copies| *copies != expected_copies)
                {
                    return Err(ValidationError::new(format!(
                        "collective partition {collective_id} does not propagate every owner exactly {expected_copies} times"
                    )));
                }
                let base = total / n;
                for (index, (owner, (offset, bytes))) in
                    state.bounds_by_owner.into_iter().enumerate()
                {
                    let owner_u64 = u64::from(owner);
                    let expected_offset = owner_u64.checked_mul(base).ok_or_else(|| {
                        ValidationError::new(format!(
                            "collective partition {collective_id} declared-total offset exceeds u64"
                        ))
                    })?;
                    let expected_bytes = if owner + 1 == state.group_size {
                        total - expected_offset
                    } else {
                        base
                    };
                    if usize::try_from(owner).ok() != Some(index)
                        || offset != expected_offset
                        || bytes != expected_bytes
                    {
                        return Err(ValidationError::new(format!(
                            "collective partition {collective_id} does not match declared total {total} under EqualRemainderLast at owner {owner}"
                        )));
                    }
                }
            }
        }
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
    let mut previous_end = receiver.next_expected_sequence;
    if previous_end > tcp.total_bytes {
        return Err(ValidationError::new(format!(
            "flow {:?} TCP receive frontier exceeds total bytes",
            generator.flow
        )));
    }
    for range in &receiver.out_of_order {
        if range.start <= previous_end || range.start >= range.end || range.end > tcp.total_bytes {
            return Err(ValidationError::new(format!(
                "flow {:?} has a noncanonical TCP receive range {}..{} after byte {}",
                generator.flow, range.start, range.end, previous_end
            )));
        }
        previous_end = range.end;
    }
    for packet in flow_index.packets_for_flow(image, generator.flow) {
        let PacketKind::TcpData(header) = packet.kind else {
            continue;
        };
        if header
            .sequence
            .checked_add(packet.size_bytes)
            .is_none_or(|end| end > tcp.total_bytes)
        {
            return Err(ValidationError::new(format!(
                "flow {:?} TCP data exceeds its byte sequence space at payload {:?}",
                generator.flow, packet.id
            )));
        }
        if header.sequence < tcp.next_sequence
            || generator.next_emission.status == GeneratorStatus::Scheduled
                && packet.id == generator.next_emission.payload
                && header.sequence == tcp.next_sequence
        {
            continue;
        }
        return Err(ValidationError::new(format!(
            "flow {:?} TCP segment ledger has unexpected initial segment at sequence {} at or beyond next sequence {}",
            generator.flow, header.sequence, tcp.next_sequence
        )));
    }
    Ok(())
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
        let mut expected_sequence = tcp.highest_ack;
        if let Some(segments) = ledger.get(&generator.flow) {
            for (&sequence, packet) in segments.range(tcp.highest_ack..tcp.next_sequence) {
                if sequence != expected_sequence {
                    return Err(incomplete_tcp_segment_ledger(
                        generator.flow,
                        tcp.highest_ack,
                        tcp.next_sequence,
                        expected_sequence,
                    ));
                }
                expected_sequence = sequence.checked_add(packet.size_bytes).ok_or_else(|| {
                    ValidationError::new(format!(
                        "flow {:?} TCP segment at sequence {sequence} overflows the byte sequence domain",
                        generator.flow
                    ))
                })?;
                if expected_sequence > tcp.next_sequence {
                    return Err(incomplete_tcp_segment_ledger(
                        generator.flow,
                        tcp.highest_ack,
                        tcp.next_sequence,
                        sequence,
                    ));
                }
            }
        }
        if expected_sequence != tcp.next_sequence {
            return Err(incomplete_tcp_segment_ledger(
                generator.flow,
                tcp.highest_ack,
                tcp.next_sequence,
                expected_sequence,
            ));
        }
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

impl<'a> StagedGenerator<'a> {
    /// `generator` in place of this view's generator, with the same stage record.
    const fn with_generator<'b>(
        self,
        generator: &'b crate::FlowGeneratorState,
    ) -> StagedGenerator<'b>
    where
        'a: 'b,
    {
        StagedGenerator {
            generator,
            stage: self.stage,
        }
    }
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
    Other,
}

impl GeneratorTransport {
    const fn of(kind: FlowGeneratorKind) -> Self {
        match kind {
            FlowGeneratorKind::Tcp(_) => Self::Tcp,
            FlowGeneratorKind::Dcqcn(_) => Self::Dcqcn,
            FlowGeneratorKind::Roce(_) => Self::Roce,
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
            Channels::AllPairs | Channels::Pair => false,
        })
        && (ring || collective.channel == 0);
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
            if count < 2
                || run.len() != count as usize
                || run.windows(2).any(|pair| pair[0] >= pair[1])
            {
                return Err(ValidationError::new(format!(
                    "flow {:?} stage join is not a strictly ascending run of at least two stage_joins entries",
                    flow.id
                )));
            }
        }
    }
    let mut inline = InlinePredecessors::default();
    let mut local_finished = 0_u32;
    for id in dependencies.local.iter(&image.stage_joins) {
        let local = flow_index
            .generator_for_flow(image, id)
            .filter(|candidate| {
                candidate.stage.is_some()
                    && candidate.flow != flow.id
                    && flow_source(image, candidate.flow) == Some(flow.source)
            })
            .ok_or_else(|| {
                ValidationError::new(format!(
                    "flow {:?} local predecessor {id:?} is not a stage on its host",
                    flow.id
                ))
            })?;
        if local.next_emission.status == GeneratorStatus::Finished {
            local_finished += 1;
        }
        if dependencies.local.one().is_some() {
            inline.local = Some(local);
        }
    }
    if dependencies.local_completed != local_finished {
        return Err(ValidationError::new(format!(
            "flow {:?} stage local completion count {} disagrees with predecessor state ({} finished)",
            flow.id, dependencies.local_completed, local_finished
        )));
    }
    let mut required = 0_u64;
    let mut frontiers = 0_u64;
    for id in dependencies.inbound.iter(&image.stage_joins) {
        let inbound = flow_index
            .generator_for_flow(image, id)
            .filter(|candidate| {
                collective_identity(*candidate).is_some()
                    && self::flow(image, candidate.flow)
                        .is_some_and(|predecessor| predecessor.target == flow.source)
            })
            .ok_or_else(|| {
                ValidationError::new(format!(
                    "flow {:?} inbound predecessor {id:?} is not a collective stage delivering to its host",
                    flow.id
                ))
            })?;
        let total = delivered_total_bytes(inbound).ok_or_else(|| {
            ValidationError::new(format!(
                "flow {:?} inbound predecessor {id:?} is not a TCP, RoCE or stage-notify stage",
                flow.id
            ))
        })?;
        let frontier = inbound_frontier(image, state, inbound).ok_or_else(|| {
            ValidationError::new(format!(
                "flow {:?} inbound predecessor {id:?} has no receiver on its host",
                flow.id
            ))
        })?;
        required = required.checked_add(total).ok_or_else(|| {
            ValidationError::new(format!(
                "flow {:?} inbound byte requirement exceeds u64",
                flow.id
            ))
        })?;
        frontiers = frontiers.checked_add(frontier).ok_or_else(|| {
            ValidationError::new(format!("flow {:?} inbound byte count exceeds u64", flow.id))
        })?;
        if dependencies.inbound.one().is_some() {
            inline.inbound = Some(inbound);
        }
    }
    if dependencies.inbound_predecessor_bytes != required {
        return Err(ValidationError::new(format!(
            "flow {:?} stage inbound requirement {} is not its predecessors' {required} bytes",
            flow.id, dependencies.inbound_predecessor_bytes
        )));
    }
    if dependencies.inbound_bytes_received != frontiers {
        return Err(ValidationError::new(format!(
            "flow {:?} stage inbound bytes {} disagree with the in-order frontiers {frontiers} of its inbound predecessors",
            flow.id, dependencies.inbound_bytes_received
        )));
    }
    if stage.activated != dependencies.prerequisites_complete() {
        return Err(ValidationError::new(format!(
            "flow {:?} stage release flag disagrees with its prerequisites",
            flow.id
        )));
    }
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
        FlowGeneratorKind::Roce(_) => state
            .roce_receivers
            .as_deref()?
            .binary_search_by_key(&predecessor.flow, |receiver| receiver.flow)
            .ok()
            .map(|index| state.roce_receivers.as_deref().expect("searched")[index].expected_psn),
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
        || constant.interval_ns == 0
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
/// a ring's final step of its last phase, any all-to-all pair, the send of a send/recv.
const fn is_completion_stage(stage: crate::CollectiveStageIdentity) -> bool {
    match stage.algorithm {
        crate::CollectiveAlgorithm::AllToAll | crate::CollectiveAlgorithm::SendRecv => true,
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

/// A TCP stage that its prerequisites have not released yet holds the pristine sender state that
/// its first activation starts from: nothing sent, acknowledged, timed, or reserved.
fn validate_unreleased_tcp_stage(
    flow: crate::FlowId,
    generator: StagedGenerator<'_>,
    tcp: crate::TcpGenerator,
) -> Result<(), ValidationError> {
    if generator.packets_emitted != 0
        || generator.bytes_emitted != 0
        || tcp.next_sequence != 0
        || tcp.highest_ack != 0
        || tcp.bytes_in_flight != 0
        || tcp.duplicate_acks != 0
        || tcp.recovery_high_sequence != 0
        || tcp.last_attempt != crate::PayloadId(0)
        || tcp.timer_generation != 0
        || tcp.active_timer.is_some()
        || generator.next_emission.departure_time_ns != 0
        || generator.next_emission.payload != crate::PayloadId(0)
    {
        return Err(ValidationError::new(format!(
            "flow {flow:?} TCP collective stage is dependency-blocked after sending state changed"
        )));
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
) -> Result<DerivedChannelDelays, ValidationError> {
    let live_payloads = flow_index.live_payloads(image);
    let live_tcp_data_flows = image
        .initial_packets
        .iter()
        .filter(|packet| {
            matches!(packet.kind, PacketKind::TcpData(_)) && live_payloads.contains(&packet.id)
        })
        .map(|packet| packet.flow)
        .collect::<BTreeSet<_>>();
    // A CE packet already admitted into the image can still create its CNP after the source has
    // finished producing data.  Its reverse path is therefore live independently of generator
    // status, just as an in-flight TCP data packet keeps its ACK path live.
    let live_dcqcn_cnp_flows = executable_resident_packets(image, flow_index)
        .into_iter()
        .filter(|packet| dcqcn_data_can_still_emit_cnp(image, flow_index, packet))
        .map(|packet| packet.flow)
        .collect::<BTreeSet<_>>();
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
        if packet.ecn_marked && !packet.kind.is_data() {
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
            let owns_token =
                sender().is_some_and(|generator| match (packet.kind, generator.kind) {
                    (PacketKind::RocePacingTimer, FlowGeneratorKind::Roce(roce)) => {
                        roce.pacing_timer_payload == packet.id
                    }
                    _ => false,
                });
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
        if let PacketKind::Pfc(header) = packet.kind {
            if packet.size_bytes != 64 {
                return Err(ValidationError::new(format!(
                    "PFC packet {:?} has size {}, expected exactly 64 bytes",
                    packet.id, packet.size_bytes
                )));
            }
            if header.priority > 7 {
                return Err(ValidationError::new(format!(
                    "PFC packet {:?} priority {} is outside 0..=7",
                    packet.id, header.priority
                )));
            }
            continue;
        }
        if let PacketKind::CreditReturn(header) = packet.kind {
            if packet.size_bytes != crate::CREDIT_RETURN_FRAME_BYTES {
                return Err(ValidationError::new(format!(
                    "credit-return packet {:?} has size {}, expected exactly {} bytes",
                    packet.id,
                    packet.size_bytes,
                    crate::CREDIT_RETURN_FRAME_BYTES
                )));
            }
            if header.credits == 0 {
                return Err(ValidationError::new(format!(
                    "credit-return packet {:?} must return at least one credit unit",
                    packet.id
                )));
            }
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
                    && matches!(sender.kind, FlowGeneratorKind::Roce(_))
            })
        {
            return Err(ValidationError::new(format!(
                "feedback packet {:?} targets unreleased RoCE stage of flow {:?}",
                packet.id, flow.id
            )));
        }
        let mut cumulative_delay = 0_u64;
        let route = packet_route(flow, packet.kind);
        // Liveness belongs to the packet. Every hop requires the same answer.
        let live = !route.is_empty() && live_payloads.contains(&packet.id);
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
                        generator_can_emit || live_tcp_data_flows.contains(&flow.id);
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
            };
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
                    .credit
                    .as_deref()
                    .copied()
                    .expect("credit host has credit state");
                state.queue.front().is_some_and(|payload| {
                    packet(image, *payload).is_none_or(|packet| {
                        credit.unit_bytes == 0
                            || credit.available_credits >= credit.packet_units(packet.size_bytes)
                    })
                })
            }
            Some(pfc) => state.queue.iter().any(|payload| {
                packet(image, *payload)
                    .and_then(|packet| {
                        flow(image, packet.flow).map(|flow| flow.packet_priority(packet.kind))
                    })
                    .is_none_or(|priority| !pfc.is_paused(usize::from(priority)))
            }),
        };
        if has_eligible_packet && state.in_service.is_none() && !state.tx_ready_pending {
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
                if let Some(egress) = credit.egress {
                    if queue.queue.is_empty() || egress.available_credits == 0 {
                        false
                    } else if egress.unit_bytes == 0 {
                        true
                    } else {
                        match queue.scheduler {
                            SchedulerKind::Fifo
                            | SchedulerKind::StaticPriority { .. }
                            | SchedulerKind::WeightedFairQueue(_) => {
                                queue.queue.front().is_some_and(|payload| {
                                    let packet = packet(image, *payload).expect(
                                        "owned-state validation established queue payloads",
                                    );
                                    egress.available_credits
                                        >= egress.packet_units(packet.size_bytes)
                                })
                            }
                            SchedulerKind::DeficitRoundRobin(_)
                            | SchedulerKind::WeightedRoundRobin(_) => {
                                let packets = queue
                                    .queue
                                    .iter()
                                    .map(|payload| {
                                        *packet(image, *payload).expect(
                                            "owned-state validation established queue payloads",
                                        )
                                    })
                                    .collect::<Vec<_>>();
                                let mut candidate = queue.scheduler.clone();
                                crate::scalar::scheduler_select_position(
                                    &mut candidate,
                                    &packets,
                                    owner.id,
                                )
                                .ok()
                                .flatten()
                                .is_some_and(|(position, _)| {
                                    egress.available_credits
                                        >= egress.packet_units(packets[position].size_bytes)
                                })
                            }
                        }
                    }
                } else {
                    !queue.queue.is_empty()
                }
            } else {
                queue.queue.iter().any(|payload| {
                    let packet = packet(image, *payload)
                        .expect("owned-state validation established queue payloads");
                    let priority = usize::from(
                        flow(image, packet.flow)
                            .expect("packet validation established flow")
                            .packet_priority(packet.kind),
                    );
                    !queue.pfc_state().is_some_and(|pfc| pfc.is_paused(priority))
                })
            };
            if has_eligible_packet && queue.in_service.is_none() && !queue.tx_ready_pending {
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

fn packet_can_still_reach_egress(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    packet: &crate::PacketDescriptor,
    egress: LinkId,
) -> bool {
    if matches!(
        packet.kind,
        PacketKind::Pfc(_) | PacketKind::CreditReturn(_)
    ) {
        return false;
    }
    let Some(flow) = flow(image, packet.flow) else {
        return false;
    };
    let route = packet_route(flow, packet.kind);
    let Some(egress_index) = route.iter().position(|link_id| *link_id == egress) else {
        return false;
    };

    flow_index.position(image, packet.id).first_selection <= egress_index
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
    let live_payloads = flow_index.live_payloads(image);
    image
        .initial_packets
        .iter()
        .filter(|packet| {
            !matches!(
                packet.kind,
                PacketKind::Pfc(_) | PacketKind::CreditReturn(_)
            ) && !packet.kind.is_timer_token()
        })
        .filter(|packet| !scheduled_payloads.contains(&packet.id))
        .filter(|packet| {
            !matches!(packet.kind, PacketKind::TcpData(_)) || live_payloads.contains(&packet.id)
        })
        .collect()
}

fn dcqcn_data_can_still_emit_cnp(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    packet: &crate::PacketDescriptor,
) -> bool {
    if packet.kind != PacketKind::Data {
        return false;
    }
    let Some(flow) = flow(image, packet.flow) else {
        return false;
    };
    let Some(source) = node(image, flow.source) else {
        return false;
    };
    if !ascending_generator(&image.host_states[source.state_slot as usize], flow.id)
        .is_some_and(|generator| matches!(generator.kind, FlowGeneratorKind::Dcqcn(_)))
    {
        return false;
    }
    if packet.ecn_marked {
        return true;
    }
    flow.route.iter().copied().any(|candidate| {
        let Some(route_link) = link(image, candidate) else {
            return false;
        };
        let Some(owner) = node(image, route_link.source) else {
            return false;
        };
        owner.kind == NodeKind::Switch
            && image.switch_states[owner.state_slot as usize]
                .queues
                .iter()
                .any(|queue| {
                    queue.egress_link == Some(candidate)
                        && queue.drop_mark != crate::DropMarkPolicy::TailDrop
                })
            && packet_can_still_reach_egress(image, flow_index, packet, candidate)
    })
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
        let route = packet_route(flow, packet.kind);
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

fn tcp_future_data_max_frame(
    image: &SimulationImage,
    flow_index: &FlowIndex,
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
    let retransmission = flow_index
        .packets_for_flow(image, generator.flow)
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
        let data = tcp_future_data_max_frame(image, flow_index, generator, tcp);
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
            for (route, feedback) in [(flow.route.as_slice(), false), (reverse, true)] {
                for &egress in route {
                    if let Some(class) = bounds.class_mut(egress, flow.id) {
                        class.generators.push(DrrContribution {
                            generator_index,
                            feedback,
                        });
                        contributes = true;
                    }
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
            if priorities.is_empty() {
                return Err(ValidationError::new(format!(
                    "switch node {owner:?} queue {queue_index} SP priorities must contain at least one class"
                )));
            }
            let mut previous = None;
            for payload in &queue.queue {
                let priority = scheduler_class_value(image, *payload, priorities)
                    .expect("packet and flow validation precede scheduler-state validation");
                if previous.is_some_and(|previous| previous < priority) {
                    return Err(ValidationError::new(format!(
                        "switch node {owner:?} queue {queue_index} SP waiting queue is not ordered by descending priority at packet {payload:?}"
                    )));
                }
                previous = Some(priority);
            }
            Ok(())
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
    let classes = wfq.weights.len();
    let mut skipped = vec![0u8; classes];
    let mut latest_in_service = None;
    for &id in queue.in_service.iter().chain(&queue.queue) {
        let packet = packet(image, id).expect("validated queue payload");
        let class = (packet.flow.0 % classes as u64) as usize;
        let priority = flow(image, packet.flow)
            .expect("validated flow")
            .packet_priority(packet.kind);
        if wfq.packet_finish_times[&id] < wfq.finish_times[class] {
            skipped[class] |= 1 << priority;
        } else if queue.in_service == Some(id) {
            latest_in_service = Some(class);
        } else {
            // Waiting tags are ordered. The last tag is still waiting, so no bypass
            // is needed to explain the class history.
            skipped[class] = 0;
        }
    }
    let mut departed = 0;
    for (class, mask) in skipped.iter_mut().enumerate() {
        if *mask == 0 {
            continue;
        }
        if (0..8)
            .any(|priority| *mask & (1 << priority) != 0 && !controlled.contains(&(link, priority)))
        {
            return Err(ValidationError::new(format!(
                "link {link:?} WFQ class {class} cannot bypass an uncontrolled priority"
            )));
        }
        if latest_in_service == Some(class) {
            *mask = 0;
        } else {
            departed += 1;
        }
    }
    if departed > switch.departed_packets {
        return Err(ValidationError::new(format!(
            "link {link:?} WFQ history requires at least {departed} prior departures"
        )));
    }
    Ok((departed != 0).then_some(skipped))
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

fn scheduler_class_value(
    image: &SimulationImage,
    payload: PayloadId,
    values: &[u64],
) -> Option<u64> {
    scheduler_class(image, payload, values.len()).map(|class| values[class])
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
        let actual_egress = flow_egress_at(image, flow, packet.kind, owner);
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
        for (route, terminal) in [
            (&flow.route, flow.target),
            (&flow.reverse_route, flow.source),
        ] {
            for (index, &link) in route.iter().enumerate() {
                let target = route_target(image, route, index, terminal)
                    .expect("validated route has a direct target");
                routes.insert((link, target));
            }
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
    let mut previous = None;
    for (index, event) in image.initial_events.iter().enumerate() {
        if let Some(previous) = previous {
            if event.key <= previous {
                // The accepted prefix is strictly increasing. Only an out-of-order key can
                // duplicate a previous one, and duplicates take diagnostic precedence.
                if image.initial_events[..index]
                    .binary_search_by_key(&event.key, |prior| prior.key)
                    .is_ok()
                {
                    return Err(ValidationError::new(format!(
                        "duplicate event key {:?} at initial event {index}",
                        event.key
                    )));
                }
                return Err(ValidationError::new(format!(
                    "initial event {index} key {:?} does not advance previous key {previous:?}",
                    event.key
                )));
            }
        }
        previous = Some(event.key);

        let origin = node(image, event.key.origin_node).ok_or_else(|| {
            ValidationError::new(format!(
                "initial event {index} has unknown origin node {:?}",
                event.key.origin_node
            ))
        })?;
        let target = node(image, event.target).ok_or_else(|| {
            ValidationError::new(format!(
                "initial event {index} targets unknown node {:?}",
                event.target
            ))
        })?;
        let expected_phase = event_phase(event.kind);
        if event.key.phase != expected_phase {
            return Err(ValidationError::new(format!(
                "initial event {index} has noncanonical phase {} for {:?}; expected {expected_phase}",
                event.key.phase, event.kind
            )));
        }
        if resolve_transition(target.kind, event.kind).is_none() {
            return Err(ValidationError::new(format!(
                "initial event {index} targets {:?} node {:?}, which does not support {:?}",
                target.kind, target.id, event.kind
            )));
        }
        if event.kind == EventKind::RetransmissionTimeout {
            if origin.id != target.id || target.kind != NodeKind::Host {
                return Err(ValidationError::new(format!(
                    "RetransmissionTimeout event {index} must be owned by one host node"
                )));
            }
            continue;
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
                if origin.id != event.target {
                    return Err(ValidationError::new(format!(
                        "{:?} event {index} origin {:?} must equal target owner {:?}",
                        event.kind, origin.id, event.target
                    )));
                }
                if !flow_route_contains_source(image, flow, packet.kind, event.target) {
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
                    let Some(ingress) =
                        pfc_ingresses.get(&(origin.id, event.target, header.controlled_link))
                    else {
                        return Err(ValidationError::new(format!(
                            "PFC RemoteArrival event {index} from {:?} to {:?} has no declared control lane for link {:?}",
                            origin.id, event.target, header.controlled_link
                        )));
                    };
                    let channel_index = ingress.control_channel_index;
                    let enabled = ingress.xoff_threshold_bytes[usize::from(header.priority)] != 0;
                    if !enabled {
                        return Err(ValidationError::new(format!(
                            "PFC RemoteArrival event {index} uses disabled priority {} on control lane {channel_index}",
                            header.priority
                        )));
                    }
                    // The key-order check above preserves the order used by causal diagnostics.
                    actions
                        .entry((channel_index, header.priority))
                        .or_default()
                        .push(header.pause);
                } else if let PacketKind::CreditReturn(header) = packet.kind {
                    let Some(ingress) =
                        credit
                            .ingresses
                            .get(&(origin.id, event.target, header.controlled_link))
                    else {
                        return Err(ValidationError::new(format!(
                            "credit-return RemoteArrival event {index} from {:?} to {:?} has no declared control lane for link {:?}",
                            origin.id, event.target, header.controlled_link
                        )));
                    };
                    *credit_inflight
                        .return_units_by_link
                        .entry(header.controlled_link)
                        .or_default() += u128::from(header.credits);
                    *credit_inflight
                        .imported_returns_by_channel
                        .entry(ingress.control_channel_index)
                        .or_default() += 1;
                } else {
                    if !packet_route(flow, packet.kind).iter().any(|link_id| {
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
                                *credit_inflight
                                    .data_units_by_link
                                    .entry(incoming)
                                    .or_default() +=
                                    u128::from(egress.packet_units(packet.size_bytes));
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
                if origin.id != event.target || event.target != flow.source {
                    return Err(ValidationError::new(format!(
                        "PacingTimer event {index} for payload {:?} must be owned by source host {:?}",
                        event.payload, flow.source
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
    }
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
    let mut remaining_delay = 0_u64;
    let mut started = false;
    for link_id in packet_route(flow, packet.kind) {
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

fn divide_rounding_up(numerator: &BigUint, denominator: &BigUint) -> BigUint {
    if numerator == &BigUint::from(0_u8) {
        return BigUint::from(0_u8);
    }
    (numerator + denominator - 1_u8) / denominator
}

fn pacing_rate(generator: StagedGenerator<'_>) -> crate::RateGenerator {
    match generator.kind {
        FlowGeneratorKind::Rate(rate) => rate,
        FlowGeneratorKind::Dcqcn(dcqcn) => dcqcn.rate,
        _ => unreachable!("only rate-paced generators have pacing state"),
    }
}

fn with_rate_numerator(
    generator: StagedGenerator<'_>,
    numerator: u64,
) -> crate::FlowGeneratorState {
    let mut adjusted = *generator;
    match &mut adjusted.kind {
        FlowGeneratorKind::Rate(rate) => rate.rate_numerator_bits_per_second = numerator,
        FlowGeneratorKind::Dcqcn(dcqcn) => {
            dcqcn.rate.rate_numerator_bits_per_second = numerator;
        }
        _ => unreachable!("only rate-paced generators have pacing state"),
    }
    adjusted
}

fn remaining_rate_pacing_ticks(generator: StagedGenerator<'_>) -> Result<BigUint, ValidationError> {
    let rate = pacing_rate(generator);
    let remaining_bytes = BigUint::from(rate.total_bytes - generator.bytes_emitted);
    let packet_size = BigUint::from(rate.packet_size_bytes);
    let full_packets = &remaining_bytes / &packet_size;
    let partial_bytes = &remaining_bytes % &packet_size;
    let scale = BigUint::from(rate.rate_denominator) * BigUint::from(1_000_000_000_u64);
    let tick_credit =
        BigUint::from(rate.rate_numerator_bits_per_second) * BigUint::from(rate.pacing_interval_ns);
    let full_packet_cost = &packet_size * BigUint::from(8_u8) * &scale;
    let mut credit = BigUint::from(rate.credit_quanta);
    let mut ticks = BigUint::from(0_u8);

    if full_packets != BigUint::from(0_u8) {
        let required_credit = &full_packets * &full_packet_cost;
        let credit_ticks = if required_credit > credit {
            divide_rounding_up(&(&required_credit - &credit), &tick_credit)
        } else {
            BigUint::from(0_u8)
        };
        let full_ticks = full_packets.clone().max(credit_ticks);
        credit += &full_ticks * &tick_credit;
        credit -= required_credit;
        ticks += full_ticks;
    }

    if partial_bytes != BigUint::from(0_u8) {
        let partial_cost = partial_bytes * BigUint::from(8_u8) * scale;
        let credit_ticks = if partial_cost > credit {
            divide_rounding_up(&(&partial_cost - &credit), &tick_credit)
        } else {
            BigUint::from(0_u8)
        };
        ticks += credit_ticks.max(BigUint::from(1_u8));
    }
    Ok(ticks)
}

fn executable_rate_pacing_ticks(
    image: &SimulationImage,
    generator: StagedGenerator<'_>,
) -> Result<BigUint, ValidationError> {
    if !matches!(
        generator.next_emission.status,
        GeneratorStatus::Scheduled | GeneratorStatus::Blocked
    ) || generator.next_emission.departure_time_ns > image.stop_time_ns
    {
        return Ok(BigUint::from(0_u8));
    }
    remaining_generator_packets(generator)?;
    let rate = pacing_rate(generator);
    let available_ticks = BigUint::from(ticks_from(
        generator.next_emission.departure_time_ns,
        image.stop_time_ns,
        rate.pacing_interval_ns,
    ));
    Ok(remaining_rate_pacing_ticks(generator)?.min(available_ticks))
}

fn rate_packets_within_ticks(
    generator: StagedGenerator<'_>,
    ticks: &BigUint,
) -> Result<u64, ValidationError> {
    let remaining_packets = remaining_generator_packets(generator)?;
    if ticks == &BigUint::from(0_u8) || remaining_packets == 0 {
        return Ok(0);
    }
    let rate = pacing_rate(generator);
    let remaining_bytes = rate.total_bytes - generator.bytes_emitted;
    let full_packets = BigUint::from(remaining_bytes / rate.packet_size_bytes);
    let partial_packet = !remaining_bytes.is_multiple_of(rate.packet_size_bytes);
    let scale = BigUint::from(rate.rate_denominator) * BigUint::from(1_000_000_000_u64);
    let tick_credit =
        BigUint::from(rate.rate_numerator_bits_per_second) * BigUint::from(rate.pacing_interval_ns);
    let full_packet_cost = BigUint::from(rate.packet_size_bytes) * BigUint::from(8_u8) * scale;
    let total_credit = BigUint::from(rate.credit_quanta) + ticks * tick_credit;
    let credit_limited = total_credit / full_packet_cost;
    let emitted_full = full_packets.clone().min(ticks.clone()).min(credit_limited);
    let emitted_all_full = emitted_full == full_packets;
    let mut emitted = u64::try_from(emitted_full).map_err(|_| {
        ValidationError::new(format!(
            "flow {:?} executable rate packet count exceeds u64",
            generator.flow
        ))
    })?;
    if partial_packet && emitted_all_full && remaining_rate_pacing_ticks(generator)? <= *ticks {
        emitted = emitted.checked_add(1).ok_or_else(|| {
            ValidationError::new(format!(
                "flow {:?} executable rate packet count exceeds u64",
                generator.flow
            ))
        })?;
    }
    Ok(emitted)
}

fn executable_rate_packets(
    image: &SimulationImage,
    generator: StagedGenerator<'_>,
) -> Result<u64, ValidationError> {
    rate_packets_within_ticks(generator, &executable_rate_pacing_ticks(image, generator)?)
}

fn rate_payload_allocations(
    image: &SimulationImage,
    generator: StagedGenerator<'_>,
) -> Result<u64, ValidationError> {
    let mut successor_ticks = executable_rate_pacing_ticks(image, generator)?;
    if successor_ticks == BigUint::from(0_u8) {
        return Ok(0);
    }
    successor_ticks -= 1_u8;
    rate_packets_within_ticks(generator, &successor_ticks)
}

fn executable_dcqcn_packets(
    image: &SimulationImage,
    generator: StagedGenerator<'_>,
) -> Result<u64, ValidationError> {
    let FlowGeneratorKind::Dcqcn(dcqcn) = generator.kind else {
        unreachable!("DCQCN packet capacity requires DCQCN state")
    };
    let fastest = with_rate_numerator(generator, dcqcn.controller.config.maximum_rate_bps);
    executable_rate_packets(image, generator.with_generator(&fastest))
}

fn executable_dcqcn_pacing_ticks(
    image: &SimulationImage,
    generator: StagedGenerator<'_>,
) -> Result<BigUint, ValidationError> {
    let FlowGeneratorKind::Dcqcn(dcqcn) = generator.kind else {
        unreachable!("DCQCN pacing capacity requires DCQCN state")
    };
    let slowest = with_rate_numerator(generator, dcqcn.controller.config.minimum_rate_bps);
    executable_rate_pacing_ticks(image, generator.with_generator(&slowest))
}

fn dcqcn_payload_allocations(
    image: &SimulationImage,
    generator: StagedGenerator<'_>,
) -> Result<u64, ValidationError> {
    let FlowGeneratorKind::Dcqcn(dcqcn) = generator.kind else {
        unreachable!("DCQCN payload capacity requires DCQCN state")
    };
    let fastest = with_rate_numerator(generator, dcqcn.controller.config.maximum_rate_bps);
    rate_payload_allocations(image, generator.with_generator(&fastest))
}

/// The device planner has no event index. Allow the entire grid for parked senders
/// there, and use the tighter checkpoint bound below for validation.
pub(crate) fn roce_grid_ticks(
    image: &SimulationImage,
    generator: &crate::FlowGeneratorState,
    roce: crate::RoceGenerator,
) -> u128 {
    let start = if roce.pacer_armed {
        generator.next_emission.departure_time_ns
    } else if generator.next_emission.status == GeneratorStatus::Blocked {
        roce.pacer.first_pacing_time_ns
    } else {
        return 0;
    };
    ticks_from(start, image.stop_time_ns, roce.pacer.pacing_interval_ns)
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
    let count = |ticks| {
        u64::try_from(ticks).map_err(|_| ValidationError::new("RoCE pacing tick count exceeds u64"))
    };
    if roce.pacer_armed || generator.next_emission.status != GeneratorStatus::Blocked {
        return count(roce_grid_ticks(image, &generator, roce));
    }
    let Some(first) = flow_index.first_admissible_event_time_ns else {
        return Ok(0);
    };
    // A stage release or feedback at or beyond a window park's floor may tick
    // immediately, off grid. Before the floor (itself on grid), the next grid
    // point also bounds that restart. Rewinds and PFC resumes use the next grid.
    let start = if generator.stage.is_some_and(|stage| !stage.activated)
        || roce.window_parked && first >= generator.next_emission.departure_time_ns
    {
        first
    } else {
        let Some(next) = crate::roce::restart_time_ns(&roce, first) else {
            return Ok(0);
        };
        next
    };
    count(ticks_from(
        start,
        image.stop_time_ns,
        roce.pacer.pacing_interval_ns,
    ))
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
    image: &SimulationImage,
    flow_index: &FlowIndex,
    rto_ns: u64,
    armed_deadline: Option<u64>,
    pacing_ticks: u64,
    feedback_packets: u64,
) -> Result<u64, ValidationError> {
    if rto_ns == 0 || (armed_deadline.is_none() && pacing_ticks == 0) {
        return Ok(0);
    }
    let Some(first) = flow_index.first_admissible_event_time_ns else {
        return Ok(0);
    };
    // An unarmed pair can start its timer chain immediately. Once armed, that
    // installation has been issued. Only the actual deadline can fire before
    // first + RTO, even if feedback replaces a distant imported deadline.
    // Every subsequent firing needs a full RTO after the preceding one.
    let start = armed_deadline.map_or(first, |deadline| deadline.min(first.saturating_add(rto_ns)));
    let timers = ticks_from(start, image.stop_time_ns, rto_ns);
    u64::try_from(u128::from(pacing_ticks) + u128::from(feedback_packets) + timers)
        .map_err(|_| ValidationError::new("RoCE timer installation bound exceeds u64"))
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

// A completed sender can still have retransmissions on the wire. Their
// ACKs need the same reverse channels, DRR allowance and PFC headroom.
fn resident_roce_data(image: &SimulationImage, index: &FlowIndex, flow: crate::FlowId) -> bool {
    index
        .packets_for_flow(image, flow)
        .any(|packet| matches!(packet.kind, PacketKind::RoceData(_)))
}

/// The largest feedback packet of a RoCE flow: an ACK or NACK (no CNP).
fn roce_feedback_max_bytes(image: &SimulationImage, flow: &FlowDescriptor) -> u64 {
    roce_receiver(image, flow).map_or(0, |receiver| receiver.ack_size_bytes)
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
) -> Result<FutureWork, ValidationError> {
    let mut service_bound = 0_u64;
    let mut timer_bound = 0_u64;
    for packet in executable_resident_packets(image, flow_index) {
        let flow = flow(image, packet.flow).expect("packet validation established the flow");
        // A packet whose only placement is an arrival at its destination
        // has no link service left, even at the inclusive endpoint.
        let position = flow_index.position(image, packet.id);
        if position.first_crossing != usize::MAX && position.first_selection == usize::MAX {
            continue;
        }
        for link_id in packet_route(flow, packet.kind) {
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
                tcp_future_data_max_frame(image, flow_index, generator, tcp)
            }
            FlowGeneratorKind::Rate(rate) => rate
                .packet_size_bytes
                .min(rate.total_bytes - generator.bytes_emitted),
            FlowGeneratorKind::Dcqcn(dcqcn) => dcqcn
                .rate
                .packet_size_bytes
                .min(dcqcn.rate.total_bytes - generator.bytes_emitted),
            FlowGeneratorKind::Roce(roce) => roce_future_data_max_bytes(roce),
        };
        for link_id in &flow.route {
            let link = link(image, *link_id).expect("flow validation established the route link");
            let delay = link
                .delay_ns(maximum_packet_size_bytes)
                .map_err(|error| {
                    ValidationError::new(format!(
                        "link {:?} delay overflows for flow {:?} generator packet size {maximum_packet_size_bytes}: {error}",
                        link.id, flow.id
                    ))
                })?;
            let flow_delay = delay.checked_mul(remaining).ok_or_else(|| {
                ValidationError::new(format!(
                    "conservative service-time bound overflows for flow {:?} generator on link {:?}",
                    flow.id, link.id
                ))
            })?;
            service_bound = service_bound.checked_add(flow_delay).ok_or_else(|| {
                ValidationError::new(format!(
                    "conservative service-time bound overflows for flow {:?} generator on link {:?}",
                    flow.id, link.id
                ))
            })?;
        }
    }
    let work = future_work(image, flow_index)?;
    for generator in image.host_states.iter().flat_map(staged_generators) {
        let flow = flow(image, generator.flow).expect("generator validation established the flow");
        // Resident replies were charged above. Each resident or future data packet
        // can generate at most one new reply, including on a marked queue pair.
        let feedback_size_bytes = match generator.kind {
            FlowGeneratorKind::Dcqcn(dcqcn) => dcqcn.cnp_size_bytes,
            FlowGeneratorKind::Roce(_) => roce_feedback_max_bytes(image, flow),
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
    for (channel_index, frames) in work.pfc_by_channel.iter().copied().enumerate() {
        if frames == 0 {
            continue;
        }
        let reverse_delay = image.channels[channel_index].min_delay_ns;
        let pfc_delay = reverse_delay.checked_mul(frames).ok_or_else(|| {
            ValidationError::new(format!(
                "PFC reverse-lane time bound overflows for channel {channel_index} with {frames} frames"
            ))
        })?;
        service_bound = service_bound.checked_add(pfc_delay).ok_or_else(|| {
            ValidationError::new(format!(
                "PFC reverse-lane time bound overflows while adding channel {channel_index}"
            ))
        })?;
    }
    // validate_events established key order. Include pending events
    // beyond the stop, since these can be present in an imported save.
    let maximum_initial_time = image
        .initial_events
        .last()
        .map_or(0, |event| event.key.time_ns);
    let latest = image.stop_time_ns.max(maximum_initial_time);
    latest
        .checked_add(service_bound)
        .and_then(|time| time.checked_add(timer_bound))
        .ok_or_else(|| {
            let service = if work.pfc_by_channel.iter().any(|&frames| frames != 0) {
                "service including PFC"
            } else {
                "service"
            };
            ValidationError::new(format!(
                "time {latest} plus conservative service and timer horizon ({service_bound} ns {service}, {timer_bound} ns timers) exceeds u64"
            ))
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
    let route = packet_route(flow, packet.kind);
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

struct FutureWork {
    data_by_flow: Vec<u64>,
    feedback_by_flow: Vec<u64>,
    pfc_by_node: Vec<u64>,
    pfc_by_channel: Vec<u64>,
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
            match &queue.pfc {
                None => continue,
                Some(crate::SwitchLinkControl::Pfc(pfc)) => {
                    for ingress in &pfc.ingresses {
                        entering
                            .entry((ingress.controlled_link, owner.id))
                            .or_default();
                    }
                }
                Some(crate::SwitchLinkControl::Credit(credit)) => {
                    for ingress in &credit.ingresses {
                        entering
                            .entry((ingress.controlled_link, owner.id))
                            .or_default();
                    }
                }
            }
        }
    }
    for (index, flow) in image.flows.iter().enumerate() {
        for (route, data) in [(&flow.route, true), (&flow.reverse_route, false)] {
            for pair in route.windows(2) {
                let Some(lists) =
                    link(image, pair[1]).and_then(|next| entering.get_mut(&(pair[0], next.source)))
                else {
                    continue;
                };
                let list = if data { &mut lists.0 } else { &mut lists.1 };
                if list.last() != Some(&index) {
                    list.push(index);
                }
            }
        }
    }
    entering
}

fn future_work(
    image: &SimulationImage,
    flow_index: &FlowIndex,
) -> Result<FutureWork, ValidationError> {
    let mut data_by_flow = vec![0_u64; image.flows.len()];
    let mut feedback_by_flow = vec![0_u64; image.flows.len()];
    let resident_packets = executable_resident_packets(image, flow_index);
    for packet in &resident_packets {
        let counts = if packet.kind.is_data() {
            &mut data_by_flow
        } else {
            &mut feedback_by_flow
        };
        let count = &mut counts[packet.flow.0 as usize];
        *count = count
            .checked_add(1)
            .ok_or_else(|| ValidationError::new("packet count exceeds the u64 counter domain"))?;
    }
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
            FlowGeneratorKind::Dcqcn(_) | FlowGeneratorKind::Roce(_) => {
                // Unreliable DCQCN may send a CNP. RoCE may send an ACK or NACK
                // with the ECN echo. Both have at most one reply per data arrival.
                let index = generator.flow.0 as usize;
                let count = executable_generator_packets(image, flow_index, generator)?;
                add_packet_count(&mut data_by_flow[index], count)?;
                add_packet_count(&mut feedback_by_flow[index], data_by_flow[index])?;
            }
        }
    }
    // Grouped after the counting loop above so that a resident whose flow is outside the dense
    // table still reaches that loop's direct index first, exactly as before.
    let resident_groups = ResidentFlowGroups::build(image, &resident_packets);
    // Built at the first PFC monitor, so an image without one never builds it.
    let mut entering = None;
    let mut pfc_by_node = vec![0_u64; image.nodes.len()];
    let mut pfc_by_channel = vec![0_u64; image.channels.len()];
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
            let mut controller_frames = 0_u64;
            let (data_flows, feedback_flows) = entering
                .get_or_insert_with(|| pfc_entering_flows(image))
                .get(&(ingress.controlled_link, owner.id))
                .map_or((&[][..], &[][..]), |(data, feedback)| {
                    (data.as_slice(), feedback.as_slice())
                });
            // The packets of one flow and kind that can still enter the controller.
            let reachable = |flow: &FlowDescriptor, data: bool| -> Result<u64, ValidationError> {
                let route = if data {
                    &flow.route
                } else {
                    &flow.reverse_route
                };
                let past_resident = u64::try_from(
                    resident_groups
                        .group(image, &resident_packets, flow.id)
                        .filter(|packet| {
                            if data {
                                packet.kind.is_data()
                            } else {
                                packet.kind.is_feedback()
                            }
                        })
                        .filter(|packet| {
                            route
                                .iter()
                                .position(|link| *link == ingress.controlled_link)
                                .is_none_or(|index| {
                                    !flow_index.position(image, packet.id).can_cross(index)
                                })
                        })
                        .count(),
                )
                .map_err(|_| ValidationError::new("PFC resident packet count exceeds u64"))?;
                let total = if data {
                    data_by_flow[flow.id.0 as usize]
                } else {
                    feedback_by_flow[flow.id.0 as usize]
                };
                Ok(total.checked_sub(past_resident).expect(
                    "resident data and feedback counts are included in the per-flow totals",
                ))
            };
            // Flow by flow, as the union of the two lists (both in flow order), so the counters
            // see the same additions in the same order as a pass over every flow would.
            let mut data_flows = data_flows.iter().copied().peekable();
            let mut feedback_flows = feedback_flows.iter().copied().peekable();
            while let Some(index) = match (data_flows.peek(), feedback_flows.peek()) {
                (Some(&data), Some(&feedback)) => Some(data.min(feedback)),
                (Some(&data), None) => Some(data),
                (None, Some(&feedback)) => Some(feedback),
                (None, None) => None,
            } {
                let flow = &image.flows[index];
                let mut monitored_packets = 0_u64;
                // Data is monitored in the flow's class, receiver feedback in its feedback class.
                if data_flows.next_if_eq(&index).is_some()
                    && ingress.xoff_threshold_bytes[usize::from(flow.priority)] != 0
                {
                    add_packet_count(&mut monitored_packets, reachable(flow, true)?)?;
                }
                if feedback_flows.next_if_eq(&index).is_some()
                    && ingress.xoff_threshold_bytes[usize::from(flow.feedback_priority)] != 0
                {
                    add_packet_count(&mut monitored_packets, reachable(flow, false)?)?;
                }
                let frames = monitored_packets
                    .checked_mul(2)
                    .ok_or_else(|| ValidationError::new("PFC control-frame bound exceeds u64"))?;
                add_packet_count(&mut controller_frames, frames)?;
            }
            for priority in 0..8 {
                if ingress.xoff_threshold_bytes[priority] != 0 && ingress.pause_asserted[priority] {
                    add_packet_count(&mut controller_frames, 1)?;
                }
            }
            add_packet_count(&mut pfc_by_node[owner.id.0 as usize], controller_frames)?;
            add_packet_count(
                &mut pfc_by_channel[ingress.control_channel_index as usize],
                controller_frames,
            )?;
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
            let mut controller_frames = 0_u64;
            let (data_flows, feedback_flows) = entering
                .get_or_insert_with(|| pfc_entering_flows(image))
                .get(&(ingress.controlled_link, owner.id))
                .map_or((&[][..], &[][..]), |(data, feedback)| {
                    (data.as_slice(), feedback.as_slice())
                });
            let reachable = |flow: &FlowDescriptor, data: bool| -> Result<u64, ValidationError> {
                let route = if data {
                    &flow.route
                } else {
                    &flow.reverse_route
                };
                let past_resident = u64::try_from(
                    resident_groups
                        .group(image, &resident_packets, flow.id)
                        .filter(|packet| {
                            if data {
                                packet.kind.is_data()
                            } else {
                                packet.kind.is_feedback()
                            }
                        })
                        .filter(|packet| {
                            route
                                .iter()
                                .position(|link| *link == ingress.controlled_link)
                                .is_none_or(|index| {
                                    !flow_index.position(image, packet.id).can_cross(index)
                                })
                        })
                        .count(),
                )
                .map_err(|_| ValidationError::new("credit resident packet count exceeds u64"))?;
                let total = if data {
                    data_by_flow[flow.id.0 as usize]
                } else {
                    feedback_by_flow[flow.id.0 as usize]
                };
                Ok(total.checked_sub(past_resident).expect(
                    "resident data and feedback counts are included in the per-flow totals",
                ))
            };
            for &index in data_flows {
                add_packet_count(
                    &mut controller_frames,
                    reachable(&image.flows[index], true)?,
                )?;
            }
            for &index in feedback_flows {
                add_packet_count(
                    &mut controller_frames,
                    reachable(&image.flows[index], false)?,
                )?;
            }
            if ingress.pending_return_units != 0 {
                add_packet_count(&mut controller_frames, 1)?;
            }
            add_packet_count(&mut pfc_by_node[owner.id.0 as usize], controller_frames)?;
            add_packet_count(
                &mut pfc_by_channel[ingress.control_channel_index as usize],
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
        for link_id in packet_route(flow, PacketKind::Data) {
            let route_link = link(image, *link_id).expect("flow validation established the link");
            add_packet_count(
                &mut departed_by_node[route_link.source.0 as usize],
                *data_count,
            )?;
            add_packet_count(
                &mut traversing_by_node[route_link.source.0 as usize],
                *data_count,
            )?;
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
    if let FlowGeneratorKind::Rate(rate) = generator.kind {
        if generator.bytes_emitted > rate.total_bytes {
            return Err(ValidationError::new(format!(
                "flow {:?} rate source emitted byte state exceeds total bytes {}",
                generator.flow, rate.total_bytes
            )));
        }
        let expected_bytes = u128::from(generator.packets_emitted)
            .checked_mul(u128::from(rate.packet_size_bytes))
            .map(|bytes| bytes.min(u128::from(rate.total_bytes)))
            .ok_or_else(|| {
                ValidationError::new(format!(
                    "flow {:?} rate source byte bookkeeping exceeds u128",
                    generator.flow
                ))
            })?;
        if u128::from(generator.bytes_emitted) != expected_bytes {
            return Err(ValidationError::new(format!(
                "flow {:?} rate source records {} emitted bytes, expected {expected_bytes}",
                generator.flow, generator.bytes_emitted
            )));
        }
        return Ok((rate.total_bytes - generator.bytes_emitted).div_ceil(rate.packet_size_bytes));
    }
    if let FlowGeneratorKind::Dcqcn(dcqcn) = generator.kind {
        let rate = dcqcn.rate;
        if generator.bytes_emitted > rate.total_bytes {
            return Err(ValidationError::new(format!(
                "flow {:?} DCQCN emitted byte state exceeds total bytes {}",
                generator.flow, rate.total_bytes
            )));
        }
        let expected_bytes = u128::from(generator.packets_emitted)
            .checked_mul(u128::from(rate.packet_size_bytes))
            .map(|bytes| bytes.min(u128::from(rate.total_bytes)))
            .ok_or_else(|| {
                ValidationError::new(format!(
                    "flow {:?} DCQCN byte bookkeeping exceeds u128",
                    generator.flow
                ))
            })?;
        if u128::from(generator.bytes_emitted) != expected_bytes {
            return Err(ValidationError::new(format!(
                "flow {:?} DCQCN records {} emitted bytes, expected {expected_bytes}",
                generator.flow, generator.bytes_emitted
            )));
        }
        return Ok((rate.total_bytes - generator.bytes_emitted).div_ceil(rate.packet_size_bytes));
    }
    if let FlowGeneratorKind::Roce(roce) = generator.kind {
        // First transmissions only: the nominal packets from the high-water mark on.
        let pacer = roce.pacer;
        if generator.bytes_emitted > pacer.total_bytes {
            return Err(ValidationError::new(format!(
                "flow {:?} RoCE emitted byte state exceeds total bytes {}",
                generator.flow, pacer.total_bytes
            )));
        }
        let expected_bytes = u128::from(generator.packets_emitted)
            .checked_mul(u128::from(pacer.mtu_bytes))
            .map(|bytes| bytes.min(u128::from(pacer.total_bytes)))
            .ok_or_else(|| {
                ValidationError::new(format!(
                    "flow {:?} RoCE byte bookkeeping exceeds u128",
                    generator.flow
                ))
            })?;
        if u128::from(generator.bytes_emitted) != expected_bytes {
            return Err(ValidationError::new(format!(
                "flow {:?} RoCE records {} emitted bytes, expected {expected_bytes}",
                generator.flow, generator.bytes_emitted
            )));
        }
        return Ok((pacer.total_bytes - generator.bytes_emitted).div_ceil(pacer.mtu_bytes));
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
        let remaining = tcp.total_bytes - tcp.next_sequence;
        return Ok(if remaining == 0 {
            0
        } else {
            1 + (remaining - 1) / tcp.mss_bytes
        });
    };
    let total = match constant.termination {
        GeneratorTermination::Bytes(bytes) => {
            if bytes == 0 {
                0
            } else {
                1 + (bytes - 1) / constant.packet_size_bytes
            }
        }
        GeneratorTermination::DurationNs(duration_ns) => {
            if duration_ns == 0 {
                0
            } else {
                1 + (duration_ns - 1) / constant.interval_ns
            }
        }
    };
    total
        .checked_mul(constant.packet_size_bytes)
        .ok_or_else(|| {
            ValidationError::new(format!(
                "flow {:?} generator byte total exceeds u64",
                generator.flow
            ))
        })?;
    let expected_bytes = generator
        .packets_emitted
        .checked_mul(constant.packet_size_bytes)
        .ok_or_else(|| {
            ValidationError::new(format!(
                "flow {:?} generator byte bookkeeping exceeds u64",
                generator.flow
            ))
        })?;
    if generator.bytes_emitted != expected_bytes {
        return Err(ValidationError::new(format!(
            "flow {:?} generator records {} emitted bytes, expected {expected_bytes}",
            generator.flow, generator.bytes_emitted
        )));
    }
    total.checked_sub(generator.packets_emitted).ok_or_else(|| {
        ValidationError::new(format!(
            "flow {:?} generator emitted {} packets, exceeding constant total {total}",
            generator.flow, generator.packets_emitted
        ))
    })
}

fn executable_generator_packets(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    generator: StagedGenerator<'_>,
) -> Result<u64, ValidationError> {
    if matches!(generator.kind, FlowGeneratorKind::Rate(_))
        && matches!(
            generator.next_emission.status,
            GeneratorStatus::Scheduled | GeneratorStatus::Blocked
        )
    {
        return executable_rate_packets(image, generator);
    }
    if matches!(generator.kind, FlowGeneratorKind::Dcqcn(_))
        && matches!(
            generator.next_emission.status,
            GeneratorStatus::Scheduled | GeneratorStatus::Blocked
        )
    {
        return executable_dcqcn_packets(image, generator);
    }
    if let FlowGeneratorKind::Roce(roce) = generator.kind {
        remaining_generator_packets(generator)?;
        return remaining_roce_ticks(image, flow_index, generator, roce);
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
    let Some(first) = flow_index.first_admissible_event_time_ns else {
        return Some(0);
    };
    let extra = flow_index
        .preloaded_tcp_acks(generator.flow)
        .extra_triggers(generator.next_emission.status);
    (image.stop_time_ns - first)
        .checked_add(1)?
        .checked_add(extra)
}

/// A Scheduled emission beyond the stop time cannot install a timer in this run.
fn tcp_timer_install_upper_bound(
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
        return Ok(0);
    };
    if tcp.highest_ack >= tcp.total_bytes
        || generator.next_emission.status == GeneratorStatus::Scheduled
            && generator.next_emission.departure_time_ns > image.stop_time_ns
    {
        return Ok(0);
    }
    tcp_trigger_upper_bound(image, flow_index, generator).ok_or_else(|| {
        ValidationError::new(format!(
            "flow {:?} TCP finite-run timer installation bound exceeds u64",
            generator.flow
        ))
    })
}

fn validate_tcp_timer_capacity(
    image: &SimulationImage,
    flow_index: &FlowIndex,
    generator: StagedGenerator<'_>,
    tcp: crate::TcpGenerator,
) -> Result<(), ValidationError> {
    let installations = tcp_timer_install_upper_bound(image, flow_index, generator)?;
    if tcp.timer_generation.checked_add(installations).is_none() {
        return Err(ValidationError::new(format!(
            "flow {:?} TCP timer generation {} overflows with remaining upper bound {installations}",
            generator.flow, tcp.timer_generation
        )));
    }
    Ok(())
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
    tcp_trigger_upper_bound(image, flow_index, generator)
        .and_then(|count| count.checked_mul(2))
        .and_then(|extra| remaining.checked_add(extra))
        .ok_or_else(|| {
            ValidationError::new(format!(
                "flow {:?} TCP finite-run attempt bound exceeds u64",
                generator.flow
            ))
        })
}

fn add_packet_count(total: &mut u64, count: u64) -> Result<(), ValidationError> {
    *total = total
        .checked_add(count)
        .ok_or_else(|| ValidationError::new("packet count exceeds the u64 counter domain"))?;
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
    for (lane, channel) in image.channels.iter().enumerate() {
        let target = channel.target.0 as usize;
        if image.nodes[target].kind != NodeKind::Host {
            continue;
        }
        let (total, largest) = &mut bounds[target];
        let mut frames = u128::from(work.pfc_by_channel[lane]);
        if !actions.is_empty() {
            for priority in 0..8 {
                if let Some(pending) = actions.get(&(lane as u32, priority)) {
                    let pauses = pending.iter().filter(|&&pause| pause).count();
                    frames += pauses as u128;
                    // Every imported RESUME may need its own wakeup, even
                    // if another PAUSE prevents it from starting service.
                    *total += (pending.len() - pauses) as u128;
                }
            }
        }
        *total += frames;
        *largest = (*largest).max(frames);
    }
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
        for link_id in packet_route(flow, PacketKind::Data) {
            let route_link = link(image, *link_id).expect("flow validation established the link");
            transmissions_by_node[route_link.source.0 as usize] += u128::from(*data_count);
        }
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
        let mut resident_roce_data = 0_u128;
        let mut roce_data = 0_u128;
        let mut send_timer_slots = 0_u128;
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
                FlowGeneratorKind::Rate(_) => {
                    let ticks = executable_rate_pacing_ticks(image, generator)?;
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
                FlowGeneratorKind::Dcqcn(_) => {
                    let pacing_ticks = executable_dcqcn_pacing_ticks(image, generator)?;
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
                    resident_roce_data += u128::from(work.data_by_flow[slot] - pacing_ticks);
                    roce_data += u128::from(work.data_by_flow[slot]);
                    let feedback_packets = work.feedback_by_flow[slot];
                    let timers = roce_timer_installations(
                        image,
                        flow_index,
                        roce.rto_ns,
                        (roce.snd_una < generator.bytes_emitted).then_some(roce.rto_deadline_ns),
                        pacing_ticks,
                        feedback_packets,
                    )?;
                    if roce.rto_ns != 0 {
                        send_timer_slots += u128::from(pacing_ticks);
                    }
                    let restarts = roce_restart_ticks(roce, pacing_ticks);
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
            };
            emissions_by_node[owner.id.0 as usize] += u128::from(emissions);
        }
        // The route pass charges every resident packet at its source. Count the
        // entire host queue conservatively when other traffic shares it.
        let slot = owner.id.0 as usize;
        let queued = state.queue.len() as u128;
        if state.credit_state().is_some() {
            // On a credit-controlled host, an enqueue while credit-parked can schedule a
            // same-instant `TxReady` that parks without transmitting, and each imported
            // `CreditReturn` on a reverse channel can wake a parked queue.
            let imported_wakeups: u128 = image
                .channels
                .iter()
                .enumerate()
                .filter(|(_, channel)| channel.target == owner.id)
                .map(|(lane, _)| {
                    u128::from(
                        credit_inflight
                            .imported_returns_by_channel
                            .get(&(lane as u32))
                            .copied()
                            .unwrap_or(0),
                    )
                })
                .sum();
            emissions_by_node[slot] += transmissions_by_node[slot] + imported_wakeups;
        } else if state.pfc_state().is_some() {
            // One potential reply per remaining data arrival, plus replies
            // already issued. Both kinds of started transmission have spent
            // TxReady, TxComplete and RemoteArrival at this host.
            let resident_replies = state
                .roce_receivers
                .as_deref()
                .unwrap_or_default()
                .iter()
                .map(|receiver| {
                    let i = receiver.flow.0 as usize;
                    u128::from(work.feedback_by_flow[i] - work.data_by_flow[i])
                })
                .sum::<u128>();
            // Paced sends and completions test eligibility after all PAUSEs.
            // Other traffic, including phase-0 replies, may wake a paused queue.
            let other = transmissions_by_node[slot] - roce_data - resident_replies;
            let started = (resident_roce_data + resident_replies).saturating_sub(queued);
            transmissions_by_node[slot] -= started;
            if transmissions_by_node[slot] != 0 {
                // A runtime RESUME can lose its wakeup only to a PAUSE on
                // another lane. Same-lane PAUSEs come first (phase 0 before
                // phase 2, equal delay, older sequence for imported frames).
                // Every such race uses a distinct frame outside the busiest lane.
                let (total, largest) = pfc_wakeups
                    .get_or_insert_with(|| host_pfc_wakeup_bounds(image, work, actions))[slot];
                let wakeups = other + total - largest;
                // The unarmed timer grid includes the first installation.
                // Each subsequent send-side installation needs a distinct
                // disarming reply, which cannot itself install a timer. Thus
                // the separate per-send allowance can cover extra wakeups.
                emissions_by_node[slot] += wakeups.saturating_sub(send_timer_slots);
            }
        } else if resident_roce_data != 0 {
            let local = queued + u128::from(state.in_service.is_some());
            transmissions_by_node[slot] -= resident_roce_data.saturating_sub(local);
        }
    }
    for (node_index, pfc_frames) in work.pfc_by_node.iter().copied().enumerate() {
        emissions_by_node[node_index] += u128::from(pfc_frames);
    }
    let owned_sequences = payload_sequences_by_owner(image);
    for node in &image.nodes {
        let next = match node.kind {
            NodeKind::Host => image.host_states[node.state_slot as usize].next_origin_seq,
            NodeKind::Switch => image.switch_states[node.state_slot as usize].next_origin_seq,
        };
        if let Some(existing) = maximum.get(&node.id) {
            if next <= *existing {
                return Err(ValidationError::new(format!(
                    "node {:?} next origin sequence {next} does not advance existing sequence {existing}",
                    node.id
                )));
            }
        }
        if node.kind == NodeKind::Switch {
            for sequence in owned_sequences[node.id.0 as usize].iter().copied() {
                if sequence >= next {
                    return Err(ValidationError::new(format!(
                        "switch node {:?} PFC payload sequence {sequence} is not below next origin sequence {next}",
                        node.id
                    )));
                }
            }
        }
        let transmission_events =
            possible_generated_events(node.id, transmissions_by_node[node.id.0 as usize])?;
        let emission_events =
            u64::try_from(emissions_by_node[node.id.0 as usize]).map_err(|_| {
                ValidationError::new(format!(
                    "node {:?} generated-event count exceeds u64",
                    node.id
                ))
            })?;
        let generated = transmission_events
            .checked_add(emission_events)
            .ok_or_else(|| {
                ValidationError::new(format!(
                    "node {:?} generated-event count exceeds u64",
                    node.id
                ))
            })?;
        if work.pfc_by_node[node.id.0 as usize] != 0 && generated != 0 {
            let last_sequence = next.checked_add(generated - 1).ok_or_else(|| {
                ValidationError::new(format!(
                    "switch node {:?} PFC payload sequence reservation exceeds u64",
                    node.id
                ))
            })?;
            let node_count = u64::try_from(image.nodes.len()).unwrap_or(u64::MAX);
            if PayloadId::from_node_sequence(node.id, node_count, last_sequence).is_none() {
                return Err(ValidationError::new(format!(
                    "switch node {:?} PFC payload identity space overflows by sequence {last_sequence}",
                    node.id
                )));
            }
        }
        if next.checked_add(generated).is_none() {
            return Err(ValidationError::new(format!(
                "node {:?} origin sequence space overflows while reserving {generated} generated events",
                node.id,
            )));
        }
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
            let owner = packet.id.0 % node_count;
            let sequence = packet.id.0 / node_count;
            let flow = flow(image, packet.flow).expect("packet validation established the flow");
            if matches!(
                packet.kind,
                PacketKind::Pfc(_) | PacketKind::CreditReturn(_)
            ) {
                let control_origin = flow_index
                    .pfc_arrival_origins
                    .get(&packet.id)
                    .copied()
                    .flatten();
                if control_origin != Some(NodeId(owner)) {
                    let label = match packet.kind {
                        PacketKind::Pfc(_) => "PFC",
                        PacketKind::CreditReturn(_) => "credit-return",
                        _ => unreachable!(),
                    };
                    return Err(ValidationError::new(format!(
                        "{label} packet {:?} is not allocated by its control-lane origin {:?}",
                        packet.id, control_origin
                    )));
                }
            } else if packet.kind.is_data() && owner != flow.source.0 {
                return Err(ValidationError::new(format!(
                    "data packet {:?} for flow {:?} is not allocated by source node {:?}",
                    packet.id, flow.id, flow.source
                )));
            } else if packet.kind.is_feedback() && owner != flow.target.0 {
                return Err(ValidationError::new(format!(
                    "feedback packet {:?} for flow {:?} is not allocated by target node {:?}",
                    packet.id, flow.id, flow.target
                )));
            }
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
                FlowGeneratorKind::Rate(_) => rate_payload_allocations(image, generator)?,
                FlowGeneratorKind::Dcqcn(_) => dcqcn_payload_allocations(image, generator)?,
                FlowGeneratorKind::Roce(_) => {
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
        for receiver in &state.dcqcn_receivers {
            allocations = allocations
                .checked_add(work.data_by_flow[receiver.flow.0 as usize])
                .ok_or_else(|| {
                    ValidationError::new(format!(
                        "node {:?} generated DCQCN CNP count exceeds u64",
                        owner.id
                    ))
                })?;
        }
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
        if state.next_payload_seq < consumed_sequences {
            return Err(ValidationError::new(format!(
                "node {:?} next payload sequence {} is below generator allocation lower bound {consumed_sequences}",
                owner.id, state.next_payload_seq
            )));
        }
        if allocations == 0 {
            continue;
        }
        let end_sequence = state
            .next_payload_seq
            .checked_add(allocations)
            .ok_or_else(|| {
                payload_reservation_error(owner.id, state.next_payload_seq, allocations)
            })?;
        let last_sequence = end_sequence - 1;
        if allocate_payload_id(owner.id, node_count, last_sequence).is_none() {
            return Err(payload_reservation_error(
                owner.id,
                state.next_payload_seq,
                allocations,
            ));
        }
        for (sequence, payload) in &payload_sequences_by_owner[owner.id.0 as usize] {
            if (state.next_payload_seq..end_sequence).contains(sequence) {
                if packet(image, *payload).is_none() {
                    return Err(ValidationError::new(format!(
                        "node {:?} imported timeout overlaps a future payload {payload:?}",
                        owner.id
                    )));
                }
                return Err(ValidationError::new(format!(
                    "node {:?} future payload sequence {sequence} collides with initial packet {:?}",
                    owner.id, payload
                )));
            }
        }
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

fn allocate_payload_id(source: NodeId, node_count: u64, sequence: u64) -> Option<PayloadId> {
    PayloadId::from_node_sequence(source, node_count, sequence)
}

fn possible_emission_links(image: &SimulationImage) -> BTreeSet<LinkId> {
    let mut links = image
        .initial_packets
        .iter()
        .filter(|packet| !packet.kind.is_control_frame())
        .flat_map(|packet| {
            flow(image, packet.flow)
                .into_iter()
                .flat_map(|flow| packet_route(flow, packet.kind).iter().copied())
        })
        .collect::<BTreeSet<_>>();
    links.extend(
        image
            .host_states
            .iter()
            .flat_map(staged_generators)
            .filter(|generator| {
                remaining_generator_packets(*generator).is_ok_and(|count| count > 0)
            })
            .filter_map(|generator| flow(image, generator.flow))
            .flat_map(|flow| flow.route.iter().copied()),
    );
    links
}

fn possible_generated_events(source: NodeId, transmissions: u128) -> Result<u64, ValidationError> {
    let transmissions = u64::try_from(transmissions).map_err(|_| {
        ValidationError::new(format!("node {source:?} generated-event count exceeds u64"))
    })?;
    transmissions.checked_mul(3).ok_or_else(|| {
        ValidationError::new(format!("node {source:?} generated-event count exceeds u64"))
    })
}

fn flow_route_contains_source(
    image: &SimulationImage,
    flow: &FlowDescriptor,
    packet_kind: PacketKind,
    source: NodeId,
) -> bool {
    flow_egress_at(image, flow, packet_kind, source).is_some()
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

pub(crate) fn event_egress(image: &SimulationImage, event: &crate::Event) -> Option<LinkId> {
    let packet = packet(image, event.payload)?;
    let flow = flow(image, packet.flow)?;
    flow_egress_at(image, flow, packet.kind, event.target)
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
    let route = packet_route(flow, packet.kind);
    let index = route.iter().position(|link_id| *link_id == egress)?;
    route_target(image, route, index, packet_terminal(flow, packet.kind))
}

pub(crate) fn packet_incoming_link_at(
    image: &SimulationImage,
    packet: &crate::PacketDescriptor,
    target: NodeId,
) -> Option<LinkId> {
    let flow = flow(image, packet.flow)?;
    let route = packet_route(flow, packet.kind);
    let terminal = packet_terminal(flow, packet.kind);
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
        PacketKind::Data | PacketKind::TcpData(_) | PacketKind::RoceData(_) => &flow.route,
        PacketKind::Feedback
        | PacketKind::TcpAck(_)
        | PacketKind::Pfc(_)
        | PacketKind::CreditReturn(_)
        | PacketKind::DcqcnCnp(_)
        | PacketKind::RoceAck(_)
        | PacketKind::RoceNack(_) => &flow.reverse_route,
        PacketKind::RocePacingTimer | PacketKind::StageNotify => &[],
    }
}

fn packet_terminal(flow: &FlowDescriptor, packet_kind: PacketKind) -> NodeId {
    match packet_kind {
        PacketKind::Data
        | PacketKind::TcpData(_)
        | PacketKind::RoceData(_)
        | PacketKind::StageNotify => flow.target,
        PacketKind::Feedback
        | PacketKind::TcpAck(_)
        | PacketKind::Pfc(_)
        | PacketKind::CreditReturn(_)
        | PacketKind::DcqcnCnp(_)
        | PacketKind::RoceAck(_)
        | PacketKind::RoceNack(_)
        | PacketKind::RocePacingTimer => flow.source,
    }
}

fn gcd_u64(mut left: u64, mut right: u64) -> u64 {
    while right != 0 {
        let remainder = left % right;
        left = right;
        right = remainder;
    }
    left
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
        let first = super::future_work(image, flow_index);
        let second = super::future_work(image, flow_index);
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
            let indexed = tcp_future_data_max_frame(image, &flow_index, generator, tcp);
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
            stage_streams: Vec::new(),
        };
        assert!(
            super::possible_emission_links(&image).is_empty(),
            "neither PFC nor CreditReturn control frames may appear in possible_emission_links"
        );
    }
}
