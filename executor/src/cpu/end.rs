//! The result of the multicore engine: what its processes hold at the end of a run.
//!
//! Aeneas translates this file to Lean, so each function has at most one loop. `input` is the image,
//! as in `start.rs`.

use super::*;
use crate::adaptive::AdaptiveState;
use crate::fel::{PendingHeap, TimerMap};
use crate::packet_store::Resident;
use crate::result::{RunParts, SprayParts, run_result};
use crate::scalar::{LocalNodeState, SprayRuntime};
use crate::{FlowId, SprayFlowState};

pub(super) fn assemble_result<H: PendingHeap, M: TimerMap>(
    input: &SimulationImage,
    lps: Vec<CpuLp<'_, H, M>>,
    observation_mode: ObservationMode,
) -> Result<RunResult, ExecutionError> {
    let all = gather_lps(input, lps)?;
    Ok(run_result(RunParts {
        host_states: owned_states(all.host_states),
        switch_states: owned_states(all.switch_states),
        summary: all.summary,
        resident_packets: with_segments(all.resident_packets, &all.tcp_segment_ledger),
        observed_packets: all.observed_packets,
        departures: all.departures,
        arrivals: all.arrivals,
        diagnostics: match observation_mode {
            ObservationMode::Summary => None,
            ObservationMode::Full => Some(DiagnosticPlanes {
                tcp_transitions: all.tcp_transitions,
                aqm_transitions: all.aqm_transitions,
                mechanism_transitions: all.mechanism_transitions,
            }),
        },
        pending_events: all.pending_events,
        spray: all.spray,
    }))
}

fn owned_states<T>(states: Vec<Option<T>>) -> Vec<T> {
    let mut owned = Vec::with_capacity(states.len());
    for state in states {
        match state {
            Some(state) => owned.push(state),
            None => panic!("every state has one LP owner"),
        }
    }
    owned
}

/// What all processes hold, used to assemble a full `RunResult` or a partition's slice. Packets and
/// pending events are in canonical order, the rows are not. TCP segment-ledger seeds stay separate
/// from resident packets.
pub(super) struct GatheredLps {
    pub(super) host_states: Vec<Option<crate::HostState>>,
    pub(super) switch_states: Vec<Option<crate::SwitchState>>,
    pub(super) summary: RunSummary,
    pub(super) resident_packets: Vec<PacketDescriptor>,
    pub(super) tcp_segment_ledger: Vec<PacketDescriptor>,
    pub(super) observed_packets: BTreeMap<PayloadId, PacketDescriptor>,
    pub(super) departures: Vec<(EventKey, PacketDeparture)>,
    pub(super) arrivals: Vec<(EventKey, PacketArrivalObservation)>,
    pub(super) tcp_transitions: Vec<crate::TcpTransitionRecord>,
    pub(super) aqm_transitions: Vec<crate::AqmTransitionRecord>,
    pub(super) mechanism_transitions: Vec<crate::MechanismTransitionRecord>,
    pub(super) pending_events: Vec<Event>,
    pub(super) spray: Option<SprayParts>,
    /// The memory of each switch under adaptive routing.
    switches: Vec<AdaptiveState>,
}

fn absent<T>(count: usize) -> Vec<Option<T>> {
    let mut list = Vec::with_capacity(count);
    while list.len() < count {
        list.push(None);
    }
    list
}

pub(super) fn gather_lps<H: PendingHeap, M: TimerMap>(
    input: &SimulationImage,
    lps: Vec<CpuLp<'_, H, M>>,
) -> Result<GatheredLps, ExecutionError> {
    let mut all = GatheredLps {
        host_states: absent(input.host_states.len()),
        switch_states: absent(input.switch_states.len()),
        summary: RunSummary::default(),
        resident_packets: Vec::new(),
        tcp_segment_ledger: Vec::new(),
        observed_packets: BTreeMap::new(),
        departures: Vec::new(),
        arrivals: Vec::new(),
        tcp_transitions: Vec::new(),
        aqm_transitions: Vec::new(),
        mechanism_transitions: Vec::new(),
        pending_events: Vec::new(),
        spray: None,
        switches: match &input.spray {
            Some(plan) => plan.switches.clone(),
            None => Vec::new(),
        },
    };
    let mut sprayed = Vec::new();
    gather(lps, &mut all, &mut sprayed)?;
    sort_packets(&mut all.resident_packets)?;
    sort_packets(&mut all.tcp_segment_ledger)?;
    all.pending_events = crate::fel::sort_events(all.pending_events)?;
    if input.spray.is_some() {
        let mut parts = join_sprayed(input.flows.len(), sprayed)?;
        parts.switches = std::mem::take(&mut all.switches);
        all.spray = Some(parts);
    }
    Ok(all)
}

/// Sorts what the processes hold by packet. What several of them hold appears once.
fn sort_packets<T: Resident + Copy + PartialEq>(held: &mut Vec<T>) -> Result<(), ExecutionError> {
    held.sort_unstable_by_key(|packet| packet.payload());
    let count = distinct(held)?;
    held.truncate(count);
    Ok(())
}

/// Moves one entry of each packet to the front of a sorted list and returns their number. Two
/// different entries for one packet are an error.
fn distinct<T: Resident + Copy + PartialEq>(held: &mut [T]) -> Result<usize, ExecutionError> {
    let mut count = 0;
    let mut i = 0;
    while i < held.len() {
        let packet = held[i];
        if count == 0 || held[count - 1].payload() != packet.payload() {
            held[count] = packet;
            count += 1;
        } else if held[count - 1] != packet {
            return Err(ExecutionError::DuplicatePayload(packet.payload()));
        }
        i += 1;
    }
    Ok(count)
}

/// The packets, and the sent segments that no process holds as a resident packet. Both lists are
/// sorted, and so is the result.
fn with_segments(
    packets: Vec<PacketDescriptor>,
    segments: &[PacketDescriptor],
) -> Vec<PacketDescriptor> {
    if segments.is_empty() {
        return packets;
    }
    let mut merged = Vec::with_capacity(packets.len() + segments.len());
    let (mut i, mut j) = (0, 0);
    while i < packets.len() || j < segments.len() {
        let (packet, next_i, next_j) = first_of(&packets, i, segments, j);
        merged.push(packet);
        (i, j) = (next_i, next_j);
    }
    merged
}

/// The first packet of two sorted lists from `i` and `j` on, and where both continue. A resident
/// packet takes the place of the segment with its identity.
fn first_of(
    packets: &[PacketDescriptor],
    i: usize,
    segments: &[PacketDescriptor],
    j: usize,
) -> (PacketDescriptor, usize, usize) {
    if j == segments.len() {
        (packets[i], i + 1, j)
    } else if i == packets.len() || segments[j].id < packets[i].id {
        (segments[j], i, j + 1)
    } else if segments[j].id == packets[i].id {
        (packets[i], i + 1, j + 1)
    } else {
        (packets[i], i + 1, j)
    }
}

/// Adds what every process holds to `all`.
fn gather<H: PendingHeap, M: TimerMap>(
    lps: Vec<CpuLp<'_, H, M>>,
    all: &mut GatheredLps,
    sprayed: &mut Vec<SprayRuntime>,
) -> Result<(), ExecutionError> {
    for lp in lps {
        gather_lp(lp, all, sprayed)?;
    }
    Ok(())
}

fn gather_lp<H: PendingHeap, M: TimerMap>(
    lp: CpuLp<'_, H, M>,
    all: &mut GatheredLps,
    sprayed: &mut Vec<SprayRuntime>,
) -> Result<(), ExecutionError> {
    let mut used = lp.pinned_packets;
    let mut pending = lp.futures.into_events();
    refer_events(&pending, &mut used);
    all.pending_events.append(&mut pending);
    let mut local = lp.transitions.finish_local();
    match &local.state {
        LocalNodeState::Host(state) => {
            refer_port(state.queue.as_slices(), state.in_service, &mut used);
        }
        LocalNodeState::Switch(state) => refer_ports(&state.queues, &mut used),
    }
    install_state(local.node, local.state, all)?;
    add_summary_checked(&mut all.summary, local.summary, local.node.id)?;
    install_residents(&local.resident_packets, &used, &mut all.resident_packets);
    install_flows(local.tcp_segments, &mut all.tcp_segment_ledger);
    install_observed(local.observed_packets, &mut all.observed_packets)?;
    all.departures.append(&mut local.departures);
    all.arrivals.append(&mut local.arrivals);
    all.tcp_transitions.append(&mut local.tcp_transitions);
    all.aqm_transitions.append(&mut local.aqm_transitions);
    all.mechanism_transitions
        .append(&mut local.mechanism_transitions);
    if let Some(spray) = local.spray {
        if let Some(memory) = spray.memory() {
            all.switches[local.node.state_slot as usize] = memory;
        }
        sprayed.push(*spray);
    }
    Ok(())
}

fn refer_events(events: &[Event], referenced: &mut BTreeSet<PayloadId>) {
    let mut i = 0;
    while i < events.len() {
        referenced.insert(events[i].payload);
        i += 1;
    }
}

pub(crate) fn refer_ports(ports: &[crate::SwitchQueueState], referenced: &mut BTreeSet<PayloadId>) {
    let mut port = 0;
    while port < ports.len() {
        refer_port(
            ports[port].queue.as_slices(),
            ports[port].in_service,
            referenced,
        );
        refer_high(&ports[port], referenced);
        port += 1;
    }
}

fn refer_high(port: &crate::SwitchQueueState, referenced: &mut BTreeSet<PayloadId>) {
    if let Some(trim) = port.trim_state() {
        refer_port(trim.high.as_slices(), None, referenced);
    }
}

pub(crate) fn refer_port(
    waiting: (&[PayloadId], &[PayloadId]),
    in_service: Option<PayloadId>,
    referenced: &mut BTreeSet<PayloadId>,
) {
    refer(waiting.0, referenced);
    refer(waiting.1, referenced);
    if let Some(payload) = in_service {
        referenced.insert(payload);
    }
}

fn refer(payloads: &[PayloadId], referenced: &mut BTreeSet<PayloadId>) {
    let mut i = 0;
    while i < payloads.len() {
        referenced.insert(payloads[i]);
        i += 1;
    }
}

fn install_state(
    node: NodeDescriptor,
    state: LocalNodeState,
    all: &mut GatheredLps,
) -> Result<(), ExecutionError> {
    let slot = node.state_slot as usize;
    let free = match &state {
        LocalNodeState::Host(_) => slot < all.host_states.len() && all.host_states[slot].is_none(),
        LocalNodeState::Switch(_) => {
            slot < all.switch_states.len() && all.switch_states[slot].is_none()
        }
    };
    if !free {
        return Err(ExecutionError::InvalidStateSlot {
            node: node.id,
            kind: node.kind,
            state_slot: node.state_slot,
        });
    }
    match state {
        LocalNodeState::Host(state) => all.host_states[slot] = Some(state),
        LocalNodeState::Switch(state) => all.switch_states[slot] = Some(state),
    }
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

/// Adds the packets that a pending event or a port of their process still refers to.
fn install_residents(
    packets: &[PacketDescriptor],
    referenced: &BTreeSet<PayloadId>,
    list: &mut Vec<PacketDescriptor>,
) {
    let mut i = 0;
    while i < packets.len() {
        install_resident(packets[i], referenced, list);
        i += 1;
    }
}

fn install_resident(
    packet: PacketDescriptor,
    referenced: &BTreeSet<PayloadId>,
    list: &mut Vec<PacketDescriptor>,
) {
    if referenced.contains(&packet.id) {
        list.push(packet);
    } else {
        #[cfg(feature = "planner-test-hooks")]
        UNREFERENCED_PACKETS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    }
}

fn install_flows(mut flows: crate::tcp_ledger::TcpSegmentLedger, list: &mut Vec<PacketDescriptor>) {
    while let Some((_, segments)) = flows.pop_last() {
        install_segments(segments, list);
    }
}

fn install_segments(
    mut segments: BTreeMap<u64, PacketDescriptor>,
    list: &mut Vec<PacketDescriptor>,
) {
    while let Some((_, packet)) = segments.pop_last() {
        list.push(packet);
    }
}

/// Adds the packets that a process has observed. A packet that several processes have seen is marked
/// if one of them has seen it marked, as in Scalar.
fn install_observed(
    mut packets: BTreeMap<PayloadId, PacketDescriptor>,
    table: &mut BTreeMap<PayloadId, PacketDescriptor>,
) -> Result<(), ExecutionError> {
    while let Some((_, packet)) = packets.pop_last() {
        if let Some(existing) = table.get_mut(&packet.id) {
            crate::result::merge_observed(existing, packet)?;
        } else {
            table.insert(packet.id, packet);
        }
    }
    Ok(())
}

/// The sprayed flows of all processes. Each flow belongs to the process of its source host.
fn join_sprayed(
    flow_count: usize,
    sprayed: Vec<SprayRuntime>,
) -> Result<SprayParts, ExecutionError> {
    let mut flows = absent(flow_count);
    let mut packets = Vec::new();
    let mut departed = Vec::new();
    for spray in sprayed {
        let (ids, mut local) = spray.finish();
        place_flows(&ids, local.flows, &mut flows)?;
        packets.append(&mut local.packets);
        departed.append(&mut local.departed);
    }
    sort_packets(&mut packets)?;
    Ok(SprayParts {
        flows: every_flow(flows)?,
        packets,
        departed,
        switches: Vec::new(),
    })
}

fn place_flows(
    ids: &[FlowId],
    mut states: Vec<SprayFlowState>,
    flows: &mut [Option<SprayFlowState>],
) -> Result<(), ExecutionError> {
    while let Some(state) = states.pop() {
        let id = ids[states.len()];
        let slot = id.0 as usize;
        if slot >= flows.len() || flows[slot].is_some() {
            return Err(ExecutionError::UnknownFlow(id));
        }
        flows[slot] = Some(state);
    }
    Ok(())
}

fn every_flow(flows: Vec<Option<SprayFlowState>>) -> Result<Vec<SprayFlowState>, ExecutionError> {
    let mut states = Vec::with_capacity(flows.len());
    for state in flows {
        match state {
            Some(state) => states.push(state),
            None => return Err(ExecutionError::UnknownFlow(FlowId(states.len() as u64))),
        }
    }
    Ok(states)
}

#[test]
fn a_packet_appears_once_in_the_result() {
    let packet = |id, size_bytes| PacketDescriptor {
        id: PayloadId(id),
        flow: crate::FlowId(0),
        size_bytes,
        ecn_marked: false,
        kind: crate::PacketKind::Data,
    };
    let mut packets = vec![packet(2, 5), packet(1, 5), packet(2, 5)];
    assert_eq!(sort_packets(&mut packets), Ok(()));
    assert_eq!(packets, [packet(1, 5), packet(2, 5)]);
    let mut different = vec![packet(2, 5), packet(1, 5), packet(2, 6)];
    let error = ExecutionError::DuplicatePayload(PayloadId(2));
    assert_eq!(sort_packets(&mut different), Err(error));
    // A resident packet wins over the sent segment with its identity.
    let segments = [packet(0, 7), packet(2, 7), packet(3, 7)];
    let merged = with_segments(packets, &segments);
    assert_eq!(
        merged,
        [segments[0], packet(1, 5), packet(2, 5), segments[2]]
    );
}
