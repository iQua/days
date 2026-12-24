//! The result of the multicore engine: what its processes hold at the end of a run.
//!
//! Aeneas translates `gather`, `sort_gathered` and what they call to Lean, so each of these functions
//! has at most one loop. The sent segments and the sprayed flows are not translated.

use super::*;
use crate::EventKind;
use crate::fel::{PendingHeap, TimerMap};
use crate::scalar::{LocalNodeState, LocalSpray, SprayRuntime};

pub(super) fn assemble_result(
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
    add_segments(&mut resident_packets, tcp_segment_ledger);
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
        resident_packets,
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
    pub(super) spray: Option<Box<crate::SprayRunState>>,
}

fn absent<T>(count: usize) -> Vec<Option<T>> {
    (0..count).map(|_| None).collect()
}

pub(super) fn gather_lps(
    image: &SimulationImage,
    lps: Vec<CpuLp<'_>>,
) -> Result<GatheredLps, ExecutionError> {
    let mut all = GatheredLps {
        host_states: absent(image.host_states.len()),
        switch_states: absent(image.switch_states.len()),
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
    };
    let mut sprayed = Vec::new();
    gather(lps, &mut all, &mut sprayed)?;
    sort_gathered(&mut all)?;
    if image.spray.is_some() {
        all.spray = Some(Box::new(spray_state(image.flows.len(), &all, sprayed)?));
    }
    Ok(all)
}

/// Puts each list into its order, whatever the order of the processes was.
fn sort_gathered(all: &mut GatheredLps) -> Result<(), ExecutionError> {
    sort_packets(&mut all.resident_packets)?;
    sort_packets(&mut all.tcp_segment_ledger)?;
    all.pending_events = crate::fel::sort_events(std::mem::take(&mut all.pending_events))?;
    all.departures.sort_unstable_by_key(|(key, _)| *key);
    all.arrivals.sort_unstable_by_key(|(key, _)| *key);
    all.tcp_transitions
        .sort_unstable_by_key(|record| record.key);
    all.aqm_transitions
        .sort_unstable_by_key(|record| record.key);
    all.mechanism_transitions
        .sort_unstable_by_key(|record| record.canonical_order_key());
    Ok(())
}

/// Sorts the packets by identity. A packet that several processes hold appears once.
fn sort_packets(packets: &mut Vec<PacketDescriptor>) -> Result<(), ExecutionError> {
    packets.sort_unstable_by_key(|packet| packet.id);
    let count = distinct(packets)?;
    packets.truncate(count);
    Ok(())
}

/// Adds the sent segments that no process holds as a resident packet. Both lists are sorted.
fn add_segments(packets: &mut Vec<PacketDescriptor>, mut segments: Vec<PacketDescriptor>) {
    if !segments.is_empty() {
        packets.append(&mut segments);
        // A stable sort keeps a resident packet before the segment with its identity.
        packets.sort_by_key(|packet| packet.id);
        packets.dedup_by_key(|packet| packet.id);
    }
}

/// Moves one packet of each identity to the front of a sorted list and returns their number. Two
/// different packets with one identity are an error.
fn distinct(packets: &mut [PacketDescriptor]) -> Result<usize, ExecutionError> {
    let mut count = 0;
    let mut i = 0;
    while i < packets.len() {
        let packet = packets[i];
        if count == 0 || packets[count - 1].id != packet.id {
            packets[count] = packet;
            count += 1;
        } else if packets[count - 1] != packet {
            return Err(ExecutionError::DuplicatePayload(packet.id));
        }
        i += 1;
    }
    Ok(count)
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

fn refer_ports(ports: &[crate::SwitchQueueState], referenced: &mut BTreeSet<PayloadId>) {
    let mut port = 0;
    while port < ports.len() {
        refer_port(
            ports[port].queue.as_slices(),
            ports[port].in_service,
            referenced,
        );
        port += 1;
    }
}

fn refer_port(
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
        if let Some(mut existing) = table.insert(packet.id, packet) {
            let marked = existing.ecn_marked;
            existing.ecn_marked = packet.ecn_marked;
            if existing != packet {
                return Err(ExecutionError::DuplicatePayload(packet.id));
            }
            if marked && !packet.ecn_marked {
                existing.ecn_marked = true;
                table.insert(packet.id, existing);
            }
        }
    }
    Ok(())
}

/// The sprayed flows and the choices of path that a later run or an observer needs.
fn spray_state(
    flow_count: usize,
    all: &GatheredLps,
    sprayed: Vec<SprayRuntime>,
) -> Result<crate::SprayRunState, ExecutionError> {
    let mut flows = absent(flow_count);
    let mut packets: Vec<crate::SprayPacketChoice> = Vec::new();
    let mut departed = Vec::new();
    for spray in sprayed {
        let LocalSpray {
            flows: local_flows,
            packets: local_packets,
            departed: local_departed,
        } = spray.finish_local();
        for (flow, state) in local_flows {
            let entry = usize::try_from(flow.0)
                .ok()
                .and_then(|slot| flows.get_mut(slot))
                .ok_or(ExecutionError::UnknownFlow(flow))?;
            if entry.replace(state).is_some() {
                return Err(ExecutionError::UnknownFlow(flow));
            }
        }
        packets.extend(local_packets);
        departed.extend(local_departed);
    }
    let mut live_injected = BTreeSet::new();
    for host in all.host_states.iter().flatten() {
        refer_port(host.queue.as_slices(), host.in_service, &mut live_injected);
    }
    for switch in all.switch_states.iter().flatten() {
        refer_ports(&switch.queues, &mut live_injected);
    }
    for event in &all.pending_events {
        if event.kind == EventKind::RemoteArrival {
            live_injected.insert(event.payload);
        }
    }
    let moved: BTreeSet<_> = (all.departures.iter().map(|(_, row)| row.payload))
        .chain(all.arrivals.iter().map(|(_, row)| row.payload))
        .filter(|id| (all.observed_packets.get(id)).is_some_and(|packet| packet.kind.is_data()))
        .collect();
    let observed_choices =
        crate::spray::observed_choices(departed.into_iter().chain(packets.iter().copied()), |id| {
            moved.contains(&id)
        });
    let mut live_choices = BTreeMap::new();
    for choice in packets {
        if live_injected.contains(&choice.payload) {
            if let Some(existing) = live_choices.insert(choice.payload, choice.value) {
                if existing != choice.value {
                    return Err(ExecutionError::DuplicatePayload(choice.payload));
                }
            }
        }
    }
    let flows = (flows.into_iter().enumerate())
        .map(|(slot, state)| state.ok_or(ExecutionError::UnknownFlow(crate::FlowId(slot as u64))))
        .collect::<Result<Vec<_>, _>>()?;
    let packet_choices = (live_choices.into_iter())
        .map(|(payload, value)| crate::SprayPacketChoice { payload, value })
        .collect();
    Ok(crate::SprayRunState {
        flows,
        packet_choices,
        observed_choices,
    })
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
    add_segments(&mut packets, vec![packet(2, 7), packet(3, 7)]);
    assert_eq!(packets, [packet(1, 5), packet(2, 5), packet(3, 7)]);
}
