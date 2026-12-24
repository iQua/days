//! The result of the multicore engine: what its processes hold at the end of a run.
//!
//! Aeneas translates `gather` and what it calls to Lean, so each of these functions has at most one
//! loop. The sorts and the sprayed flows are not translated, as in `finish` of Scalar.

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
pub(super) struct GatheredLps {
    pub(super) host_states: Vec<Option<crate::HostState>>,
    pub(super) switch_states: Vec<Option<crate::SwitchState>>,
    pub(super) summary: RunSummary,
    pub(super) resident_packets: BTreeMap<PayloadId, PacketDescriptor>,
    pub(super) tcp_segment_ledger: BTreeMap<PayloadId, PacketDescriptor>,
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
        resident_packets: BTreeMap::new(),
        tcp_segment_ledger: BTreeMap::new(),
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
    all.pending_events = crate::fel::sort_events(all.pending_events)?;
    if image.spray.is_some() {
        all.spray = Some(Box::new(spray_state(image.flows.len(), &all, sprayed)?));
    }
    all.departures.sort_unstable_by_key(|(key, _)| *key);
    all.arrivals.sort_unstable_by_key(|(key, _)| *key);
    all.tcp_transitions
        .sort_unstable_by_key(|record| record.key);
    all.aqm_transitions
        .sort_unstable_by_key(|record| record.key);
    all.mechanism_transitions
        .sort_unstable_by_key(crate::MechanismTransitionRecord::canonical_order_key);
    Ok(all)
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
    let mut referenced = lp.pinned_packets;
    let mut pending = lp.futures.into_events();
    refer_events(&pending, &mut referenced);
    all.pending_events.append(&mut pending);
    let mut local = lp.transitions.finish_local();
    match &local.state {
        LocalNodeState::Host(state) => {
            refer_port(state.queue.as_slices(), state.in_service, &mut referenced);
        }
        LocalNodeState::Switch(state) => refer_ports(&state.queues, &mut referenced),
    }
    install_state(local.node, local.state, all)?;
    add_summary_checked(&mut all.summary, local.summary, local.node.id)?;
    install_residents(
        &local.resident_packets,
        &referenced,
        &mut all.resident_packets,
    )?;
    install_flows(local.tcp_segments, &mut all.tcp_segment_ledger)?;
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
    table: &mut BTreeMap<PayloadId, PacketDescriptor>,
) -> Result<(), ExecutionError> {
    let mut i = 0;
    while i < packets.len() {
        if referenced.contains(&packets[i].id) {
            install_packet(packets[i], table)?;
        } else {
            #[cfg(feature = "planner-test-hooks")]
            UNREFERENCED_PACKETS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
        i += 1;
    }
    Ok(())
}

fn install_flows(
    mut flows: crate::tcp_ledger::TcpSegmentLedger,
    table: &mut BTreeMap<PayloadId, PacketDescriptor>,
) -> Result<(), ExecutionError> {
    while let Some((_, segments)) = flows.pop_last() {
        install_segments(segments, table)?;
    }
    Ok(())
}

fn install_segments(
    mut segments: BTreeMap<u64, PacketDescriptor>,
    table: &mut BTreeMap<PayloadId, PacketDescriptor>,
) -> Result<(), ExecutionError> {
    while let Some((_, packet)) = segments.pop_last() {
        install_packet(packet, table)?;
    }
    Ok(())
}

fn install_packet(
    packet: PacketDescriptor,
    table: &mut BTreeMap<PayloadId, PacketDescriptor>,
) -> Result<(), ExecutionError> {
    if let Some(existing) = table.insert(packet.id, packet) {
        if existing != packet {
            return Err(ExecutionError::DuplicatePayload(packet.id));
        }
    }
    Ok(())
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
