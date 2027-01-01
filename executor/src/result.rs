//! The result of a run, built in one way from what Scalar, the multicore engine and a partitioned
//! run hold at the end.
//!
//! Aeneas translates this file to Lean, so each function has at most one loop. An event is called
//! `pending`, because `event` would hide the Lean module of this name.

use std::collections::{BTreeMap, BTreeSet};

use crate::adaptive::AdaptiveState;
use crate::cpu::end::{refer_port, refer_ports};
use crate::scalar::{
    DiagnosticPlanes, PacketArrivalObservation, PacketDeparture, RunResult, RunSummary,
};
use crate::{
    Event, EventKey, EventKind, HostState, PacketDescriptor, PayloadId, SprayFlowState,
    SprayPacketChoice, SprayRunState, SwitchState,
};

// Apart from its caller: Aeneas repeats what follows a match in each of its arms.
#[inline(always)]
fn nscc_acks(
    a: crate::PacketKind,
    b: crate::PacketKind,
) -> Option<(crate::RoceNsccAckHeader, crate::RoceNsccAckHeader)> {
    match (a, b) {
        (crate::PacketKind::RoceNsccAck(a), crate::PacketKind::RoceNsccAck(b)) => Some((a, b)),
        _ => None,
    }
}

/// Observations may arrive in LP order. A trim preserves the attempt's
/// identity and marks. Prefer its original descriptor in either order.
pub(crate) fn merge_observed(
    existing: &mut PacketDescriptor,
    mut incoming: PacketDescriptor,
) -> Result<(), crate::ExecutionError> {
    use crate::PacketKind::{RoceData, RoceTrimmed};
    let conflict = crate::ExecutionError::DuplicatePayload(incoming.id);
    if existing.id != incoming.id || existing.flow != incoming.flow {
        return Err(conflict);
    }
    let marked = existing.ecn_marked || incoming.ecn_marked;
    incoming.ecn_marked = existing.ecn_marked;
    if *existing != incoming {
        // The ACK's host replaces its time on the wire. Both observations can reach
        // the collector, in either LP order. All the other fields must agree.
        if let Some((a, b)) = nscc_acks(existing.kind, incoming.kind) {
            if existing.size_bytes != incoming.size_bytes
                || a.departed() == b.departed()
                || a.sack_bitmap != b.sack_bitmap
                || a.expected_ord != b.expected_ord
                || a.rcvd_units != b.rcvd_units
                || a.stamp >> 42 != b.stamp >> 42
            {
                return Err(conflict);
            }
            if b.departed() {
                existing.kind = incoming.kind;
            }
            existing.ecn_marked = marked;
            return Ok(());
        }
        let (data, header, whole, cut) = match (existing.kind, incoming.kind) {
            (RoceData(data), RoceTrimmed(header)) => (data, header, *existing, incoming.size_bytes),
            (RoceTrimmed(header), RoceData(data)) => (data, header, incoming, existing.size_bytes),
            _ => return Err(conflict),
        };
        if cut > whole.size_bytes || crate::trim::trimmed_header(data, header.last_hop) != header {
            return Err(conflict);
        }
        *existing = whole;
    }
    existing.ecn_marked = marked;
    Ok(())
}

/// What a run holds at its end. Departures and arrivals come in any order.
pub(crate) struct RunParts {
    pub host_states: Vec<HostState>,
    pub switch_states: Vec<SwitchState>,
    pub summary: RunSummary,
    pub resident_packets: Vec<PacketDescriptor>,
    pub observed_packets: BTreeMap<PayloadId, PacketDescriptor>,
    pub departures: Vec<(EventKey, PacketDeparture)>,
    pub arrivals: Vec<(EventKey, PacketArrivalObservation)>,
    /// Full observation only, in any order.
    pub diagnostics: Option<DiagnosticPlanes>,
    pub pending_events: Vec<Event>,
    pub spray: Option<SprayParts>,
}

/// What a run holds of its sprayed flows.
pub(crate) struct SprayParts {
    pub flows: Vec<SprayFlowState>,
    /// The choices of the packets that a process still has.
    pub packets: Vec<SprayPacketChoice>,
    /// Full observation only: the choices of the packets that have left a process.
    pub departed: Vec<SprayPacketChoice>,
    pub switches: Vec<AdaptiveState>,
}

pub(crate) fn run_result(mut parts: RunParts) -> RunResult {
    let spray = match parts.spray {
        None => None,
        Some(spray) => {
            let mut live = BTreeSet::new();
            refer_hosts(&parts.host_states, &mut live);
            refer_switches(&parts.switch_states, &mut live);
            refer_arrivals(&parts.pending_events, &mut live);
            let mut observed = BTreeMap::new();
            if parts.diagnostics.is_some() {
                let mut moved = BTreeSet::new();
                move_departures(&parts.departures, &parts.observed_packets, &mut moved);
                move_arrivals(&parts.arrivals, &parts.observed_packets, &mut moved);
                keep_choices(&spray.departed, &moved, &mut observed);
                keep_choices(&spray.packets, &moved, &mut observed);
            }
            let mut kept = BTreeMap::new();
            keep_choices(&spray.packets, &live, &mut kept);
            Some(Box::new(SprayRunState {
                flows: spray.flows,
                packet_choices: values(kept),
                observed_choices: values(observed),
                switches: spray.switches,
            }))
        }
    };
    if let Some(planes) = &mut parts.diagnostics {
        sort_planes(planes);
    }
    RunResult {
        host_states: parts.host_states,
        switch_states: parts.switch_states,
        summary: parts.summary,
        resident_packets: parts.resident_packets,
        observed_packets: values(parts.observed_packets).into_boxed_slice(),
        departures: without_keys(parts.departures),
        arrivals: without_keys(parts.arrivals),
        diagnostics: parts.diagnostics,
        pending_events: parts.pending_events,
        spray,
    }
}

pub(crate) fn sort_planes(planes: &mut DiagnosticPlanes) {
    (planes.tcp_transitions).sort_unstable_by_key(|record| record.key);
    (planes.aqm_transitions).sort_unstable_by_key(|record| record.key);
    (planes.mechanism_transitions).sort_unstable_by_key(|record| record.canonical_order_key());
}

pub(crate) fn sort_rows<T>(rows: &mut [(EventKey, T)]) {
    rows.sort_unstable_by_key(|(key, _)| *key);
}

/// The rows in the order of their keys, which are dropped.
fn without_keys<T>(mut keyed: Vec<(EventKey, T)>) -> Vec<T> {
    sort_rows(&mut keyed);
    let mut rows = Vec::with_capacity(keyed.len());
    for (_, row) in keyed {
        rows.push(row);
    }
    rows
}

/// The values of a table in the order of their keys.
fn values<V>(table: BTreeMap<PayloadId, V>) -> Vec<V> {
    let mut list = Vec::with_capacity(table.len());
    for value in table.into_values() {
        list.push(value);
    }
    list
}

fn refer_hosts(hosts: &[HostState], live: &mut BTreeSet<PayloadId>) {
    let mut i = 0;
    while i < hosts.len() {
        refer_port(hosts[i].queue.as_slices(), hosts[i].in_service, live);
        i += 1;
    }
}

fn refer_switches(switches: &[SwitchState], live: &mut BTreeSet<PayloadId>) {
    let mut i = 0;
    while i < switches.len() {
        refer_ports(&switches[i].queues, live);
        i += 1;
    }
}

/// The packets that a pending arrival brings to another node.
fn refer_arrivals(events: &[Event], live: &mut BTreeSet<PayloadId>) {
    let mut i = 0;
    while i < events.len() {
        refer_arrival(&events[i], live);
        i += 1;
    }
}

fn refer_arrival(pending: &Event, live: &mut BTreeSet<PayloadId>) {
    if pending.kind == EventKind::RemoteArrival {
        live.insert(pending.payload);
    }
}

fn move_departures(
    rows: &[(EventKey, PacketDeparture)],
    observed: &BTreeMap<PayloadId, PacketDescriptor>,
    moved: &mut BTreeSet<PayloadId>,
) {
    let mut i = 0;
    while i < rows.len() {
        move_packet(rows[i].1.payload, observed, moved);
        i += 1;
    }
}

fn move_arrivals(
    rows: &[(EventKey, PacketArrivalObservation)],
    observed: &BTreeMap<PayloadId, PacketDescriptor>,
    moved: &mut BTreeSet<PayloadId>,
) {
    let mut i = 0;
    while i < rows.len() {
        move_packet(rows[i].1.payload, observed, moved);
        i += 1;
    }
}

/// Keep the choices of both data packets and the replies that echo them.
fn move_packet(
    id: PayloadId,
    observed: &BTreeMap<PayloadId, PacketDescriptor>,
    moved: &mut BTreeSet<PayloadId>,
) {
    if let Some(packet) = observed.get(&id) {
        if crate::validate::spray::packet_needs_spray_choice(packet.kind) {
            moved.insert(id);
        }
    }
}

/// Adds the choices of the packets in `wanted`.
fn keep_choices(
    choices: &[SprayPacketChoice],
    wanted: &BTreeSet<PayloadId>,
    kept: &mut BTreeMap<PayloadId, SprayPacketChoice>,
) {
    let mut i = 0;
    while i < choices.len() {
        keep_choice(choices[i], wanted, kept);
        i += 1;
    }
}

/// Under adaptive routing the processes of a packet can know different values, since each switch
/// refines the rank of its path. The largest is the last.
fn keep_choice(
    choice: SprayPacketChoice,
    wanted: &BTreeSet<PayloadId>,
    kept: &mut BTreeMap<PayloadId, SprayPacketChoice>,
) {
    if !wanted.contains(&choice.payload) {
        return;
    }
    if let Some(known) = kept.get(&choice.payload) {
        if known.value >= choice.value {
            return;
        }
    }
    kept.insert(choice.payload, choice);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{PacketKind, RoceDataHeader, trim::trimmed_header};

    #[test]
    fn observed_header_and_data_must_describe_the_same_attempt() {
        let data = RoceDataHeader {
            psn: 4000,
            sent_time_ns: 500,
            retransmission: true,
        };
        let whole = PacketDescriptor {
            id: PayloadId(7),
            flow: crate::FlowId(3),
            size_bytes: 4000,
            kind: PacketKind::RoceData(data),
            ecn_marked: false,
        };
        let header = PacketDescriptor {
            kind: PacketKind::RoceTrimmed(trimmed_header(data, true)),
            size_bytes: 64,
            ecn_marked: true,
            ..whole
        };
        for (mut left, right) in [(header, whole), (whole, header)] {
            merge_observed(&mut left, right).unwrap();
            assert_eq!(
                left,
                PacketDescriptor {
                    ecn_marked: true,
                    ..whole
                }
            );
        }
        for other in [
            PacketDescriptor {
                flow: crate::FlowId(2),
                ..whole
            },
            PacketDescriptor {
                size_bytes: 63,
                ..whole
            },
            PacketDescriptor {
                kind: PacketKind::RoceData(RoceDataHeader {
                    sent_time_ns: 501,
                    ..data
                }),
                ..whole
            },
            PacketDescriptor {
                kind: PacketKind::RoceData(RoceDataHeader { psn: 0, ..data }),
                ..whole
            },
            PacketDescriptor {
                kind: PacketKind::RoceData(RoceDataHeader {
                    retransmission: false,
                    ..data
                }),
                ..whole
            },
        ] {
            let mut existing = header;
            assert!(matches!(
                merge_observed(&mut existing, other),
                Err(crate::ExecutionError::DuplicatePayload(_))
            ));
        }
    }
}
