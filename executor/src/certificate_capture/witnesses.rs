//! Common sidecars for a producer trace, including a continuation from a real checkpoint.
//! A dispatch ordinal joins the tables without assuming that time or a payload is unique.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use super::{CertificateCaptureError, bit, packet_kind_name, transport};
use crate::mechanism_trace::{collective_cause, optional_u64, status};
use crate::scalar::{TransitionState, remove_superseded_timer, run_scalar_events};
use crate::{
    ArrivalDisposition, Backend, Event, EventKey, EventKind, ExecutionError, FlowId,
    MechanismTransitionRecord, NodeId, NodeKind, ObservationMode, PacketDescriptor, PacketKind,
    PayloadId, RunResult, SimulationImage, validate,
};

/// Headered CSV tables. `at` is `initial`, `final`, or the one-based dispatch ordinal.
/// Only the latter can own new packets, children, cancellations and progress.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProducerWitnesses {
    pub run: String,
    pub flows: String,
    pub links: String,
    pub channels: String,
    pub nodes: String,
    pub queues: String,
    pub monitors: String,
    pub pauses: String,
    pub stages: String,
    pub events: String,
    pub packets: String,
    pub progress: String,
    pub transport: transport::TransportWitnesses,
}

impl ProducerWitnesses {
    /// File stems for the shared witness bundle, including header-only companions.
    pub fn tables(&self) -> [(&'static str, &str); 20] {
        let t = &self.transport;
        [
            ("run", &self.run),
            ("flows", &self.flows),
            ("links", &self.links),
            ("channels", &self.channels),
            ("nodes", &self.nodes),
            ("queues", &self.queues),
            ("monitors", &self.monitors),
            ("pauses", &self.pauses),
            ("stages", &self.stages),
            ("events", &self.events),
            ("packets", &self.packets),
            ("progress", &self.progress),
            ("sources", &t.sources),
            ("senders", &t.senders),
            ("tcp", &t.tcp),
            ("ledger", &t.ledger),
            ("tcp_receivers", &t.tcp_receivers),
            ("roce_receivers", &t.roce_receivers),
            ("controllers", &t.controllers),
            ("roce", &t.roce),
        ]
    }

    fn packet(&mut self, image: &SimulationImage, at: &str, packet: PacketDescriptor) {
        use PacketKind::*;
        write!(
            self.packets,
            "{at},{},{},{},{},{},",
            packet.id.0,
            packet.flow.0,
            packet_kind_name(packet.kind),
            packet.size_bytes,
            bit(packet.ecn_marked && packet.kind.travels_forward())
        )
        .unwrap();
        // Variant-specific fields are named, with absent fields empty (zero is a valid value).
        let csv = &mut self.packets;
        match packet.kind {
            TcpData(h) => writeln!(
                csv,
                "{},{},{},,,,,,,",
                h.sequence,
                h.sent_time_ns,
                bit(h.retransmission)
            ),
            RoceData(h) => writeln!(
                csv,
                "{},{},{},,,,,,,",
                h.psn,
                h.sent_time_ns,
                bit(h.retransmission)
            ),
            SwiftData(h) => writeln!(
                csv,
                "{},{},{},,,,,,,",
                h.psn,
                h.t1_ns,
                bit(h.retransmission)
            ),
            // The three bits AR, ER and the kind are not columns of this file.
            FalconData(h) => writeln!(csv, "{},{},,,,,,,,", h.psn, h.t1_ns),
            HpccData(h) => writeln!(
                csv,
                "{},{},{},,,,,,,",
                h.psn,
                h.sent_time_ns,
                bit(h.retransmission)
            ),
            TcpAck(h) => writeln!(
                csv,
                ",,,{},{},{},{},,,",
                h.acknowledgment,
                h.acknowledged_bytes,
                h.echoed_sent_time_ns,
                if packet.ecn_marked { "1" } else { "" }
            ),
            RoceAck(h) | RoceNack(h) | HpccAck(h) | HpccNack(h) => writeln!(
                csv,
                ",,,{},{},{},{},,,",
                h.acknowledgment,
                h.acknowledged_bytes,
                h.echoed_sent_time_ns,
                bit(h.ce_echo)
            ),
            RoceSelectiveNack(h) => writeln!(
                csv,
                ",,,{},{},{},{},,,",
                h.acknowledgment,
                h.acknowledged_bytes,
                h.echoed_sent_time_ns,
                bit(h.ce_echo)
            ),
            RoceSelectiveAck(h) => writeln!(
                csv,
                ",,,{},{},{},{},,,",
                h.acknowledgment,
                h.sack_bitmap,
                u64::from(h.trigger_offset as u32) | (u64::from(h.sack_offset) << 32),
                bit(h.ce_echo)
            ),
            SwiftAck(h) | SwiftNack(h) | SwiftResourceNack(h) | FalconAck(h)
            | FalconExtendedAck(h) | FalconNack(h) => writeln!(
                csv,
                ",,,{},,{},{},,,",
                h.acknowledgment,
                h.t1_ns,
                crate::swift::ack_meta_level(h.meta)
            ),
            Pfc(h) => writeln!(
                csv,
                ",,,,,,,{},{},{}",
                h.controlled_link.0,
                h.priority,
                bit(h.pause)
            ),
            CreditReturn(h) => writeln!(csv, ",,,,,,,{},{},", h.controlled_link.0, h.credits),
            Data | Feedback | RocePacingTimer | StageNotify | SwiftPacingTimer
            | SwiftDrainTimer | HpccPacingTimer | FalconPacingTimer | FalconAckTimer
            | TcpPacingTimer => {
                writeln!(csv, ",,,,,,,,,")
            }
            // The side table carries the echoed size and ordered ranges by payload.
            TcpSackAck(h) => writeln!(
                csv,
                ",,,{},,{},{},,,",
                h.acknowledgment,
                h.echoed_sent_time_ns,
                if packet.ecn_marked { "1" } else { "" }
            ),
            // The ACK column holds the byte frontier used by stage replay. The sequence
            // column carries the receive counter, and the echo word retains all stamp bits.
            RoceNsccAck(h) => {
                let flow = &image.flows[packet.flow.0 as usize];
                let slot = image.nodes[flow.target.0 as usize].state_slot;
                let peer = image.host_states[slot as usize]
                    .selective_receiver(packet.flow)
                    .unwrap();
                writeln!(
                    csv,
                    "{},,{},{},{},{},{},,,",
                    h.rcvd_units,
                    bit(h.retransmission()),
                    h.selective(peer.mtu_bytes, peer.total_bytes).acknowledgment,
                    h.sack_bitmap,
                    h.stamp,
                    bit(h.ce_echo())
                )
            }
            RoceTrimmed(_) => writeln!(csv, ",,,,,,,,,"),
        }
        .unwrap();
    }
}

/// Capture the same Full result as ordinary Scalar, plus independent image and dispatch
/// witnesses. Unlike the original TailDrop/ECMP formats this includes both boundary states.
#[cold]
pub fn run_scalar_with_witnesses(
    image: &SimulationImage,
    exclusive_horizon_ns: Option<u64>,
) -> Result<(RunResult, ProducerWitnesses), CertificateCaptureError> {
    validate(image, Backend::Scalar).map_err(CertificateCaptureError::Validation)?;
    if image.has_plb() {
        return Err(CertificateCaptureError::PlbManifestUnsupported);
    }
    let mut capture = Capture::new(image);
    let initial =
        crate::tcp_ledger::seed_image(image).map_err(crate::scalar::tcp_segment_conflict_error)?;
    capture
        .out
        .transport
        .boundary("initial", &image.host_states, &image.nodes, &initial);
    drop(initial);
    capture.out.boundary(
        "initial",
        image,
        &image.host_states,
        &image.switch_states,
        &capture.packets,
    );
    for &packet in &image.initial_packets {
        capture.out.packet(image, "initial", packet);
    }
    for &event in &image.initial_events {
        capture.event("initial", "pending", event);
    }
    let mut status = Ok(());
    let (state, pending) = run_scalar_events(
        image,
        exclusive_horizon_ns,
        ObservationMode::Full,
        |s, e, children| {
            if status.is_ok() {
                status = capture.dispatch(s, e, children);
            }
        },
    )?;
    status?;
    for &event in &pending {
        capture.event("final", "pending", event);
    }
    let mut out = capture.out;
    writeln!(
        out.run,
        "{},{},{},{}",
        image.seed,
        image.stop_time_ns,
        optional_u64(exclusive_horizon_ns),
        capture.step
    )
    .unwrap();
    let (hosts, switches) = state.capture_states();
    out.transport
        .boundary("final", hosts, &image.nodes, state.capture_ledger());
    out.boundary("final", image, hosts, switches, &capture.packets);
    let result = state.finish(pending);
    for &packet in &result.resident_packets {
        out.packet(image, "final", packet);
    }
    Ok((result, out))
}

pub(super) fn list(values: impl IntoIterator<Item = u64>) -> String {
    values
        .into_iter()
        .map(|v| v.to_string())
        .collect::<Vec<_>>()
        .join(";")
}

pub(super) fn hop(
    image: &SimulationImage,
    packet: &PacketDescriptor,
    sender: NodeId,
) -> Option<usize> {
    if packet.kind.is_control_frame() || matches!(packet.kind, PacketKind::StageNotify) {
        return None;
    }
    let flow = &image.flows[packet.flow.0 as usize];
    let route = if packet.kind.travels_forward() {
        &flow.route
    } else {
        &flow.reverse_route
    };
    route
        .iter()
        .position(|link| image.links[link.0 as usize].source == sender)
}

pub(super) const fn event_kind(kind: EventKind) -> &'static str {
    match kind {
        EventKind::PacketArrival => "packet_arrival",
        EventKind::RemoteArrival => "remote_arrival",
        EventKind::TxReady => "tx_ready",
        EventKind::TxComplete => "tx_complete",
        EventKind::PacingTimer => "pacing_timer",
        EventKind::RetransmissionTimeout => "timeout",
    }
}

struct Capture<'a> {
    image: &'a SimulationImage,
    out: ProducerWitnesses,
    step: u64,
    mechanisms: usize,
    next_payload: Vec<u64>,
    packets: BTreeMap<PayloadId, PacketDescriptor>,
    timers: BTreeMap<EventKey, Event>,
    carriers: BTreeMap<FlowId, &'static str>,
}

impl<'a> Capture<'a> {
    fn new(image: &'a SimulationImage) -> Self {
        Self {
            image,
            out: ProducerWitnesses::new(image),
            step: 0,
            mechanisms: 0,
            next_payload: image
                .host_states
                .iter()
                .map(|h| h.next_payload_seq)
                .collect(),
            packets: image.initial_packets.iter().map(|p| (p.id, *p)).collect(),
            timers: BTreeMap::new(),
            carriers: image
                .host_states
                .iter()
                .flat_map(|host| host.generators_with_stages())
                .map(|(g, stage)| (g.flow, transport::source_kind(g, stage)))
                .collect(),
        }
    }

    fn event(&mut self, at: &str, action: &str, event: Event) {
        let key = event.key;
        let position = match event.kind {
            EventKind::TxComplete | EventKind::RemoteArrival => {
                hop(self.image, &self.packets[&event.payload], key.origin_node)
            }
            _ => None,
        };
        write!(
            self.out.events,
            "{at},{action},{},{},{},{},{},{},{},{}",
            key.time_ns,
            key.phase,
            key.origin_node.0,
            key.origin_seq,
            event_kind(event.kind),
            event.target.0,
            event.payload.0,
            optional_u64(position.map(|i| i as u64))
        )
        .unwrap();
        if action != "dispatch" {
            self.out.events.push_str(",,,\n");
        }
        if event.kind == EventKind::RetransmissionTimeout {
            if action == "dispatch" {
                self.timers.remove(&key);
            } else if action == "child" || at == "initial" {
                self.timers.insert(key, event);
            }
        }
    }

    fn dispatch(
        &mut self,
        state: &TransitionState<'_>,
        event: Event,
        children: &[Event],
    ) -> Result<(), ExecutionError> {
        self.step += 1;
        let at = self.step.to_string();
        let node = state.node_descriptor(event.target)?;
        self.event(&at, "dispatch", event);
        let disposition = match state.last_arrival().filter(|(key, _)| *key == event.key) {
            Some((_, arrival)) => match arrival.disposition {
                ArrivalDisposition::Admitted => "admitted",
                ArrivalDisposition::Dropped => "dropped",
                ArrivalDisposition::Delivered => "delivered",
                ArrivalDisposition::Feedback => "feedback",
                ArrivalDisposition::Trimmed => "trimmed",
            },
            None => "",
        };
        let ce = if disposition.is_empty() {
            None
        } else {
            state
                .observed_packet(event.payload)
                .map(|p| u64::from(p.ecn_marked && p.kind.travels_forward()))
        };
        let mut enqueued = Vec::new();
        let records = &state.capture_mechanisms()[self.mechanisms..];
        self.mechanisms += records.len();
        // At `TxReady` a host can build the frame of the sender that its card serves.
        if node.kind == NodeKind::Host && event.kind != EventKind::TxComplete {
            let host = state.host_state_ref(node)?;
            let mut affected = BTreeSet::new();
            if event.kind != EventKind::TxReady {
                if let Some(packet) = self.packets.get(&event.payload) {
                    if !packet.kind.is_control_frame() {
                        affected.insert(packet.flow);
                    }
                }
            }
            // Scheduled descriptors become observed only upon actual injection. The rest of
            // the burst is the newly allocated, already observed subset of this host's ids.
            if matches!(
                event.kind,
                EventKind::PacketArrival | EventKind::PacingTimer
            ) && state.observed_packet(event.payload).is_some()
            {
                enqueued.push(event.payload.0);
            }
            let next = &mut self.next_payload[node.state_slot as usize];
            for seq in *next..host.next_payload_seq {
                let id = PayloadId::from_node_sequence(node.id, self.image.nodes.len() as u64, seq)
                    .ok_or(ExecutionError::PayloadSequenceOverflow(node.id))?;
                let packet = state.packet_descriptor(id)?;
                self.packets.insert(id, packet);
                if let Some(row) = host.tcp_receivers.sack().and_then(|t| t.live.get(&id)) {
                    self.out.transport.sack_ack(&at, node.id.0, id, row);
                }
                self.out.packet(self.image, &at, packet);
                affected.insert(packet.flow);
                if state.observed_packet(id).is_some() {
                    enqueued.push(id.0);
                }
            }
            *next = host.next_payload_seq;
            for record in records {
                match record {
                    MechanismTransitionRecord::Collective(r) => {
                        affected.insert(r.flow);
                        writeln!(self.out.progress, "{at},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{}",
                            r.ordinal, r.node.0, r.flow.0, collective_cause(r.cause), r.cause_flow.0,
                            self.carriers[&r.cause_flow], r.segment_sequence, r.segment_bytes, r.arrival_bytes,
                            r.ack_number, r.cause_origin_ns, r.cause_delay_ns, r.before_local_completed, r.after_local_completed,
                            r.before_inbound_bytes, r.after_inbound_bytes, bit(r.activated), r.after_packets_emitted,
                            r.after_bytes_emitted, status(r.after_status), r.after_next_time_ns,
                            bit(r.after_local_complete), bit(r.after_inbound_complete)).unwrap();
                    }
                    MechanismTransitionRecord::Roce(r) => {
                        affected.insert(r.flow());
                    }
                    MechanismTransitionRecord::RoceSelective(r) => {
                        affected.insert(r.flow());
                    }
                    _ => {}
                }
            }
            for flow in affected {
                self.out.transport.step(self.step, host, node.id, flow);
            }
        }
        writeln!(
            self.out.events,
            ",{disposition},{},{}",
            optional_u64(ce),
            list(enqueued)
        )
        .unwrap();
        for &timer in state.capture_cancellations() {
            let removed = remove_superseded_timer(&mut self.timers, timer)?;
            self.event(&at, "cancel", removed);
        }
        for &child in children {
            // The only new switch descriptor is an out-of-band PFC frame.
            if node.kind == NodeKind::Switch
                && child.kind == EventKind::RemoteArrival
                && !self.packets.contains_key(&child.payload)
            {
                let packet = state.packet_descriptor(child.payload)?;
                self.packets.insert(packet.id, packet);
                self.out.packet(self.image, &at, packet);
            }
            self.event(&at, "child", child);
        }
        Ok(())
    }
}
