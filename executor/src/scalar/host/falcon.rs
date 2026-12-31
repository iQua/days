//! A host's steps for Falcon queue pairs. The rules of the two ends are in `crate::falcon`; the
//! card, the tick and the turn are those of the other RoCE senders.

use super::*;
use crate::falcon::{
    FalconDataHeader, FalconRefusal, FalconReply, FalconReplyKind, FalconSender, reply_bytes,
};
use crate::{FalconHandle, FalconHost, FlowGeneratorState, SackReply, SwiftHostReceivers};

impl FalconReplyKind {
    /// The kind of a Falcon reply, with its header.
    pub(crate) fn of(kind: PacketKind) -> Option<(Self, crate::SwiftAckHeader)> {
        match kind {
            PacketKind::FalconAck(header) => Some((Self::Ack, header)),
            PacketKind::FalconExtendedAck(header) => Some((Self::ExtendedAck, header)),
            PacketKind::FalconNack(header) => Some((Self::Nack, header)),
            _ => None,
        }
    }
}

fn refused(refusal: FalconRefusal, flow: FlowId, payload: PayloadId) -> ExecutionError {
    match refusal {
        FalconRefusal::Time => ExecutionError::GeneratorTimeOverflow(flow),
        FalconRefusal::Invalid => ExecutionError::InconsistentRocePacket { flow, payload },
    }
}

/// The Falcon ends of a host.
fn ends(host: &mut Option<Box<SwiftHostReceivers>>) -> Option<&mut FalconHost> {
    let Some(host) = host else {
        return None;
    };
    match &mut host.falcon {
        Some(falcon) => Some(falcon),
        None => None,
    }
}

fn sender_mut(
    host: &mut Option<Box<SwiftHostReceivers>>,
    flow: FlowId,
) -> Option<&mut FalconSender> {
    let Some(host) = ends(host) else {
        return None;
    };
    host.senders.get_mut(&flow)
}

/// Decides what the sender does next, see [`card::decide`], and when its timers are looked at again.
/// One timeout is pending for all timers of the sender. If the first one is due at another time
/// than the pending timeout, a new timeout replaces it.
#[inline(always)]
fn settle(
    generator: &mut FlowGeneratorState,
    mut handle: FalconHandle,
    sender: &FalconSender,
    now_ns: u64,
    by_ns: u64,
    stop_ns: u64,
) -> Result<qp::Timers, ExecutionError> {
    let turn_ns = crate::swift::turn_ns(&sender.control);
    let tick_ns = card::decide(
        generator.flow,
        &mut generator.next_emission,
        &mut handle.pacer_armed,
        crate::falcon::need(sender),
        || turn_ns,
        u64::MAX,
        by_ns,
        stop_ns,
    )?;
    let outstanding = generator.bytes_emitted - crate::falcon::acknowledged_bytes(sender);
    generator.feedback.outstanding_bytes = outstanding;
    generator.feedback.unacknowledged_bytes = outstanding;
    let due_ns = match crate::falcon::due_ns(sender) {
        Some(due_ns) if due_ns < now_ns => Some(now_ns),
        Some(due_ns) if due_ns <= stop_ns => Some(due_ns),
        _ => None,
    };
    let mut timers = qp::Timers {
        superseded_ns: None,
        timer_ns: None,
        tick_ns,
    };
    if due_ns != handle.timer_ns {
        timers.superseded_ns = handle.timer_ns;
        timers.timer_ns = due_ns;
        handle.timer_ns = due_ns;
    }
    generator.kind = FlowGeneratorKind::Falcon(handle);
    Ok(timers)
}

/// The step at a tick of the sender.
#[inline(always)]
pub(super) fn tick(
    generator: &mut FlowGeneratorState,
    mut handle: FalconHandle,
    host: &mut Option<Box<SwiftHostReceivers>>,
    now_ns: u64,
    stop_ns: u64,
) -> Option<Result<qp::Timers, ExecutionError>> {
    let Some(sender) = sender_mut(host, generator.flow) else {
        return None;
    };
    card::release(&mut generator.next_emission, &mut handle.pacer_armed);
    Some(settle(generator, handle, sender, now_ns, now_ns, stop_ns))
}

/// The card has chosen the sender: builds its next packet. `source` is the host, the number of
/// nodes and the parent event.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
pub(super) fn frame(
    generator: &mut FlowGeneratorState,
    mut handle: FalconHandle,
    host: &mut Option<Box<SwiftHostReceivers>>,
    next: &mut u64,
    sourced: &mut u64,
    source: (NodeId, u64, Event),
    link: &crate::LinkDescriptor,
    stop_ns: u64,
) -> Result<(PacketDescriptor, qp::Timers), ExecutionError> {
    let (node, count, parent) = source;
    let now_ns = parent.key.time_ns;
    let flow = generator.flow;
    let Some(sender) = sender_mut(host, flow) else {
        return Err(ExecutionError::UnknownGenerator { node, flow });
    };
    let sent = match crate::falcon::on_frame(sender, now_ns) {
        Ok(sent) => sent,
        Err(refusal) => return Err(refused(refusal, flow, parent.payload)),
    };
    if !sent.repeated {
        generator.packets_emitted += 1;
        generator.bytes_emitted += sent.bytes;
    }
    let data = PacketDescriptor {
        id: swift::allocate(node, count, next, sourced)?,
        flow,
        size_bytes: sent.bytes,
        ecn_marked: false,
        kind: PacketKind::FalconData(sent.header),
    };
    card::release(&mut generator.next_emission, &mut handle.pacer_armed);
    let end_ns = pair::end_ns(link, now_ns, data.size_bytes)?;
    let timers = settle(generator, handle, sender, now_ns, end_ns, stop_ns)?;
    Ok((data, timers))
}

/// What a reply did in the sender's host.
struct Replied {
    token: PayloadId,
    superseded_ns: Option<u64>,
    outcome: crate::falcon::FalconReplyOutcome,
    /// Bytes of the flow and of its last packet, the smallest one.
    total_bytes: u64,
    last_bytes: u64,
}

/// A reply that a receiver makes, and whether the card must be asked.
struct Answer {
    packet: PacketDescriptor,
    row: Option<SackReply>,
    label: u32,
    ready: bool,
}

/// Whether a new packet wakes the card, which then has its `TxReady` pending.
#[inline(always)]
fn wakes(idle: bool, pending: &mut bool) -> bool {
    let ready = idle && !*pending;
    if ready {
        *pending = true;
    }
    ready
}

impl TransitionState<'_> {
    /// A Falcon ACK, extended ACK or NACK arrives at the sender.
    #[inline(never)]
    pub(in crate::scalar) fn host_falcon_reply<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: PacketDescriptor,
        reply: (FalconReplyKind, crate::SwiftAckHeader),
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let flow = self.flow(packet.flow)?;
        if flow.source != node.id {
            return Err(ExecutionError::FlowRouteMiss {
                flow: flow.id,
                node: node.id,
            });
        }
        let (kind, header) = reply;
        let bitmap = if sack::carries_option(packet.kind) {
            self.take_sack(node, packet.id, true)?.bitmap()
        } else {
            [0, 0]
        };
        self.deliver::<SPRAY>(node.id, parent, &packet, ArrivalDisposition::Feedback)?;
        let reply = FalconReply {
            kind,
            header,
            bitmap,
        };
        let out = self.falcon_replied::<SPRAY>(node, parent, &packet, &reply, children)?;
        if SPRAY {
            if let Some(event) = out.outcome.plb {
                self.plb_ack(
                    packet.flow,
                    crate::plb::AckEvent {
                        packets_acked: event.packets_acked,
                        smoothed_delay_ns: event.smoothed_delay_ns,
                        delay_target_ns: event.delay_target_ns,
                        old_window_q16: event.old_window_q16,
                    },
                )?;
            }
        }
        self.supersede(node.id, out.token, out.superseded_ns);
        self.ask_card(node, parent, children)?;
        if !out.outcome.completed {
            return Ok(());
        }
        let mut causes = PendingCauses::default();
        self.complete_pair(
            node,
            &packet,
            out.total_bytes,
            header.t1_ns,
            out.last_bytes,
            &mut causes,
        )?;
        self.activate_causes::<SPRAY>(node, parent, causes, children)
    }

    /// The reply in its host's own state.
    #[inline(always)]
    fn falcon_replied<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: &PacketDescriptor,
        reply: &FalconReply,
        children: &mut Vec<Event>,
    ) -> Result<Replied, ExecutionError> {
        let flow = packet.flow;
        let now_ns = parent.key.time_ns;
        let stop_ns = self.image.stop_time_ns;
        let class = image_flow_priority(self.image, flow)?;
        let unknown = ExecutionError::UnknownGenerator {
            node: node.id,
            flow,
        };
        let Some(position) = self.source_position(node, flow)? else {
            return Err(unknown);
        };
        let slot = self.local_state_slot(node)?;
        let Some(table) = self.hosts.swift_table(slot, position) else {
            return Err(unknown);
        };
        let table = *table;
        let state = match self.source_mut(node, position) {
            Ok(state) => state,
            Err(error) => return Err(error),
        };
        let generator = state.generator;
        let FlowGeneratorKind::Falcon(handle) = generator.kind else {
            return Err(unknown);
        };
        let Some(sender) = sender_mut(state.swift_receivers, flow) else {
            return Err(unknown);
        };
        qp::note_feedback(generator, node.id)?;
        let waited = card::waits(generator);
        let outcome = match crate::falcon::on_reply(sender, &table, reply, now_ns, SPRAY) {
            Ok(outcome) => outcome,
            Err(refusal) => return Err(refused(refusal, flow, packet.id)),
        };
        let timers = settle(generator, handle, sender, now_ns, now_ns, stop_ns)?;
        reseat(node.id, state.pfc, class, position, waited, generator)?;
        qp::timers(
            node.id,
            parent,
            handle.pacing_timer_payload,
            timers.tick_ns,
            timers.timer_ns,
            state.port.next_origin_seq,
            children,
        )?;
        let (mtu, total) = (sender.control.mtu_bytes, sender.control.total_bytes);
        Ok(Replied {
            token: handle.pacing_timer_payload,
            superseded_ns: timers.superseded_ns,
            outcome,
            total_bytes: total,
            last_bytes: crate::swift::packet_size(mtu, total, (sender.packets - 1) * mtu),
        })
    }

    /// The pending timeout of a sender comes.
    #[inline(never)]
    pub(in crate::scalar) fn host_falcon_timeout(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        if !self.falcon_expire(node, parent, children)? {
            self.retire_stale_timeout(parent);
            return Ok(());
        }
        self.ask_card(node, parent, children)
    }

    /// The timeout in its host's own state. Returns whether it was the pending one.
    #[inline(always)]
    fn falcon_expire(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        children: &mut Vec<Event>,
    ) -> Result<bool, ExecutionError> {
        let flow = self.packet(parent.payload)?.flow;
        let now_ns = parent.key.time_ns;
        let stop_ns = self.image.stop_time_ns;
        let class = image_flow_priority(self.image, flow)?;
        let unknown = ExecutionError::UnknownGenerator {
            node: node.id,
            flow,
        };
        let (position, state) = match self.flow_source_mut(node, flow) {
            Ok(Some(source)) => source,
            Ok(None) => return Err(unknown),
            Err(error) => return Err(error),
        };
        let generator = state.generator;
        let FlowGeneratorKind::Falcon(mut handle) = generator.kind else {
            return Err(unknown);
        };
        let Some(sender) = sender_mut(state.swift_receivers, flow) else {
            return Err(unknown);
        };
        if handle.timer_ns != Some(now_ns) || handle.pacing_timer_payload != parent.payload {
            return Ok(false);
        }
        handle.timer_ns = None;
        let waited = card::waits(generator);
        crate::falcon::on_timer(sender, now_ns);
        let timers = settle(generator, handle, sender, now_ns, now_ns, stop_ns)?;
        reseat(node.id, state.pfc, class, position, waited, generator)?;
        qp::timers(
            node.id,
            parent,
            parent.payload,
            timers.tick_ns,
            timers.timer_ns,
            state.port.next_origin_seq,
            children,
        )?;
        Ok(true)
    }

    /// A Falcon data packet arrives at the receiver.
    #[inline(never)]
    pub(in crate::scalar) fn host_falcon_data<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: PacketDescriptor,
        header: FalconDataHeader,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let flow = self.flow(packet.flow)?;
        if flow.target != node.id {
            return Err(ExecutionError::FlowRouteMiss {
                flow: flow.id,
                node: node.id,
            });
        }
        let label = self.echoed_choice::<SPRAY>(packet.id);
        let mut causes = PendingCauses::default();
        let answer = self.falcon_receive(node, parent, &packet, header, label, &mut causes)?;
        self.deliver::<SPRAY>(node.id, parent, &packet, ArrivalDisposition::Delivered)?;
        self.falcon_answer::<SPRAY>(node, parent, answer, children)?;
        self.falcon_ack_timer(node, parent, packet.flow, children)?;
        self.activate_causes::<SPRAY>(node, parent, causes, children)
    }

    /// The data packet in its host's own state.
    #[inline(always)]
    fn falcon_receive(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: &PacketDescriptor,
        header: FalconDataHeader,
        label: Option<u32>,
        causes: &mut PendingCauses,
    ) -> Result<Option<Answer>, ExecutionError> {
        let nodes = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let (state, index) = match self.host_parts_mut(node) {
            Ok(parts) => parts,
            Err(error) => return Err(error),
        };
        let unknown = ExecutionError::UnknownGenerator {
            node: node.id,
            flow: packet.flow,
        };
        let Some(host) = ends(state.swift_receivers) else {
            return Err(unknown);
        };
        let Some(receiver) = host.receivers.get_mut(&packet.flow) else {
            return Err(unknown);
        };
        let (mtu, total) = (receiver.mtu_bytes, receiver.total_bytes);
        let before = crate::roce_selective::frontier_bytes(mtu, total, receiver.base);
        let label = label.unwrap_or(0);
        let arrival = match crate::falcon::on_data(
            receiver,
            parent.key.time_ns,
            packet.size_bytes,
            header,
            label,
        ) {
            Ok(arrival) => arrival,
            Err(refusal) => return Err(refused(refusal, packet.flow, packet.id)),
        };
        let after = crate::roce_selective::frontier_bytes(mtu, total, receiver.base);
        *state.received_packets = state
            .received_packets
            .checked_add(1)
            .ok_or(ExecutionError::CounterOverflow(node.id))?;
        record_inbound_progress(
            state.generators,
            state.stages,
            index,
            packet.flow,
            InboundProgress::Segment {
                sequence: u64::from(header.psn) * mtu,
                bytes: packet.size_bytes,
                advance: after - before,
            },
            node.id,
            causes,
        )?;
        let Some(reply) = arrival.reply else {
            return Ok(None);
        };
        let ready = wakes(state.in_service.is_none(), state.tx_ready_pending);
        let id = swift::allocate(
            node.id,
            nodes,
            state.next_payload_seq,
            state.sourced_packets,
        )?;
        Ok(Some(answer(id, packet.flow, reply, label, ready)))
    }

    /// The timer of a receiver comes: it sends the ACK that it has held back. After an ACK in
    /// between, the timer can come too early. Then it is set again.
    #[inline(never)]
    pub(in crate::scalar) fn host_falcon_ack_due<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        flow: FlowId,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let answer = self.falcon_held_ack(node, parent, flow)?;
        self.falcon_answer::<SPRAY>(node, parent, answer, children)?;
        self.falcon_ack_timer(node, parent, flow, children)
    }

    /// The timer in its host's own state.
    #[inline(always)]
    fn falcon_held_ack(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        flow: FlowId,
    ) -> Result<Option<Answer>, ExecutionError> {
        let nodes = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let state = match self.host_state_mut(node) {
            Ok(state) => state,
            Err(error) => return Err(error),
        };
        let unexpected = ExecutionError::UnexpectedGeneratorEmission {
            node: node.id,
            flow,
            payload: parent.payload,
        };
        let Some(host) = ends(&mut state.swift_receivers) else {
            return Err(unexpected);
        };
        let Some(receiver) = host.receivers.get_mut(&flow) else {
            return Err(unexpected);
        };
        if !receiver.ack_timer_armed || receiver.ack_timer_payload != parent.payload {
            return Err(unexpected);
        }
        let Some(reply) = crate::falcon::on_ack_timer(receiver, parent.key.time_ns) else {
            return Ok(None);
        };
        let ready = state.in_service.is_none() && !state.tx_ready_pending;
        let id = swift::allocate(
            node.id,
            nodes,
            &mut state.next_payload_seq,
            &mut state.sourced_packets,
        )?;
        state.tx_ready_pending = state.tx_ready_pending || ready;
        Ok(Some(answer(id, flow, reply, receiver.label, ready)))
    }

    /// Sends a reply of the receiver. The bitmap of an extended ACK waits beside it at the host.
    #[inline(always)]
    fn falcon_answer<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        answer: Option<Answer>,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let Some(answer) = answer else {
            return Ok(());
        };
        if let Some(row) = answer.row {
            self.put_sack(node, answer.packet.id, row)?;
        }
        let label = if SPRAY && self.has_label(answer.packet.flow) {
            Some(answer.label)
        } else {
            None
        };
        self.send_reply::<SPRAY>(node, parent, &answer.packet, label, answer.ready, children)
    }

    /// Sets the timer of a receiver that holds an ACK back, unless its last one is still to come.
    #[inline(always)]
    fn falcon_ack_timer(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        flow: FlowId,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let stop_ns = self.image.stop_time_ns;
        let state = match self.host_state_mut(node) {
            Ok(state) => state,
            Err(error) => return Err(error),
        };
        let Some(host) = ends(&mut state.swift_receivers) else {
            return Ok(());
        };
        let Some(receiver) = host.receivers.get_mut(&flow) else {
            return Ok(());
        };
        let Some(due_ns) = receiver.ack_due_ns else {
            return Ok(());
        };
        if receiver.ack_timer_armed || due_ns > stop_ns {
            return Ok(());
        }
        receiver.ack_timer_armed = true;
        let timer = ChildEmission {
            target: node.id,
            kind: EventKind::PacingTimer,
            payload: receiver.ack_timer_payload,
            time_ns: due_ns,
        };
        timer.emit(node.id, &mut state.next_origin_seq, parent, children)
    }
}

fn answer(id: PayloadId, flow: FlowId, reply: FalconReply, label: u32, ready: bool) -> Answer {
    let (kind, row) = match reply.kind {
        FalconReplyKind::Ack => (PacketKind::FalconAck(reply.header), None),
        FalconReplyKind::ExtendedAck => (
            PacketKind::FalconExtendedAck(reply.header),
            Some(SackReply::of_bitmap(reply.bitmap)),
        ),
        FalconReplyKind::Nack => (PacketKind::FalconNack(reply.header), None),
    };
    Answer {
        packet: PacketDescriptor {
            id,
            flow,
            size_bytes: reply_bytes(reply.kind),
            ecn_marked: false,
            kind,
        },
        row,
        label,
        ready,
    }
}
