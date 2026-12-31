//! A host's steps for TCP senders with BBR (R44). The rules are in `crate::sack::bbr`. The receiver
//! and the option beside an ACK are those of the other flows with selective acknowledgements.

use super::*;
use crate::sack::bbr as rule;
use crate::sack::{SackAck, SackBlocks, TimerAction};
use crate::{SackHost, TcpGenerator};

pub(in crate::scalar) enum Input {
    Start,
    Feedback(PacketDescriptor),
    Expiry,
    /// The event of a departure.
    Tick,
}

/// What a step hands over: at most one packet, the timer and the event of the next departure.
pub(in crate::scalar) struct Step {
    pub plan: TcpSendPlan,
    pub departure: Option<ChildEmission>,
    superseded: Option<SupersededTimer>,
    completed: Option<TcpAckHeader>,
}

/// The ACK with the option that travels beside it.
fn read_ack(
    table: &mut SackHost,
    packet: PacketDescriptor,
) -> Result<(TcpAckHeader, SackBlocks), ExecutionError> {
    let unknown = ExecutionError::UnknownPacket(packet.id);
    match packet.kind {
        PacketKind::TcpAck(header) => Ok((header, SackBlocks::default())),
        PacketKind::TcpSackAck(header) => match table.live.remove(&packet.id) {
            Some(row) => Ok((
                TcpAckHeader {
                    acknowledgment: header.acknowledgment,
                    acknowledged_bytes: row.acknowledged_bytes,
                    echoed_sent_time_ns: header.echoed_sent_time_ns,
                },
                SackBlocks {
                    count: header.block_count as usize,
                    ranges: row.ranges,
                },
            )),
            None => Err(unknown),
        },
        _ => Err(unknown),
    }
}

/// Removes the pending timer unless it stays. `tcp::arm` then starts the next one.
#[allow(clippy::manual_map)] // The proof extraction has no model of `Option::map`.
fn release_timer(
    node: NodeId,
    sender: &mut TcpGenerator,
    action: TimerAction,
) -> Option<SupersededTimer> {
    if matches!(action, TimerAction::Keep) {
        return None;
    }
    let timer = sender.active_timer;
    sender.active_timer = None;
    match timer {
        Some(timer) => Some(SupersededTimer {
            target: node,
            payload: timer.attempt,
            deadline_ns: timer.deadline_ns,
        }),
        None => None,
    }
}

/// One step of a sender, in its host's own state.
#[inline(never)]
fn step(
    source: tcp::Source,
    state: &mut HostState,
    position: usize,
    input: Input,
) -> Result<Step, ExecutionError> {
    let node = source.node;
    let flow = source.flow;
    let missing = ExecutionError::UnknownGenerator { node, flow };
    let generator = &mut state.generators[position];
    let FlowGeneratorKind::Tcp(mut sender) = generator.kind else {
        return Err(missing);
    };
    let Some(table) = state.tcp_receivers.sack_mut() else {
        return Err(missing);
    };
    let mut acknowledged = None;
    if let Input::Feedback(packet) = input {
        let (header, blocks) = read_ack(table, packet)?;
        apply_generator_feedback(generator, node)?;
        acknowledged = Some((
            header,
            SackAck {
                edge: header.acknowledgment,
                echoed_sent_time_ns: header.echoed_sent_time_ns,
                ece: packet.ecn_marked,
                blocks,
            },
        ));
    }
    let Some(board) = table.senders.get_mut(&flow) else {
        return Err(missing);
    };
    let Some(host) = &mut table.bbr else {
        return Err(missing);
    };
    let Some(row) = host.senders.get_mut(&flow) else {
        return Err(missing);
    };
    let mut out = Vec::new();
    let mut superseded = None;
    let mut completed = None;
    match input {
        Input::Start => rule::begin(&mut sender, board, row, source.now, &mut out),
        Input::Expiry => {
            sender.active_timer = None;
            rule::on_timeout(&mut sender, board, row, source.now, &mut out);
        }
        Input::Tick => {
            let action = rule::on_tick(&mut sender, board, row, source.now, &mut out);
            superseded = release_timer(node, &mut sender, action);
        }
        Input::Feedback(_) => {
            if let Some((header, ack)) = acknowledged {
                let before = sender.highest_ack;
                let action = rule::on_ack(&mut sender, board, row, &ack, source.now, &mut out);
                superseded = release_timer(node, &mut sender, action);
                if before < sender.total_bytes && sender.highest_ack == sender.total_bytes {
                    completed = Some(TcpAckHeader {
                        acknowledgment: sender.highest_ack,
                        ..header
                    });
                }
            }
        }
    }
    let departure = match rule::arm(&sender, board, row) {
        Some(time_ns) => Some(ChildEmission {
            target: node,
            kind: EventKind::PacingTimer,
            payload: row.token,
            time_ns,
        }),
        None => None,
    };
    let packets = crate::scalar::sack::attempts(
        source,
        &out,
        generator,
        &mut sender,
        &mut state.next_payload_seq,
    )?;
    let timer = tcp::arm(source, &mut sender, false)?;
    generator.next_emission.status = if sender.highest_ack >= sender.total_bytes {
        GeneratorStatus::Finished
    } else {
        GeneratorStatus::Blocked
    };
    tcp::store(generator, sender);
    state.sourced_packets = tcp::add(node, state.sourced_packets, packets.len() as u64)?;
    Ok(Step {
        plan: TcpSendPlan { packets, timer },
        departure,
        superseded,
        completed,
    })
}

impl TransitionState<'_> {
    /// Whether the flow is a sender of this host with BBR.
    // Aeneas models BTreeMap::get for these side tables.
    #[allow(clippy::unnecessary_get_then_check)]
    pub(super) fn bbr_endpoint(
        &self,
        node: NodeDescriptor,
        flow: FlowId,
    ) -> Result<bool, ExecutionError> {
        match self.host_state(node) {
            Ok(host) => match host.tcp_receivers.sack() {
                Some(table) => Ok(table.bbr_sender(flow).is_some()),
                None => Ok(false),
            },
            Err(error) => Err(error),
        }
    }

    pub(super) fn bbr_step(
        &mut self,
        node: NodeDescriptor,
        flow: FlowId,
        now: u64,
        input: Input,
    ) -> Result<Step, ExecutionError> {
        let source = tcp::Source {
            node: node.id,
            nodes: self.image.nodes.len() as u64,
            flow,
            now,
        };
        let position = match self.source_position(node, flow)? {
            Some(position) => position,
            None => {
                return Err(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow,
                });
            }
        };
        let step = match self.host_state_mut(node) {
            Ok(host) => step(source, host, position, input)?,
            Err(error) => return Err(error),
        };
        if let Some(timer) = step.superseded {
            self.superseded_timers.push(timer);
        }
        Ok(step)
    }

    /// The packet, the timer and the ready card as for each TCP sender, then the departure.
    pub(super) fn install_bbr<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        step: Step,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        self.install_tcp_attempts::<SPRAY>(node, parent, step.plan, children)?;
        match step.departure {
            Some(departure) => self.emit_from_host(node, parent, departure, children),
            None => Ok(()),
        }
    }

    /// The event of a start, a timeout or a departure.
    #[inline(never)]
    pub(super) fn host_bbr<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        flow: FlowId,
        input: Input,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let step = self.bbr_step(node, flow, parent.key.time_ns, input)?;
        self.install_bbr::<SPRAY>(node, parent, step, children)
    }

    #[inline(never)]
    pub(super) fn host_bbr_ack<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: PacketDescriptor,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let step = self.bbr_step(
            node,
            packet.flow,
            parent.key.time_ns,
            Input::Feedback(packet),
        )?;
        let mut causes = PendingCauses::default();
        if let Some(h) = step.completed {
            self.complete_pair(
                node,
                &packet,
                h.acknowledgment,
                h.echoed_sent_time_ns,
                h.acknowledged_bytes,
                &mut causes,
            )?;
        }
        self.install_bbr::<SPRAY>(node, parent, step, children)?;
        self.activate_causes::<SPRAY>(node, parent, causes, children)
    }
}
