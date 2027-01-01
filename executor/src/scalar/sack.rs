//! SACK transport at an endpoint and ownership of the option between endpoints.
use super::*;
use crate::sack::{self as rule, SackAck, SackBlocks, TimerAction};
use crate::{FlowGeneratorState, SackReplies, SackReply, TcpGenerator, TcpSackAckHeader};

pub(super) enum Input {
    Start,
    Feedback(PacketDescriptor),
    Expiry,
}

pub(super) struct Step {
    pub plan: TcpSendPlan,
    pub superseded: Option<SupersededTimer>,
    pub completed: Option<TcpAckHeader>,
}

/// Materialize the segments in exactly the order returned by the protocol. Resends
/// are wire attempts but do not advance the generator's fresh-byte counters.
#[inline(never)]
pub(super) fn step(
    source: tcp::Source,
    state: &mut HostState,
    position: usize,
    input: Input,
) -> Result<Step, ExecutionError> {
    let node = source.node;
    let flow = source.flow;
    let missing = ExecutionError::UnknownGenerator { node, flow };
    let generator = &mut state.generators[position];
    let FlowGeneratorKind::Tcp(mut tcp) = generator.kind else {
        return Err(missing);
    };
    let Some(table) = state.tcp_receivers.sack_mut() else {
        return Err(missing);
    };
    let Some(board) = table.senders.get_mut(&flow) else {
        return Err(missing);
    };
    let mut out = Vec::new();
    let mut superseded = None;
    let mut completed = None;
    match input {
        Input::Start => rule::fill(&mut tcp, &mut out),
        Input::Expiry => {
            tcp.active_timer = None;
            out.push(rule::on_timeout(&mut tcp, board));
        }
        Input::Feedback(packet) => {
            let (header, blocks) = match packet.kind {
                PacketKind::TcpAck(h) => (h, SackBlocks::default()),
                PacketKind::TcpSackAck(h) => {
                    let row = table
                        .live
                        .remove(&packet.id)
                        .ok_or(ExecutionError::UnknownPacket(packet.id))?;
                    (
                        TcpAckHeader {
                            acknowledgment: h.acknowledgment,
                            acknowledged_bytes: row.acknowledged_bytes,
                            echoed_sent_time_ns: h.echoed_sent_time_ns,
                        },
                        SackBlocks {
                            count: h.block_count as usize,
                            ranges: row.ranges,
                        },
                    )
                }
                _ => return Err(ExecutionError::UnknownPacket(packet.id)),
            };
            apply_generator_feedback(generator, node)?;
            let before = tcp.highest_ack;
            let ack = SackAck {
                edge: header.acknowledgment,
                echoed_sent_time_ns: header.echoed_sent_time_ns,
                ece: packet.ecn_marked,
                blocks,
            };
            let action = rule::on_ack(&mut tcp, board, &ack, source.now, &mut out);
            if !matches!(action, TimerAction::Keep) {
                if let Some(timer) = tcp.active_timer.take() {
                    superseded = Some(SupersededTimer {
                        target: node,
                        payload: timer.attempt,
                        deadline_ns: timer.deadline_ns,
                    });
                }
            }
            if before < tcp.total_bytes && tcp.highest_ack == tcp.total_bytes {
                completed = Some(TcpAckHeader {
                    acknowledgment: tcp.highest_ack,
                    ..header
                });
            }
        }
    }
    let packets = attempts(
        source,
        &out,
        generator,
        &mut tcp,
        &mut state.next_payload_seq,
    )?;
    let reserved = generator.next_emission.status == GeneratorStatus::Scheduled;
    let timer = tcp::arm(source, &mut tcp, reserved)?;
    if !reserved {
        generator.next_emission.status = if tcp.highest_ack >= tcp.total_bytes {
            GeneratorStatus::Finished
        } else {
            GeneratorStatus::Blocked
        };
    }
    tcp::store(generator, tcp);
    state.sourced_packets = tcp::add(node, state.sourced_packets, packets.len() as u64)?;
    Ok(Step {
        plan: TcpSendPlan { packets, timer },
        superseded,
        completed,
    })
}

/// Allocate in send order after ending the borrow of the scoreboard.
pub(super) fn attempts(
    source: tcp::Source,
    out: &[rule::Segment],
    generator: &mut FlowGeneratorState,
    tcp: &mut TcpGenerator,
    next: &mut u64,
) -> Result<Vec<PacketDescriptor>, ExecutionError> {
    let node = source.node;
    let mut packets = Vec::with_capacity(out.len());
    let mut i = 0;
    while i < out.len() {
        let segment = out[i];
        let id = tcp::allocate(node, source.nodes, next)?;
        tcp.last_attempt = id;
        if !segment.again {
            generator.packets_emitted = tcp::add(node, generator.packets_emitted, 1)?;
            generator.bytes_emitted = tcp::add(node, generator.bytes_emitted, segment.size)?;
        }
        packets.push(source.data(id, segment.start, segment.size, segment.again));
        i += 1;
    }
    Ok(packets)
}

// Aeneas models BTreeMap::get for these side tables.
#[allow(clippy::unnecessary_get_then_check)]
pub(super) fn expired(state: &HostState, parent: Event) -> Option<FlowId> {
    let table = state.tcp_receivers.sack()?;
    let mut i = 0;
    while i < state.generators.len() {
        let g = &state.generators[i];
        if let FlowGeneratorKind::Tcp(t) = &g.kind {
            if t.active_timer
                .is_some_and(|x| x.attempt == parent.payload && x.deadline_ns == parent.key.time_ns)
                && table.senders.get(&g.flow).is_some()
            {
                return Some(g.flow);
            }
        }
        i += 1;
    }
    None
}

/// Only a nonempty SACK reply and an extended ACK of Falcon own a side-table row.
#[inline(always)]
pub(crate) fn carries_option(kind: PacketKind) -> bool {
    #[cfg(all(test, not(feature = "viz")))]
    super::REPLY_CHECKS.set(super::REPLY_CHECKS.get() + 1);
    matches!(
        kind,
        PacketKind::TcpSackAck(_) | PacketKind::FalconExtendedAck(_)
    )
}

impl TransitionState<'_> {
    /// Index only the endpoint's side tables. No stage or generator scan.
    #[inline(always)]
    pub(super) fn sack_host(&self, node: NodeDescriptor) -> Result<bool, ExecutionError> {
        #[cfg(all(test, not(feature = "viz")))]
        super::REPLY_CHECKS.set(super::REPLY_CHECKS.get() + 1);
        match self.host_state(node) {
            Ok(host) => Ok(host.tcp_receivers.sack().is_some()),
            Err(error) => Err(error),
        }
    }

    #[inline(always)]
    #[allow(clippy::unnecessary_get_then_check)]
    pub(super) fn sack_endpoint(
        &self,
        node: NodeDescriptor,
        flow: FlowId,
        sender: bool,
    ) -> Result<bool, ExecutionError> {
        match self.host_state(node) {
            Ok(host) => match host.tcp_receivers.sack() {
                Some(table) if sender => Ok(table.senders.get(&flow).is_some()),
                Some(table) => Ok(table.receivers.get(&flow).is_some()),
                None => Ok(false),
            },
            Err(error) => Err(error),
        }
    }

    pub(super) fn sack_receive(
        &mut self,
        node: NodeDescriptor,
        p: &PacketDescriptor,
        h: TcpDataHeader,
    ) -> Result<(u64, SackBlocks), ExecutionError> {
        let missing = || ExecutionError::UnknownGenerator {
            node: node.id,
            flow: p.flow,
        };
        let slot = self.local_state_slot(node)?;
        let Some((host, index)) = self.hosts.entry_mut(slot) else {
            return Err(invalid_slot(node));
        };
        let Some(i) = index.parts_mut().0.first_receiver(p.flow) else {
            return Err(missing());
        };
        let Some(table) = host.tcp_receivers.sack_mut() else {
            return Err(missing());
        };
        let Some(held) = table.receivers.get_mut(&p.flow) else {
            return Err(missing());
        };
        let frontier = &mut table.rows[i].next_expected_sequence;
        let old = *frontier;
        held.receive(
            frontier,
            h.sequence,
            tcp::add(node.id, h.sequence, p.size_bytes)?,
        );
        Ok((*frontier - old, held.blocks()))
    }

    pub(super) fn attach_sack(
        &mut self,
        node: NodeDescriptor,
        ack: &mut PacketDescriptor,
        blocks: SackBlocks,
    ) -> Result<(), ExecutionError> {
        if blocks.count == 0 {
            return Ok(());
        }
        let PacketKind::TcpAck(header) = ack.kind else {
            return Err(ExecutionError::UnknownPacket(ack.id));
        };
        ack.kind = PacketKind::TcpSackAck(TcpSackAckHeader {
            acknowledgment: header.acknowledgment,
            echoed_sent_time_ns: header.echoed_sent_time_ns,
            block_count: blocks.count as u8,
        });
        ack.size_bytes += rule::option_bytes(blocks.count as u64);
        self.put_sack(
            node,
            ack.id,
            SackReply {
                acknowledged_bytes: header.acknowledged_bytes,
                ranges: blocks.ranges,
            },
        )
    }

    pub(super) fn sack_step(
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
        let position =
            self.source_position(node, flow)?
                .ok_or(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow,
                })?;
        match self.host_state_mut(node) {
            Ok(host) => step(source, host, position, input),
            Err(error) => Err(error),
        }
    }

    /// The rows of a node. A host keeps those of Falcon, which are bitmaps, with its Falcon ends.
    // Match explicitly across the returned borrow. Aeneas cannot write back through Try.
    #[allow(clippy::question_mark)]
    fn live_sack(
        &mut self,
        node: NodeDescriptor,
        bitmap: bool,
    ) -> Result<&mut SackReplies, ExecutionError> {
        let slot = match self.local_state_slot(node) {
            Ok(slot) => slot,
            Err(error) => return Err(error),
        };
        match node.kind {
            NodeKind::Host => {
                if let Some((host, _)) = self.hosts.entry_mut(slot) {
                    if bitmap {
                        if let Some(table) = host.falcon_mut() {
                            return Ok(&mut table.live);
                        }
                    } else if let Some(table) = host.tcp_receivers.sack_mut() {
                        return Ok(&mut table.live);
                    }
                }
            }
            NodeKind::Switch => {
                if let Some(crate::SwitchLinkControl::Sack(port)) =
                    &mut self.switch_states[slot].queues[0].pfc
                {
                    return Ok(&mut port.live);
                }
            }
        }
        Err(invalid_slot(node))
    }

    pub(crate) fn take_sack(
        &mut self,
        node: NodeDescriptor,
        id: PayloadId,
        bitmap: bool,
    ) -> Result<SackReply, ExecutionError> {
        match self.live_sack(node, bitmap) {
            Ok(table) => table.remove(&id).ok_or(ExecutionError::UnknownPacket(id)),
            Err(error) => Err(error),
        }
    }

    pub(crate) fn put_sack(
        &mut self,
        node: NodeDescriptor,
        id: PayloadId,
        row: SackReply,
    ) -> Result<(), ExecutionError> {
        match self.live_sack(node, row.is_bitmap()) {
            Ok(table) => match table.insert(id, row) {
                Some(_) => Err(ExecutionError::DuplicatePayload(id)),
                None => Ok(()),
            },
            Err(error) => Err(error),
        }
    }

    /// Scalar can transfer ownership immediately. CPU sends the option with the event.
    #[inline(never)]
    pub(super) fn forward_sack(
        &mut self,
        node: NodeDescriptor,
        target: &Result<NodeId, ExecutionError>,
        packet: &PacketDescriptor,
    ) -> Result<(), ExecutionError> {
        if self.local_node.is_none() {
            if let Ok(next) = target {
                let bitmap = matches!(packet.kind, PacketKind::FalconExtendedAck(_));
                let row = self.take_sack(node, packet.id, bitmap)?;
                self.put_sack(self.node(*next)?, packet.id, row)?;
            }
        }
        Ok(())
    }
}
