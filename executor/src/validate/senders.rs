//! Which flow each sender of a host serves, and which packet is its timer token. The Dispatch
//! proofs extract these checks (`proofs/Proof/Time/roots.d/D1j`): no two hosts send the same flow,
//! and a timer token is no data packet.

use crate::{
    CollectiveStage, ConstantGenerator, FlowDescriptor, FlowGeneratorKind, FlowGeneratorState,
    FlowId, GeneratorStatus, GeneratorTermination, NodeId, PacketDescriptor, PacketKind, PayloadId,
    StageRole,
};

/// The transport of a flow's generator, as `validate_generators` records it per flow.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum GeneratorTransport {
    Tcp,
    Roce,
    Swift,
    Falcon,
    /// A constant source without a stage, and the size of its packets.
    Constant(u64),
    Other,
}

impl GeneratorTransport {
    pub(super) fn of(kind: FlowGeneratorKind, staged: bool) -> Self {
        match kind {
            FlowGeneratorKind::Constant(constant) => {
                if staged {
                    Self::Other
                } else {
                    Self::Constant(constant.packet_size_bytes)
                }
            }
            FlowGeneratorKind::Tcp(_) => Self::Tcp,
            FlowGeneratorKind::Roce(_) | FlowGeneratorKind::Hpcc(_) => Self::Roce,
            FlowGeneratorKind::Swift(_) => Self::Swift,
            FlowGeneratorKind::Falcon(_) => Self::Falcon,
        }
    }

    /// The flow of this sender can have a receiver in the table of the transport `table`.
    pub(super) const fn serves(self, table: Self) -> bool {
        match table {
            Self::Tcp => matches!(self, Self::Tcp),
            Self::Roce => matches!(self, Self::Roce),
            Self::Swift => matches!(self, Self::Swift),
            Self::Falcon => matches!(self, Self::Falcon),
            Self::Constant(_) | Self::Other => false,
        }
    }
}

/// The generator of a flow, if it has one, can have a packet of this kind: a TCP packet needs a TCP
/// sender, and the data of a TCP, RoCE, Swift or Falcon sender carries a header. The checks of the other
/// transports cover their own packets.
pub(super) const fn carries(kind: PacketKind, transport: Option<GeneratorTransport>) -> bool {
    match kind {
        PacketKind::TcpData(_) | PacketKind::TcpAck(_) | PacketKind::TcpSackAck(_) => {
            matches!(transport, Some(GeneratorTransport::Tcp))
        }
        PacketKind::RoceTrimmed(_) => matches!(transport, Some(GeneratorTransport::Roce)),
        PacketKind::Data => !matches!(
            transport,
            Some(
                GeneratorTransport::Tcp
                    | GeneratorTransport::Roce
                    | GeneratorTransport::Swift
                    | GeneratorTransport::Falcon
            )
        ),
        _ => true,
    }
}

/// A Falcon sender only accepts its own reply headers.
pub(super) fn generic_feedback(kind: &FlowGeneratorKind) -> bool {
    !matches!(kind, FlowGeneratorKind::Falcon(_))
}

/// Why a sender is not the one of its flow.
pub(super) enum SenderRefusal<'a> {
    /// Its flow does not follow the flow of the sender before it.
    Order,
    Unknown,
    /// The flow starts at another node.
    Source(&'a FlowDescriptor),
}

/// The flow `id`, which starts at `owner`.
pub(super) fn own_flow(
    flows: &[FlowDescriptor],
    owner: NodeId,
    id: FlowId,
) -> Result<&FlowDescriptor, SenderRefusal<'_>> {
    let position = id.0 as usize;
    if position >= flows.len() || flows[position].id != id {
        return Err(SenderRefusal::Unknown);
    }
    let flow = &flows[position];
    if flow.source != owner {
        return Err(SenderRefusal::Source(flow));
    }
    Ok(flow)
}

/// The flow of the sender at `index` in the table of host `owner`. The flows of the table ascend,
/// and each one starts at `owner`.
pub(super) fn sender_flow<'a>(
    flows: &'a [FlowDescriptor],
    owner: NodeId,
    senders: &[FlowGeneratorState],
    index: usize,
) -> Result<&'a FlowDescriptor, SenderRefusal<'a>> {
    let id = senders[index].flow;
    if index > 0 && senders[index - 1].flow.0 >= id.0 {
        return Err(SenderRefusal::Order);
    }
    own_flow(flows, owner, id)
}

/// The flow `id` comes from another host to `owner`, which has its receiver.
pub(super) fn hears(flows: &[FlowDescriptor], owner: NodeId, id: FlowId) -> bool {
    let position = id.0 as usize;
    if position >= flows.len() || flows[position].id != id {
        return false;
    }
    flows[position].target == owner && flows[position].source != owner
}

/// The flows of a table of receivers ascend, so the table has at most one receiver of a flow.
pub(super) fn ascends(previous: Option<FlowId>, flow: FlowId) -> bool {
    match previous {
        Some(last) => last.0 < flow.0,
        None => true,
    }
}

/// A pending timer has one event. `count` is `None` if the caller found none.
pub(super) fn ticks_once(count: Option<usize>) -> bool {
    match count {
        Some(count) => count == 1,
        None => false,
    }
}

/// `packet` can be the timer token of an HPCC, Swift or Falcon sender. `qp::token` checks a RoCE sender's.
pub(super) fn timer_token(generator: &FlowGeneratorState, packet: &PacketDescriptor) -> bool {
    let kind = match generator.kind {
        FlowGeneratorKind::Hpcc(_) => matches!(packet.kind, PacketKind::HpccPacingTimer),
        FlowGeneratorKind::Swift(_) => matches!(packet.kind, PacketKind::SwiftPacingTimer),
        FlowGeneratorKind::Falcon(_) => matches!(packet.kind, PacketKind::FalconPacingTimer),
        _ => false,
    };
    kind && packet.flow == generator.flow && packet.size_bytes == 0 && !packet.ecn_marked
}

/// The timer of a compute stage: a constant sender of no bytes whose interval is the duration.
pub(super) fn compute_timer(generator: &FlowGeneratorState, duration_ns: u64) -> bool {
    let FlowGeneratorKind::Constant(constant) = generator.kind else {
        return false;
    };
    constant.packet_size_bytes == 0
        && matches!(constant.termination, GeneratorTermination::Bytes(0))
        && constant.first_departure_ns == 0
        && constant.interval_ns == duration_ns
        && duration_ns != 0
        && generator.packets_emitted == 0
        && generator.bytes_emitted == 0
}

/// `owner`, one of `nodes` LPs, has issued `payload`: its sequence is below the `next` one.
pub(super) const fn allocated(payload: PayloadId, owner: NodeId, nodes: u64, next: u64) -> bool {
    match payload.0.checked_sub(owner.0) {
        Some(offset) => nodes != 0 && offset % nodes == 0 && offset / nodes < next,
        None => false,
    }
}

/// A scheduled payload that its host cannot emit next.
pub(super) enum EmissionRefusal {
    /// Another node issues it.
    Owner,
    /// The host has not issued the sequence.
    Unissued(u64),
    /// The flow has emitted more packets than the sequence.
    Consumed(u64),
}

/// `payload` is one that `owner`, one of `nodes` LPs, issued below the `next` sequence, and none of the `emitted` packets.
#[allow(clippy::manual_is_multiple_of)]
pub(super) fn scheduled(
    payload: PayloadId,
    owner: NodeId,
    nodes: u64,
    next: u64,
    emitted: u64,
) -> Result<(), EmissionRefusal> {
    if payload.0 < owner.0 || nodes == 0 || (payload.0 - owner.0) % nodes != 0 {
        return Err(EmissionRefusal::Owner);
    }
    let sequence = (payload.0 - owner.0) / nodes;
    if sequence >= next {
        return Err(EmissionRefusal::Unissued(sequence));
    }
    if sequence < emitted {
        return Err(EmissionRefusal::Consumed(sequence));
    }
    Ok(())
}

/// No data and no feedback of the packet's flow is on the way while the stage of its queue pair has
/// not started. Even a zero-frontier NACK can arm the pacer of such a pair.
pub(super) fn awake(
    packet: &PacketDescriptor,
    sender: &FlowGeneratorKind,
    stage: Option<&CollectiveStage>,
) -> bool {
    !(packet.kind.travels_forward() || packet.kind.is_feedback())
        || !matches!(
            sender,
            FlowGeneratorKind::Roce(_) | FlowGeneratorKind::Hpcc(_) | FlowGeneratorKind::Falcon(_)
        )
        || !matches!(stage, Some(stage) if !stage.activated)
}

/// A port serves no control frame: a frame is on the lane of its link, and arrives there once.
pub(super) const fn served(packet: &PacketDescriptor) -> bool {
    !packet.kind.is_control_frame()
}

/// A pending input is data at the source of its flow.
pub(super) fn input(packet: &PacketDescriptor, source: NodeId, target: NodeId) -> bool {
    packet.kind.is_data() && target == source
}

/// A pending pacing timer carries a queue-pair token, a compute packet or a stage notice.
pub(super) fn tick(packet: &PacketDescriptor) -> bool {
    packet.kind.is_timer_token()
        || !packet.ecn_marked && matches!(packet.kind, PacketKind::Data | PacketKind::StageNotify)
}

/// The host of a pending pacing timer. The timer of a Swift or Falcon receiver is at the target of the flow,
/// and every other one is at the source.
pub(super) const fn tick_owner(flow: &FlowDescriptor, packet: &PacketDescriptor) -> NodeId {
    if matches!(
        packet.kind,
        PacketKind::SwiftDrainTimer | PacketKind::FalconAckTimer
    ) {
        flow.target
    } else {
        flow.source
    }
}

/// A pending pacing timer fires at the host that owns it.
pub(super) fn ticks_at(flow: &FlowDescriptor, packet: &PacketDescriptor, target: NodeId) -> bool {
    target == tick_owner(flow, packet)
}

/// A stage notice in flight goes from the source of its flow to the target.
pub(super) fn notice(flow: &FlowDescriptor, origin: NodeId, target: NodeId) -> bool {
    origin == flow.source && target == flow.target
}

/// The token of a compute stage: unmarked data of no bytes.
pub(super) fn compute_token(packet: &PacketDescriptor, flow: FlowId) -> bool {
    packet.flow == flow
        && packet.size_bytes == 0
        && matches!(packet.kind, PacketKind::Data)
        && !packet.ecn_marked
}

/// A stage notify: a collective stage whose transport is a constant timer generator.
/// Its timer names a `StageNotify` packet of the whole chunk, which then crosses out of band to
/// the target host on the pair's lane. TCP and RoCE stages carry their own generators.
pub(super) const fn notifies(sender: &FlowGeneratorKind, stage: Option<&CollectiveStage>) -> bool {
    matches!(sender, FlowGeneratorKind::Constant(_))
        && match stage {
            Some(stage) => matches!(stage.role, StageRole::Collective(_)),
            None => false,
        }
}

/// The one emission of a stage notify that may credit its stage, still scheduled or in flight.
pub(super) fn notified(
    packet: &PacketDescriptor,
    sender: &FlowGeneratorState,
    stage: Option<&CollectiveStage>,
) -> bool {
    notifies(&sender.kind, stage)
        && sender.next_emission.payload == packet.id
        && matches!(
            sender.next_emission.status,
            GeneratorStatus::Scheduled | GeneratorStatus::Finished
        )
}

/// The timer of a stage notify sends its chunk once. `lane` is the latency that the notice crosses
/// after the lead, `interval_ns`.
pub(super) fn notice_timer(
    sender: &FlowGeneratorState,
    timer: ConstantGenerator,
    lane: Option<u64>,
    chunk: u64,
) -> bool {
    let sent = if matches!(sender.next_emission.status, GeneratorStatus::Finished) {
        (1, chunk)
    } else {
        (0, 0)
    };
    matches!(lane, Some(latency) if latency == timer.first_departure_ns)
        && super::notify_duration_fits(timer.interval_ns, timer.first_departure_ns)
        && timer.packet_size_bytes == chunk
        && matches!(timer.termination, GeneratorTermination::Bytes(bytes) if bytes == chunk)
        && sender.packets_emitted == sent.0
        && sender.bytes_emitted == sent.1
}

/// The notice of a stage, unmarked and of the size of its chunk.
pub(super) fn stage_notice(packet: &PacketDescriptor, flow: FlowId, chunk: u64) -> bool {
    packet.flow == flow
        && packet.size_bytes == chunk
        && matches!(packet.kind, PacketKind::StageNotify)
        && !packet.ecn_marked
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::PayloadId;

    /// `validate_generators` claims each pending timer at its host first, so no whole image shows
    /// this comparison alone.
    #[test]
    fn a_pacing_timer_is_at_the_host_that_owns_it() {
        let (source, target) = (NodeId(1), NodeId(2));
        let flow = FlowDescriptor {
            id: FlowId(0),
            source,
            target,
            priority: 0,
            feedback_priority: 0,
            dctcp: false,
            route: Vec::new(),
            reverse_route: Vec::new(),
        };
        for (kind, owner, other) in [
            (PacketKind::SwiftDrainTimer, target, source),
            (PacketKind::SwiftPacingTimer, source, target),
            (PacketKind::RocePacingTimer, source, target),
            (PacketKind::HpccPacingTimer, source, target),
            (PacketKind::StageNotify, source, target),
            (PacketKind::Data, source, target),
        ] {
            let packet = PacketDescriptor {
                id: PayloadId(0),
                flow: flow.id,
                size_bytes: 0,
                ecn_marked: false,
                kind,
            };
            assert!(ticks_at(&flow, &packet, owner), "{kind:?}");
            assert!(!ticks_at(&flow, &packet, other), "{kind:?}");
        }
    }
}
