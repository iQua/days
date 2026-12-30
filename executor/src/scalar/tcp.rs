//! Host-local TCP transitions. The caller supplies the indexed sender or receiver,
//! the packet store and the stage callbacks. A send plan owns its packets in wire order.

use super::*;
use crate::tcp_ledger::{Flows, Segments};
use crate::{FlowGeneratorState, TcpGenerator, TcpPhase, TcpReceiverState};

/// Consume the payload already reserved by the scheduled event.
#[inline(always)]
pub(super) fn initial(
    node: NodeId,
    now: u64,
    packet: PacketDescriptor,
    header: TcpDataHeader,
    generator: &mut FlowGeneratorState,
    sourced: &mut u64,
) -> Result<(), ExecutionError> {
    let unexpected = ExecutionError::UnexpectedGeneratorEmission {
        node,
        flow: packet.flow,
        payload: packet.id,
    };
    let FlowGeneratorKind::Tcp(mut sender) = generator.kind else {
        return Err(unexpected);
    };
    let emission = generator.next_emission;
    if emission.status != GeneratorStatus::Scheduled
        || emission.payload != packet.id
        || emission.departure_time_ns != now
        || header.sequence != sender.next_sequence
        || header.sent_time_ns != now
        || header.retransmission
    {
        return Err(unexpected);
    }
    source::next_packet(
        packet,
        sender.mss_bytes,
        sender.total_bytes,
        sender.next_sequence,
    )?;
    generator.packets_emitted = add(node, generator.packets_emitted, 1)?;
    generator.bytes_emitted = add(node, generator.bytes_emitted, packet.size_bytes)?;
    sender.next_sequence = add(node, sender.next_sequence, packet.size_bytes)?;
    sender.bytes_in_flight = add(node, sender.bytes_in_flight, packet.size_bytes)?;
    sender.last_attempt = packet.id;
    generator.next_emission.status = GeneratorStatus::Blocked;
    store(generator, sender);
    *sourced = add(node, *sourced, 1)?;
    Ok(())
}

#[inline(always)]
pub(super) fn add(node: NodeId, n: u64, delta: u64) -> Result<u64, ExecutionError> {
    n.checked_add(delta)
        .ok_or(ExecutionError::CounterOverflow(node))
}

#[inline(always)]
pub(super) fn store(generator: &mut FlowGeneratorState, sender: TcpGenerator) {
    generator.feedback.outstanding_bytes = sender.bytes_in_flight;
    generator.feedback.unacknowledged_bytes = sender.bytes_in_flight;
    generator.kind = FlowGeneratorKind::Tcp(sender);
}

/// The collective stage observes only bytes newly covered by the contiguous prefix.
#[inline(always)]
pub(super) fn receive(
    node: NodeId,
    receiver: &mut TcpReceiverState,
    start: u64,
    size: u64,
) -> Result<u64, ExecutionError> {
    let end = add(node, start, size)?;
    let before = receiver.next_expected_sequence;
    tcp_receive_range(receiver, start, end);
    Ok(receiver.next_expected_sequence - before)
}

#[inline(always)]
pub(super) fn allocate(
    node: NodeId,
    nodes: u64,
    cursor: &mut u64,
) -> Result<PayloadId, ExecutionError> {
    let id = allocate_payload_id(node, nodes, *cursor)
        .ok_or(ExecutionError::PayloadSequenceOverflow(node))?;
    *cursor = cursor
        .checked_add(1)
        .ok_or(ExecutionError::PayloadSequenceOverflow(node))?;
    Ok(id)
}

/// Even duplicates and arrivals beyond a gap elicit the current cumulative ACK.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(super) fn reply(
    node: NodeId,
    nodes: u64,
    packet: PacketDescriptor,
    sent: u64,
    dctcp: bool,
    receiver: &TcpReceiverState,
    cursor: &mut u64,
    received: &mut u64,
    sourced: &mut u64,
) -> Result<PacketDescriptor, ExecutionError> {
    let id = allocate(node, nodes, cursor)?;
    *received = add(node, *received, 1)?;
    *sourced = add(node, *sourced, 1)?;
    Ok(PacketDescriptor {
        id,
        flow: packet.flow,
        size_bytes: receiver.ack_size_bytes,
        ecn_marked: dctcp & packet.ecn_marked,
        kind: PacketKind::TcpAck(TcpAckHeader {
            acknowledgment: receiver.next_expected_sequence,
            acknowledged_bytes: packet.size_bytes,
            echoed_sent_time_ns: sent,
        }),
    })
}

#[derive(Clone, Copy)]
pub(super) struct Request {
    pub(super) retry: Option<u64>,
    pub(super) fill: bool,
    pub(super) reserved: bool,
}

impl Request {
    pub(super) const START: Self = Self {
        retry: None,
        fill: true,
        reserved: false,
    };
}

struct Action {
    input: Option<TcpTransitionInput>,
    retry: Option<u64>,
    fill: bool,
    superseded: Option<TcpTimerState>,
}

/// The input of the sender. The echoed wire size is used only by stage accounting.
pub(super) struct Ack {
    pub(super) acknowledgment: u64,
    pub(super) echoed_sent_time_ns: u64,
    pub(super) ece: bool,
}

#[inline(always)]
fn progress<const DCTCP: bool>(
    sender: &mut TcpGenerator,
    ack: u64,
    now: u64,
    echo: u64,
    ece: bool,
) -> Action {
    let bytes = ack - sender.highest_ack;
    let flight = sender.bytes_in_flight;
    let sample = now.saturating_sub(echo).max(1);
    sender.rto_ns = crate::tcp::update_rto_ns(&mut sender.srtt_ns, &mut sender.rtt_var_ns, sample);
    sender
        .control
        .on_ack_mode::<DCTCP>(bytes, now, sample, flight, ack, ece);
    sender.bytes_in_flight = flight.saturating_sub(bytes);
    sender.highest_ack = ack;
    sender.duplicate_acks = 0;
    sender.recovery_high_sequence = sender.control.recovery_high_sequence();
    // Below the recovery point the next byte is missing, in fast recovery and after a timeout.
    let partial = ack < sender.recovery_high_sequence;
    let input = if DCTCP {
        TcpTransitionInput::DctcpAck {
            acknowledged_bytes: bytes,
            rtt_sample_ns: sample,
            flight_size_bytes: flight,
            acknowledgment: ack,
            ece,
        }
    } else {
        TcpTransitionInput::NewAck {
            acknowledged_bytes: bytes,
            rtt_sample_ns: sample,
            flight_size_bytes: flight,
            acknowledgment: ack,
        }
    };
    Action {
        input: Some(input),
        retry: partial.then_some(ack),
        fill: ack < sender.total_bytes,
        superseded: sender.active_timer.take(),
    }
}

#[inline(always)]
fn duplicate(sender: &mut TcpGenerator, now: u64) -> Action {
    let flight = sender.bytes_in_flight;
    let enter = sender.control.on_duplicate_ack(flight, now);
    sender.duplicate_acks = sender.control.duplicate_acks();
    if enter {
        sender.recovery_high_sequence = sender.next_sequence;
        sender
            .control
            .set_recovery_high_sequence(sender.next_sequence);
    }
    Action {
        input: Some(TcpTransitionInput::DuplicateAck {
            flight_size_bytes: flight,
            recovery_high_sequence: sender.next_sequence,
        }),
        retry: enter.then_some(sender.highest_ack),
        fill: !enter && sender.control.phase() == TcpPhase::FastRecovery,
        superseded: if enter {
            sender.active_timer.take()
        } else {
            None
        },
    }
}

#[inline(always)]
fn acknowledge<const DCTCP: bool>(sender: &mut TcpGenerator, header: Ack, now: u64) -> Action {
    let ack = header.acknowledgment.min(sender.next_sequence);
    if ack > sender.highest_ack {
        progress::<DCTCP>(sender, ack, now, header.echoed_sent_time_ns, header.ece)
    } else if ack == sender.highest_ack
        && sender.highest_ack < sender.total_bytes
        && sender.bytes_in_flight != 0
    {
        duplicate(sender, now)
    } else {
        Action {
            input: None,
            retry: None,
            fill: false,
            superseded: None,
        }
    }
}

pub(super) struct Feedback {
    pub(super) through: Option<u64>,
    pub(super) superseded: Option<TcpTimerState>,
    pub(super) transition: Option<TcpTransitionRecord>,
    pub(super) request: Option<Request>,
    pub(super) stage_completed: bool,
}

#[inline(always)]
pub(super) fn feedback<const DCTCP: bool>(
    node: NodeId,
    key: EventKey,
    flow: FlowId,
    header: Ack,
    is_stage: bool,
    generator: &mut FlowGeneratorState,
) -> Result<Feedback, ExecutionError> {
    let FlowGeneratorKind::Tcp(mut sender) = generator.kind else {
        return Err(ExecutionError::UnknownGenerator { node, flow });
    };
    apply_generator_feedback(generator, node)?;
    let before = sender.control;
    let action = acknowledge::<DCTCP>(&mut sender, header, key.time_ns);
    store(generator, sender);
    let through = match action.input {
        Some(
            TcpTransitionInput::NewAck { acknowledgment, .. }
            | TcpTransitionInput::DctcpAck { acknowledgment, .. },
        ) => Some(acknowledgment),
        _ => None,
    };
    let transition = action.input.map(|input| TcpTransitionRecord {
        key,
        node,
        flow,
        mss_bytes: sender.mss_bytes,
        input,
        before,
        after: sender.control,
    });
    // A scheduled packet owns next_sequence until its event. An earlier hole
    // can still be retried, without refilling or replacing that reservation.
    let reserved = generator.next_emission.status == GeneratorStatus::Scheduled;
    let request = if action.input.is_some() && !(reserved && action.retry.is_none()) {
        Some(Request {
            retry: action.retry,
            fill: action.fill && !reserved,
            reserved,
        })
    } else {
        None
    };
    Ok(Feedback {
        through,
        superseded: action.superseded,
        transition,
        request,
        stage_completed: is_stage && through.is_some_and(|ack| ack >= sender.total_bytes),
    })
}

/// Every timer disarmed by feedback must be removed by the queue owner
/// before indexing children, even if its replacement has the same deadline.
#[inline(always)]
pub(super) fn commit(
    ledger: &mut impl Flows,
    cancellations: &mut Vec<SupersededTimer>,
    transitions: &mut Vec<TcpTransitionRecord>,
    node: NodeId,
    flow: FlowId,
    full: bool,
    feedback: &Feedback,
) -> Result<(), crate::tcp_ledger::TcpSegmentConflict> {
    if let Some(timer) = feedback.superseded {
        cancellations.push(SupersededTimer {
            target: node,
            payload: timer.attempt,
            deadline_ns: timer.deadline_ns,
        });
    }
    if let Some(ack) = feedback.through {
        crate::tcp_ledger::acknowledge_segments(ledger, flow, ack)?;
    }
    if full {
        if let Some(record) = feedback.transition {
            transitions.push(record);
        }
    }
    Ok(())
}

// Keep the option match explicit. Aeneas models Result's Try, but not Option's.
#[allow(clippy::question_mark)]
#[inline(always)]
fn timeout(
    generator: &mut FlowGeneratorState,
    node: NodeId,
    expiry: Event,
) -> Option<(FlowId, u64, TcpTransitionRecord)> {
    let FlowGeneratorKind::Tcp(mut sender) = generator.kind else {
        return None;
    };
    let Some(timer) = sender.active_timer else {
        return None;
    };
    if timer.attempt != expiry.payload || timer.deadline_ns != expiry.key.time_ns {
        return None;
    }
    sender.active_timer = None;
    let before = sender.control;
    sender.control.on_timeout(
        sender.bytes_in_flight,
        expiry.key.time_ns,
        sender.next_sequence,
    );
    sender.duplicate_acks = 0;
    sender.recovery_high_sequence = sender.next_sequence;
    sender
        .control
        .set_recovery_high_sequence(sender.next_sequence);
    sender.rto_ns = timer
        .rto_ns
        .saturating_add(timer.rto_ns)
        .min(crate::tcp::MAX_RTO_NS);
    generator.kind = FlowGeneratorKind::Tcp(sender);
    Some((
        generator.flow,
        sender.highest_ack,
        TcpTransitionRecord {
            key: expiry.key,
            node,
            flow: generator.flow,
            mss_bytes: sender.mss_bytes,
            input: TcpTransitionInput::Timeout {
                flight_size_bytes: sender.bytes_in_flight,
                recovery_high_sequence: sender.next_sequence,
            },
            before,
            after: sender.control,
        },
    ))
}

/// Only the first matching live timer consumes this event. An imported stale
/// event has no TCP effect and is left for the other timer owner to classify.
#[inline(always)]
pub(super) fn expire(
    generators: &mut [FlowGeneratorState],
    node: NodeId,
    expiry: Event,
) -> Option<(FlowId, u64, TcpTransitionRecord)> {
    let mut i = 0;
    while i < generators.len() {
        let hit = timeout(&mut generators[i], node, expiry);
        if hit.is_some() {
            return hit;
        }
        i += 1;
    }
    None
}

/// A retry uses the segment left at the cumulative ACK after any trimming.
#[inline(always)]
pub(super) fn select(
    ledger: &impl Flows,
    flow: FlowId,
    retry: Option<u64>,
) -> Result<Option<(u64, u64)>, ExecutionError> {
    let Some(sequence) = retry else {
        return Ok(None);
    };
    if let Some(queue) = ledger.queue(flow) {
        if let Some(packet) = queue.get(sequence) {
            return Ok(Some((sequence, packet.size_bytes)));
        }
    }
    Err(ExecutionError::MissingTcpSegment { flow, sequence })
}

#[derive(Clone, Copy)]
pub(super) struct Source {
    pub(super) node: NodeId,
    pub(super) nodes: u64,
    pub(super) flow: FlowId,
    pub(super) now: u64,
}

impl Source {
    #[inline(always)]
    pub(super) fn data(
        self,
        id: PayloadId,
        sequence: u64,
        size_bytes: u64,
        retransmission: bool,
    ) -> PacketDescriptor {
        PacketDescriptor {
            id,
            flow: self.flow,
            size_bytes,
            ecn_marked: false,
            kind: PacketKind::TcpData(TcpDataHeader {
                sequence,
                sent_time_ns: self.now,
                retransmission,
            }),
        }
    }
}

/// CUBIC saves fractional window credit for the next complete segment or tail.
/// Reno can spend the credit on a shorter segment now.
#[inline(always)]
fn allowance(sender: &TcpGenerator) -> u64 {
    let room = sender
        .control
        .cwnd_bytes(sender.mss_bytes)
        .saturating_sub(sender.bytes_in_flight);
    if room == 0 || sender.next_sequence >= sender.total_bytes {
        return 0;
    }
    let segment = sender
        .mss_bytes
        .min(sender.total_bytes - sender.next_sequence);
    if segment > room && matches!(sender.control, TcpCongestionControl::Cubic(_)) {
        return 0;
    }
    segment.min(room)
}

#[inline(always)]
fn fill(
    source: Source,
    sender: &mut TcpGenerator,
    cursor: &mut u64,
    count: &mut u64,
    bytes: &mut u64,
    packets: &mut Vec<PacketDescriptor>,
) -> Result<(), ExecutionError> {
    loop {
        let size = allowance(sender);
        if size == 0 {
            return Ok(());
        }
        let id = allocate(source.node, source.nodes, cursor)?;
        let sequence = sender.next_sequence;
        sender.next_sequence = add(source.node, sequence, size)?;
        sender.bytes_in_flight = add(source.node, sender.bytes_in_flight, size)?;
        sender.last_attempt = id;
        *count = add(source.node, *count, 1)?;
        *bytes = add(source.node, *bytes, size)?;
        packets.push(source.data(id, sequence, size, false));
        // A recovery duplicate or partial ACK permits one fresh segment.
        if sender.control.phase() == TcpPhase::FastRecovery {
            return Ok(());
        }
    }
}

#[inline(always)]
pub(super) fn arm(
    source: Source,
    sender: &mut TcpGenerator,
    reserved: bool,
) -> Result<Option<TcpTimerState>, ExecutionError> {
    if reserved || sender.active_timer.is_some() || sender.bytes_in_flight == 0 {
        return Ok(None);
    }
    sender.timer_generation = add(source.node, sender.timer_generation, 1)?;
    let deadline_ns = source
        .now
        .checked_add(sender.rto_ns)
        .ok_or(ExecutionError::GeneratorTimeOverflow(source.flow))?;
    let timer = TcpTimerState {
        attempt: sender.last_attempt,
        sequence: sender.highest_ack,
        deadline_ns,
        generation: sender.timer_generation,
        rto_ns: sender.rto_ns,
    };
    sender.active_timer = Some(timer);
    Ok(Some(timer))
}

#[inline(always)]
pub(super) fn prepare(
    source: Source,
    generator: &mut FlowGeneratorState,
    cursor: &mut u64,
    sourced: &mut u64,
    retry: Option<(u64, u64)>,
    fill_window: bool,
    reserved: bool,
) -> Result<TcpSendPlan, ExecutionError> {
    let FlowGeneratorKind::Tcp(mut sender) = generator.kind else {
        return Err(ExecutionError::UnknownGenerator {
            node: source.node,
            flow: source.flow,
        });
    };
    let mut packets = Vec::new();
    if let Some((sequence, size)) = retry {
        if sequence < sender.total_bytes {
            let id = allocate(source.node, source.nodes, cursor)?;
            sender.last_attempt = id;
            packets.push(source.data(id, sequence, size, true));
        }
    }
    if fill_window {
        fill(
            source,
            &mut sender,
            cursor,
            &mut generator.packets_emitted,
            &mut generator.bytes_emitted,
            &mut packets,
        )?;
    }
    let timer = arm(source, &mut sender, reserved)?;
    if !reserved {
        generator.next_emission.status = if sender.highest_ack >= sender.total_bytes {
            GeneratorStatus::Finished
        } else {
            GeneratorStatus::Blocked
        };
    }
    store(generator, sender);
    *sourced = add(
        source.node,
        *sourced,
        u64::try_from(packets.len()).unwrap_or(u64::MAX),
    )?;
    Ok(TcpSendPlan { packets, timer })
}

/// Commit every ledger write before making the first attempt visible to the queue.
#[inline(always)]
pub(super) fn record_attempts(
    ledger: &mut impl Flows,
    packets: &[PacketDescriptor],
) -> Result<(), crate::tcp_ledger::TcpSegmentConflict> {
    let mut i = 0;
    while i < packets.len() {
        crate::tcp_ledger::seed_segment(ledger, packets[i])?;
        i += 1;
    }
    Ok(())
}

/// Where a planned segment goes.
pub(super) trait SegmentSink {
    fn send<const SPRAY: bool>(
        &mut self,
        node: crate::NodeDescriptor,
        now_ns: u64,
        packet: PacketDescriptor,
    ) -> Result<(), ExecutionError>;
}

/// Sends the planned segments in order and stops at the first failure, before
/// claiming the transmitter.
#[inline(always)]
pub(super) fn publish<S: SegmentSink, const SPRAY: bool>(
    sink: &mut S,
    node: crate::NodeDescriptor,
    now_ns: u64,
    packets: &[PacketDescriptor],
) -> Result<(), ExecutionError> {
    let mut i = 0;
    while i < packets.len() {
        sink.send::<SPRAY>(node, now_ns, packets[i])?;
        i += 1;
    }
    Ok(())
}

#[inline(always)]
pub(super) fn wake(
    queue: &impl pfc::host::Queue,
    busy: Option<PayloadId>,
    pending: &mut bool,
) -> Option<PayloadId> {
    if busy.is_some() || *pending {
        return None;
    }
    let head = queue.head();
    if head.is_some() {
        *pending = true;
    }
    head
}

/// Allocate the timer's ordinal first. The equal-time ready event is ordered
/// by phase, independently of the order in which the children were stamped.
#[inline(always)]
pub(super) fn issue(
    node: NodeId,
    parent: Event,
    timer: Option<TcpTimerState>,
    ready: Option<PayloadId>,
    cursor: &mut u64,
    children: &mut Vec<Event>,
) -> Result<(), ExecutionError> {
    if let Some(timer) = timer {
        ChildEmission {
            target: node,
            kind: EventKind::RetransmissionTimeout,
            payload: timer.attempt,
            time_ns: timer.deadline_ns,
        }
        .emit(node, cursor, parent, children)?;
    }
    if let Some(payload) = ready {
        ChildEmission {
            target: node,
            kind: EventKind::TxReady,
            payload,
            time_ns: parent.key.time_ns,
        }
        .emit(node, cursor, parent, children)?;
    }
    Ok(())
}

/// Check the receiving endpoint and return the flow's ACK profile. The combined
/// difference is zero exactly for an ordinary packet at the right node. Only
/// DCTCP and misrouted packets need the second comparison.
#[inline(always)]
pub(super) fn arrival_profile(
    node: NodeId,
    endpoint: NodeId,
    flow: FlowId,
    dctcp: bool,
) -> Result<bool, ExecutionError> {
    let difference = node.0 ^ endpoint.0;
    let echo = dctcp as u64;
    if difference | echo == 0 {
        Ok(false)
    } else if node == endpoint {
        Ok(true)
    } else {
        Err(ExecutionError::FlowRouteMiss { flow, node })
    }
}
