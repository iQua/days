//! Admission of packet trimming (R31): what [`crate::trim::refusal`] must know of an image, and the
//! class `high` of a port in a checkpoint.

use crate::scalar::selective::find_sender;
use crate::trim::{TrimConfig, TrimQueueState, TrimRefusal, TrimScenario, refusal};
use crate::{
    DropMarkPolicy, FlowDescriptor, FlowGeneratorKind, FlowGeneratorState, FlowId, HostState,
    NodeId, NodeKind, PacketDescriptor, PacketKind, PayloadId, RoceCongestionControl,
    RoceReceiverState, RoceSelectiveReceiverState, SchedulerKind, SimulationImage,
    SwiftReceiverState, SwitchQueueState,
};

use super::ValidationError;
use super::packets::flow_at;

fn smaller(least: Option<u64>, value: u64) -> Option<u64> {
    match least {
        Some(least) if least <= value => Some(least),
        _ => Some(value),
    }
}

fn weighted_fair(scheduler: &SchedulerKind) -> bool {
    matches!(scheduler, SchedulerKind::WeightedFairQueue(_))
}

/// The facts of the queues of one switch.
fn queues(queues: &[SwitchQueueState], mut facts: TrimScenario) -> TrimScenario {
    let mut index = 0;
    while index < queues.len() {
        let queue = &queues[index];
        facts.lossless =
            facts.lossless || queue.pfc_state().is_some() || queue.credit_state().is_some();
        facts.weighted_fair = facts.weighted_fair || weighted_fair(&queue.scheduler);
        match queue.drop_mark {
            DropMarkPolicy::TailDrop => {
                if queue.queue_capacity_packets == 0 {
                    facts.unlimited_data = true;
                }
            }
            DropMarkPolicy::EcnRamp(ramp) | DropMarkPolicy::EcnRampAtDeparture(ramp) => {
                facts.ramp_capacity_bytes = smaller(facts.ramp_capacity_bytes, ramp.capacity_bytes);
            }
        }
        index += 1;
    }
    facts
}

/// A local stage notice carries the whole chunk without crossing a switch.
fn local(flows: &[FlowDescriptor], id: FlowId) -> bool {
    match flow_at(flows, id) {
        Some(flow) => flow.route.is_empty(),
        None => false,
    }
}

fn dcqcn(control: RoceCongestionControl) -> bool {
    matches!(control, RoceCongestionControl::Dcqcn)
}

/// The facts of one sender of `host`.
fn sender(
    network: &SimulationImage,
    host: &HostState,
    generator: &FlowGeneratorState,
    mut facts: TrimScenario,
) -> TrimScenario {
    let (data, control) = match generator.kind {
        FlowGeneratorKind::Constant(source) => (source.packet_size_bytes, 0),
        FlowGeneratorKind::Tcp(tcp) => (
            tcp.mss_bytes.min(tcp.total_bytes),
            super::sack::max_ack(network, generator.flow, tcp.ack_size_bytes),
        ),
        FlowGeneratorKind::Roce(pair) => {
            if find_sender(&host.roce_selective, generator.flow).is_some() {
                facts.smallest_trimmable_bytes =
                    smaller(facts.smallest_trimmable_bytes, pair.pacer.mtu_bytes);
                facts.dcqcn = facts.dcqcn || dcqcn(pair.congestion_control);
            }
            (pair.pacer.mtu_bytes.min(pair.pacer.total_bytes), 0)
        }
        FlowGeneratorKind::Swift(pair) => (pair.mtu_bytes.min(pair.total_bytes), 0),
        FlowGeneratorKind::Falcon(pair) => (
            pair.mtu_bytes.min(pair.total_bytes),
            super::falcon::MAX_REPLY_BYTES,
        ),
        FlowGeneratorKind::Hpcc(pair) => (
            (pair.pacer.mtu_bytes.min(pair.pacer.total_bytes)).saturating_add(pair.int_wire_bytes),
            0,
        ),
    };
    facts.largest_data_bytes = facts.largest_data_bytes.max(data);
    facts.largest_control_bytes = facts.largest_control_bytes.max(control);
    facts
}

fn go_back_n_replies(rows: &[RoceReceiverState], mut largest: u64) -> u64 {
    let mut index = 0;
    while index < rows.len() {
        largest = largest.max(rows[index].ack_size_bytes);
        index += 1;
    }
    largest
}

fn selective_replies(rows: &[RoceSelectiveReceiverState], mut largest: u64) -> u64 {
    let mut index = 0;
    while index < rows.len() {
        largest = largest.max(rows[index].ack_size_bytes);
        index += 1;
    }
    largest
}

fn swift_replies(rows: &[SwiftReceiverState], mut largest: u64) -> u64 {
    let mut index = 0;
    while index < rows.len() {
        largest = largest.max(rows[index].ack_size_bytes);
        index += 1;
    }
    largest
}

/// The largest ACK or NACK that a queue pair of the host sends, but at least `largest`.
fn replies(host: &HostState, mut largest: u64) -> u64 {
    if let Some(rows) = &host.roce_receivers {
        largest = go_back_n_replies(rows, largest);
    }
    if let Some(own) = &host.roce_selective {
        largest = selective_replies(&own.receivers, largest);
    }
    if let Some(own) = &host.swift_receivers {
        largest = swift_replies(&own.receivers, largest);
    }
    largest
}

/// The facts of the senders of `host`.
fn senders(network: &SimulationImage, host: &HostState, mut facts: TrimScenario) -> TrimScenario {
    let mut index = 0;
    while index < host.generators.len() {
        let generator = &host.generators[index];
        if !local(&network.flows, generator.flow) {
            facts = sender(network, host, generator, facts);
        }
        index += 1;
    }
    facts
}

/// The facts of one host. It has a `pfc_state` also without PFC if it has RoCE senders, so the
/// switches tell of PFC. The ACKs and NACKs of queue pairs have the size that their receiver holds.
fn host(network: &SimulationImage, host: &HostState, mut facts: TrimScenario) -> TrimScenario {
    facts.lossless = facts.lossless || host.credit_state().is_some();
    facts = senders(network, host, facts);
    facts.largest_control_bytes = replies(host, facts.largest_control_bytes);
    facts
}

/// Reads the facts of an image, once for each run with `[switch.trim]`.
pub fn facts(network: &SimulationImage) -> TrimScenario {
    let mut facts = TrimScenario {
        lossless: false,
        weighted_fair: false,
        dcqcn: false,
        unlimited_data: false,
        ramp_capacity_bytes: None,
        smallest_trimmable_bytes: None,
        largest_data_bytes: 0,
        largest_control_bytes: 0,
    };
    let mut index = 0;
    while index < network.switch_states.len() {
        facts = queues(&network.switch_states[index].queues, facts);
        index += 1;
    }
    let mut index = 0;
    while index < network.host_states.len() {
        facts = host(network, &network.host_states[index], facts);
        index += 1;
    }
    facts
}

/// A packet that waits in the class `high`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HighPacket {
    pub trimmed: bool,
    pub size_bytes: u64,
}

fn count(
    waiting: &[PayloadId],
    mut bytes: u64,
    trim_size_bytes: u64,
    packet: &impl Fn(PayloadId) -> Option<HighPacket>,
) -> Result<u64, &'static str> {
    let mut index = 0;
    while index < waiting.len() {
        let Some(found) = packet(waiting[index]) else {
            return Err("holds a packet that is neither trimmed nor without data");
        };
        if found.trimmed && found.size_bytes > trim_size_bytes {
            return Err("holds a trimmed packet above `size_bytes`");
        }
        let Some(sum) = bytes.checked_add(found.size_bytes) else {
            return Err("holds more than 2^64 - 1 bytes");
        };
        bytes = sum;
        index += 1;
    }
    Ok(bytes)
}

/// Checks the class `high` of a port. `packet` finds a resident packet, or `None` if it is unknown
/// or does not belong here.
pub fn high(
    port: &TrimQueueState,
    packet: &impl Fn(PayloadId) -> Option<HighPacket>,
) -> Result<(), &'static str> {
    let (first, second) = port.high.as_slices();
    let size = port.config.size_bytes;
    let bytes = count(first, 0, size, packet)?;
    let bytes = count(second, bytes, size, packet)?;
    if bytes != port.high_bytes {
        return Err("disagrees with the bytes of its packets");
    }
    if bytes > port.config.control_capacity_bytes {
        return Err("holds more than `control_capacity_bytes`");
    }
    Ok(())
}

/// The host has a sender of a protocol that cannot use a trimmed packet.
fn untrimmable(generators: &[FlowGeneratorState]) -> bool {
    let mut index = 0;
    while index < generators.len() {
        if matches!(
            generators[index].kind,
            FlowGeneratorKind::Swift(_) | FlowGeneratorKind::Hpcc(_)
        ) {
            return true;
        }
        index += 1;
    }
    false
}

pub(super) enum Refusal {
    /// Some sender is one of Swift or HPCC.
    Sender,
    Rule(TrimRefusal),
}

/// The checks of `[switch.trim]` on the image.
pub(super) fn allow(network: &SimulationImage, config: &TrimConfig) -> Result<(), Refusal> {
    let mut index = 0;
    while index < network.host_states.len() {
        if untrimmable(&network.host_states[index].generators) {
            return Err(Refusal::Sender);
        }
        index += 1;
    }
    match refusal(&facts(network), config) {
        Some(reason) => Err(Refusal::Rule(reason)),
        None => Ok(()),
    }
}

pub(super) fn check(image: &SimulationImage, config: &TrimConfig) -> Result<(), ValidationError> {
    allow(image, config).map_err(|refusal| match refusal {
        Refusal::Sender => ValidationError::new("switch.trim does not support Swift or HPCC"),
        Refusal::Rule(reason) => ValidationError::new(format!("invalid switch.trim: {reason:?}")),
    })
}

/// The port has the settings `config` of the image.
pub(super) fn alike(queue: &SwitchQueueState, config: Option<TrimConfig>) -> bool {
    match (queue.trim_state(), config) {
        (Some(port), Some(config)) => port.config == config,
        (None, None) => true,
        _ => false,
    }
}

fn is_trimmed(kind: PacketKind) -> bool {
    matches!(kind, PacketKind::RoceTrimmed(_))
}

/// What the class `high` may hold: trimmed packets and packets without data.
pub(super) fn waits(packet: &PacketDescriptor) -> Option<HighPacket> {
    let trimmed = is_trimmed(packet.kind);
    if trimmed || (packet.kind.is_feedback() && !packet.kind.is_control_frame()) {
        Some(HighPacket {
            trimmed,
            size_bytes: packet.size_bytes,
        })
    } else {
        None
    }
}

/// The source of a flow does not hold a trimmed packet: a switch made it.
pub(super) fn held(packet: &PacketDescriptor, owner: NodeId, source: NodeId) -> bool {
    !is_trimmed(packet.kind) || owner != source
}

/// A trimmed packet arrives from a switch, and behind the last hop at the target of its flow.
pub(super) fn arrives(
    packet: &PacketDescriptor,
    origin: NodeKind,
    node: NodeId,
    target: NodeId,
) -> bool {
    match packet.kind {
        PacketKind::RoceTrimmed(header) => {
            matches!(origin, NodeKind::Switch) && (!header.last_hop || node == target)
        }
        _ => true,
    }
}

pub(super) fn check_port(
    image: &SimulationImage,
    queue: &SwitchQueueState,
    port: &TrimQueueState,
) -> Result<(), ValidationError> {
    high(port, &|id| waits(super::packet(image, id)?))
        .map_err(|why| ValidationError::new(format!("switch.trim high queue {why}")))?;
    if queue
        .queue
        .iter()
        .any(|id| super::packet(image, *id).is_some_and(|p| !p.kind.is_data()))
    {
        return Err(ValidationError::new(
            "switch.trim data queue contains a header or control packet",
        ));
    }
    Ok(())
}
