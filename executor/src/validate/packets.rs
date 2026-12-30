//! The packets of the image and those its senders can still make: their sizes, their flows and the
//! hops they take.
//!
//! The Dispatch proofs extract [`check`], [`senders`] and [`shortened`] (`D1j` and `W1` in
//! `proofs/Proof/Time/roots.d`): each packet has a flow, only a timer token is empty, and each hop
//! that a packet can take is noted with a delay that is no greater than the packet's.

use crate::{
    FlowDescriptor, FlowGeneratorKind, FlowGeneratorState, FlowId, GeneratorStatus, HostState,
    LinkDescriptor, LinkId, NodeId, PacketDescriptor, PacketKind, RoceSelectiveSenderState,
    spray::DecodedPath,
};

use super::route::{self, HopError};
use super::{
    ValidationError, hop_error, hpcc_future_data_min_bytes, packet_route, packet_terminal,
    placement, roce_future_data_min_bytes, senders, swift_future_data_min_bytes,
};

/// The first rule that a packet breaks, in the order the rules are checked.
enum Rule<E> {
    /// The token of a compute stage names its timer event. It is never enqueued or sent.
    ComputeToken,
    /// No engine has the mechanism of the packet yet.
    Unsupported,
    Empty,
    Flow,
    Mark,
    TimerToken,
    /// The caller's check of a frame or a reply.
    Frame(E),
    Hop(LinkId, HopError),
}

/// The hops that a packet of the image takes.
pub(super) enum Way {
    /// The route of its flow.
    Fixed,
    /// The path of the choice that a sprayed packet has.
    Chosen(DecodedPath),
    /// Those of all paths of its flow: a sprayed packet without a choice gets one when it leaves.
    Any(Vec<(LinkId, NodeId)>),
}

/// The packet, by index, that breaks `rule`.
pub(super) struct Refusal<E> {
    index: usize,
    rule: Rule<E>,
}

pub(super) fn flow_at(flows: &[FlowDescriptor], id: FlowId) -> Option<&FlowDescriptor> {
    let index = id.0 as usize;
    if index as u64 == id.0 && index < flows.len() && flows[index].id == id {
        Some(&flows[index])
    } else {
        None
    }
}

/// Packet kinds reserved for future mechanisms.
fn unsupported(kind: PacketKind) -> bool {
    matches!(kind, PacketKind::RoceNsccAck(_))
}

#[allow(clippy::too_many_arguments)]
fn packet<E>(
    links: &[LinkDescriptor],
    flows: &[FlowDescriptor],
    packet: &PacketDescriptor,
    compute: &impl Fn(&PacketDescriptor) -> bool,
    owned: &impl Fn(&PacketDescriptor, &FlowDescriptor) -> bool,
    frame: &impl Fn(&PacketDescriptor, &FlowDescriptor) -> Result<(), E>,
    way: &impl Fn(&PacketDescriptor, &FlowDescriptor) -> Way,
    note: &mut impl FnMut(LinkId, NodeId, u64, bool),
) -> Result<(), Rule<E>> {
    if compute(packet) {
        if senders::compute_token(packet, packet.flow) {
            return Ok(());
        }
        return Err(Rule::ComputeToken);
    }
    if unsupported(packet.kind) {
        return Err(Rule::Unsupported);
    }
    let token = packet.kind.is_timer_token();
    if packet.size_bytes == 0 && !token {
        return Err(Rule::Empty);
    }
    let Some(flow) = flow_at(flows, packet.flow) else {
        return Err(Rule::Flow);
    };
    if packet.ecn_marked && !placement::may_mark(packet.kind, flow.dctcp) {
        return Err(Rule::Mark);
    }
    if token {
        if packet.size_bytes == 0 && owned(packet, flow) {
            return Ok(());
        }
        return Err(Rule::TimerToken);
    }
    if let Err(error) = frame(packet, flow) {
        return Err(Rule::Frame(error));
    }
    if packet.kind.is_control_frame() {
        return Ok(());
    }
    let terminal = packet_terminal(flow, packet.kind);
    let bytes = packet.size_bytes;
    // A header's size says nothing about the host link it crossed as intact data.
    let skip = match packet.kind {
        PacketKind::RoceTrimmed(_) => Some(flow.source),
        _ => None,
    };
    let walked = match way(packet, flow) {
        Way::Fixed => {
            let path = packet_route(flow, packet.kind);
            route::delays(links, path, terminal, bytes, true, true, skip, note)
        }
        Way::Chosen(path) => {
            let path = &path.links[..path.len as usize];
            route::delays(links, path, terminal, bytes, true, true, skip, note)
        }
        Way::Any(hops) => spread(links, &hops, bytes, true, skip, note),
    };
    match walked {
        Ok(()) => Ok(()),
        Err((link, error)) => Err(Rule::Hop(link, error)),
    }
}

/// Checks the packets in table order and passes each hop of their routes to `note`.
///
/// `compute` says whether a compute stage owns the packet, `owned` whether a timer token is the one
/// of its queue pair, and `way` which hops it takes. `frame` is the caller's check of control frames
/// and replies.
#[allow(clippy::too_many_arguments)]
pub(super) fn check<E>(
    links: &[LinkDescriptor],
    flows: &[FlowDescriptor],
    packets: &[PacketDescriptor],
    compute: &impl Fn(&PacketDescriptor) -> bool,
    owned: &impl Fn(&PacketDescriptor, &FlowDescriptor) -> bool,
    frame: &impl Fn(&PacketDescriptor, &FlowDescriptor) -> Result<(), E>,
    way: &impl Fn(&PacketDescriptor, &FlowDescriptor) -> Way,
    note: &mut impl FnMut(LinkId, NodeId, u64, bool),
) -> Result<(), Refusal<E>> {
    let mut index = 0;
    while index < packets.len() {
        let next = &packets[index];
        if let Err(rule) = packet(links, flows, next, compute, owned, frame, way, note) {
            return Err(Refusal { index, rule });
        }
        index += 1;
    }
    Ok(())
}

impl Refusal<ValidationError> {
    pub(super) fn report(self, packets: &[PacketDescriptor]) -> ValidationError {
        let PacketDescriptor { id, flow, kind, .. } = packets[self.index];
        ValidationError::new(match self.rule {
            Rule::ComputeToken => {
                format!("compute timer token {id:?} must be a zero-byte NotECT data token")
            }
            Rule::Unsupported => {
                format!(
                    "packet {id:?} of kind {} needs NSCC, which no engine supports yet",
                    crate::packet_kind_name(kind)
                )
            }
            Rule::Empty => {
                format!("packet {id:?} has zero size, which cannot certify positive serialization")
            }
            Rule::Flow => format!("packet {id:?} references unknown flow {flow:?}"),
            Rule::Mark => format!(
                "packet {id:?} has an ECN mark on non-data kind {kind:?}; control and feedback are NotECT"
            ),
            Rule::TimerToken => {
                format!("timer token {id:?} must be zero-byte NotECT state owned by its queue pair")
            }
            Rule::Frame(error) => return error,
            Rule::Hop(link, error) => {
                return hop_error(link, &error, format_args!("packet {id:?}"));
            }
        })
    }
}

/// A hop of a sender's data, or of the replies to it, that has no usable delay.
pub(super) struct SenderRefusal<'a> {
    sender: &'a FlowGeneratorState,
    reply: bool,
    link: LinkId,
    error: HopError,
}

/// The least size of a packet that the sender can still make.
fn least(sender: &FlowGeneratorState) -> u64 {
    match sender.kind {
        FlowGeneratorKind::Constant(constant) => constant.packet_size_bytes,
        // TCP may send a short last segment, or one that the congestion window limits. So one byte
        // is the lower bound for every later segment.
        FlowGeneratorKind::Tcp(_) => 1,
        FlowGeneratorKind::Roce(roce) => roce_future_data_min_bytes(roce),
        FlowGeneratorKind::Swift(swift) => swift_future_data_min_bytes(swift),
        FlowGeneratorKind::Hpcc(hpcc) => hpcc_future_data_min_bytes(hpcc),
    }
}

/// The size of a reply to the sender's data, and whether data that it sent can still cause one.
/// `None` for a sender without replies.
fn reply(
    sender: &FlowGeneratorState,
    flow: &FlowDescriptor,
    reply_bytes: &impl Fn(&FlowDescriptor) -> u64,
) -> Option<(u64, bool)> {
    match sender.kind {
        FlowGeneratorKind::Constant(_) => None,
        FlowGeneratorKind::Tcp(tcp) => Some((tcp.ack_size_bytes, false)),
        FlowGeneratorKind::Roce(roce) => {
            Some((reply_bytes(flow), roce.snd_una < sender.bytes_emitted))
        }
        FlowGeneratorKind::Swift(swift) => {
            Some((reply_bytes(flow), swift.snd_una < sender.bytes_emitted))
        }
        FlowGeneratorKind::Hpcc(hpcc) => {
            Some((reply_bytes(flow), hpcc.snd_una < sender.bytes_emitted))
        }
    }
}

/// Passes each of `hops`, the links of all paths of a sprayed flow, to `note`.
fn spread(
    links: &[LinkDescriptor],
    hops: &[(LinkId, NodeId)],
    bytes: u64,
    live: bool,
    skip: Option<NodeId>,
    note: &mut impl FnMut(LinkId, NodeId, u64, bool),
) -> Result<(), (LinkId, HopError)> {
    let mut index = 0;
    while index < hops.len() {
        let (id, target) = hops[index];
        let link = route::link_at(links, id).expect("validated spray route names an existing link");
        match link.delay_ns(bytes) {
            Ok(delay) => {
                if skip != Some(link.source) {
                    note(link.id, target, delay, live);
                }
            }
            Err(error) => return Err((link.id, HopError::Delay(error))),
        }
        index += 1;
    }
    Ok(())
}

/// Only a finished sender stays silent. Feedback can restart a stopped one. The reply channels are
/// required as long as the image has any data of the flow, also data that can no longer cause a
/// reply: the proofs know only which packets the image has.
#[allow(clippy::too_many_arguments)]
fn sender<'a>(
    links: &[LinkDescriptor],
    flows: &[FlowDescriptor],
    sender: &'a FlowGeneratorState,
    sprayed: bool,
    hops: &impl Fn(&FlowDescriptor, bool) -> Vec<(LinkId, NodeId)>,
    reply_bytes: &impl Fn(&FlowDescriptor) -> u64,
    data: &impl Fn(FlowId) -> bool,
    note: &mut impl FnMut(LinkId, NodeId, u64, bool),
) -> Result<(), SenderRefusal<'a>> {
    let flow = flow_at(flows, sender.flow).expect("generator validation established flow");
    let live = !matches!(sender.next_emission.status, GeneratorStatus::Finished);
    if let Some((bytes, caused)) = reply(sender, flow, reply_bytes) {
        let live = live || caused || data(flow.id);
        let (path, end) = (&flow.reverse_route, flow.source);
        let walked = if sprayed {
            spread(links, &hops(flow, true), bytes, live, None, note)
        } else {
            route::delays(links, path, end, bytes, live, false, None, note)
        };
        if let Err((link, error)) = walked {
            return Err(SenderRefusal {
                sender,
                reply: true,
                link,
                error,
            });
        }
    }
    let bytes = least(sender);
    let walked = if sprayed {
        spread(links, &hops(flow, false), bytes, live, None, note)
    } else {
        route::delays(
            links,
            &flow.route,
            flow.target,
            bytes,
            live,
            false,
            None,
            note,
        )
    };
    match walked {
        Ok(()) => Ok(()),
        Err((link, error)) => Err(SenderRefusal {
            sender,
            reply: false,
            link,
            error,
        }),
    }
}

/// [`senders`] for the senders of one host.
#[allow(clippy::too_many_arguments)]
fn table_senders<'a>(
    links: &[LinkDescriptor],
    flows: &[FlowDescriptor],
    table: &'a [FlowGeneratorState],
    sprayed: bool,
    hops: &impl Fn(&FlowDescriptor, bool) -> Vec<(LinkId, NodeId)>,
    reply_bytes: &impl Fn(&FlowDescriptor) -> u64,
    data: &impl Fn(FlowId) -> bool,
    note: &mut impl FnMut(LinkId, NodeId, u64, bool),
) -> Result<(), SenderRefusal<'a>> {
    let mut index = 0;
    while index < table.len() {
        let next = &table[index];
        sender(links, flows, next, sprayed, hops, reply_bytes, data, note)?;
        index += 1;
    }
    Ok(())
}

/// Passes each hop that a later packet of a sender, or a reply to one, can take to `note`.
///
/// `hops` lists the hops of all paths of a flow in a `sprayed` image. `reply_bytes` is the size of
/// a reply from the receiver of a queue pair, and `data` says whether the image has data of a flow.
#[allow(clippy::too_many_arguments)]
pub(super) fn senders<'a>(
    links: &[LinkDescriptor],
    flows: &[FlowDescriptor],
    hosts: &'a [HostState],
    sprayed: bool,
    hops: &impl Fn(&FlowDescriptor, bool) -> Vec<(LinkId, NodeId)>,
    reply_bytes: &impl Fn(&FlowDescriptor) -> u64,
    data: &impl Fn(FlowId) -> bool,
    note: &mut impl FnMut(LinkId, NodeId, u64, bool),
) -> Result<(), SenderRefusal<'a>> {
    let mut host = 0;
    while host < hosts.len() {
        let table = &hosts[host].generators;
        table_senders(links, flows, table, sprayed, hops, reply_bytes, data, note)?;
        host += 1;
    }
    Ok(())
}

/// Notes one hop of a trimmed packet from `source`. The first link carries whole packets only. A
/// delay that is not representable bounds nothing.
fn cut_hop(
    links: &[LinkDescriptor],
    source: NodeId,
    id: LinkId,
    target: NodeId,
    bytes: u64,
    note: &mut impl FnMut(LinkId, NodeId, u64, bool),
) {
    let link = route::link_at(links, id).expect("route links were resolved before validation");
    if link.source != source {
        if let Ok(delay) = link.delay_ns(bytes) {
            note(id, target, delay, false);
        }
    }
}

/// [`shortened`] for all paths of a flow.
fn cut_spread(
    links: &[LinkDescriptor],
    source: NodeId,
    hops: &[(LinkId, NodeId)],
    bytes: u64,
    note: &mut impl FnMut(LinkId, NodeId, u64, bool),
) {
    let mut index = 0;
    while index < hops.len() {
        let (id, target) = hops[index];
        cut_hop(links, source, id, target, bytes, note);
        index += 1;
    }
}

/// [`shortened`] for one path.
fn cut_path(
    links: &[LinkDescriptor],
    source: NodeId,
    path: &[LinkId],
    terminal: NodeId,
    bytes: u64,
    note: &mut impl FnMut(LinkId, NodeId, u64, bool),
) {
    let mut step = 0;
    while step < path.len() {
        let target = route::direct_target(links, path, step, terminal);
        cut_hop(links, source, path[step], target, bytes, note);
        step += 1;
    }
}

/// Passes each hop that a trimmed packet of `bytes` can take to `note`. All future data and all
/// resident data of a queue pair have a sender. Its possible forward hops cover the fixed path and
/// every choice of the sprayer.
#[allow(clippy::too_many_arguments)]
pub(super) fn shortened(
    links: &[LinkDescriptor],
    flows: &[FlowDescriptor],
    hosts: &[HostState],
    sprayed: bool,
    bytes: u64,
    hops: &impl Fn(&FlowDescriptor, bool) -> Vec<(LinkId, NodeId)>,
    note: &mut impl FnMut(LinkId, NodeId, u64, bool),
) {
    let mut host = 0;
    while host < hosts.len() {
        if let Some(selective) = &hosts[host].roce_selective {
            cut_senders(links, flows, &selective.senders, sprayed, bytes, hops, note);
        }
        host += 1;
    }
}

/// [`shortened`] for the senders of one host.
#[allow(clippy::too_many_arguments)]
fn cut_senders(
    links: &[LinkDescriptor],
    flows: &[FlowDescriptor],
    senders: &[RoceSelectiveSenderState],
    sprayed: bool,
    bytes: u64,
    hops: &impl Fn(&FlowDescriptor, bool) -> Vec<(LinkId, NodeId)>,
    note: &mut impl FnMut(LinkId, NodeId, u64, bool),
) {
    let mut index = 0;
    while index < senders.len() {
        let flow = &flows[senders[index].flow.0 as usize];
        if sprayed {
            cut_spread(links, flow.source, &hops(flow, false), bytes, note);
        } else {
            cut_path(links, flow.source, &flow.route, flow.target, bytes, note);
        }
        index += 1;
    }
}

impl SenderRefusal<'_> {
    pub(super) fn report(self) -> ValidationError {
        let what = if !self.reply {
            "generator"
        } else {
            match self.sender.kind {
                FlowGeneratorKind::Tcp(_) => "TCP ACK",
                FlowGeneratorKind::Swift(_) => "Swift feedback",
                FlowGeneratorKind::Hpcc(_) => "HPCC feedback",
                FlowGeneratorKind::Roce(_) | FlowGeneratorKind::Constant(_) => "RoCE feedback",
            }
        };
        let who = format_args!("flow {:?} {what}", self.sender.flow).to_string();
        hop_error(self.link, &self.error, who)
    }
}
