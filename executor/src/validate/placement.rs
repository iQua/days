//! Where the packets of an image are when the run starts: which one each LP serves, and which
//! events carry one. Refusals build their message only on the error path.

use std::collections::BTreeMap;

use super::ValidationError;
use super::route::{direct_target, link_at};
use crate::{
    Event, EventKind, HostState, LinkDescriptor, LinkId, NodeDescriptor, NodeId, NodeKind,
    PacketKind, PayloadId, SimulationImage, SwitchState,
};

/// Whether a packet may carry the ECN bit: a congestion mark on data, or the echo on the ACK of a
/// DCTCP receiver.
pub(super) fn may_mark(kind: PacketKind, dctcp: bool) -> bool {
    kind.is_data() || (dctcp && matches!(kind, PacketKind::TcpAck(_)))
}

/// The pending service events of one LP.
#[derive(Clone, Copy)]
struct Service {
    ready: usize,
    completions: usize,
    /// The packet of the last completion.
    payload: PayloadId,
}

/// The LP, by node index, whose service state and events disagree.
pub(super) enum ServiceRefusal {
    Readies(usize, usize),
    Flag(usize, bool, usize),
    Completions(usize, Option<PayloadId>),
}

impl ServiceRefusal {
    #[cold]
    pub(super) fn report(self, image: &SimulationImage) -> ValidationError {
        let (Self::Readies(index, _) | Self::Flag(index, ..) | Self::Completions(index, _)) = self;
        let node = image.nodes[index];
        let egress = match node.kind {
            NodeKind::Host => None,
            NodeKind::Switch => image.switch_states[node.state_slot as usize].queues[0].egress_link,
        };
        let owner = node.id;
        ValidationError::new(match self {
            Self::Readies(_, count) => format!(
                "node {owner:?} egress {egress:?} has {count} TxReady events; at most one is allowed"
            ),
            Self::Flag(_, pending, count) => format!(
                "node {owner:?} egress {egress:?} TxReady flag is {pending}, but matching event count is {count}"
            ),
            Self::Completions(_, in_service) => {
                let completions = image
                    .initial_events
                    .iter()
                    .filter(|event| event.kind == EventKind::TxComplete && event.target == owner)
                    .map(|event| event.payload)
                    .collect::<Vec<_>>();
                format!(
                    "node {owner:?} egress {egress:?} in-service payload is {in_service:?}, but matching TxComplete payloads are {completions:?}"
                )
            }
        })
    }
}

fn services(events: &[Event], nodes: usize) -> Vec<Service> {
    let mut services = vec![
        Service {
            ready: 0,
            completions: 0,
            payload: PayloadId(0),
        };
        nodes
    ];
    let mut index = 0;
    while index < events.len() {
        let item = events[index];
        let target = item.target.0 as usize;
        match item.kind {
            EventKind::TxReady => services[target].ready += 1,
            EventKind::TxComplete => {
                services[target].completions += 1;
                services[target].payload = item.payload;
            }
            _ => {}
        }
        index += 1;
    }
    services
}

/// One port agrees with its events: a wakeup is pending exactly if the flag says so, and a
/// completion exactly if a packet is in service.
fn port(
    index: usize,
    service: Service,
    pending: bool,
    in_service: Option<PayloadId>,
) -> Result<(), ServiceRefusal> {
    if service.ready > 1 {
        return Err(ServiceRefusal::Readies(index, service.ready));
    }
    if pending != (service.ready == 1) {
        return Err(ServiceRefusal::Flag(index, pending, service.ready));
    }
    match in_service {
        Some(payload) if service.completions == 1 && service.payload == payload => Ok(()),
        None if service.completions == 0 => Ok(()),
        _ => Err(ServiceRefusal::Completions(index, in_service)),
    }
}

/// Each LP serves exactly the packet whose completion is pending there. An LP has at most one
/// queue, so its events are those that target it.
pub(super) fn service_events(
    nodes: &[NodeDescriptor],
    hosts: &[HostState],
    switches: &[SwitchState],
    events: &[Event],
) -> Result<(), ServiceRefusal> {
    let services = services(events, nodes.len());
    host_ports(nodes, hosts, &services)?;
    switch_ports(nodes, switches, &services)
}

fn host_ports(
    nodes: &[NodeDescriptor],
    hosts: &[HostState],
    services: &[Service],
) -> Result<(), ServiceRefusal> {
    let mut index = 0;
    while index < nodes.len() {
        if nodes[index].kind == NodeKind::Host {
            let state = &hosts[nodes[index].state_slot as usize];
            let (pending, served) = (state.tx_ready_pending, state.in_service);
            port(index, services[index], pending, served)?;
        }
        index += 1;
    }
    Ok(())
}

fn switch_ports(
    nodes: &[NodeDescriptor],
    switches: &[SwitchState],
    services: &[Service],
) -> Result<(), ServiceRefusal> {
    let mut index = 0;
    while index < nodes.len() {
        if nodes[index].kind == NodeKind::Switch {
            let queues = &switches[nodes[index].state_slot as usize].queues;
            if !queues.is_empty() {
                let (pending, served) = (queues[0].tx_ready_pending, queues[0].in_service);
                port(index, services[index], pending, served)?;
            }
        }
        index += 1;
    }
    Ok(())
}

/// The events of one packet, by index.
#[derive(Clone, Copy)]
struct Named {
    /// The first two `PacketArrival`s, and the first event of another kind.
    input: Option<usize>,
    second_input: Option<usize>,
    other: Option<usize>,
    /// The first two `PacingTimer`s.
    timer: Option<usize>,
    second_timer: Option<usize>,
    /// An event that is neither a pacer nor a retransmission timeout.
    live: bool,
    completion: Option<usize>,
    second_completion: Option<usize>,
    arrival: Option<usize>,
    second_arrival: Option<usize>,
}

#[allow(clippy::derivable_impls)] // The proofs have no model of `Option::default`.
impl Default for Named {
    fn default() -> Self {
        Self {
            input: None,
            second_input: None,
            other: None,
            timer: None,
            second_timer: None,
            live: false,
            completion: None,
            second_completion: None,
            arrival: None,
            second_arrival: None,
        }
    }
}

pub(super) enum PositionRefusal {
    Ready(usize),
    /// Two events that place the packet at different points of its route.
    Incompatible(PayloadId, usize, usize),
    Pacer(PayloadId),
    /// A TCP segment whose completion has no arrival.
    Segment(PayloadId),
}

fn first(slot: &mut Option<usize>, index: usize) {
    if slot.is_none() {
        *slot = Some(index);
    }
}

/// Keeps the first two.
fn first_two(slot: &mut Option<usize>, second: &mut Option<usize>, index: usize) {
    if slot.is_none() {
        *slot = Some(index);
    } else {
        first(second, index);
    }
}

fn note(named: &mut Named, kind: EventKind, index: usize) {
    if kind == EventKind::PacketArrival {
        first_two(&mut named.input, &mut named.second_input, index);
    } else {
        first(&mut named.other, index);
    }
    match kind {
        EventKind::PacingTimer => {
            first_two(&mut named.timer, &mut named.second_timer, index);
        }
        EventKind::RetransmissionTimeout => {}
        _ => named.live = true,
    }
    if kind == EventKind::TxComplete {
        first_two(&mut named.completion, &mut named.second_completion, index);
    }
    if kind == EventKind::RemoteArrival {
        first_two(&mut named.arrival, &mut named.second_arrival, index);
    }
}

fn by_packet(events: &[Event]) -> Result<BTreeMap<PayloadId, Named>, PositionRefusal> {
    let mut packets = BTreeMap::new();
    let mut index = 0;
    while index < events.len() {
        // Service wakeups are local to the issuing instant. Fresh images
        // never seed them and a checkpoint drains all events at that time.
        if events[index].kind == EventKind::TxReady {
            return Err(PositionRefusal::Ready(index));
        }
        note(
            packets.entry(events[index].payload).or_default(),
            events[index].kind,
            index,
        );
        index += 1;
    }
    Ok(packets)
}

fn apart(
    payload: PayloadId,
    first: Option<usize>,
    second: Option<usize>,
) -> Result<(), PositionRefusal> {
    if let (Some(first), Some(second)) = (first, second) {
        return Err(PositionRefusal::Incompatible(payload, first, second));
    }
    Ok(())
}

/// `segment` tells TCP data, and `siblings` whether a completion and an arrival are of one
/// transmission.
fn compatible(
    events: &[Event],
    payload: PayloadId,
    named: Named,
    segment: &impl Fn(PayloadId) -> bool,
    siblings: &impl Fn(Event, Event) -> bool,
) -> Result<(), PositionRefusal> {
    apart(payload, named.input, named.other)?;
    apart(payload, named.input, named.second_input)?;
    // A QP's pacer and retransmission timeout share a permanent token.
    // An unissued packet cannot simultaneously travel on a link.
    if named.timer.is_some() && named.live {
        return Err(PositionRefusal::Pacer(payload));
    }
    apart(payload, named.timer, named.second_timer)?;
    apart(payload, named.completion, named.second_completion)?;
    apart(payload, named.arrival, named.second_arrival)?;
    match (named.completion, named.arrival) {
        // TCP sends always emit both siblings. Without the arrival there
        // is no delivery to retire the wire copy (including its CE mark).
        (Some(_), None) if segment(payload) => Err(PositionRefusal::Segment(payload)),
        (Some(completion), Some(arrival)) if !siblings(events[completion], events[arrival]) => {
            Err(PositionRefusal::Incompatible(payload, completion, arrival))
        }
        _ => Ok(()),
    }
}

/// The events of each packet place it at one point of its route.
#[allow(clippy::while_let_on_iterator)] // The proofs do not extract a `for` loop over a map.
pub(super) fn positions(
    events: &[Event],
    segment: impl Fn(PayloadId) -> bool,
    siblings: impl Fn(Event, Event) -> bool,
) -> Result<(), PositionRefusal> {
    let packets = by_packet(events)?;
    let mut rest = packets.range(PayloadId(0)..);
    while let Some((payload, named)) = rest.next() {
        compatible(events, *payload, *named, &segment, &siblings)?;
    }
    Ok(())
}

/// Whether `link` leaves `source`.
fn leaves(links: &[LinkDescriptor], link: LinkId, source: NodeId) -> bool {
    match link_at(links, link) {
        Some(link) => link.source == source,
        None => false,
    }
}

/// The step at which `path` first leaves `source`.
pub(super) fn leaving(links: &[LinkDescriptor], path: &[LinkId], source: NodeId) -> Option<usize> {
    let mut step = 0;
    while step < path.len() {
        if leaves(links, path[step], source) {
            return Some(step);
        }
        step += 1;
    }
    None
}

/// The step at which a packet that enters `node` goes on: the end of its path at `terminal`. A
/// packet without a path, such as a timer token, enters no LP.
pub(super) fn onward(
    links: &[LinkDescriptor],
    path: &[LinkId],
    node: NodeId,
    terminal: NodeId,
) -> Option<usize> {
    if node == terminal && !path.is_empty() {
        return Some(path.len());
    }
    leaving(links, path, node)
}

/// Whether `sum` is `left + right`.
fn adds(left: u64, right: u64, sum: u64) -> bool {
    match left.checked_add(right) {
        Some(total) => total == sum,
        None => false,
    }
}

/// Whether `completion` and `arrival` are one transmission of a packet that takes `path` to
/// `terminal`: the completing LP sent it over its link of the path, and the next LP receives it
/// one propagation delay later. The two events come from one departure, in this order.
pub(super) fn one_transmission(
    links: &[LinkDescriptor],
    path: &[LinkId],
    terminal: NodeId,
    completion: Event,
    arrival: Event,
) -> bool {
    let Some(step) = leaving(links, path, completion.target) else {
        return false;
    };
    let link = links[path[step].0 as usize];
    completion.target == arrival.key.origin_node
        && arrival.target == direct_target(links, path, step, terminal)
        && adds(
            completion.key.time_ns,
            link.propagation_ns,
            arrival.key.time_ns,
        )
        && adds(completion.key.origin_seq, 1, arrival.key.origin_seq)
}
