//! Admission of the three rings and the option carried beside a live ACK.
//!
//! The Dispatch proofs extract [`sender`], [`receiver`], [`gather`] and [`settle`]
//! (`proofs/Proof/Time/roots.d/W1`): each scoreboard belongs to its sender, the rings of a receiver
//! hold the same blocks, and each option belongs to a live ACK.
use super::*;
use crate::sack::{Mode, Range, RangeRing, SackReceiver, SackSender, mode, option_bytes};
use crate::{
    FlowId, HostState, NodeDescriptor, PacketDescriptor, SackReplies, SackReply, SwitchLinkControl,
    SwitchQueueState, SwitchState, TcpDataHeader, TcpGenerator, TcpSackAckHeader,
};

fn ordered(ring: &RangeRing, mut low: u64, high: u64) -> bool {
    if !ring.valid() {
        return false;
    }
    let mut i = 0;
    while i < ring.len() {
        let r = ring.get(i);
        if r.start < low || r.start >= r.end || r.end > high {
            return false;
        }
        low = r.end.saturating_add(1);
        i += 1;
    }
    true
}

fn receiver(row: &SackReceiver, frontier: u64, total: u64) -> bool {
    if !ordered(&row.sorted, frontier.saturating_add(1), total)
        || !row.recent.valid()
        || row.sorted.len() != row.recent.len()
    {
        return false;
    }
    let mut reported = Vec::with_capacity(row.recent.len());
    let mut i = 0;
    while i < row.recent.len() {
        reported.push(row.recent.get(i));
        i += 1;
    }
    reported.sort_unstable_by_key(|r| r.start);
    let mut i = 0;
    while i < reported.len() {
        if reported[i] != row.sorted.get(i) {
            return false;
        }
        i += 1;
    }
    true
}

fn scheduled(status: GeneratorStatus) -> bool {
    matches!(status, GeneratorStatus::Scheduled)
}

/// The timer of the sender runs for the present timeout.
fn timed(state: &TcpGenerator) -> bool {
    match state.active_timer {
        Some(timer) => timer.rto_ns == state.rto_ns,
        None => true,
    }
}

/// Octets from SND.UNA to `high_rxt` that no range has.
fn resent(board: &SackSender, una: u64) -> u64 {
    let mut again = board.high_rxt.saturating_sub(una);
    let mut i = 0;
    while i < board.ranges.len() {
        let r = board.ranges.get(i);
        again -= r.end.min(board.high_rxt).saturating_sub(r.start);
        i += 1;
    }
    again
}

fn sender(board: &SackSender, state: &TcpGenerator, status: GeneratorStatus) -> bool {
    let una = state.highest_ack;
    let nxt = state.next_sequence;
    let recover = state.control.recovery_high_sequence();
    if state.total_bytes > (usize::MAX as u64 - 3) / 2
        || state.ack_size_bytes.checked_add(option_bytes(4)).is_none()
        || (scheduled(status) && nxt != 0)
        || !timed(state)
        || board.limited > nxt - una
        || !ordered(&board.ranges, una, nxt)
    {
        return false;
    }
    match mode(state) {
        Mode::Ordinary => return board.again == 0,
        Mode::Recovery if una >= recover => return false,
        Mode::AfterTimeout if board.high_rxt > recover => return false,
        _ => {}
    }
    board.high_rxt <= nxt && board.again == resent(board, una)
}

fn option(
    tcp: &TcpGenerator,
    bytes: u64,
    h: crate::TcpSackAckHeader,
    row: &crate::SackReply,
) -> bool {
    let n = usize::from(h.block_count);
    if !(1..=4).contains(&n)
        || bytes != tcp.ack_size_bytes + option_bytes(n as u64)
        || !(1..=tcp.mss_bytes).contains(&row.acknowledged_bytes)
        || row.ranges[n..].iter().any(|&r| r != Range::default())
    {
        return false;
    }
    let mut blocks = row.ranges;
    blocks[..n].sort_unstable_by_key(|r| r.start);
    let mut after = h.acknowledgment;
    for r in &blocks[..n] {
        // Adjacent blocks in a received option coalesce on update.
        if r.start <= h.acknowledgment
            || r.start < after
            || r.start >= r.end
            || r.end > tcp.total_bytes
        {
            return false;
        }
        after = r.end;
    }
    true
}

/// The options of the packets at one LP, each with its owner.
type Rows = BTreeMap<PayloadId, (NodeId, SackReply)>;

/// Exactly the ports on a reverse route of a SACK or Falcon flow, `ports`, have a table. A port with a table
/// that trims has neither INT nor PFC.
fn seated(
    queues: &[SwitchQueueState],
    node: NodeId,
    ports: &mut BTreeSet<NodeId>,
) -> Result<(), &'static str> {
    let mut i = 0;
    while i < queues.len() {
        if let Some(SwitchLinkControl::Sack(port)) = &queues[i].pfc {
            if i != 0
                || !ports.remove(&node)
                || (port.trim.is_some() && (port.int.is_some() || port.pfc.is_some()))
            {
                return Err("unexpected SACK switch table");
            }
        }
        i += 1;
    }
    Ok(())
}

/// The table of a switch LP. Only its first port can have one.
fn port_table(queues: &[SwitchQueueState]) -> Option<&SackReplies> {
    if queues.is_empty() {
        return None;
    }
    match &queues[0].pfc {
        Some(SwitchLinkControl::Sack(port)) => Some(&port.live),
        _ => None,
    }
}

/// Adds the options of `node` to `live`. Whether no other LP has one of them.
#[allow(clippy::while_let_on_iterator)]
fn take(rows: &SackReplies, node: NodeId, live: &mut Rows, bitmaps: bool) -> bool {
    let mut rows = rows.range(PayloadId(0)..);
    let mut previous = None;
    while let Some((id, row)) = rows.next() {
        if bitmaps && !row.is_bitmap() {
            return false;
        }
        // The proofs read the order of the map from this comparison.
        if matches!(previous, Some(last) if last >= id.0) {
            return false;
        }
        previous = Some(id.0);
        if live.insert(*id, (node, *row)).is_some() {
            return false;
        }
    }
    true
}

fn add(rows: Option<&SackReplies>, node: NodeId, live: &mut Rows) -> Result<(), &'static str> {
    let single = match rows {
        Some(rows) => take(rows, node, live, false),
        None => true,
    };
    if single {
        Ok(())
    } else {
        Err("duplicate SACK option owner")
    }
}

/// The table of a host.
// The proof extraction reads `match`, not a closure that returns a reference.
#[allow(clippy::manual_map)]
fn host_table(host: &HostState) -> Option<&SackReplies> {
    match host.tcp_receivers.sack() {
        Some(table) => Some(&table.live),
        None => None,
    }
}

/// Adds the options of one LP to `live`.
fn collect(
    node: &NodeDescriptor,
    hosts: &[HostState],
    switches: &[SwitchState],
    ports: &mut BTreeSet<NodeId>,
    live: &mut Rows,
) -> Result<(), &'static str> {
    let slot = node.state_slot as usize;
    match node.kind {
        NodeKind::Host => {
            let host = &hosts[slot];
            if let Some(ends) = host.falcon() {
                if !take(&ends.live, node.id, live, true) {
                    return Err("a Falcon host holds a row that is not its own");
                }
            }
            add(host_table(host), node.id, live)
        }
        NodeKind::Switch => {
            let queues = &switches[slot].queues;
            seated(queues, node.id, ports)?;
            add(port_table(queues), node.id, live)
        }
    }
}

/// [`collect`] for each LP.
fn gather(
    nodes: &[NodeDescriptor],
    hosts: &[HostState],
    switches: &[SwitchState],
    ports: &mut BTreeSet<NodeId>,
    live: &mut Rows,
) -> Result<(), &'static str> {
    let mut index = 0;
    while index < nodes.len() {
        collect(&nodes[index], hosts, switches, ports, live)?;
        index += 1;
    }
    Ok(())
}

/// Each row belongs to a TCP SACK ACK or Falcon extended ACK. `ack` and `extended` check
/// these packets with their rows, and `data` checks TCP data.
fn settle(
    packets: &[PacketDescriptor],
    mut live: Rows,
    ack: &impl Fn(
        &PacketDescriptor,
        TcpSackAckHeader,
        Option<(NodeId, SackReply)>,
    ) -> Result<(), &'static str>,
    extended: &impl Fn(&PacketDescriptor, Option<(NodeId, SackReply)>) -> Result<(), &'static str>,
    data: &impl Fn(&PacketDescriptor, TcpDataHeader) -> Result<(), &'static str>,
) -> Result<(), &'static str> {
    let mut index = 0;
    while index < packets.len() {
        let packet = &packets[index];
        match packet.kind {
            PacketKind::TcpSackAck(header) => {
                let row = live.remove(&packet.id);
                ack(packet, header, row)?;
                // `ack` refuses such a row too, but the proofs do not see inside of it.
                match row {
                    Some((_, row)) if row.is_bitmap() => {
                        return Err("invalid SACK option or owner");
                    }
                    _ => {}
                }
            }
            PacketKind::FalconExtendedAck(_) => {
                let row = live.remove(&packet.id);
                extended(packet, row)?;
            }
            PacketKind::TcpData(header) => data(packet, header)?,
            _ => {}
        }
        index += 1;
    }
    if live.is_empty() {
        Ok(())
    } else {
        Err("SACK option without a live ACK")
    }
}

pub(super) fn validate(image: &SimulationImage, index: &FlowIndex) -> Result<(), ValidationError> {
    let error = |message| Err(ValidationError::new(message));
    let mut active = BTreeMap::new();
    let mut ports = BTreeSet::new();
    let mut receivers = 0;
    let mut senders = 0;
    for host in &image.host_states {
        let Some(table) = host.tcp_receivers.sack() else {
            continue;
        };
        senders += table.senders.len();
        receivers += table.receivers.len();
        if table.senders.is_empty() && table.receivers.is_empty() {
            return error("empty SACK host table");
        }
        for g in &host.generators {
            let Some(board) = table.senders.get(&g.flow) else {
                continue;
            };
            let FlowGeneratorKind::Tcp(tcp) = &g.kind else {
                return error("SACK requires TCP");
            };
            if !sender(board, tcp, g.next_emission.status) {
                return error("invalid SACK scoreboard, timer or byte domain");
            }
            let f = &image.flows[g.flow.0 as usize];
            let target = &image.host_states[image.nodes[f.target.0 as usize].state_slot as usize];
            let Some(held) = target
                .tcp_receivers
                .sack()
                .and_then(|t| t.receivers.get(&g.flow))
            else {
                return error("SACK sender missing its receiver");
            };
            let Some(rx) = host_tcp_receiver(target, g.flow) else {
                return error("SACK requires TCP receiver");
            };
            if !rx.out_of_order.is_empty()
                || !receiver(held, rx.next_expected_sequence, tcp.total_bytes)
            {
                return error("invalid SACK receiver ranges");
            }
            if tcp.next_sequence == 0 && table.bbr_sender(g.flow).is_some() {
                let mut ack = false;
                for p in index.packets_for_flow(image, g.flow) {
                    ack |= bbr::answers(p.kind);
                }
                bbr::unsent(rx.next_expected_sequence, held, ack).map_err(ValidationError::new)?;
            }
            for &link in image.link_union(f, true).as_ref() {
                let id = image.links[link.0 as usize].source;
                if image.nodes[id.0 as usize].kind == NodeKind::Switch {
                    ports.insert(id);
                }
                if image.links[link.0 as usize]
                    .delay_ns(tcp.ack_size_bytes + option_bytes(4))
                    .is_err()
                {
                    return error("SACK reply delay exceeds u64");
                }
            }
            active.insert(g.flow, tcp);
        }
    }
    if senders != active.len() || receivers != active.len() {
        return error("SACK tables must match local TCP endpoints");
    }
    if senders != 0 && crate::device_pfc::image_has_credit(image) {
        return error("TCP SACK cannot be combined with link credits");
    }
    let falcon = image.has_falcon();
    for flow in image.flows.iter().filter(|_| falcon) {
        if image.falcon_sender(flow.id).is_none() {
            continue;
        }
        for &link in image.link_union(flow, true).as_ref() {
            let link = &image.links[link.0 as usize];
            if image.nodes[link.source.0 as usize].kind == NodeKind::Switch {
                ports.insert(link.source);
            }
            if link.delay_ns(super::falcon::MAX_REPLY_BYTES).is_err() {
                return error("Falcon reply delay exceeds u64");
            }
        }
    }
    if falcon && crate::device_pfc::image_has_credit(image) {
        return error("Falcon cannot be combined with link credits");
    }
    let (nodes, hosts, switches) = (&image.nodes, &image.host_states, &image.switch_states);
    let mut live = BTreeMap::new();
    gather(nodes, hosts, switches, &mut ports, &mut live).map_err(ValidationError::new)?;
    if !ports.is_empty() {
        return error("missing SACK switch table on reverse route");
    }
    let mut owners = BTreeMap::new();
    if !live.is_empty() {
        visit_packet_placements(image, |id, node, placement| {
            if !matches!(placement, Placement::InService) && live.contains_key(&id) {
                owners
                    .entry(id)
                    .and_modify(|owner| *owner = None)
                    .or_insert(Some(node));
            }
        });
    }
    let ack = |p: &PacketDescriptor, h, row: Option<(NodeId, SackReply)>| {
        let Some(tcp) = active.get(&p.flow) else {
            return Err("tcp_sack_ack needs a TCP SACK flow");
        };
        let Some((owner, row)) = row else {
            return Err("missing SACK option");
        };
        if owners.get(&p.id) != Some(&Some(owner)) || !option(tcp, p.size_bytes, h, &row) {
            return Err("invalid SACK option or owner");
        }
        Ok(())
    };
    let extended = |p: &PacketDescriptor, row: Option<(NodeId, SackReply)>| {
        let Some((owner, row)) = row else {
            return Err("missing bitmap of an extended ACK");
        };
        if owners.get(&p.id) != Some(&Some(owner)) || !super::falcon::row_agrees(image, p, &row) {
            return Err("invalid bitmap of an extended ACK, or invalid owner");
        }
        Ok(())
    };
    let data = |p: &PacketDescriptor, h: TcpDataHeader| {
        if let Some(tcp) = active.get(&p.flow) {
            if !index.live_payloads(image).contains(&p.id)
                || p.size_bytes > tcp.mss_bytes
                || (tcp.next_sequence != 0 && h.sequence + p.size_bytes > tcp.next_sequence)
            {
                return Err("SACK data must be live and within the sent prefix");
            }
        }
        Ok(())
    };
    settle(&image.initial_packets, live, &ack, &extended, &data).map_err(ValidationError::new)
}

pub(super) fn max_ack(network: &SimulationImage, flow: FlowId, bytes: u64) -> u64 {
    if network.sack_sender(flow).is_some() {
        bytes.saturating_add(option_bytes(4))
    } else {
        bytes
    }
}

/// Charge at least one octet per attempt. HighRxt crosses an octet once in
/// each recovery. Two recoveries later UNA has reached the NXT at the end
/// of the first, so two passes cover even a recovery already in progress.
/// One rescue per increasing recovery point costs at most one more pass.
/// Each expiry starts another pass and consecutive expiries are at least
/// one minimum RTO apart, including when an ACK restarts the timer.
pub(crate) fn attempts(tcp: &TcpGenerator, span: u128) -> u128 {
    let rto = tcp.rto_ns.clamp(1, TcpGenerator::INITIAL_RTO_NS);
    let expiries = span.div_ceil(u128::from(rto));
    let remaining = u128::from(tcp.total_bytes - tcp.highest_ack);
    let fresh = u128::from(tcp.total_bytes - tcp.next_sequence);
    fresh.saturating_add(remaining.saturating_mul(3 + expiries))
}
