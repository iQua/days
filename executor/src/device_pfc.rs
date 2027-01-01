//! Device PFC plane codec shared by Metal and CUDA.
//!
//! The planner appends a PFC region to the scheduler plane only for images with PFC state.
//! The shared `P_PFC_OFFSET` word holds its offset, a tagged credit-region offset on credit
//! images, or [`NONE`] when neither form of link control is present.
//!
//! Region layout, as absolute word offsets from the region start `R`:
//!
//! - `R + node`: the PFC queue row offset (absolute in the plane), or [`NONE`]. For an adaptive
//!   switch with PFC this points to a directory: the first device port row, the port count,
//!   then one PFC row offset or [`NONE`] per port. Host card and class offsets stay unchanged.
//! - `R + node_count + flow`: the flow's PFC class word, `priority | ((feedback_priority ^
//!   priority) << 8) | (slot << 16)`. Bits 0..8 hold the data class. A RoCE ACK or NACK
//!   uses `(word ^ (word >> 8)) & 0xff` for its feedback class. Bits 16..64 hold a RoCE sender's
//!   slot at the card of its host and are zero for every other flow. If the classes agree and the
//!   slot is zero, the word equals `priority`.
//! - One row per switch queue carrying `PfcQueueState`:
//!   - `+0` controller count `C`
//!   - `+1` ingress-monitor count `I`
//!   - `+2` bitset words per priority `W` (image-wide)
//!   - `+3` absolute offset of the pause bitsets
//!   - `+4` absolute offset of the ingress records
//!   - `+5 ..+5+C` controller node ids, ascending
//!   - the pause bitsets: priority-major, `8 * W` words. Bit `b` of priority `p` is set while
//!     controller `b` asserts pause. A priority is paused while any bit of its words is set.
//!   - `I` ingress records of [`PFC_INGRESS_WORDS`] words, in image order
//!
//! - Each host with egress pause state (`HostPfcState`) uses the same header. Hosts have no
//!   monitors, so `+1` is zero. Word `+4` gives the absolute offset of the host's card, see
//!   [`append_card`]. Every host with a RoCE sender has such a row, also when no switch sends PFC
//!   frames. Then the image has no controllers, and a row no pause bitsets (`W` is zero).
//!
//! Scalar keeps `paused_by_controller: [BTreeSet<NodeId>; 8]`. A queue's possible controllers are
//! static image data: the downstream LPs with an ingress monitor on the queue's egress link, which
//! validation requires to be the only pause holders. The bitset is therefore an exact, fixed-width
//! encoding of every reachable set.

#![cfg_attr(
    not(any(feature = "cuda", all(feature = "metal", target_vendor = "apple"))),
    allow(dead_code)
)]

use std::collections::BTreeSet;

use crate::device_ports::PortRows;
use crate::validate::packet_incoming_link_at;
use crate::{
    HostState, LinkId, NodeId, NodeKind, PacketDescriptor, PfcQueueState, SimulationImage,
    SwitchQueueState,
};

pub(crate) const NONE: u64 = u64::MAX;

#[cfg(any(test, all(feature = "cuda", feature = "planner-test-hooks")))]
std::thread_local! {
    /// Test-only: whole-fabric PFC-state scans on this thread ([`image_has_pfc`] and
    /// [`pfc_control_lane_producers`]). Per thread, so parallel tests never share it.
    static PFC_STATE_SCANS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Test-only: counts one whole-fabric PFC-state scan on this thread.
fn count_pfc_state_scan() {
    #[cfg(any(test, all(feature = "cuda", feature = "planner-test-hooks")))]
    PFC_STATE_SCANS.with(|scans| scans.set(scans.get() + 1));
}

/// Test-only: returns this thread's PFC-state scan count and resets it to zero.
#[cfg(any(test, all(feature = "cuda", feature = "planner-test-hooks")))]
pub(crate) fn take_pfc_state_scans_for_testing() -> usize {
    PFC_STATE_SCANS.with(|scans| scans.replace(0))
}
pub(crate) const PFC_ROW_HEADER_WORDS: usize = 5;
pub(crate) const PFC_INGRESS_WORDS: usize = 43;
const INGRESS_LINK: usize = 0;
const INGRESS_TARGET: usize = 1;
const INGRESS_DELAY: usize = 2;
const INGRESS_CAPACITY: usize = 3;
const INGRESS_XOFF: usize = 11;
const INGRESS_XON: usize = 19;
const INGRESS_OCCUPANCY: usize = 27;
const INGRESS_ASSERTED: usize = 35;

/// The controllers that may hold pause on an egress link: every switch LP whose PFC ingress
/// monitors control that link, ascending by node id, plus any residual holder in `paused`.
fn link_controllers(
    image: &SimulationImage,
    egress: Option<LinkId>,
    paused: &[BTreeSet<NodeId>; 8],
) -> Vec<NodeId> {
    let mut controllers = BTreeSet::new();
    if let Some(egress) = egress {
        // In an adaptive image the physical receiver is one LP with all its ports.
        let candidates = if image.has_adaptive() {
            std::slice::from_ref(&image.nodes[image.links[egress.0 as usize].target.0 as usize])
        } else {
            &image.nodes[..]
        };
        for node in candidates
            .iter()
            .filter(|node| node.kind == NodeKind::Switch)
        {
            let monitors = image.switch_states[node.state_slot as usize]
                .queues
                .iter()
                .filter_map(|queue| queue.pfc_state())
                .flat_map(|pfc| &pfc.ingresses);
            if monitors
                .into_iter()
                .any(|ingress| ingress.controlled_link == egress)
            {
                controllers.insert(node.id);
            }
        }
    }
    // Validation admits pause state only for declared controllers; keeping any residue here makes
    // the encoding total rather than silently dropping a holder.
    controllers.extend(paused.iter().flatten().copied());
    controllers.into_iter().collect()
}

/// One row of the PFC region: a switch port, or a host with egress pause state.
#[derive(Clone, Copy)]
enum PfcRow<'a> {
    Switch(&'a SwitchQueueState),
    Host(&'a HostState),
}

impl PfcRow<'_> {
    fn paused(&self) -> &[BTreeSet<NodeId>; 8] {
        match self {
            Self::Switch(queue) => &queue.pfc_state().expect("a PFC row").paused_by_controller,
            Self::Host(state) => {
                &state
                    .pfc
                    .as_deref()
                    .expect("a PFC row")
                    .paused_by_controller
            }
        }
    }

    fn controllers(&self, image: &SimulationImage) -> Vec<NodeId> {
        let egress = match self {
            Self::Switch(queue) => queue.egress_link,
            Self::Host(state) => Some(state.egress_link),
        };
        link_controllers(image, egress, self.paused())
    }

    fn ingress_count(&self) -> usize {
        match self {
            Self::Switch(queue) => queue.pfc_state().map_or(0, |pfc| pfc.ingresses.len()),
            Self::Host(_) => 0,
        }
    }
}

/// Words of the head of a card.
pub(crate) const CARD_HEADER_WORDS: usize = 3;

/// The place and the flow of each RoCE sender of a host, in the order of their places.
fn host_senders(state: &HostState) -> impl Iterator<Item = (usize, u64)> + '_ {
    state
        .generators
        .iter()
        .enumerate()
        .filter(|(_, generator)| crate::validate::card::takes_part(&generator.kind))
        .map(|(place, generator)| (place, generator.flow.0))
}

/// Words of the card of a host with `senders` RoCE senders.
pub(crate) const fn card_words(senders: usize) -> usize {
    CARD_HEADER_WORDS + senders + 8 * senders.div_ceil(64)
}

/// Words of the card of a host.
pub(crate) fn host_card_words(state: &HostState) -> usize {
    card_words(host_senders(state).count())
}

/// Appends the card of a host (`scalar::card`), and puts the slot of each of its senders into the
/// flow's class word, which the table at `classes` holds.
///
/// A slot is the place of a sender among the `Q` RoCE senders of the host. The words are:
///
/// - `+0` the slot from which the round goes on: the one after the sender served last, or zero
/// - `+1` the number of senders `Q`
/// - `+2` the classes of the senders, one bit each
/// - `+3 .. +3+Q` the flow of each slot
/// - eight words for each 64 slots, one per class: bit `s` of word `c` is set exactly while the
///   sender at that slot waits for the card in class `c`
pub(crate) fn append_card(
    state: &HostState,
    classes: std::ops::Range<usize>,
    words: &mut Vec<u64>,
) -> Result<(), String> {
    let link = state.pfc.as_deref().ok_or("a card needs a link state")?;
    let card = words.len();
    let senders = host_senders(state).count();
    let bits = card + CARD_HEADER_WORDS + senders;
    words.resize(card + card_words(senders), 0);
    words[card + 1] = senders as u64;
    for (slot, (place, flow)) in host_senders(state).enumerate() {
        if place < link.next {
            words[card] = slot as u64 + 1;
        }
        words[card + CARD_HEADER_WORDS + slot] = flow;
        let word = usize::try_from(flow)
            .ok()
            .and_then(|flow| classes.start.checked_add(flow))
            .filter(|word| classes.contains(word))
            .ok_or("a RoCE sender references an unknown flow")?;
        let class = (words[word] & 0xff) as usize;
        words[word] |= (slot as u64) << 16;
        words[card + 2] |= 1 << class;
        if link.waiting[class].contains(&place) {
            words[bits + slot / 64 * 8 + class] |= 1 << (slot % 64);
        }
    }
    let waiting: usize = link.waiting.iter().map(BTreeSet::len).sum();
    let packed: u32 = words[bits..].iter().map(|word| word.count_ones()).sum();
    if waiting != packed as usize {
        return Err("a place that waits for the card is not a RoCE sender of its class".to_owned());
    }
    Ok(())
}

/// Restores the round and the waiting senders of a host from its card.
pub(crate) fn restore_card(
    words: &[u64],
    card: usize,
    state: &mut HostState,
) -> Result<(), String> {
    let senders: Vec<(usize, u64)> = host_senders(state).collect();
    let words = words
        .get(card..)
        .and_then(|words| words.get(..card_words(senders.len())))
        .ok_or("the card of a host is truncated")?;
    let (head, bits) = words.split_at(CARD_HEADER_WORDS + senders.len());
    let same = head[CARD_HEADER_WORDS..]
        .iter()
        .zip(&senders)
        .all(|(word, (_, flow))| word == flow);
    if head[1] != senders.len() as u64 || !same {
        return Err("the card of a host changed immutable state".to_owned());
    }
    let link = state
        .pfc
        .as_deref_mut()
        .ok_or("a card needs a link state")?;
    link.next = match head[0] {
        0 => 0,
        after => {
            let served = usize::try_from(after - 1)
                .ok()
                .and_then(|slot| senders.get(slot))
                .ok_or("the round of a card goes on after an unknown sender")?;
            served.0 + 1
        }
    };
    for (class, waiting) in link.waiting.iter_mut().enumerate() {
        *waiting = senders
            .iter()
            .enumerate()
            .filter(|(slot, _)| bits[slot / 64 * 8 + class] >> (slot % 64) & 1 != 0)
            .map(|(_, (place, _))| *place)
            .collect();
    }
    Ok(())
}

/// Host cards and switch queues in device port order.
fn pfc_rows<'a>(
    image: &'a SimulationImage,
    ports: &'a PortRows,
) -> impl Iterator<Item = (usize, usize, PfcRow<'a>)> {
    ports.each(image).filter_map(|(node, _, port)| {
        let slot = node.state_slot as usize;
        let row = match node.kind {
            NodeKind::Switch => {
                let q = image.switch_states[slot].queues.get(port)?;
                q.pfc_state()?;
                PfcRow::Switch(q)
            }
            NodeKind::Host => {
                let host = image.host_states.get(slot)?;
                host.pfc.as_ref()?;
                PfcRow::Host(host)
            }
        };
        Some((node.id.0 as usize, port, row))
    })
}

/// Whether the image carries any hop-by-hop credit flow-control state or in-flight credit returns.
pub(crate) fn image_has_credit(image: &SimulationImage) -> bool {
    hosts_have_credit(&image.host_states)
        || switches_have_credit(&image.switch_states)
        || packets_return_credit(&image.initial_packets)
}

pub(crate) fn hosts_have_credit(hosts: &[crate::HostState]) -> bool {
    let mut host = 0;
    while host < hosts.len() {
        if hosts[host].credit_state().is_some() {
            return true;
        }
        host += 1;
    }
    false
}

pub(crate) fn switches_have_credit(switches: &[crate::SwitchState]) -> bool {
    let mut switch = 0;
    while switch < switches.len() {
        if queues_have_credit(&switches[switch].queues) {
            return true;
        }
        switch += 1;
    }
    false
}

fn queues_have_credit(queues: &[crate::SwitchQueueState]) -> bool {
    let mut queue = 0;
    while queue < queues.len() {
        if queues[queue].credit_state().is_some() {
            return true;
        }
        queue += 1;
    }
    false
}

fn packets_return_credit(packets: &[crate::PacketDescriptor]) -> bool {
    let mut packet = 0;
    while packet < packets.len() {
        if matches!(packets[packet].kind, crate::PacketKind::CreditReturn(_)) {
            return true;
        }
        packet += 1;
    }
    false
}

/// Whether the region exists: a switch queue or a host has PFC state, and no link uses credit. The
/// credit region holds the cards of an image with credit. One pass over the nodes.
pub(crate) fn image_has_pfc(image: &SimulationImage) -> bool {
    count_pfc_state_scan();
    (image.host_states.iter().any(|h| h.pfc.is_some())
        || image
            .switch_states
            .iter()
            .flat_map(|s| &s.queues)
            .any(|q| q.pfc_state().is_some()))
        && !image_has_credit(image)
}

/// `(producer, target)` LP pairs of every PFC reverse control lane.
///
/// Control frames travel on these lanes, never on a flow route, so the exchange's inbound-producer
/// sets derived from routes must include them. Empty without PFC state.
pub(crate) fn pfc_control_lane_producers(image: &SimulationImage) -> Vec<(u64, usize)> {
    count_pfc_state_scan();
    image
        .switch_states
        .iter()
        .flat_map(|state| &state.queues)
        .filter_map(|queue| queue.pfc_state())
        .flat_map(|pfc| &pfc.ingresses)
        .filter_map(|ingress| image.channels.get(ingress.control_channel_index as usize))
        .map(|channel| (channel.source.0, channel.target.0 as usize))
        .collect()
}

/// Upper bound on PFC control frames, which are transitions the round bound must cover.
///
/// Every frame is an XOFF emitted by an admission or an XON emitted by a dequeue at an ingress
/// monitor, and every admission or dequeue belongs to one packet at one route hop. So each counted
/// packet contributes at most two frames per hop of its longer route. The caller asks only if a
/// switch has a monitor.
pub(crate) fn pfc_frame_transition_bound(image: &SimulationImage, counts: &[usize]) -> usize {
    image
        .flows
        .iter()
        .zip(counts)
        .fold(0_usize, |bound, (flow, count)| {
            bound.saturating_add(
                count
                    .saturating_mul(2)
                    .saturating_mul(flow.route.len().max(flow.reverse_route.len())),
            )
        })
}

/// The PFC class word of a flow: the data class, with the feedback class's difference in bits
/// 8..16 (zero whenever the classes agree).
pub(crate) fn flow_class_word(flow: &crate::FlowDescriptor) -> u64 {
    u64::from(flow.priority) | (u64::from(flow.feedback_priority ^ flow.priority) << 8)
}

/// Words the PFC region occupies: zero exactly when the image carries no PFC state.
pub(crate) fn pfc_region_words(image: &SimulationImage, ports: &PortRows) -> usize {
    if !image_has_pfc(image) {
        return 0;
    }
    let mut directory = image.nodes.len().saturating_add(image.flows.len());
    let mut previous = None;
    let rows = pfc_rows(image, ports)
        .map(|(lp, _, row)| {
            if ports.split() && matches!(row, PfcRow::Switch(_)) && previous != Some(lp) {
                directory = directory.saturating_add(2 + ports.of(NodeId(lp as u64)).len());
                previous = Some(lp);
            }
            (row, row.controllers(image).len())
        })
        .collect::<Vec<_>>();
    let bitset_words = rows
        .iter()
        .map(|(_, controllers)| controllers.div_ceil(64))
        .max()
        .unwrap_or(0);
    rows.iter().fold(directory, |total, (row, controllers)| {
        let tail = match row {
            PfcRow::Switch(_) => row.ingress_count().saturating_mul(PFC_INGRESS_WORDS),
            PfcRow::Host(state) => host_card_words(state),
        };
        total
            .saturating_add(PFC_ROW_HEADER_WORDS)
            .saturating_add(*controllers)
            .saturating_add(8 * bitset_words)
            .saturating_add(tail)
    })
}

/// Appends the PFC region to the scheduler plane and returns its start, or `None` (no words
/// appended) when the image carries no PFC state.
pub(crate) fn append_pfc_region(
    image: &SimulationImage,
    ports: &PortRows,
    words: &mut Vec<u64>,
) -> Result<Option<usize>, String> {
    if !image_has_pfc(image) {
        return Ok(None);
    }
    let node_count = image.nodes.len();
    let flow_count = image.flows.len();
    let region = words.len();
    words.resize(region + node_count + flow_count, 0);
    words[region..region + node_count].fill(NONE);
    for (index, flow) in image.flows.iter().enumerate() {
        words[region + node_count + index] = flow_class_word(flow);
    }
    // Allocate the port directories first. Each row then needs only its
    // destination word, just as on a switch that owns a single output.
    let rows = pfc_rows(image, ports)
        .map(|(lp, port, row)| {
            let mut entry = region + lp;
            if ports.split() && matches!(row, PfcRow::Switch(_)) {
                if words[entry] == NONE {
                    let range = ports.of(NodeId(lp as u64));
                    words[entry] = words.len() as u64;
                    words.extend([range.start as u64, range.len() as u64]);
                    words.resize(words.len() + range.len(), NONE);
                }
                entry = words[entry] as usize + 2 + port;
            }
            (entry, row, row.controllers(image))
        })
        .collect::<Vec<_>>();
    let bitset_words = rows
        .iter()
        .map(|(_, _, controllers)| controllers.len().div_ceil(64))
        .max()
        .unwrap_or(0);
    for (entry, row, controllers) in rows {
        let start = words.len();
        let bitsets = start + PFC_ROW_HEADER_WORDS + controllers.len();
        let tail = bitsets + 8 * bitset_words;
        let tail_words = match row {
            PfcRow::Switch(_) => row
                .ingress_count()
                .checked_mul(PFC_INGRESS_WORDS)
                .ok_or("PFC ingress region overflows usize")?,
            PfcRow::Host(state) => host_card_words(state),
        };
        let end = tail
            .checked_add(tail_words)
            .ok_or("PFC region overflows usize")?;
        words.resize(end, 0);
        words[entry] = start as u64;
        words[start] = controllers.len() as u64;
        words[start + 1] = row.ingress_count() as u64;
        words[start + 2] = bitset_words as u64;
        words[start + 3] = bitsets as u64;
        words[start + 4] = tail as u64;
        for (index, controller) in controllers.iter().enumerate() {
            words[start + PFC_ROW_HEADER_WORDS + index] = controller.0;
        }
        for (priority, holders) in row.paused().iter().enumerate() {
            for holder in holders {
                let bit = controllers
                    .binary_search(holder)
                    .expect("the controllers include every pause holder");
                words[bitsets + priority * bitset_words + bit / 64] |= 1_u64 << (bit % 64);
            }
        }
        match row {
            PfcRow::Switch(queue) => {
                let pfc = queue.pfc_state().expect("a PFC row");
                for (index, ingress) in pfc.ingresses.iter().enumerate() {
                    let base = tail + index * PFC_INGRESS_WORDS;
                    let channel = image
                        .channels
                        .get(ingress.control_channel_index as usize)
                        .ok_or("PFC ingress references an unknown control channel")?;
                    words[base + INGRESS_LINK] = ingress.controlled_link.0;
                    words[base + INGRESS_TARGET] = channel.target.0;
                    words[base + INGRESS_DELAY] = channel.min_delay_ns;
                    for priority in 0..8 {
                        words[base + INGRESS_CAPACITY + priority] =
                            ingress.buffer_capacity_bytes[priority];
                        words[base + INGRESS_XOFF + priority] =
                            ingress.xoff_threshold_bytes[priority];
                        words[base + INGRESS_XON + priority] =
                            ingress.xon_threshold_bytes[priority];
                        words[base + INGRESS_OCCUPANCY + priority] =
                            ingress.occupancy_bytes[priority];
                        words[base + INGRESS_ASSERTED + priority] =
                            u64::from(ingress.pause_asserted[priority]);
                    }
                }
            }
            PfcRow::Host(state) => {
                words.truncate(tail);
                let lp = entry - region;
                let classes = region + node_count..region + node_count + flow_count;
                append_card(state, classes, words)
                    .map_err(|error| format!("host LP {lp}: {error}"))?;
            }
        }
    }
    debug_assert_eq!(words.len() - region, pfc_region_words(image, ports));
    Ok(Some(region))
}

fn queue_row(words: &[u64], region: usize, lp: usize, port: Option<usize>) -> u64 {
    let row = words[region + lp];
    match port {
        Some(index) if row != NONE => words[row as usize + 2 + index],
        _ => row,
    }
}

/// The ingress record that counts a packet in the queue of `node`, or [`NONE`]. The kernels write it
/// into the target word of the queue record at admission, and the planner does so for the packets
/// that an image starts with.
pub(crate) fn packet_monitor(
    image: &SimulationImage,
    words: &[u64],
    region: Option<usize>,
    packet: PacketDescriptor,
    node: NodeId,
    port: Option<usize>,
) -> u64 {
    let row = region.map_or(NONE, |region| {
        queue_row(words, region, node.0 as usize, port)
    });
    if row == NONE {
        return NONE;
    }
    let Some(link) = packet_incoming_link_at(image, &packet, node) else {
        return NONE;
    };
    let priority = image.flows[packet.flow.0 as usize].packet_priority(packet.kind);
    let (count, first) = (words[row as usize + 1], words[row as usize + 4]);
    (0..count)
        .map(|index| first + index * PFC_INGRESS_WORDS as u64)
        .find(|&ingress| words[ingress as usize + INGRESS_LINK] == link.0)
        .filter(|&ingress| words[ingress as usize + INGRESS_XOFF + usize::from(priority)] != 0)
        .unwrap_or(NONE)
}

/// Restores a host's egress pause sets and its card from its PFC row, and checks that the host still
/// has no ingress monitors.
pub(crate) fn restore_host_pfc(
    words: &[u64],
    region: usize,
    lp: usize,
    state: &mut HostState,
) -> Result<(), String> {
    let row_word = words[region + lp];
    if state.pfc.is_none() {
        return if row_word == NONE {
            Ok(())
        } else {
            Err(format!(
                "PFC row published for host LP {lp} without pause state"
            ))
        };
    }
    let row = usize::try_from(row_word).map_err(|_| "PFC row offset overflows usize")?;
    let controllers = usize::try_from(words[row]).map_err(|_| "PFC controller count")?;
    let bitset_words = usize::try_from(words[row + 2]).map_err(|_| "PFC bitset width")?;
    let bitsets = usize::try_from(words[row + 3]).map_err(|_| "PFC bitset offset")?;
    let card = usize::try_from(words[row + 4]).map_err(|_| "card offset")?;
    if words[row + 1] != 0 {
        return Err(format!("PFC row for host LP {lp} changed immutable state"));
    }
    let link = state
        .pfc
        .as_deref_mut()
        .ok_or("a card needs a link state")?;
    link.paused_by_controller = std::array::from_fn(|priority| {
        (0..controllers)
            .filter(|bit| {
                words[bitsets + priority * bitset_words + bit / 64] & (1_u64 << (bit % 64)) != 0
            })
            .map(|bit| NodeId(words[row + PFC_ROW_HEADER_WORDS + bit]))
            .collect()
    });
    restore_card(words, card, state).map_err(|error| format!("host LP {lp}: {error}"))
}

/// Restores one LP queue's PFC state from the region.
///
/// Pause sets and per-priority occupancy/assertion are device-written. Every other word is image
/// data no transition writes, and is checked rather than trusted.
pub(crate) fn restore_pfc_queue(
    words: &[u64],
    region: usize,
    lp: usize,
    port: Option<usize>,
    queue: &mut SwitchQueueState,
) -> Result<(), String> {
    let row_word = queue_row(words, region, lp, port);
    let Some(pfc) = queue.pfc_state_mut() else {
        return if row_word == NONE {
            Ok(())
        } else {
            Err(format!("PFC row published for LP {lp} without PFC state"))
        };
    };
    let row = usize::try_from(row_word).map_err(|_| "PFC row offset overflows usize")?;
    let controllers = usize::try_from(words[row]).map_err(|_| "PFC controller count")?;
    let bitset_words = usize::try_from(words[row + 2]).map_err(|_| "PFC bitset width")?;
    let bitsets = usize::try_from(words[row + 3]).map_err(|_| "PFC bitset offset")?;
    let ingresses = usize::try_from(words[row + 4]).map_err(|_| "PFC ingress offset")?;
    if words[row + 1] != pfc.ingresses.len() as u64 {
        return Err(format!("PFC row for LP {lp} changed its ingress count"));
    }
    let mut restored = PfcQueueState {
        paused_by_controller: std::array::from_fn(|priority| {
            (0..controllers)
                .filter(|bit| {
                    words[bitsets + priority * bitset_words + bit / 64] & (1_u64 << (bit % 64)) != 0
                })
                .map(|bit| NodeId(words[row + PFC_ROW_HEADER_WORDS + bit]))
                .collect()
        }),
        ingresses: pfc.ingresses.clone(),
    };
    for (index, ingress) in restored.ingresses.iter_mut().enumerate() {
        let base = ingresses + index * PFC_INGRESS_WORDS;
        if words[base + INGRESS_LINK] != ingress.controlled_link.0
            || (0..8).any(|priority| {
                words[base + INGRESS_CAPACITY + priority] != ingress.buffer_capacity_bytes[priority]
                    || words[base + INGRESS_XOFF + priority]
                        != ingress.xoff_threshold_bytes[priority]
                    || words[base + INGRESS_XON + priority] != ingress.xon_threshold_bytes[priority]
            })
        {
            return Err(format!(
                "PFC ingress {index} of LP {lp} changed immutable state"
            ));
        }
        for priority in 0..8 {
            ingress.occupancy_bytes[priority] = words[base + INGRESS_OCCUPANCY + priority];
            ingress.pause_asserted[priority] = match words[base + INGRESS_ASSERTED + priority] {
                0 => false,
                1 => true,
                _ => return Err(format!("PFC ingress {index} of LP {lp} has a non-boolean")),
            };
        }
    }
    *pfc = restored;
    Ok(())
}
