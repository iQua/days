//! Admission and checkpoint-cut validation for per-packet spraying (R26).
//!
//! Pure checks in this module are extracted directly into Lean (`proofs/Proof/Spray/Admit.lean`)
//! via `proofs/Proof/Time/roots.d/R26`.

#![allow(clippy::manual_is_multiple_of)]

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use crate::scalar::indexed_lookup;
use crate::spray::{
    SprayConfig, SprayFabric, SprayFabricKind, SprayFlowState, SprayImage, SprayMode,
    SprayPacketChoice, candidate_count, choice_domain, collect_pair_forward_hops, config_valid,
    decode_path_links, fabric_shape_valid, feedback_fifo_valid,
};
use crate::{
    Event, EventKind, FlowDescriptor, FlowGeneratorKind, LinkDescriptor, LinkId, NodeDescriptor,
    NodeId, NodeKind, PacketDescriptor, PacketKind, PayloadId, SimulationImage, SwitchState,
    ValidationError,
};

/// Pure admission check for one flow's spray state against `config` and `fabric`.
pub fn validate_flow_spray_state(
    config: SprayConfig,
    fabric: &SprayFabric,
    sf: &SprayFlowState,
    route_is_empty: bool,
    is_roce_gbn: bool,
    min_pending_time_ns: Option<u64>,
) -> bool {
    if is_roce_gbn {
        return false;
    }
    if route_is_empty {
        return !sf.routed && sf.send_ordinal == 0 && sf.feedback.is_none();
    }
    if !sf.routed {
        return false;
    }
    let src_slot = sf.src_slot as usize;
    let dst_slot = sf.dst_slot as usize;
    if src_slot >= fabric.host_switch.len() || dst_slot >= fabric.host_switch.len() {
        return false;
    }
    let src_sw = fabric.host_switch[src_slot];
    let dst_sw = fabric.host_switch[dst_slot];
    if candidate_count(fabric.kind, fabric.param_a, fabric.param_b, src_sw, dst_sw) == 0 {
        return false;
    }
    match config.mode {
        SprayMode::Feedback => match &sf.feedback {
            Some(fb) => feedback_fifo_valid(
                fb,
                config.entropy_count,
                config.hold_ns,
                min_pending_time_ns,
            ),
            None => false,
        },
        SprayMode::Random | SprayMode::Permute | SprayMode::Ecmp => sf.feedback.is_none(),
    }
}

/// Pure check that `choices` is strictly sorted by ascending `payload`.
pub fn packet_choices_sorted(choices: &[SprayPacketChoice]) -> bool {
    let mut ok = true;
    let mut i = 1_usize;
    while ok && i < choices.len() {
        if choices[i - 1].payload.0 >= choices[i].payload.0 {
            ok = false;
        } else {
            i += 1;
        }
    }
    ok
}

/// Pure check that a single packet choice value lies in its flow's legal domain.
pub fn valid_packet_choice(config: SprayConfig, m: u32, value: u32) -> bool {
    value < choice_domain(config, m)
}

/// Binary search for `payload` in a sorted slice of `SprayPacketChoice`.
pub fn lookup_packet_choice(choices: &[SprayPacketChoice], payload: PayloadId) -> Option<u32> {
    let mut lo = 0_usize;
    let mut hi = choices.len();
    let mut found = None;
    while found.is_none() && lo < hi {
        let mid = lo + (hi - lo) / 2;
        let p = choices[mid].payload.0;
        if p == payload.0 {
            found = Some(choices[mid].value);
        } else if p < payload.0 {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    found
}

/// The time of the earliest pending event.
pub(super) fn earliest(events: &[Event]) -> Option<u64> {
    let mut first = None;
    let mut i = 0;
    while i < events.len() {
        let time = events[i].key.time_ns;
        first = match first {
            Some(before) if before <= time => Some(before),
            _ => Some(time),
        };
        i += 1;
    }
    first
}

/// The sizes that the tables of a run can hold: 2^15 planes or spines, and 2^30 choices.
pub(super) fn plan_fits(planes: u32, choices: usize) -> bool {
    planes <= 1 << 15 && choices <= 1 << 30
}

fn link_of(links: &[LinkDescriptor], id: LinkId) -> Option<&LinkDescriptor> {
    indexed_lookup(links, id.0, |link| link.id == id)
}

/// The physical switch of an LP, if the LP is a switch port.
fn switch_of(nodes: &[NodeDescriptor], switches: &[SwitchState], id: NodeId) -> Option<u64> {
    let node = indexed_lookup(nodes, id.0, |node| node.id == id)?;
    match node.kind {
        NodeKind::Host => None,
        NodeKind::Switch => switches
            .get(node.state_slot as usize)
            .map(|state| state.physical_switch),
    }
}

fn is_switch(found: Option<u64>, expected: u64) -> bool {
    match found {
        Some(switch) => switch == expected,
        None => false,
    }
}

pub(super) enum SwitchLinkRefusal {
    Unknown,
    Ends(Option<u64>, Option<u64>),
}

/// The link of a fabric table joins the switches `source` and `target`.
pub(super) fn switch_link(
    nodes: &[NodeDescriptor],
    switches: &[SwitchState],
    links: &[LinkDescriptor],
    id: LinkId,
    source: u64,
    target: u64,
) -> Result<(), SwitchLinkRefusal> {
    let Some(link) = link_of(links, id) else {
        return Err(SwitchLinkRefusal::Unknown);
    };
    let from = switch_of(nodes, switches, link.source);
    let to = switch_of(nodes, switches, link.target);
    if is_switch(from, source) && is_switch(to, target) {
        Ok(())
    } else {
        Err(SwitchLinkRefusal::Ends(from, to))
    }
}

pub(super) enum HostLinkRefusal {
    Leaf(u32),
    Egress(LinkId),
    UnknownUplink(LinkId),
    Uplink(LinkId, u32),
    UnknownDownlink(LinkId),
    Downlink(LinkId, u32),
}

/// The two links of the host in `slot` join it with its leaf switch.
pub(super) fn host_links(
    nodes: &[NodeDescriptor],
    switches: &[SwitchState],
    links: &[LinkDescriptor],
    fabric: &SprayFabric,
    slot: usize,
    host: NodeId,
    egress: LinkId,
) -> Result<(), HostLinkRefusal> {
    let leaf = fabric.host_switch[slot];
    if leaf >= fabric.param_a {
        return Err(HostLinkRefusal::Leaf(leaf));
    }
    let id = fabric.host_uplink[slot];
    if id.0 != egress.0 {
        return Err(HostLinkRefusal::Egress(id));
    }
    let Some(up) = link_of(links, id) else {
        return Err(HostLinkRefusal::UnknownUplink(id));
    };
    if up.source.0 != host.0 || !is_switch(switch_of(nodes, switches, up.target), u64::from(leaf)) {
        return Err(HostLinkRefusal::Uplink(id, leaf));
    }
    let id = fabric.host_downlink[slot];
    let Some(down) = link_of(links, id) else {
        return Err(HostLinkRefusal::UnknownDownlink(id));
    };
    if !is_switch(switch_of(nodes, switches, down.source), u64::from(leaf))
        || down.target.0 != host.0
    {
        return Err(HostLinkRefusal::Downlink(id, leaf));
    }
    Ok(())
}

pub(super) enum SeatRefusal {
    Slots,
    Path,
    Route,
}

/// The slots of a sprayed flow are those of its two hosts, and its route is the first path of the
/// fabric between them.
pub(super) fn seated(
    fabric: &SprayFabric,
    flow: &SprayFlowState,
    source: u32,
    target: u32,
    route: &[LinkId],
) -> Result<(), SeatRefusal> {
    if flow.src_slot != source || flow.dst_slot != target {
        return Err(SeatRefusal::Slots);
    }
    let Some(first) = decode_path_links(fabric, flow.src_slot as usize, flow.dst_slot as usize, 0)
    else {
        return Err(SeatRefusal::Path);
    };
    if route.len() != first.len as usize {
        return Err(SeatRefusal::Route);
    }
    let mut i = 0;
    while i < route.len() {
        if route[i].0 != first.links[i].0 {
            return Err(SeatRefusal::Route);
        }
        i += 1;
    }
    Ok(())
}

pub(super) enum ChoiceRefusal {
    Missing,
    Outside(u32, u32),
}

/// Whether a packet that is on its way has a choice. A packet of a sprayed flow needs one.
pub(super) fn choice(plan: &SprayImage, packet: &PacketDescriptor) -> Result<bool, ChoiceRefusal> {
    let Some(flow) = plan.flows.get(packet.flow.0 as usize) else {
        return Ok(false);
    };
    if !flow.routed || !packet_needs_spray_choice(packet.kind) {
        return Ok(false);
    }
    let Some(value) = lookup_packet_choice(&plan.packet_choices, packet.id) else {
        return Err(ChoiceRefusal::Missing);
    };
    let paths = candidate_count(
        plan.fabric.kind,
        plan.fabric.param_a,
        plan.fabric.param_b,
        plan.fabric.host_switch[flow.src_slot as usize],
        plan.fabric.host_switch[flow.dst_slot as usize],
    );
    if !valid_packet_choice(plan.config, paths, value) {
        return Err(ChoiceRefusal::Outside(
            value,
            choice_domain(plan.config, paths),
        ));
    }
    Ok(true)
}

/// The rules of a spray plan as a whole. A run has one set of handlers: for Swift, for HPCC or for
/// spraying.
fn plan(image: &SimulationImage, plan: &SprayImage) -> Result<(), &'static str> {
    if crate::scalar::image_has_swift(image) {
        return Err("an image cannot combine Swift with per-packet spraying");
    }
    if crate::scalar::image_has_hpcc(image) {
        return Err("an image cannot combine HPCC with per-packet spraying");
    }
    if !config_valid(plan.config) {
        return Err("invalid spray routing configuration (domain, hold_ns, or saturated_pct)");
    }
    if !plan_fits(plan.fabric.param_b, plan.packet_choices.len()) {
        return Err("a spray plan has at most 32768 planes and 1073741824 packet choices");
    }
    if !fabric_shape_valid(&plan.fabric) {
        return Err("invalid spray fabric dimensions or link-table lengths");
    }
    if plan.fabric.host_switch.len() != image.host_states.len() {
        return Err("spray fabric host table length disagrees with host_states");
    }
    if plan.flows.len() != image.flows.len() {
        return Err("spray flow table length disagrees with image.flows");
    }
    Ok(())
}

/// Validates every `SimulationImage::spray` invariant: config, fabric coordinates and physical
/// links, flow spray states, R25 requirement for reliable RoCE QPs, feedback FIFO cut
/// consistency, and live packet choices.
pub(super) fn validate_spray_image(image: &SimulationImage) -> Result<(), ValidationError> {
    let Some(spray) = image.spray.as_deref() else {
        return Ok(());
    };
    plan(image, spray).map_err(ValidationError::new)?;
    validate_fabric_links(image, &spray.fabric)?;
    if !packet_choices_sorted(&spray.packet_choices) {
        return Err(ValidationError::new(
            "spray packet_choices must be strictly sorted by ascending payload id",
        ));
    }

    // No blocked value outlives the hold time that starts at the earliest pending event.
    let first = earliest(&image.initial_events);

    // Identify any Go-Back-N RoCE queue pair flows (refused under per-packet spraying).
    let mut gbn_roce_flows = BTreeSet::new();
    for host in &image.host_states {
        if let Some(receivers) = host.roce_receivers.as_deref() {
            for receiver in receivers {
                gbn_roce_flows.insert(receiver.flow);
            }
        }
        for generator in &host.generators {
            if matches!(generator.kind, FlowGeneratorKind::Roce(_))
                && host.selective_sender(generator.flow).is_none()
            {
                gbn_roce_flows.insert(generator.flow);
            }
        }
    }

    for (idx, flow) in image.flows.iter().enumerate() {
        let sf = &spray.flows[idx];
        let is_gbn = gbn_roce_flows.contains(&flow.id);
        let src_node = image
            .nodes
            .get(flow.source.0 as usize)
            .ok_or_else(|| ValidationError::new(format!("flow {:?} unknown source", flow.id)))?;
        let dst_node = image
            .nodes
            .get(flow.target.0 as usize)
            .ok_or_else(|| ValidationError::new(format!("flow {:?} unknown target", flow.id)))?;
        if !validate_flow_spray_state(
            spray.config,
            &spray.fabric,
            sf,
            flow.route.is_empty(),
            is_gbn,
            first,
        ) {
            if is_gbn && !flow.route.is_empty() {
                return Err(ValidationError::new(format!(
                    "sprayed reliable RoCE flow {:?} requires selective recovery (R25)",
                    flow.id
                )));
            }
            return Err(ValidationError::new(format!(
                "invalid spray state for flow {:?}",
                flow.id
            )));
        }
        if !sf.routed {
            continue;
        }
        let route = flow.route.as_slice();
        seated(
            &spray.fabric,
            sf,
            src_node.state_slot,
            dst_node.state_slot,
            route,
        )
        .map_err(|refusal| {
            let reason = match refusal {
                SeatRefusal::Slots => "host slots disagree with FlowDescriptor endpoints",
                SeatRefusal::Path => "cannot decode canonical rank-0 path",
                SeatRefusal::Route => "FlowDescriptor::route disagrees with canonical rank-0 path",
            };
            ValidationError::new(format!("spray flow {:?} {reason}", flow.id))
        })?;
    }

    validate_live_packet_choices(image, spray)
}

fn validate_fabric_links(
    image: &SimulationImage,
    fabric: &SprayFabric,
) -> Result<(), ValidationError> {
    // Map host state slot -> Host NodeId.
    let mut host_node_of_slot = vec![None; image.host_states.len()];
    for node in &image.nodes {
        if node.kind == NodeKind::Host {
            let slot = node.state_slot as usize;
            if slot < host_node_of_slot.len() {
                host_node_of_slot[slot] = Some(node.id);
            }
        }
    }
    let check_switch_link = |link_id: LinkId, expected_src_sw: u64, expected_dst_sw: u64| {
        switch_link(
            &image.nodes,
            &image.switch_states,
            &image.links,
            link_id,
            expected_src_sw,
            expected_dst_sw,
        )
        .map_err(|refusal| {
            ValidationError::new(match refusal {
                SwitchLinkRefusal::Unknown => {
                    format!("spray fabric references unknown link {link_id:?}")
                }
                SwitchLinkRefusal::Ends(src_sw, dst_sw) => format!(
                    "spray fabric link {link_id:?} connects {src_sw:?}->{dst_sw:?}, expected S({expected_src_sw})->S({expected_dst_sw})"
                ),
            })
        })
    };

    for (slot, host) in image.host_states.iter().enumerate() {
        let host_node = host_node_of_slot[slot]
            .ok_or_else(|| ValidationError::new(format!("missing host node for slot {slot}")))?;
        host_links(
            &image.nodes,
            &image.switch_states,
            &image.links,
            fabric,
            slot,
            host_node,
            host.egress_link,
        )
        .map_err(|refusal| {
            ValidationError::new(match refusal {
                HostLinkRefusal::Leaf(leaf) => format!(
                    "spray host slot {slot} attachment switch {leaf} out of range {}",
                    fabric.param_a
                ),
                HostLinkRefusal::Egress(up) => format!(
                    "spray host slot {slot} uplink {up:?} disagrees with HostState::egress_link"
                ),
                HostLinkRefusal::UnknownUplink(up) => format!("unknown spray uplink {up:?}"),
                HostLinkRefusal::Uplink(up, leaf) => format!(
                    "spray host slot {slot} uplink {up:?} endpoints disagree with attachment switch {leaf}"
                ),
                HostLinkRefusal::UnknownDownlink(down) => {
                    format!("unknown spray downlink {down:?}")
                }
                HostLinkRefusal::Downlink(down, leaf) => format!(
                    "spray host slot {slot} downlink {down:?} endpoints disagree with attachment switch {leaf}"
                ),
            })
        })?;
    }

    match fabric.kind {
        SprayFabricKind::FatTree => {
            let leaves = fabric.param_a as usize;
            let width = fabric.param_b as usize;
            let k = width * 2;
            for e in 0..leaves {
                let p = e / width;
                for g in 0..width {
                    let agg = leaves + p * width + g;
                    check_switch_link(fabric.link_a[e * width + g], e as u64, agg as u64)?;
                }
            }
            for p in 0..k {
                for g in 0..width {
                    let agg = leaves + p * width + g;
                    for i in 0..width {
                        let edge = p * width + i;
                        check_switch_link(
                            fabric.link_b[(p * width + g) * width + i],
                            agg as u64,
                            edge as u64,
                        )?;
                    }
                    for c in 0..width {
                        let core = 2 * leaves + g * width + c;
                        check_switch_link(
                            fabric.link_c[(p * width + g) * width + c],
                            agg as u64,
                            core as u64,
                        )?;
                    }
                }
            }
            for g in 0..width {
                for c in 0..width {
                    let core = 2 * leaves + g * width + c;
                    for p in 0..k {
                        let agg = leaves + p * width + g;
                        check_switch_link(
                            fabric.link_d[(g * width + c) * k + p],
                            core as u64,
                            agg as u64,
                        )?;
                    }
                }
            }
        }
        SprayFabricKind::Rail => {
            let asws = fabric.param_a as usize;
            let psws = fabric.param_b as usize;
            for a in 0..asws {
                for p in 0..psws {
                    let psw = asws + p;
                    check_switch_link(fabric.link_a[a * psws + p], a as u64, psw as u64)?;
                    check_switch_link(fabric.link_b[p * asws + a], psw as u64, a as u64)?;
                }
            }
        }
    }
    Ok(())
}

/// Whether a live injected packet of a routed sprayed flow carries a spray choice
/// (either a forward sprayed data packet or an echoed feedback packet).
pub(crate) const fn packet_needs_spray_choice(kind: PacketKind) -> bool {
    kind.is_data()
        || matches!(
            kind,
            PacketKind::Feedback
                | PacketKind::TcpAck(_)
                | PacketKind::DcqcnCnp(_)
                | PacketKind::RoceSelectiveAck(_)
                | PacketKind::RoceSelectiveNack(_)
                | PacketKind::RoceNsccAck(_)
                | PacketKind::TcpSackAck(_)
        )
}

fn validate_live_packet_choices(
    image: &SimulationImage,
    spray: &SprayImage,
) -> Result<(), ValidationError> {
    // Collect payloads currently injected (in queues, in-service, or transit/service events).
    let mut injected = BTreeSet::new();
    for host in &image.host_states {
        injected.extend(host.queue.iter().copied());
        if let Some(id) = host.in_service {
            injected.insert(id);
        }
    }
    for switch in &image.switch_states {
        for queue in &switch.queues {
            injected.extend(queue.queue.iter().copied());
            if let Some(id) = queue.in_service {
                injected.insert(id);
            }
        }
    }
    for event in &image.initial_events {
        if event.kind == EventKind::RemoteArrival {
            injected.insert(event.payload);
        }
    }

    let mut expected_payloads = BTreeSet::new();
    let packets_by_id: BTreeMap<PayloadId, &crate::PacketDescriptor> =
        image.initial_packets.iter().map(|p| (p.id, p)).collect();
    for payload in injected {
        let Some(&packet) = packets_by_id.get(&payload) else {
            continue;
        };
        let chosen = choice(spray, packet).map_err(|refusal| {
            ValidationError::new(match refusal {
                ChoiceRefusal::Missing => format!(
                    "live sprayed packet {payload:?} of flow {:?} is missing its spray choice",
                    packet.flow
                ),
                ChoiceRefusal::Outside(value, domain) => format!(
                    "live sprayed packet {payload:?} choice {value} outside domain {domain}"
                ),
            })
        })?;
        if chosen {
            expected_payloads.insert(payload);
        }
    }

    for entry in &spray.packet_choices {
        if !expected_payloads.contains(&entry.payload) {
            return Err(ValidationError::new(format!(
                "spray packet_choices contains unexpected or un-injected payload {:?}",
                entry.payload
            )));
        }
    }
    Ok(())
}

/// Decodes a live data packet's exact sprayed forward route if `image.spray` is enabled and the
/// packet carries a committed choice; returns `None` to fall back to `flow.route` / `reverse_route`.
pub(super) fn live_sprayed_data_path(
    image: &SimulationImage,
    packet: &crate::PacketDescriptor,
) -> Option<crate::spray::DecodedPath> {
    let spray = image.spray.as_deref()?;
    sprayed_data_path(image.seed, spray, &spray.packet_choices, packet)
}

/// Whether the packet is data of a sprayed flow. Its path follows its choice once it has one.
pub(super) fn is_sprayed_data(image: &SimulationImage, packet: &crate::PacketDescriptor) -> bool {
    image.spray.as_deref().is_some_and(|spray| {
        packet.kind.is_data()
            && (spray.flows.get(packet.flow.0 as usize)).is_some_and(|flow| flow.routed)
    })
}

/// The links an observed packet follows. A data packet of a sprayed flow follows the path of its
/// recorded choice, so its route is empty before its first departure. `spray` is the image's seed
/// and spray tables.
pub fn observed_route<'a>(
    flows: &'a [FlowDescriptor],
    spray: Option<(u64, &SprayImage)>,
    result: &crate::RunResult,
    packet: &crate::PacketDescriptor,
) -> Cow<'a, [LinkId]> {
    let slot = packet.flow.0 as usize;
    if let Some((seed, spray)) = spray.filter(|(_, spray)| spray.flows[slot].routed) {
        if packet.kind.is_data() {
            let choices = (result.spray.as_deref()).map_or(&[][..], |run| &run.observed_choices);
            return sprayed_data_path(seed, spray, choices, packet)
                .map_or(Cow::Borrowed(&[]), |path| {
                    Cow::Owned(path.links[..path.len as usize].to_vec())
                });
        }
    }
    Cow::Borrowed(super::packet_route(&flows[slot], packet.kind))
}

/// Decodes a data packet's sprayed forward route from its entry in `choices`.
fn sprayed_data_path(
    seed: u64,
    spray: &SprayImage,
    choices: &[SprayPacketChoice],
    packet: &crate::PacketDescriptor,
) -> Option<crate::spray::DecodedPath> {
    if !packet.kind.is_data() {
        return None;
    }
    let sf = spray.flows.get(packet.flow.0 as usize)?;
    if !sf.routed {
        return None;
    }
    let choice = lookup_packet_choice(choices, packet.id)?;
    let src_sw = spray.fabric.host_switch[sf.src_slot as usize];
    let dst_sw = spray.fabric.host_switch[sf.dst_slot as usize];
    let rank = crate::spray::choice_to_rank(
        spray.fabric.kind,
        spray.fabric.param_a,
        spray.fabric.param_b,
        spray.config.mode,
        seed,
        sf.flow_key,
        src_sw,
        dst_sw,
        choice,
    )?;
    decode_path_links(
        &spray.fabric,
        sf.src_slot as usize,
        sf.dst_slot as usize,
        rank,
    )
}

/// Invokes `f(link_id, target_lp)` for every forward `(link, target_lp)` hop in the union of
/// candidate paths of `flow` (using `collect_pair_forward_hops` when `image.spray` is present,
/// or `flow.route` otherwise).
pub(super) fn for_each_forward_hop(
    image: &SimulationImage,
    flow: &FlowDescriptor,
    mut f: impl FnMut(LinkId, NodeId),
) {
    if let Some(spray) = image.spray.as_deref() {
        if let Some(sf) = spray.flows.get(flow.id.0 as usize).filter(|sf| sf.routed) {
            let mut hops = Vec::new();
            if collect_pair_forward_hops(
                &spray.fabric,
                sf.src_slot as usize,
                sf.dst_slot as usize,
                &mut hops,
            ) {
                for (link_id, next_opt) in hops {
                    let target = match next_opt {
                        Some(next_id) => image.links[next_id.0 as usize].source,
                        None => flow.target,
                    };
                    f(link_id, target);
                }
                return;
            }
        }
    }
    for (index, &link_id) in flow.route.iter().enumerate() {
        let target = flow
            .route
            .get(index + 1)
            .map_or(flow.target, |next| image.links[next.0 as usize].source);
        f(link_id, target);
    }
}

/// Invokes `f(link_id)` for every distinct forward link reachable by `flow`.
pub(super) fn for_each_forward_link(
    image: &SimulationImage,
    flow: &FlowDescriptor,
    mut f: impl FnMut(LinkId),
) {
    if let Some(spray) = image.spray.as_deref() {
        if let Some(sf) = spray.flows.get(flow.id.0 as usize).filter(|sf| sf.routed) {
            let mut hops = Vec::new();
            if collect_pair_forward_hops(
                &spray.fabric,
                sf.src_slot as usize,
                sf.dst_slot as usize,
                &mut hops,
            ) {
                let mut seen = BTreeSet::new();
                for (link_id, _) in hops {
                    if seen.insert(link_id) {
                        f(link_id);
                    }
                }
                return;
            }
        }
    }
    for &link_id in &flow.route {
        f(link_id);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The engine chooses a path for each data packet of a sprayed flow, so an image that has one
    /// in flight must have its choice. The compiler sprays no HPCC or Swift flow today.
    #[test]
    fn every_data_packet_needs_a_choice() {
        let swift = PacketKind::SwiftData(crate::SwiftDataHeader {
            psn: 0,
            t1_ns: 0,
            retransmission: false,
            departed: false,
        });
        let hpcc = PacketKind::HpccData(crate::HpccDataHeader {
            psn: 0,
            sent_time_ns: 0,
            payload_bytes: 1,
            retransmission: false,
        });
        for kind in [PacketKind::Data, swift, hpcc] {
            assert!(packet_needs_spray_choice(kind), "{kind:?}");
        }
        assert!(!packet_needs_spray_choice(PacketKind::StageNotify));
    }

    /// The Go-Back-N handlers release stages without the sprayer, so a sprayed image has no such
    /// pair, also not one whose flow has no route.
    #[test]
    fn a_go_back_n_pair_is_refused_with_or_without_a_route() {
        let config = SprayConfig {
            mode: SprayMode::Permute,
            entropy_count: 0,
            saturated_pct: 0,
            hold_ns: 0,
        };
        let fabric = SprayFabric {
            kind: SprayFabricKind::FatTree,
            param_a: 2,
            param_b: 1,
            host_switch: vec![0, 1],
            host_uplink: Vec::new(),
            host_downlink: Vec::new(),
            link_a: Vec::new(),
            link_b: Vec::new(),
            link_c: Vec::new(),
            link_d: Vec::new(),
        };
        for routed in [true, false] {
            let flow = SprayFlowState {
                flow_key: 0,
                routed,
                src_slot: 0,
                dst_slot: 1,
                send_ordinal: 0,
                feedback: None,
            };
            let accepted =
                |gbn| validate_flow_spray_state(config, &fabric, &flow, !routed, gbn, None);
            assert!(accepted(false), "routed {routed}");
            assert!(!accepted(true), "Go-Back-N, routed {routed}");
        }
    }

    #[test]
    fn a_plan_has_limited_planes_and_choices() {
        assert!(plan_fits(1 << 15, 1 << 30));
        assert!(!plan_fits((1 << 15) + 1, 0));
        assert!(!plan_fits(1, (1 << 30) + 1));
    }
}
