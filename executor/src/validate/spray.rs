//! Admission and checkpoint-cut validation for per-packet spraying (R26).
//!
//! Pure checks in this module are extracted directly into Lean (`proofs/Proof/Spray/Admit.lean`)
//! via `proofs/Proof/Time/roots.d/R26`.

#![allow(clippy::manual_is_multiple_of)]

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use crate::spray::{
    SprayConfig, SprayFabric, SprayFabricKind, SprayFlowState, SprayImage, SprayMode,
    SprayPacketChoice, candidate_count, choice_domain, collect_pair_forward_hops, config_valid,
    decode_path_links, fabric_shape_valid, feedback_fifo_valid,
};
use crate::{
    EventKind, FlowDescriptor, FlowGeneratorKind, LinkId, NodeId, NodeKind, PacketKind, PayloadId,
    SimulationImage, ValidationError,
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

/// The sizes that the tables of a run can hold: 2^15 planes or spines, and 2^30 choices.
pub(super) fn plan_fits(planes: u32, choices: usize) -> bool {
    planes <= 1 << 15 && choices <= 1 << 30
}

/// Validates every `SimulationImage::spray` invariant: config, fabric coordinates and physical
/// links, flow spray states, R25 requirement for reliable RoCE QPs, feedback FIFO cut
/// consistency, and live packet choices.
pub(super) fn validate_spray_image(image: &SimulationImage) -> Result<(), ValidationError> {
    let Some(spray) = image.spray.as_deref() else {
        return Ok(());
    };
    // A run has one set of handlers: for Swift, for HPCC or for spraying.
    if crate::scalar::image_has_swift(image) {
        return Err(ValidationError::new(
            "an image cannot combine Swift with per-packet spraying",
        ));
    }
    if crate::scalar::image_has_hpcc(image) {
        return Err(ValidationError::new(
            "an image cannot combine HPCC with per-packet spraying",
        ));
    }
    if !config_valid(spray.config) {
        return Err(ValidationError::new(
            "invalid spray routing configuration (domain, hold_ns, or saturated_pct)",
        ));
    }
    if !plan_fits(spray.fabric.param_b, spray.packet_choices.len()) {
        return Err(ValidationError::new(
            "a spray plan has at most 32768 planes and 1073741824 packet choices",
        ));
    }
    if !fabric_shape_valid(&spray.fabric) {
        return Err(ValidationError::new(
            "invalid spray fabric dimensions or link-table lengths",
        ));
    }
    if spray.fabric.host_switch.len() != image.host_states.len() {
        return Err(ValidationError::new(
            "spray fabric host table length disagrees with host_states",
        ));
    }
    validate_fabric_links(image, &spray.fabric)?;
    if spray.flows.len() != image.flows.len() {
        return Err(ValidationError::new(
            "spray flow table length disagrees with image.flows",
        ));
    }
    if !packet_choices_sorted(&spray.packet_choices) {
        return Err(ValidationError::new(
            "spray packet_choices must be strictly sorted by ascending payload id",
        ));
    }

    // Earliest pending event timestamp per host LP (for feedback FIFO cut consistency).
    let mut min_pending_by_host: Vec<Option<u64>> = vec![None; image.host_states.len()];
    for event in &image.initial_events {
        if let Some(node) = image.nodes.get(event.target.0 as usize) {
            if node.kind == NodeKind::Host {
                let slot = node.state_slot as usize;
                if slot < min_pending_by_host.len() {
                    min_pending_by_host[slot] = Some(
                        min_pending_by_host[slot]
                            .map_or(event.key.time_ns, |prev| prev.min(event.key.time_ns)),
                    );
                }
            }
        }
    }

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
        let min_pending = min_pending_by_host
            .get(src_node.state_slot as usize)
            .copied()
            .flatten();
        if !validate_flow_spray_state(
            spray.config,
            &spray.fabric,
            sf,
            flow.route.is_empty(),
            is_gbn,
            min_pending,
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
        if sf.src_slot != src_node.state_slot || sf.dst_slot != dst_node.state_slot {
            return Err(ValidationError::new(format!(
                "spray flow {:?} host slots disagree with FlowDescriptor endpoints",
                flow.id
            )));
        }
        let Some(rank0) =
            decode_path_links(&spray.fabric, sf.src_slot as usize, sf.dst_slot as usize, 0)
        else {
            return Err(ValidationError::new(format!(
                "spray flow {:?} cannot decode canonical rank-0 path",
                flow.id
            )));
        };
        if flow.route.as_slice() != &rank0.links[..rank0.len as usize] {
            return Err(ValidationError::new(format!(
                "spray flow {:?} FlowDescriptor::route disagrees with canonical rank-0 path",
                flow.id
            )));
        }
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
    let switch_of_node = |id: NodeId| -> Option<u64> {
        let node = image.nodes.get(id.0 as usize)?;
        if node.kind != NodeKind::Switch {
            return None;
        }
        Some(
            image
                .switch_states
                .get(node.state_slot as usize)?
                .physical_switch,
        )
    };
    let check_switch_link = |link_id: LinkId, expected_src_sw: u64, expected_dst_sw: u64| {
        let Some(link) = image
            .links
            .get(link_id.0 as usize)
            .filter(|l| l.id == link_id)
        else {
            return Err(ValidationError::new(format!(
                "spray fabric references unknown link {link_id:?}"
            )));
        };
        let src_sw = switch_of_node(link.source);
        let dst_sw = switch_of_node(link.target);
        if src_sw != Some(expected_src_sw) || dst_sw != Some(expected_dst_sw) {
            return Err(ValidationError::new(format!(
                "spray fabric link {link_id:?} connects {src_sw:?}->{dst_sw:?}, expected S({expected_src_sw})->S({expected_dst_sw})"
            )));
        }
        Ok(())
    };

    for slot in 0..image.host_states.len() {
        let host_node = host_node_of_slot[slot]
            .ok_or_else(|| ValidationError::new(format!("missing host node for slot {slot}")))?;
        let leaf = fabric.host_switch[slot];
        if leaf >= fabric.param_a {
            return Err(ValidationError::new(format!(
                "spray host slot {slot} attachment switch {leaf} out of range {}",
                fabric.param_a
            )));
        }
        let up_id = fabric.host_uplink[slot];
        if up_id != image.host_states[slot].egress_link {
            return Err(ValidationError::new(format!(
                "spray host slot {slot} uplink {up_id:?} disagrees with HostState::egress_link"
            )));
        }
        let up = image
            .links
            .get(up_id.0 as usize)
            .filter(|l| l.id == up_id)
            .ok_or_else(|| ValidationError::new(format!("unknown spray uplink {up_id:?}")))?;
        if up.source != host_node || switch_of_node(up.target) != Some(u64::from(leaf)) {
            return Err(ValidationError::new(format!(
                "spray host slot {slot} uplink {up_id:?} endpoints disagree with attachment switch {leaf}"
            )));
        }
        let down_id = fabric.host_downlink[slot];
        let down = image
            .links
            .get(down_id.0 as usize)
            .filter(|l| l.id == down_id)
            .ok_or_else(|| ValidationError::new(format!("unknown spray downlink {down_id:?}")))?;
        if switch_of_node(down.source) != Some(u64::from(leaf)) || down.target != host_node {
            return Err(ValidationError::new(format!(
                "spray host slot {slot} downlink {down_id:?} endpoints disagree with attachment switch {leaf}"
            )));
        }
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
        let Some(sf) = spray.flows.get(packet.flow.0 as usize) else {
            continue;
        };
        if !sf.routed || !packet_needs_spray_choice(packet.kind) {
            continue;
        }
        let Some(value) = lookup_packet_choice(&spray.packet_choices, payload) else {
            return Err(ValidationError::new(format!(
                "live sprayed packet {payload:?} of flow {:?} is missing its spray choice",
                packet.flow
            )));
        };
        let src_sw = spray.fabric.host_switch[sf.src_slot as usize];
        let dst_sw = spray.fabric.host_switch[sf.dst_slot as usize];
        let m = candidate_count(
            spray.fabric.kind,
            spray.fabric.param_a,
            spray.fabric.param_b,
            src_sw,
            dst_sw,
        );
        if !valid_packet_choice(spray.config, m, value) {
            return Err(ValidationError::new(format!(
                "live sprayed packet {payload:?} choice {value} outside domain {}",
                choice_domain(spray.config, m)
            )));
        }
        expected_payloads.insert(payload);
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
