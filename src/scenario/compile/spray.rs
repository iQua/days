//! Lowering for per-packet spraying (`[routing] policy = "Spray"`, R26).
//!
//! Canonicalizes the structured FatTree or SpectrumX Rail fabric into flow-independent
//! indexed link slices, validates `[routing]` options and R25 selective recovery
//! requirements, sets each routed flow's rank-0 `route` and rank-0 `reverse_route`,
//! and caches the hops of each ordered host pair for channels, PFC, and
//! credit lowering.

use std::collections::{BTreeMap, BTreeSet};

use days_executor::plb::{PlbFlow, feedback_key};
use days_executor::spray::{
    DIR_FORWARD, MAX_ENTROPY_COUNT, SprayConfig, SprayFabric, SprayFabricKind, SprayFeedbackState,
    SprayFlowState, SprayImage, SprayMode, collect_pair_forward_hops, config_valid,
    decode_path_links, flow_key,
};
use days_executor::{FlowDescriptor, LinkId, adaptive::AdaptiveState};

use super::{
    CollectiveKey, CompileError, ComputeKey, FlowInput, RoceControlKey, RoceRecoveryKey,
    RoceTrafficKey, SourceRouting, TrafficKind, descriptors, generator_seed, roce_key,
};
use crate::scenario::ids::{LinkKey, PhysicalNodeKey, StableIds};
use crate::topos::build::TopologyProfile;
use crate::topos::route::fat_tree;

/// Refuses stray spray fields on non-`Spray` routing policies.
pub(super) fn reject_spray_options(routing: &SourceRouting) -> Result<(), CompileError> {
    if routing.spray.is_some()
        || routing.entropy_count.is_some()
        || routing.hold_ns.is_some()
        || routing.saturated_pct.is_some()
    {
        return Err(CompileError::Invalid(
            "spray options (`spray`, `entropy_count`, `hold_ns`, `saturated_pct`) require \
             `routing.policy = \"Spray\"`"
                .to_owned(),
        ));
    }
    Ok(())
}

/// Parses and validates `[routing]` fields for `routing.policy = "Spray"`.
pub(super) fn parse_spray_config(routing: &SourceRouting) -> Result<SprayConfig, CompileError> {
    let mode_name = routing.spray.as_deref().ok_or_else(|| {
        CompileError::Invalid(
            "`routing.policy = \"Spray\"` requires `routing.spray` \
             (\"random\", \"permute\", \"ecmp\", or \"feedback\")"
                .to_owned(),
        )
    })?;
    let mode = match mode_name {
        "random" => SprayMode::Random,
        "permute" => SprayMode::Permute,
        "ecmp" => SprayMode::Ecmp,
        "feedback" => SprayMode::Feedback,
        other => {
            return Err(CompileError::Unsupported(format!(
                "unsupported `routing.spray` `{other}`; expected \"random\", \"permute\", \
                 \"ecmp\", or \"feedback\""
            )));
        }
    };

    let parse_entropy = |raw: Option<u64>, label: &str| -> Result<u32, CompileError> {
        let Some(value) = raw else {
            return Err(CompileError::Invalid(format!(
                "`routing.spray = \"{label}\"` requires `routing.entropy_count` in 1..={MAX_ENTROPY_COUNT}"
            )));
        };
        if value == 0 || value > u64::from(MAX_ENTROPY_COUNT) {
            return Err(CompileError::Invalid(format!(
                "`routing.entropy_count` must be in 1..={MAX_ENTROPY_COUNT}, got {value}"
            )));
        }
        Ok(value as u32)
    };

    let cfg = match mode {
        SprayMode::Static | SprayMode::Adaptive | SprayMode::Random | SprayMode::Permute => {
            if routing.entropy_count.is_some() {
                return Err(CompileError::Invalid(format!(
                    "`routing.entropy_count` is not allowed when `routing.spray = \"{mode_name}\"`"
                )));
            }
            if routing.hold_ns.is_some() || routing.saturated_pct.is_some() {
                return Err(CompileError::Invalid(format!(
                    "`routing.hold_ns` and `routing.saturated_pct` are valid only when \
                     `routing.spray = \"feedback\"` (got \"{mode_name}\")"
                )));
            }
            SprayConfig {
                mode,
                entropy_count: 0,
                saturated_pct: 0,
                hold_ns: 0,
            }
        }
        SprayMode::Ecmp => {
            if routing.hold_ns.is_some() || routing.saturated_pct.is_some() {
                return Err(CompileError::Invalid(
                    "`routing.hold_ns` and `routing.saturated_pct` are valid only when \
                     `routing.spray = \"feedback\"`"
                        .to_owned(),
                ));
            }
            let entropy_count = parse_entropy(routing.entropy_count, "ecmp")?;
            SprayConfig {
                mode,
                entropy_count,
                saturated_pct: 0,
                hold_ns: 0,
            }
        }
        SprayMode::Feedback => {
            let entropy_count = parse_entropy(routing.entropy_count, "feedback")?;
            let hold_ns = routing.hold_ns.ok_or_else(|| {
                CompileError::Invalid(
                    "`routing.spray = \"feedback\"` requires positive `routing.hold_ns`".to_owned(),
                )
            })?;
            if hold_ns == 0 {
                return Err(CompileError::Invalid(
                    "`routing.hold_ns` must be positive".to_owned(),
                ));
            }
            let saturated_raw = routing.saturated_pct.ok_or_else(|| {
                CompileError::Invalid(
                    "`routing.spray = \"feedback\"` requires `routing.saturated_pct` in 1..=100"
                        .to_owned(),
                )
            })?;
            if saturated_raw == 0 || saturated_raw > 100 {
                return Err(CompileError::Invalid(format!(
                    "`routing.saturated_pct` must be in 1..=100, got {saturated_raw}"
                )));
            }
            SprayConfig {
                mode,
                entropy_count,
                saturated_pct: saturated_raw as u8,
                hold_ns,
            }
        }
    };
    if !config_valid(cfg) {
        return Err(CompileError::Invalid(
            "invalid spray routing configuration".to_owned(),
        ));
    }
    Ok(cfg)
}

/// Builds the flow-independent [`SprayFabric`] and per-flow [`SprayImage`], verifies R25
/// selective recovery on all routed RoCE flows, and installs canonical rank-0 `route` and
/// rank-0 `reverse_route` into `flow_descriptors`.
#[allow(clippy::too_many_arguments)]
pub(super) fn build_spray_image(
    config: SprayConfig,
    seed: u64,
    profile: TopologyProfile,
    graph: &petgraph::graph::UnGraph<usize, ()>,
    host_topology_ids: &BTreeSet<u64>,
    host_attachment_switches: &BTreeMap<u64, u64>,
    ids: &StableIds,
    flows: &[FlowInput],
    collectives: &[CollectiveKey],
    computes: &[ComputeKey],
    roce_keys: &[RoceTrafficKey],
    flow_descriptors: &mut [FlowDescriptor],
) -> Result<SprayImage, CompileError> {
    let host_slot_of: BTreeMap<u64, u32> = host_topology_ids
        .iter()
        .enumerate()
        .map(|(slot, &host)| {
            let slot = u32::try_from(slot)
                .map_err(|_| CompileError::Invalid("host count exceeds u32".to_owned()))?;
            Ok((host, slot))
        })
        .collect::<Result<_, CompileError>>()?;

    let fabric = build_fabric(
        profile,
        graph,
        host_topology_ids,
        host_attachment_switches,
        ids,
    )
    .map_err(|error| {
        if !roce_keys.iter().any(|key| key.control.plb().is_some()) {
            return error;
        }
        // Without `routing.policy = "Spray"` the refusal must not speak of it.
        let mut reason = format!(": {error}");
        if config.mode == SprayMode::Static && reason.contains("routing.policy") {
            reason.clear();
        }
        CompileError::Unsupported(format!(
            "PLB requires a canonical fat tree or SpectrumX rail with leaf hosts{reason}"
        ))
    })?;

    let mut spray_flows = Vec::with_capacity(flows.len());
    for (index, flow) in flows.iter().enumerate() {
        let roce = match flow.traffic.kind {
            TrafficKind::Roce(ordinal) => Some(roce_key(roce_keys, ordinal)),
            _ => None,
        };
        let plb = roce.and_then(|key| key.control.plb());
        if !flow.routed() || (config.mode == SprayMode::Static && plb.is_none()) {
            spray_flows.push(SprayFlowState {
                flow_key: 0,
                send_ordinal: 0,
                src_slot: 0,
                dst_slot: 0,
                plb: None,
                feedback: None,
            });
            continue;
        }
        if super::bbr::is_bbr_flow(&flow.traffic) {
            return Err(super::bbr::sprayed());
        }
        // `adaptive::accept` checks the transports of an adaptive image.
        if let Some(key) = roce.filter(|_| plb.is_none() && config.mode != SprayMode::Adaptive) {
            if matches!(key.control, RoceControlKey::Swift(_)) {
                return Err(CompileError::Unsupported(format!(
                    "Swift under Spray requires PLB for flow {} -> {}",
                    flow.source, flow.target
                )));
            }
            if !matches!(key.recovery, RoceRecoveryKey::Selective { .. }) {
                return Err(CompileError::Unsupported(format!(
                    "sprayed reliable RoCE flow {} -> {} requires selective recovery",
                    flow.source, flow.target
                )));
            }
        }
        let src_slot = *host_slot_of.get(&flow.source).ok_or_else(|| {
            CompileError::Invalid(format!("spray flow unknown source host {}", flow.source))
        })?;
        let dst_slot = *host_slot_of.get(&flow.target).ok_or_else(|| {
            CompileError::Invalid(format!("spray flow unknown target host {}", flow.target))
        })?;

        let Some(fwd) = decode_path_links(&fabric, src_slot as usize, dst_slot as usize, 0) else {
            return Err(CompileError::Unsupported(format!(
                "unsupported unreachable sprayed flow {} -> {}",
                flow.source, flow.target
            )));
        };
        let Some(rev) = decode_path_links(&fabric, dst_slot as usize, src_slot as usize, 0) else {
            return Err(CompileError::Unsupported(format!(
                "unsupported unreachable sprayed reverse flow {} -> {}",
                flow.target, flow.source
            )));
        };
        descriptors::set_route(
            flow_descriptors,
            index,
            fwd.links[..fwd.len as usize].to_vec(),
            rev.links[..rev.len as usize].to_vec(),
        );

        let semantic_seed = generator_seed(seed, &flow.key, collectives, computes, roce_keys);
        let fk = flow_key(seed, semantic_seed, DIR_FORWARD, flow.source, flow.target);
        let feedback = (plb.is_none() && config.mode == SprayMode::Feedback)
            .then(|| SprayFeedbackState::new(config.entropy_count));
        spray_flows.push(SprayFlowState {
            flow_key: fk,
            send_ordinal: 0,
            src_slot,
            dst_slot,
            plb: plb.map(|&config| {
                Box::new(PlbFlow {
                    config,
                    src_host: flow.source,
                    dst_host: flow.target,
                    feedback_key: feedback_key(seed, semantic_seed, flow.source, flow.target),
                    state: Default::default(),
                })
            }),
            feedback,
        });
    }

    Ok(SprayImage {
        config,
        fabric,
        flows: spray_flows,
        packet_choices: Vec::new(),
        switches: match config.mode {
            SprayMode::Adaptive => vec![AdaptiveState::default(); graph.node_count()],
            _ => Vec::new(),
        },
    })
}

fn build_fabric(
    profile: TopologyProfile,
    graph: &petgraph::graph::UnGraph<usize, ()>,
    host_topology_ids: &BTreeSet<u64>,
    host_attachment_switches: &BTreeMap<u64, u64>,
    ids: &StableIds,
) -> Result<SprayFabric, CompileError> {
    let host_count = host_topology_ids.len();
    let mut host_switch = Vec::with_capacity(host_count);
    let mut host_uplink = Vec::with_capacity(host_count);
    let mut host_downlink = Vec::with_capacity(host_count);

    let (kind, param_a, param_b, link_a, link_b, link_c, link_d) = match profile {
        TopologyProfile::Rail(rail) => {
            let asws = rail.asws as usize;
            let psws = rail.psws as usize;
            if asws == 0 || psws == 0 {
                return Err(CompileError::Invalid(
                    "spray rail fabric requires positive ASW and PSW counts".to_owned(),
                ));
            }
            let mut asw_to_psw = Vec::with_capacity(asws * psws);
            for a in 0..asws {
                for p in 0..psws {
                    let psw = (asws + p) as u64;
                    asw_to_psw.push(ids.link(LinkKey {
                        source: PhysicalNodeKey::Switch(a as u64),
                        target: PhysicalNodeKey::Switch(psw),
                    }));
                }
            }
            let mut psw_to_asw = Vec::with_capacity(psws * asws);
            for p in 0..psws {
                let psw = (asws + p) as u64;
                for a in 0..asws {
                    psw_to_asw.push(ids.link(LinkKey {
                        source: PhysicalNodeKey::Switch(psw),
                        target: PhysicalNodeKey::Switch(a as u64),
                    }));
                }
            }
            (
                SprayFabricKind::Rail,
                rail.asws,
                rail.psws,
                asw_to_psw,
                psw_to_asw,
                Vec::new(),
                Vec::new(),
            )
        }
        TopologyProfile::Torus | TopologyProfile::Dragonfly { .. } => {
            return Err(CompileError::Unsupported(
                "unsupported `routing.policy = \"Spray\"` on Torus or Dragonfly; \
                 per-packet spraying requires a canonical FatTree or SpectrumX Rail topology"
                    .to_owned(),
            ));
        }
        TopologyProfile::FatTree { .. } | TopologyProfile::Custom => {
            let Some((leaves, width, _)) = fat_tree::shape(graph) else {
                return Err(CompileError::Unsupported(
                    "unsupported `routing.policy = \"Spray\"` on an ambiguous or non-canonical \
                     topology; per-packet spraying requires a canonical FatTree or SpectrumX Rail"
                        .to_owned(),
                ));
            };
            let leaves_u32 = u32::try_from(leaves)
                .map_err(|_| CompileError::Invalid("fat-tree leaf count exceeds u32".to_owned()))?;
            let width_u32 = u32::try_from(width)
                .map_err(|_| CompileError::Invalid("fat-tree width exceeds u32".to_owned()))?;
            let k = width * 2;
            let mut edge_to_agg = Vec::with_capacity(leaves * width);
            for e in 0..leaves {
                let p = e / width;
                for g in 0..width {
                    let agg = leaves + p * width + g;
                    edge_to_agg.push(ids.link(LinkKey {
                        source: PhysicalNodeKey::Switch(e as u64),
                        target: PhysicalNodeKey::Switch(agg as u64),
                    }));
                }
            }
            let mut agg_to_edge = Vec::with_capacity(leaves * width);
            let mut agg_to_core = Vec::with_capacity(leaves * width);
            for p in 0..k {
                for g in 0..width {
                    let agg = leaves + p * width + g;
                    for i in 0..width {
                        let edge = p * width + i;
                        agg_to_edge.push(ids.link(LinkKey {
                            source: PhysicalNodeKey::Switch(agg as u64),
                            target: PhysicalNodeKey::Switch(edge as u64),
                        }));
                    }
                    for c in 0..width {
                        let core = 2 * leaves + g * width + c;
                        agg_to_core.push(ids.link(LinkKey {
                            source: PhysicalNodeKey::Switch(agg as u64),
                            target: PhysicalNodeKey::Switch(core as u64),
                        }));
                    }
                }
            }
            let mut core_to_agg = Vec::with_capacity(leaves * width);
            for g in 0..width {
                for c in 0..width {
                    let core = 2 * leaves + g * width + c;
                    for p in 0..k {
                        let agg = leaves + p * width + g;
                        core_to_agg.push(ids.link(LinkKey {
                            source: PhysicalNodeKey::Switch(core as u64),
                            target: PhysicalNodeKey::Switch(agg as u64),
                        }));
                    }
                }
            }
            (
                SprayFabricKind::FatTree,
                leaves_u32,
                width_u32,
                edge_to_agg,
                agg_to_edge,
                agg_to_core,
                core_to_agg,
            )
        }
    };

    for &host in host_topology_ids {
        let leaf = host_attachment_switches[&host];
        if leaf >= u64::from(param_a) {
            return Err(CompileError::Unsupported(format!(
                "host {host} attaches to switch {leaf}, which is not a leaf/ASW switch (< {param_a})"
            )));
        }
        host_switch.push(leaf as u32);
        host_uplink.push(ids.link(LinkKey {
            source: PhysicalNodeKey::Host(host),
            target: PhysicalNodeKey::Switch(leaf),
        }));
        host_downlink.push(ids.link(LinkKey {
            source: PhysicalNodeKey::Switch(leaf),
            target: PhysicalNodeKey::Host(host),
        }));
    }

    Ok(SprayFabric {
        kind,
        param_a,
        param_b,
        host_switch,
        host_uplink,
        host_downlink,
        link_a,
        link_b,
        link_c,
        link_d,
    })
}

pub(super) type PairHop = (LinkId, Option<LinkId>);

/// Cache of all link transitions for each ordered `(src_slot, dst_slot)` attachment pair.
pub(super) struct PairHopCache<'a> {
    fabric: &'a SprayFabric,
    entries: BTreeMap<(usize, usize), Vec<PairHop>>,
}

impl<'a> PairHopCache<'a> {
    pub(super) fn new(fabric: &'a SprayFabric) -> Self {
        Self {
            fabric,
            entries: BTreeMap::new(),
        }
    }

    pub(super) fn edges(&mut self, (src_slot, dst_slot): (usize, usize)) -> &[PairHop] {
        let fabric = self.fabric;
        self.entries
            .entry((src_slot, dst_slot))
            .or_insert_with(|| {
                let mut out = Vec::new();
                collect_pair_forward_hops(fabric, src_slot, dst_slot, &mut out);
                out
            })
            .as_slice()
    }
}
