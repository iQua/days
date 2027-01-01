//! Lowering for DRILL(2, 1). Feedback can use every return path, independently
//! of the forward choices.

use days_executor::LinkDescriptor;
use days_executor::spray::{SprayFabric, fabric_shape_valid};
use petgraph::graph::UnGraph;

use super::spray::reject_spray_options;
use super::{
    CompileError, FlowInput, HostAttachments, RoceControlKey, RoceRecoveryKey, RoceTrafficKey,
    SourceRouting, TopologyProfile, TrafficKind,
};
use crate::topos::route::fat_tree;

/// Adaptive has no configuration beyond its policy name.
pub(super) fn parse(routing: &SourceRouting) -> Result<(), CompileError> {
    if routing.policy != "Adaptive" {
        return Err(CompileError::Unsupported(
            "expected `routing.policy = \"Adaptive\"`".into(),
        ));
    }
    reject_spray_options(routing).map_err(|error| match error {
        CompileError::Invalid(reason) => CompileError::Invalid(format!("Adaptive: {reason}")),
        other => other,
    })
}

/// What the scenario has beside a transport and a fabric. The parser refuses PLB and Falcon, and
/// the engines refuse partitions and the viewer.
#[derive(Default)]
pub(super) struct Uses {
    pub(super) pfc: bool,
    pub(super) credits: bool,
    pub(super) bbr: bool,
    pub(super) serving_graft: bool,
    pub(super) ecmp_manifest: bool,
}

pub(super) fn check_uses(uses: Uses) -> Result<(), CompileError> {
    for (enabled, name) in [
        (uses.pfc, "PFC"),
        (uses.credits, "link credits"),
        (uses.bbr, "BBR"),
        (uses.serving_graft, "serving grafts"),
        (uses.ecmp_manifest, "the ECMP manifest"),
    ] {
        if enabled {
            return Err(CompileError::Unsupported(format!(
                "Adaptive routing cannot be used with {name}"
            )));
        }
    }
    Ok(())
}

/// Custom edge lists qualify only when they wire the same canonical fat tree.
pub(super) fn check_topology(
    profile: TopologyProfile,
    graph: &UnGraph<usize, ()>,
    hosts: &HostAttachments,
) -> Result<(), CompileError> {
    let leaves = match profile {
        TopologyProfile::Rail(rail) if rail.asws > 0 && rail.psws > 0 => Some(rail.asws as usize),
        TopologyProfile::FatTree { .. } | TopologyProfile::Custom => {
            fat_tree::shape(graph).map(|(leaves, _, _)| leaves)
        }
        _ => None,
    }
    .ok_or_else(|| {
        CompileError::Unsupported(
            "Adaptive routing requires a canonical FatTree or SpectrumX Rail fabric".into(),
        )
    })?;
    if let Some(host) = hosts.iter().find(|h| h.switch_id >= leaves) {
        return Err(CompileError::Unsupported(format!(
            "Adaptive host {} is not attached to a leaf",
            host.host_id
        )));
    }
    Ok(())
}

/// Check the resolved rates and delays, after custom edge overrides. Both directions of
/// each cable share them. Host links do not enter.
pub(super) fn accept(
    fabric: &SprayFabric,
    links: &[LinkDescriptor],
    flows: &[FlowInput],
    keys: &[RoceTrafficKey],
) -> Result<(), CompileError> {
    if !fabric_shape_valid(fabric) || fabric.host_switch.iter().any(|&s| s >= fabric.param_a) {
        return Err(CompileError::Invalid(
            "Adaptive fabric has invalid dimensions or leaf attachments".into(),
        ));
    }
    for (stage, up, down) in [
        ("leaf", &fabric.link_a, &fabric.link_b),
        ("core", &fabric.link_c, &fabric.link_d),
    ] {
        let mut first = None;
        for &id in up.iter().chain(down) {
            let link = links
                .get(id.0 as usize)
                .filter(|link| link.id == id)
                .ok_or_else(|| {
                    CompileError::Invalid(format!("Adaptive fabric is missing link {id:?}"))
                })?;
            let (rate, delay) = *first.get_or_insert((link.rate_bps, link.propagation_ns));
            if rate != link.rate_bps {
                return Err(CompileError::Unsupported(format!(
                    "Adaptive routing found unequal rates in the {stage} stage at link {id:?}"
                )));
            }
            if delay != link.propagation_ns {
                return Err(CompileError::Unsupported(format!(
                    "Adaptive routing found unequal delays in the {stage} stage at link {id:?}"
                )));
            }
        }
    }
    for (index, flow) in flows.iter().filter(|flow| flow.routed()).enumerate() {
        let TrafficKind::Roce(ordinal) = flow.traffic.kind else {
            continue;
        };
        let key = keys.get(ordinal as usize).ok_or_else(|| {
            CompileError::Invalid(format!("Adaptive flow {index} has no RoCE key {ordinal}"))
        })?;
        let reason = match key.control {
            RoceControlKey::Swift(_) => "Swift",
            RoceControlKey::Hpcc(_) => "HPCC",
            _ if key.recovery == RoceRecoveryKey::GoBackN => "Go-back-N",
            _ => continue,
        };
        return Err(CompileError::Unsupported(format!(
            "Adaptive routing refuses {reason} on flow {index} ({} -> {})",
            flow.source, flow.target
        )));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use days_executor::SimulationImage;
    use rand::SeedableRng;
    use rand::rngs::SmallRng;

    use super::super::{
        Backend, RouteWorkers, SourceConfig, build_graph_with_profile_from_str, compile_text,
        flow_sets, parse_model,
    };
    use super::*;

    const TREE: &str = include_str!("../../../tests/sprayed_pair.toml");
    const RAIL: &str = include_str!("../../../tests/accept/Spray.toml");
    const CONSTANT: &str = include_str!("../../../tests/accept/Constant.toml");
    const GBN: &str = include_str!("../../../tests/accept/GoBackN.toml");
    const TCP: &str = include_str!("../../../tests/accept/Reno.toml");
    const SWIFT: &str = include_str!("../../../tests/accept/StagesSwift.toml");
    const HPCC: &str = include_str!("../../../tests/accept/Hpcc.toml");

    fn refused(result: Result<(), CompileError>, name: &str) {
        let message = result.unwrap_err().to_string();
        assert!(
            message.matches("invalid scenario:").count() <= 1,
            "{message}"
        );
        assert!(
            message.contains("Adaptive") && message.contains(name),
            "{name}: {message}"
        );
    }

    #[test]
    fn adaptive_has_no_options() {
        let routing = |policy: &str, options: &str| {
            let text = TREE
                .replace("policy = \"Spray\"", &format!("policy = \"{policy}\""))
                .replace("spray = \"permute\"", options);
            let config: SourceConfig = toml::from_str(&text).unwrap();
            parse(&config.routing.unwrap())
        };
        routing("Adaptive", "").unwrap();
        refused(routing("adaptive", ""), "policy");
        for (name, value) in [
            ("spray", "\"ecmp\""),
            ("entropy_count", "2"),
            ("hold_ns", "100"),
            ("saturated_pct", "75"),
        ] {
            refused(routing("Adaptive", &format!("{name} = {value}")), name);
        }
        assert!(toml::from_str::<SourceRouting>("policy='Adaptive'\nd=2").is_err());
    }

    #[test]
    fn refuses_every_incompatible_use_by_name() {
        check_uses(Uses::default()).unwrap();
        #[rustfmt::skip]
        let uses = [
            (Uses { pfc: true, ..Uses::default() }, "PFC"),
            (Uses { credits: true, ..Uses::default() }, "link credits"),
            (Uses { bbr: true, ..Uses::default() }, "BBR"),
            (Uses { serving_graft: true, ..Uses::default() }, "serving graft"),
            (Uses { ecmp_manifest: true, ..Uses::default() }, "ECMP manifest"),
        ];
        for (uses, name) in uses {
            refused(check_uses(uses), name);
        }
    }

    #[test]
    fn only_canonical_fabrics_and_leaf_attachments() {
        for text in [TREE, RAIL] {
            let (graph, hosts, profile) = build_graph_with_profile_from_str(text).unwrap();
            check_topology(profile, &graph, &hosts).unwrap();
            refused(
                check_topology(TopologyProfile::Torus, &graph, &hosts),
                "fabric",
            );
            refused(
                check_topology(
                    TopologyProfile::Dragonfly {
                        groups: 2,
                        routers_per_group: 1,
                    },
                    &graph,
                    &hosts,
                ),
                "fabric",
            );
        }
        let (mut graph, hosts, _) = build_graph_with_profile_from_str(TREE).unwrap();
        check_topology(TopologyProfile::Custom, &graph, &hosts).unwrap();
        graph.remove_edge(0u32.into());
        refused(
            check_topology(TopologyProfile::Custom, &graph, &hosts),
            "fabric",
        );
        let (graph, hosts, profile) = build_graph_with_profile_from_str(CONSTANT).unwrap();
        refused(check_topology(profile, &graph, &hosts), "fabric");
        let mut image = image(TREE);
        let f = &mut image.spray.as_mut().unwrap().fabric;
        f.host_switch[1] = f.param_a;
        refused(accept(f, &image.links, &[], &[]), "leaf");
    }

    // Only the shared fabric builder and the canonical traffic keys are needed here.
    fn image(text: &str) -> SimulationImage {
        compile_text(text, RouteWorkers::serial(), None, Backend::Scalar)
            .unwrap()
            .image
            .into_image()
    }

    fn inputs(text: &str) -> (Vec<FlowInput>, Vec<RoceTrafficKey>) {
        let model = parse_model(text, None).unwrap();
        let (_, hosts, _) = build_graph_with_profile_from_str(text).unwrap();
        let mut rng = SmallRng::seed_from_u64(model.seed);
        let flows =
            flow_sets::build(model.explicit_flows, model.flow_sets, &hosts, &mut rng).unwrap();
        (flows, model.roce_keys)
    }

    #[test]
    fn case_15_equal_tiers_and_one_slow_cable() {
        let mut image = image(TREE);
        let f = &image.spray.as_deref().unwrap().fabric;
        let (mut flows, keys) = inputs(TREE);
        flows.extend(inputs(TCP).0);
        flows.extend(inputs(CONSTANT).0);
        for link in &mut image.links {
            link.rate_bps = 100;
        }
        accept(f, &image.links, &flows, &keys).unwrap();
        for &link in f.link_c.iter().chain(&f.link_d) {
            image.links[link.0 as usize].rate_bps = 400;
        }
        image.links[f.host_uplink[1].0 as usize].propagation_ns = 300;
        image.links[f.host_uplink[0].0 as usize].rate_bps = 50;
        accept(f, &image.links, &flows[..1], &keys).unwrap();
        // Aggregation switch 8 to core 17.
        image.links[f.link_c[1].0 as usize].rate_bps = 40;
        refused(accept(f, &image.links, &flows[..1], &keys), "unequal rates");
        image.links[f.link_c[1].0 as usize].rate_bps = 400;
        image.links[f.link_b[1].0 as usize].propagation_ns += 1;
        refused(
            accept(f, &image.links, &flows[..1], &keys),
            "unequal delays in the leaf stage",
        );
    }

    #[test]
    fn case_15_go_back_n_at_index_one() {
        let image = image(&RAIL.replace("psws = 2", "psws = 4"));
        let f = &image.spray.as_deref().unwrap().fabric;
        let (mut flows, mut keys) = inputs(RAIL);
        let (mut gbn, gbn_keys) = inputs(GBN);
        gbn[0].traffic.kind = super::super::TrafficKind::Roce(keys.len() as u64);
        keys.extend(gbn_keys);
        flows.extend(gbn);
        let mut links = image.links;
        for link in &mut links {
            link.rate_bps = 100;
        }
        refused(accept(f, &links, &flows, &keys), "Go-back-N");
        refused(accept(f, &links, &flows, &keys), "flow 1");
        links[f.link_b[0].0 as usize].rate_bps = 40;
        refused(accept(f, &links, &flows, &keys), "unequal rates");
    }

    #[test]
    fn transport_specific_refusals_precede_generic_recovery() {
        let image = image(TREE);
        let f = &image.spray.as_deref().unwrap().fabric;
        for (text, name) in [(SWIFT, "Swift"), (HPCC, "HPCC"), (GBN, "Go-back-N")] {
            let (flows, keys) = inputs(text);
            refused(accept(f, &image.links, &flows, &keys), name);
            refused(accept(f, &image.links, &flows, &[]), "key");
        }
        refused(accept(f, &[], &[], &[]), "link");
    }
}
