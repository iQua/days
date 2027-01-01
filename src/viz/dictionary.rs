//! Project a validated, freshly lowered image into a fixed v1 dictionary.

use std::collections::{BTreeMap, BTreeSet};

use days::topos::build::{TopologyProfile, build_graph_with_profile_from_str};
use days_executor::{DropMarkPolicy, LinkId, NodeKind, SimulationImage, StageOperation, StageRole};

use super::wire::{Dict, Hardware, Link, Lp, Placement, PlacementNode, Route, Stage};

fn index(value: impl TryInto<u32>) -> Result<u32, String> {
    value
        .try_into()
        .map_err(|_| "v1 dictionary index exceeds u32".to_owned())
}

fn topology(config: &str, image: &SimulationImage) -> Result<(Vec<Hardware>, Vec<Lp>), String> {
    let (_, hosts, profile) = build_graph_with_profile_from_str(config)
        .map_err(|e| format!("unsupported topology for recording: {e}"))?;
    // Lowering assigns host state slots by sorted original host ID. A host and its
    // attachment switch can share that ID, so their namespaces must stay separate.
    let mut attachments: Vec<_> = hosts.iter().collect();
    attachments.sort_unstable_by_key(|a| a.host_id);
    if attachments.len() != image.host_states.len() {
        return Err("unsupported recording: host identities unavailable".into());
    }

    let mut hardware = Vec::new();
    for (attachment, host) in attachments.iter().zip(&image.host_states) {
        let peer = image.links[host.egress_link.0 as usize].target;
        let node = &image.nodes[peer.0 as usize];
        if node.kind != NodeKind::Switch
            || image.switch_states[node.state_slot as usize].physical_switch
                != attachment.switch_id as u64
        {
            return Err("unsupported recording: host attachment mismatch".into());
        }
        let server = match profile {
            TopologyProfile::Rail(rail) => Some(rail.server_of(index(attachment.host_id)?)),
            _ => None,
        };
        hardware.push(Hardware {
            id: attachment.host_id as u64,
            kind: 0,
            tier: 0,
            has_server: u8::from(server.is_some()),
            server: u64::from(server.unwrap_or(0)),
        });
    }
    let mut switches: BTreeMap<_, _> = image
        .switch_states
        .iter()
        .map(|state| (state.physical_switch, 0))
        .collect();
    for (&id, hw) in &mut switches {
        *hw = index(hardware.len())?;
        let tier = match profile {
            TopologyProfile::Rail(rail) => {
                if rail.is_asw(index(id)?) {
                    1
                } else {
                    2
                }
            }
            TopologyProfile::FatTree { edge_switches, .. } if id < edge_switches => 1,
            _ => 0,
        };
        hardware.push(Hardware {
            id,
            kind: 1,
            tier,
            has_server: 0,
            server: 0,
        });
    }
    let lps = image
        .nodes
        .iter()
        .map(|node| {
            let hw = match node.kind {
                NodeKind::Host => node.state_slot,
                NodeKind::Switch => {
                    switches[&image.switch_states[node.state_slot as usize].physical_switch]
                }
            };
            Lp {
                id: node.id.0,
                hw,
                partition: 0,
            }
        })
        .collect();
    Ok((hardware, lps))
}

fn packet_links(image: &SimulationImage, lps: &[Lp]) -> Result<Vec<Link>, String> {
    // Enumerate actual egresses, including idle ones. A delay-only notification
    // consumes a LinkId in the image but has no transmitter or Sample.
    let mut egresses = BTreeMap::new();
    for host in &image.host_states {
        egresses.insert(host.egress_link, (0, 0));
    }
    for queue in image.switch_states.iter().flat_map(|s| &s.queues) {
        if let Some(id) = queue.egress_link {
            let capacity = match queue.drop_mark {
                DropMarkPolicy::TailDrop => (
                    queue.queue_capacity_packets,
                    u8::from(queue.queue_capacity_packets != 0),
                ),
                DropMarkPolicy::EcnRamp(policy) | DropMarkPolicy::EcnRampAtDeparture(policy) => {
                    (policy.capacity_bytes, 2)
                }
            };
            egresses.insert(id, capacity);
        }
    }
    egresses
        .into_iter()
        .map(|(id, (limit, limit_unit))| {
            let link = image.links[id.0 as usize];
            Ok(Link {
                id: id.0,
                sender: index(link.source.0)?,
                to: lps[link.target.0 as usize].hw,
                rate: link.rate_bps,
                propagation: link.propagation_ns,
                limit,
                limit_unit,
            })
        })
        .collect()
}

fn routes(image: &SimulationImage, links: &[Link]) -> Result<Vec<Route>, String> {
    if image.trim_config().is_some() {
        return Err("the viewer does not support switch.trim".to_owned());
    }
    if image.has_bbr() {
        return Err("the viewer does not support BBR".to_owned());
    }
    if image.has_sack() {
        return Err("the viewer does not support TCP SACK".to_owned());
    }
    if image.has_falcon() {
        return Err("the viewer does not support Falcon".to_owned());
    }
    if image.has_plb() {
        return Err("the viewer does not support PLB".to_owned());
    }
    if image.has_adaptive() {
        return Err("the viewer does not support Adaptive routing".to_owned());
    }
    if image.has_spray() {
        return Err("the viewer draws one route per flow and does not support Spray".to_owned());
    }
    let mut positions = vec![None; image.links.len()];
    for (i, link) in links.iter().enumerate() {
        positions[link.id as usize] = Some(index(i)?);
    }
    let hops = |path: &[LinkId]| {
        path.iter()
            .map(|id| {
                positions[id.0 as usize].ok_or_else(|| format!("missing packet egress {id:?}"))
            })
            .collect::<Result<_, _>>()
    };
    image
        .flows
        .iter()
        .map(|flow| {
            Ok(Route {
                flow: flow.id.0,
                source: index(flow.source.0)?,
                target: index(flow.target.0)?,
                priority: flow.priority,
                feedback_priority: flow.feedback_priority,
                forward: hops(&flow.route)?,
                reverse: hops(&flow.reverse_route)?,
            })
        })
        .collect()
}

fn stages(image: &SimulationImage) -> Vec<Stage> {
    let stream = |op| {
        image
            .stage_streams
            .binary_search_by_key(&op, |s| s.operation)
            .map_or(0, |i| image.stage_streams[i].stream)
    };
    let mut stages = Vec::new();
    for (generator, stage) in image
        .host_states
        .iter()
        .flat_map(|h| h.generators_with_stages())
    {
        let Some(stage) = stage else { continue };
        let flow = generator.flow.0;
        stages.push(match stage.role {
            StageRole::Collective(c) => {
                let (phase, channel, rank, step) = c.flow_position();
                Stage {
                    flow,
                    op: c.collective_id,
                    role: 0,
                    algorithm: c.algorithm as u8,
                    phase,
                    rank,
                    channel,
                    step,
                    stream: stream(StageOperation::Collective(c.collective_id)),
                }
            }
            StageRole::Compute(c) => Stage {
                flow,
                op: c.compute_id,
                role: 1,
                algorithm: 0,
                phase: 0,
                rank: c.rank,
                channel: 0,
                step: 0,
                stream: stream(c.consumption_of().map_or(
                    StageOperation::Compute(c.compute_id),
                    StageOperation::Collective,
                )),
            },
        });
    }
    stages.sort_unstable_by_key(|stage| stage.flow);
    stages
}

// Show both paths of one routed flow in detail. Aggregate the rest by
// direction between tiers, keeping hosts distinct from unclassified switches.
fn groups(dict: &Dict, focus_flow: Option<u64>) -> Result<Vec<Vec<u32>>, String> {
    // Cap an automatically selected dense Sample table at 8 KiB per ROUND.
    const MAX_DENSE_LINKS: usize = 256;
    if dict.links.len() <= MAX_DENSE_LINKS && focus_flow.is_none() {
        return Ok(Vec::new());
    }
    let mut detail = BTreeSet::new();
    if let Some(route) = dict
        .routes
        .iter()
        .find(|r| !r.forward.is_empty() && focus_flow.is_none_or(|id| r.flow == id))
    {
        detail.extend(route.forward.iter().chain(&route.reverse).copied());
    } else if let Some(flow) = focus_flow {
        return Err(format!("focus flow {flow} has no packet route"));
    }

    let tier = |hw: u32| {
        let h = &dict.hardware[hw as usize];
        (h.kind, h.tier)
    };
    let mut groups = Vec::new();
    let mut tiers = BTreeMap::new();
    for (i, link) in dict.links.iter().enumerate() {
        let i = index(i)?;
        if detail.contains(&i) {
            groups.push(vec![i]);
        } else {
            let key = (tier(dict.lps[link.sender as usize].hw), tier(link.to));
            tiers.entry(key).or_insert_with(Vec::new).push(i);
        }
    }
    groups.extend(tiers.into_values());
    groups.sort_unstable_by_key(|g| g[0]);
    Ok(groups)
}

// Read only the display fields from the same TOML that supplied the image.
// The executor has no placement state. Custom sites name both the router and
// its attached host, while generated topologies have separate ID namespaces.
pub(super) fn placement(config: &str, hardware: &[Hardware]) -> Result<Option<Placement>, String> {
    #[derive(serde::Deserialize)]
    struct Display {
        edges: Option<serde::de::IgnoredAny>,
        #[serde(default)]
        nodes: Vec<Node>,
    }
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Node {
        id: u64,
        kind: Option<String>,
        name: Option<String>,
        lat: Option<f64>,
        lon: Option<f64>,
        x: Option<f64>,
        y: Option<f64>,
        z: Option<f64>,
    }
    let source: Display =
        toml::from_str(config).map_err(|e| format!("invalid display metadata: {e}"))?;
    if source.nodes.is_empty() {
        return Ok(None);
    }
    let custom = source.edges.is_some();
    let mut entries = BTreeMap::new();
    let mut system = 0;
    for n in source.nodes {
        let kind = match (custom, n.kind.as_deref()) {
            (true, None) | (false, Some("switch")) => 1,
            (false, Some("host")) => 0,
            _ => return Err("expected a custom site id or a (kind, id) hardware key".into()),
        };
        let key = (kind, n.id);
        if hardware
            .binary_search_by_key(&key, |h| (h.kind, h.id))
            .is_err()
        {
            return Err(format!("unknown placement key {key:?}"));
        }
        if n.name.as_deref() == Some("") {
            return Err("empty placement name".into());
        }
        let point = PlacementNode {
            name: n.name.unwrap_or_default(),
            lat: n.lat,
            lon: n.lon,
            x: n.x,
            y: n.y,
            z: n.z,
        };
        let point_system = point.system().map_err(|e| e.to_string())?;
        if point_system != 0 {
            if system != 0 && point_system != system {
                return Err("cannot mix geo and xyz coordinates".into());
            }
            system = point_system;
        } else if point.name.is_empty() {
            return Err("expected a name or coordinates".into());
        }
        if entries.insert(key, point).is_some() {
            return Err(format!("duplicate placement key {key:?}"));
        }
    }
    let mut nodes = Vec::with_capacity(hardware.len());
    let mut located = 0;
    for hw in hardware {
        let key = (if custom { 1 } else { hw.kind }, hw.id);
        let mut point = entries.get(&key).cloned().unwrap_or_default();
        if point.name.is_empty() {
            let kind = if hw.kind == 0 { "host" } else { "switch" };
            point.name = format!("{kind}-{}", hw.id);
        }
        located += usize::from(point.lat.is_some() || point.x.is_some());
        nodes.push(point);
    }
    if located > 0 && located != nodes.len() {
        super::diagnostic(format_args!(
            "days-viz: coordinates supplied for {located}/{} hardware entries, omitting positions",
            nodes.len()
        ));
        system = 0;
        for node in &mut nodes {
            *node = PlacementNode {
                name: std::mem::take(&mut node.name),
                ..Default::default()
            };
        }
    }
    let block = Placement {
        version: 1,
        system,
        nodes,
    };
    block.checked_size(hardware).map_err(|e| e.to_string())?;
    Ok(Some(block))
}

pub fn dictionary(
    config: &str,
    image: &SimulationImage,
    backend: u8,
    end: u128,
    image_bytes: u64,
    image_fnv: u64,
    focus_flow: Option<u64>,
) -> Result<Dict, String> {
    let lookahead = match image.channels.iter().map(|c| c.min_delay_ns).min() {
        Some(0) => return Err("unsupported recording: zero-delay channel".into()),
        delay => delay.unwrap_or(0),
    };
    let (hardware, lps) = topology(config, image)?;
    let links = packet_links(image, &lps)?;
    let routes = routes(image, &links)?;
    let placement = placement(config, &hardware)?;
    let mut dict = Dict {
        image_bytes,
        image_fnv,
        stop: image.stop_time_ns,
        end,
        lookahead,
        time_unit: 1,
        size_unit: 1,
        rate_unit: 1,
        mode: 0,
        backend,
        k: 0,
        hardware,
        lps,
        links,
        routes,
        stages: stages(image),
        placement,
        groups: Vec::new(),
    };
    dict.groups = groups(&dict, focus_flow)?;
    dict.mode = u8::from(!dict.groups.is_empty());
    Ok(dict)
}

#[cfg(test)]
mod tests {
    use std::fs;

    use days::scenario::compile_config;

    use super::*;

    fn compile(text: &str) -> SimulationImage {
        let file = tempfile::NamedTempFile::new().unwrap();
        fs::write(file.path(), text).unwrap();
        compile_config(file.path()).unwrap()
    }

    #[test]
    fn host_slots_follow_sorted_topology_ids_even_when_switch_ids_overlap() {
        let text = include_str!("../../configs/ci/leanguard_wfq.toml")
            .replace("flow_id = 0\n", "")
            .replace("0, 1", "7, 3");
        let image = compile(&text);
        let dict = dictionary(&text, &image, 1, 0, 1, 0, None).unwrap();
        assert_eq!(
            dict.hardware
                .iter()
                .map(|h| (h.kind, h.id))
                .collect::<Vec<_>>(),
            [(0, 3), (0, 7), (1, 3), (1, 7)]
        );
        assert_eq!(dict.routes[0].source, 1);
        assert_eq!(dict.routes[0].target, 0);
        assert_eq!((dict.links[2].limit_unit, dict.links[2].limit), (1, 100));
        assert!(dictionary("", &image, 1, 0, 1, 0, None).is_err());
    }

    #[test]
    fn adaptive_routing_has_no_route_to_draw() {
        let text = include_str!("../../tests/sprayed_pair.toml");
        for (policy, name) in [
            ("policy = \"Adaptive\"", "Adaptive"),
            ("policy = \"Spray\"\nspray = \"permute\"", "Spray"),
        ] {
            let text = text.replace("policy = \"Spray\"\nspray = \"permute\"", policy);
            let image = compile(&text);
            let error = dictionary(&text, &image, 1, 0, 1, 0, None).err().unwrap();
            assert!(error.contains(name), "{error}");
        }
    }

    #[test]
    fn collective_stage_labels_round_trip_through_the_wire_dictionary() {
        use crate::viz::{
            Backend, Source,
            wire::{Body, Decoder},
        };
        for (path, expected) in [
            (
                "configs/collective_rendezvous.toml",
                vec![((0, 6), 36), ((0, 7), 36)],
            ),
            (
                "tests/fixtures/tree_witness.toml",
                vec![((5, 4), 20), ((5, 5), 20)],
            ),
            ("tests/fixtures/broadcast_witness.toml", vec![((10, 5), 8)]),
            (
                "tests/fixtures/nvls_witness.toml",
                vec![((11, 4), 12), ((11, 5), 12)],
            ),
            (
                "tests/fixtures/hierarchy_rail.toml",
                vec![((9, 0), 32), ((9, 1), 32)],
            ),
            (
                "tests/fixtures/recursive_witness.toml",
                vec![((6, 0), 24), ((6, 1), 24), ((7, 0), 24), ((8, 1), 24)],
            ),
        ] {
            let bytes = Source::Offline(Backend::Scalar)
                .record(path.as_ref(), Some(1), None, 1)
                .unwrap();
            let mut decoder = Decoder::default();
            let mut labels = BTreeMap::new();
            decoder
                .push(&bytes, |record| {
                    if let Body::Dict(d) = record.body {
                        for s in d.stages.iter().filter(|s| s.role == 0) {
                            *labels.entry((s.algorithm, s.phase)).or_default() += 1;
                        }
                    }
                })
                .unwrap();
            decoder.finish().unwrap();
            assert_eq!(labels.into_iter().collect::<Vec<(_, usize)>>(), expected);
        }
    }

    #[test]
    fn rail_notifies_have_stages_but_no_physical_link_rows() {
        let text = include_str!("../../configs/rail/rail_mini_roce.toml");
        let image = compile(text);
        let dict = dictionary(text, &image, 1, 0, 1, 0, None).unwrap();
        assert_eq!(dict.hardware.len(), 14);
        assert_eq!(
            (dict.hardware[2].has_server, dict.hardware[2].server),
            (1, 1)
        );
        assert_eq!((dict.hardware[8].tier, dict.hardware[12].tier), (1, 2));
        assert_eq!(dict.links.len(), 32);
        assert_eq!(dict.links.last().unwrap().id, 35);
        assert_eq!(
            (dict.links[8].limit_unit, dict.links[8].limit),
            (2, 33_554_432)
        );
        assert_eq!(dict.stages.len(), image.flows.len());
        assert!(
            dict.routes
                .iter()
                .any(|r| r.forward.is_empty() && r.reverse.is_empty())
        );
        let flow = dict.routes.iter().find(|r| !r.forward.is_empty()).unwrap();
        let grouped = dictionary(text, &image, 1, 0, 1, 0, Some(flow.flow)).unwrap();
        assert!(grouped.groups.len() < dict.links.len());
        for &hop in flow.forward.iter().chain(&flow.reverse) {
            assert!(grouped.groups.iter().any(|members| members == &[hop]));
        }
        assert!(dictionary(text, &image, 1, 0, 1, 0, Some(u64::MAX)).is_err());
    }

    #[test]
    fn streams_are_keyed_by_operation_and_role() {
        let text = include_str!("../../configs/roce/roce_compute_dag.toml")
            .replace("[[compute]]", "[[compute]]\nstream = 7")
            .replace("[[collective]]", "[[collective]]\nstream = 2");
        let image = compile(&text);
        let dict = dictionary(&text, &image, 1, 0, 1, 0, None).unwrap();
        assert_eq!(dict.stages.iter().filter(|s| s.role == 1).count(), 8);
        for stage in &dict.stages {
            let route = &dict.routes[stage.flow as usize];
            if stage.role == 1 {
                assert_eq!((stage.stream, stage.step), (7, 0));
                assert!(route.forward.is_empty() && route.reverse.is_empty());
            } else {
                assert_eq!(stage.stream, 2);
                assert_eq!((route.priority, route.feedback_priority), (3, 0));
            }
        }
    }

    #[test]
    fn large_projections_retain_one_path_and_cover_every_link_once() {
        let text = include_str!("../../configs/rail/rail_mini_roce.toml")
            .replace("gpus = 8", "gpus = 128");
        let image = compile(&text);
        let dict = dictionary(&text, &image, 1, 0, 1, 0, None).unwrap();
        // 128 host links and 64 × 2 uplinks in each direction. Four tier pairs
        // and at most four hops on each of the selected route's two paths.
        assert_eq!(dict.links.len(), 512);
        assert!((1..=12).contains(&dict.groups.len()));
        let flow = dict.routes.iter().find(|r| !r.forward.is_empty()).unwrap();
        for &hop in flow.forward.iter().chain(&flow.reverse) {
            assert!(dict.groups.iter().any(|members| members == &[hop]));
        }
        let mut members: Vec<_> = dict.groups.iter().flatten().copied().collect();
        members.sort_unstable();
        assert_eq!(members, (0..512).collect::<Vec<_>>());
    }
}
