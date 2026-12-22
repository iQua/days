use std::collections::{BTreeMap, BTreeSet};

use super::super::{link, node, route_target};
use super::*;

fn physical_location(image: &SimulationImage, id: NodeId) -> PhysicalLocation {
    location(&image.nodes, &image.switch_states, id)
}

/// The rule as it was written before `check`. It fixes every message and the order of the errors.
fn reference(
    image: &SimulationImage,
    flow: &FlowDescriptor,
    route: &[LinkId],
    start: NodeId,
    terminal: NodeId,
    label: &str,
) -> Result<(), ValidationError> {
    for (step, link_id) in route.iter().enumerate() {
        if link(image, *link_id).is_none() {
            return Err(ValidationError::new(format!(
                "flow {:?} {label} step {step} references unknown link {link_id:?}",
                flow.id,
            )));
        }
    }

    let mut expected_source = start;
    let mut visited = BTreeSet::from([physical_location(image, start)]);
    for (step, link_id) in route.iter().enumerate() {
        let link = link(image, *link_id).expect("route links were resolved before validation");
        if link.source != expected_source {
            return Err(ValidationError::new(format!(
                "flow {:?} {label} step {step} link {:?} starts at {:?}, expected {:?}",
                flow.id, link.id, link.source, expected_source,
            )));
        }
        if step > 0 {
            let interior =
                node(image, link.source).expect("link validation established every route source");
            if interior.kind != NodeKind::Switch {
                return Err(ValidationError::new(format!(
                    "flow {:?} {label} step {step} uses interior {:?} node {:?}; only Switch nodes may forward",
                    flow.id, interior.kind, interior.id,
                )));
            }
        }
        let direct_target = route_target(image, route, step, terminal)
            .expect("flow route lookup established the next link");
        let physical_target = physical_location(image, link.target);
        if step + 1 < route.len() && physical_target != physical_location(image, direct_target) {
            return Err(ValidationError::new(format!(
                "flow {:?} {label} step {step} physical link {:?} reaches {:?}, but next egress LP {:?} belongs to a different physical node",
                flow.id, link.id, link.target, direct_target,
            )));
        }
        if step + 1 == route.len() && link.target != terminal {
            return Err(ValidationError::new(format!(
                "flow {:?} {label} ends at node {:?}, expected {:?}",
                flow.id, link.target, terminal,
            )));
        }
        if !visited.insert(physical_target) {
            return Err(ValidationError::new(format!(
                "flow {:?} {label} revisits physical node {:?} at step {step}",
                flow.id, link.target,
            )));
        }
        if step + 1 < route.len() {
            let interior = node(image, direct_target)
                .expect("link validation established the direct route target");
            if interior.kind != NodeKind::Switch {
                return Err(ValidationError::new(format!(
                    "flow {:?} {label} reaches interior {:?} node {:?} at step {step}; only Switch nodes may forward",
                    flow.id, interior.kind, interior.id,
                )));
            }
        }
        expected_source = direct_target;
    }
    Ok(())
}

/// Small random fabrics, with two ports per physical switch and links between arbitrary nodes. A
/// walk over them breaks every rule at some step.
#[test]
fn every_refusal_matches_the_reference() {
    let mut image = crate::cpu::target_interleaved_outbox_image();
    let host = image.nodes[0];
    let port = image.nodes[1];
    let switch = image.switch_states[0].clone();
    let link = image.links[0];
    let mut state = 20_261_222_u64;
    let mut below = |bound: u64| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state % bound
    };
    let mut outcomes = BTreeMap::<String, u32>::new();
    for _ in 0..200_000 {
        let hosts = 2 + below(2);
        let ports = 2 * (1 + below(4));
        image.nodes = (0..hosts + ports)
            .map(|id| {
                let mut node = if id < hosts { host } else { port };
                node.id = NodeId(id);
                node.state_slot = (if id < hosts { id } else { id - hosts }) as u32;
                node
            })
            .collect();
        image.switch_states = (0..ports)
            .map(|slot| {
                let mut state = switch.clone();
                state.physical_switch = slot / 2;
                state
            })
            .collect();
        // Most links continue a walk, so that long routes occur.
        let (start, terminal) = (NodeId(0), NodeId(1));
        let mut at = start;
        let length = 1 + below(6);
        image.links = (0..length + 2)
            .map(|id| {
                let mut link = link;
                link.id = LinkId(id);
                link.source = if below(12) == 0 {
                    NodeId(below(hosts + ports))
                } else {
                    at
                };
                link.target = if id + 1 == length && below(8) != 0 {
                    terminal
                } else if below(12) == 0 {
                    NodeId(below(hosts + ports))
                } else {
                    NodeId(hosts + below(ports))
                };
                // The other port of the switch that the link reaches may send on.
                at = match link.target.0.checked_sub(hosts) {
                    Some(port) => NodeId(hosts + (port ^ below(2))),
                    None => link.target,
                };
                link
            })
            .collect();
        let mut path = (0..length).map(LinkId).collect::<Vec<_>>();
        if below(20) == 0 {
            path[below(length) as usize] = LinkId(below(length + 5));
        }
        let flow = &image.flows[0];
        let expected = reference(&image, flow, &path, start, terminal, "route");
        let (links, nodes, switches) = (&image.links, &image.nodes, &image.switch_states);
        let actual = check(links, nodes, switches, &path, start, terminal)
            .map_err(|refusal| refusal.report(&image, flow, &path, start, terminal, "route"));
        let text =
            |result: Result<(), ValidationError>| result.err().map(|error| error.to_string());
        let (expected, actual) = (text(expected), text(actual));
        assert_eq!(actual, expected);
        let words = expected.unwrap_or_else(|| format!("accepted {length}"));
        let rule = words
            .split_whitespace()
            .filter(|word| word.chars().all(char::is_alphabetic));
        *outcomes
            .entry(rule.collect::<Vec<_>>().join(" "))
            .or_default() += 1;
    }
    // The reference has a seventh rule, a host as the source of a later link. It never applies:
    // the step before has refused that host.
    let refused = outcomes.keys().filter(|rule| *rule != "accepted").count();
    assert_eq!(refused, 6, "{outcomes:#?}");
}
