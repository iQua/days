use super::*;

fn graph(n: usize, edges: &[(usize, usize)]) -> UnGraph<usize, ()> {
    let mut net = UnGraph::default();
    for v in 0..n {
        net.add_node(v);
    }
    for &(a, b) in edges {
        net.add_edge(NodeIndex::new(a), NodeIndex::new(b), ());
    }
    net
}

fn path(vertices: &[usize]) -> Vec<NodeIndex> {
    vertices.iter().copied().map(NodeIndex::new).collect()
}

#[test]
fn both_ties_are_shortest_but_wrong_endpoints_broken_hops_and_detours_fail() {
    let net = graph(5, &[(0, 1), (1, 3), (0, 2), (2, 3), (2, 4), (4, 3)]);
    let s = NodeIndex::new(0);
    let t = NodeIndex::new(3);
    for route in [[0, 1, 3], [0, 2, 3]] {
        let candidate = Some(path(&route));
        assert_eq!(
            publish_one(&net, &s, &t, candidate.clone(), 0, 0),
            Some(candidate)
        );
    }
    for route in [
        &[][..],
        &[0],
        &[0, 3],
        &[1, 3],
        &[0, 1],
        &[0, 5, 3],
        &[0, 2, 4, 3],
    ] {
        assert_eq!(publish_one(&net, &s, &t, Some(path(route)), 0, 0), None);
    }
    assert_eq!(publish_one(&net, &s, &t, None, 0, 0), None);
    assert_eq!(
        publish_one(&net, &s, &s, Some(path(&[0, 1, 0])), 0, 0),
        None
    );
}

#[test]
fn every_link_in_both_directions_and_both_endpoints_constrain_the_labels() {
    let net = graph(6, &[(0, 1), (2, 1), (2, 3), (3, 4)]);
    assert!(labels_ok(&net, 0, 4, 4, 1, &[0, 1, 2, 3, 4, 4]));
    assert!(labels_ok(&net, 0, 5, 1, 0, &[0, 0, 0, 0, 0, 1]));
    for labels in [
        &[0, 1, 2, 3, 4][..],
        &[1, 1, 2, 3, 4, 0],
        &[0, 1, 2, 3, 3, 0],
        &[0, 2, 2, 3, 4, 0],
        &[0, 1, 3, 3, 4, 0],
    ] {
        assert!(!labels_ok(&net, 0, 4, 4, 1, labels));
    }
    assert!(!labels_ok(&net, 0, 4, 1, 0, &[0, 0, 0, 0, 1, 1]));
    let s = NodeIndex::new(0);
    let t = NodeIndex::new(5);
    assert_eq!(publish_one(&net, &s, &t, None, 0, 0), Some(None));
}

#[test]
fn a_pod_hint_cannot_hide_a_cross_pod_shortcut() {
    let mut net = graph(20, &[(8, 0), (8, 16), (16, 10), (2, 10)]);
    let s = NodeIndex::new(0);
    let t = NodeIndex::new(2);
    let route = Some(path(&[0, 8, 16, 10, 2]));
    assert_eq!(
        publish_one(&net, &s, &t, route.clone(), 8, 2),
        Some(route.clone())
    );
    net.add_edge(s, NodeIndex::new(10), ());
    assert_eq!(publish_one(&net, &s, &t, route, 8, 2), None);
}

#[test]
fn a_batch_must_certify_each_submitted_position() {
    let net = graph(6, &[(0, 1), (1, 2), (3, 2), (3, 4)]);
    let a = NodeIndex::new(0);
    let b = NodeIndex::new(4);
    let requests = [(a, b), (b, a), (b, NodeIndex::new(5))];
    let mut routes = vec![
        Some(path(&[0, 1, 2, 3, 4])),
        Some(path(&[4, 3, 2, 1, 0])),
        None,
    ];
    assert_eq!(
        publish(&net, &requests, routes.clone(), 0, 0),
        Some(routes.clone())
    );
    routes.swap(0, 1);
    assert_eq!(publish(&net, &requests, routes.clone(), 0, 0), None);
    routes.swap(0, 1);
    routes.pop();
    assert_eq!(publish(&net, &requests, routes, 0, 0), None);
}
#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn shortest_witness() {
    use std::process::Command;

    use crate::scenario::{
        EcmpManifestPolicy, EcmpPhysicalEndpoint::*, EcmpTopologyParams,
        compile_config_with_witnesses,
    };
    use crate::topos::build::build_graph;
    use crate::topos::route::ShortestPath;

    let path = "tests/fixtures/shortest_chain.toml";
    let (net, _) = build_graph(path).unwrap();
    let (image, inputs) = compile_config_with_witnesses(path).unwrap();
    let run = days_executor::run_scalar(&image, None).unwrap();
    assert!(run.pending_events.is_empty());
    assert_eq!(run.summary.received_bytes, 42_000);
    assert_eq!(run.summary.dropped_packets, 0);
    let m = inputs.routing;
    assert_eq!(m.policy, EcmpManifestPolicy::ShortestPath);
    assert_eq!(m.topology, EcmpTopologyParams::Graph { switches: 7 });
    assert_eq!(m.flows.len(), image.flows.len());
    assert!(ShortestPath::fat_tree_params(&net).is_none());
    assert!(m.hosts.iter().all(|h| h.switch_id == h.host_id));

    // Exercise every graph read, including the neighbor lists the long route skips.
    assert_eq!(Network::node_count(&net), 7);
    assert_eq!(Network::edge_count(&net), 6);
    for a in 0usize..7 {
        assert_eq!(NodeIndex::new(a).id(), a);
        let adjacent = (0..7).filter(|&b| a.abs_diff(b) == 1).collect::<Vec<_>>();
        assert_eq!(Network::neighbors(&net, a), adjacent);
        for b in 0..7 {
            assert_eq!(net.linked(a, b), a.abs_diff(b) == 1);
        }
    }

    // Read the published image through the directed physical-link manifest.
    let switches = |links: &[days_executor::LinkId], s, t| {
        let mut current = Host(s);
        let mut vertices = Vec::new();
        for &id in links {
            let link = &m.links[id.0 as usize];
            assert_eq!(link.link_id, id);
            assert_eq!(link.source, current);
            current = link.target;
            if let Switch(v) = current {
                vertices.push(v as usize);
            }
        }
        assert_eq!(current, Host(t));
        vertices
    };

    let mut requests = Vec::new();
    let mut paths = Vec::new();
    let mut labels = Vec::new();
    for (flow, descriptor) in m.flows.iter().zip(&image.flows) {
        assert!(flow.routed);
        assert_eq!(flow.flow_id, descriptor.id.0);
        let (s, t) = (flow.source_host, flow.target_host);
        let route = switches(&descriptor.route, s, t);
        let reverse = switches(&descriptor.reverse_route, t, s);
        assert!(route.iter().eq(reverse.iter().rev()));
        let (a, b) = (NodeIndex::new(s as usize), NodeIndex::new(t as usize));
        let single = ShortestPath::try_compute_route_in(&net, a, b).unwrap();
        assert!(single.iter().map(Vertex::id).eq(route.iter().copied()));
        requests.push((a.id(), b.id()));
        // Replay the immutable proposal even where a batch reuses a certificate.
        labels.push(net.propose(a.id(), route.len() - 1, 1));
        paths.push(route);
    }

    let input = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(
        input.as_file(),
        &serde_json::json!({
            "size": net.node_count(),
            "links": (0..net.edge_count()).map(|i| net.edge(i)).collect::<Vec<_>>(),
            "requests": requests,
            "paths": paths,
            "labels": labels,
        }),
    )
    .unwrap();
    let result = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "CheckShortest.lean"])
        .arg(input.path())
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&result.stdout);
    assert!(
        result.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert!(stdout.contains("PASS 7 shortest paths"), "{stdout}");
    print!("{stdout}");
}

#[test]
fn repeated_results_require_equal_requests_and_every_vertex() {
    let a = NodeIndex::new(0);
    let b = NodeIndex::new(3);
    let requests = [(a, b), (a, b), (b, a)];
    let left = Some(path(&[0, 1, 3]));
    let mut routes = vec![left.clone(), left.clone(), left];
    assert!(!repeated(&requests, &routes, 0));
    assert!(repeated(&requests, &routes, 1));
    assert!(!repeated(&requests, &routes, 2));
    routes[1] = Some(path(&[0, 2, 3]));
    assert!(!repeated(&requests, &routes, 1));
    routes[1] = Some(path(&[0, 1]));
    assert!(!repeated(&requests, &routes, 1));
    routes[1] = None;
    assert!(!repeated(&requests, &routes, 1));
    routes[0] = None;
    assert!(repeated(&requests, &routes, 1));
}

#[test]
fn parallel_links_do_not_repeat_the_neighborhood_scan() {
    let net = graph(5, &[(1, 0), (0, 2), (0, 1), (0, 2), (2, 3), (3, 4)]);
    let s = NodeIndex::new(0);
    let t = NodeIndex::new(4);
    assert_eq!(Network::neighbors(&net, 0), vec![1, 2]);
    assert!(near(&net, s.id(), t.id(), 3));
    assert!(!near(&net, s.id(), 3, 3));
}
