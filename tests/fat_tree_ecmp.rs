//! `FatTreeEcmp` lowering: which switch graphs qualify, and the order of its refusals.
//!
//! A graph that is not a k-ary fat tree is refused before any flow, even with none routed. On a
//! fat tree, the first routed flow in flow order with an endpoint off the edge layer names the
//! refusal. A host attached elsewhere that routes no flow is admitted.

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use days::scenario::compile_config;

fn scenario_path(body: &str, tag: &str) -> PathBuf {
    static FIXTURE_ID: AtomicU64 = AtomicU64::new(0);
    let path = std::env::temp_dir().join(format!(
        "days-fat-tree-ecmp-{tag}-{}-{}.toml",
        std::process::id(),
        FIXTURE_ID.fetch_add(1, Ordering::Relaxed)
    ));
    fs::write(&path, body).expect("scenario fixture should be writable");
    path
}

const SWITCH: &str = r#"
[switch]
port_rate = 100_000_000_000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"

[link]
propagation_ns = 500

[routing]
policy = "FatTreeEcmp"
"#;

fn flow(source: u64, target: u64) -> String {
    format!(
        r#"
[[flow]]
flow_type = "TCP"
graph = [[{source}, {target}]]

[flow.traffic]
initial_delay = 0.0
size = 3000
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}

[flow.traffic.tcp]
cc_algorithm = "Reno"
"#
    )
}

/// A custom graph with the k = 2 fat tree's cables: edge switches 0 and 1, aggregation switches
/// 2 and 3, core 4.
fn k2(hosts: &str, flows: &[(u64, u64)]) -> String {
    let mut body = format!(
        "seed = 5\nduration = 0.00001\nedges = [[0, 2], [1, 3], [2, 4], [3, 4]]\nhosts = {hosts}\n{SWITCH}"
    );
    for &(source, target) in flows {
        body += &flow(source, target);
    }
    body
}

const NOT_FAT_TREE: &str = "unsupported `routing.policy = \"FatTreeEcmp\"` on a topology that is \
                            not a canonical fat tree; equal-cost multipath selection is defined \
                            only for the FatTree profile";

#[test]
fn a_graph_that_is_not_a_fat_tree_is_refused_before_any_flow() {
    let torus = format!(
        "seed = 5\nduration = 0.00001\n\n[topology]\ncategory = \"Torus\"\n\n[topology.torus]\ndim = 2\nn = 4\n{SWITCH}"
    );
    for (tag, body) in [
        ("torus", torus.clone()),
        ("torus-flow", torus + &flow(0, 5)),
        // One extra cable: the k = 2 cables plus 0-1.
        (
            "extra",
            k2("[0, 1]", &[(0, 1)]).replace("[3, 4]]", "[3, 4], [0, 1]]"),
        ),
    ] {
        let error = compile_config(scenario_path(&body, tag))
            .expect_err("FatTreeEcmp off a fat tree must be refused");
        assert_eq!(error.to_string(), NOT_FAT_TREE, "{tag}");
    }
}

#[test]
fn the_first_routed_flow_off_the_edge_layer_names_the_refusal() {
    // Hosts 2 and 3 attach to aggregation switches. Flows sort by source, so 2 -> 0 comes first.
    let body = k2("[0, 1, 2, 3]", &[(3, 1), (0, 1), (2, 0)]);
    let error = compile_config(scenario_path(&body, "off-edge"))
        .expect_err("a routed endpoint off the edge layer must be refused");
    assert_eq!(
        error.to_string(),
        "unsupported unreachable flow 2 -> 0; no static topology route exists"
    );
}

#[test]
fn a_custom_fat_tree_routes_its_edge_flows_beside_a_host_off_the_edge_layer() {
    // Host 2 attaches to aggregation switch 2 and routes nothing.
    let image = compile_config(scenario_path(&k2("[0, 1, 2]", &[(0, 1)]), "custom"))
        .expect("a custom k = 2 fat tree must lower");
    let routed = image
        .flows
        .iter()
        .filter(|flow| !flow.route.is_empty())
        .collect::<Vec<_>>();
    assert_eq!(routed.len(), 1);
    // Cross-pod: host 0, edge 0, aggregation 2, core 4, aggregation 3, edge 1, host 1.
    assert_eq!(routed[0].route.len(), 6);
    assert_eq!(routed[0].reverse_route.len(), 6);
}

#[test]
fn fat_tree_builder_refusals_keep_their_messages_and_order() {
    use days::topos::build::build_graph_with_profile_from_str;
    let refusal = |k: u64, hosts: Option<u64>| {
        let hosts = hosts.map_or(String::new(), |h| format!("hosts_per_edge = {h}\n"));
        let text =
            format!("[topology]\ncategory = \"FatTree\"\n\n[topology.fat_tree]\nk = {k}\n{hosts}");
        build_graph_with_profile_from_str(&text)
            .err()
            .map(|error| error.to_string())
    };
    let invalid = |message: &str| Some(format!("Invalid topology configuration: {message}"));
    let overflow = |message: &str| Some(format!("Numeric overflow in calculation: {message}"));
    assert_eq!(
        refusal(1 << 32, None),
        overflow("FatTree k parameter overflow")
    );
    assert_eq!(
        refusal((1 << 32) + 1, None),
        overflow("FatTree k parameter overflow")
    );
    assert_eq!(refusal(65_537, None), invalid("k must be even"));
    assert_eq!(refusal(3, Some(0)), invalid("k must be even"));
    assert_eq!(refusal(0, None), invalid("k must be positive"));
    assert_eq!(
        refusal(4, Some(3)),
        invalid("hosts_per_edge must be in 1..=2 for k = 4, got 3")
    );
    assert_eq!(
        refusal(65_536, Some(0)),
        invalid("hosts_per_edge must be in 1..=32768 for k = 65536, got 0")
    );
    assert_eq!(refusal(65_536, None), overflow("FatTree layer size"));
    assert_eq!(refusal(60_000, None), overflow("FatTree switch count"));
    assert_eq!(refusal(2_048, None), overflow("FatTree edge count"));
    assert_eq!(refusal(4, Some(2)), None);
}
