//! Custom edge attributes and physical-node placement in Days AGO.
#[path = "support/image_fnv.rs"]
mod image_fnv;

use days::scenario::{CompileError, compile_config};
use days_executor::{
    LinkDescriptor, RemoteChannel, SimulationImage, run_scalar, run_scalar_rounds,
};

const GRAPH: &str = r#"
seed = 584
duration = 1
edges = [[2, 1], [0, 1]]
hosts = [2, 0]
[switch]
port_rate = 1000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"
[[flow]]
flow_type = "TCP"
graph = [[0, 2]]
[flow.traffic]
initial_delay = 0
size = 24000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1200, high = 1200 }
[flow.traffic.tcp]
cc_algorithm = "CUBIC"
[link]
propagation_ns = 4000000
"#;

const ATTRS: &str =
    "edge_attributes = [{propagation_ns=3000000}, {propagation_ns=2000000, rate_bps=100000000}]";
const NODES: &str = r#"nodes = [
    { id = 2, name = "Montréal", lat = 45.5, lon = -73.56 },
    { id = 1, lat = -90, lon = 180 },
]"#;

fn scenario(text: &str) -> tempfile::NamedTempFile {
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(file.path(), text).unwrap();
    file
}

fn lower(text: &str) -> Result<SimulationImage, CompileError> {
    compile_config(scenario(text).path())
}

#[test]
fn both_directions_and_safe_windows_use_the_edge_in_input_order() {
    let image = lower(&format!("{GRAPH}{ATTRS}")).unwrap();
    let flow = &image.flows[0];
    let access = (4_000_000, 1_000_000_000);
    let hops = [
        access,
        (2_000_000, 100_000_000),
        (3_000_000, 1_000_000_000),
        access,
    ];
    let attrs = |id: &days_executor::LinkId| {
        let link = image.links[id.0 as usize];
        (link.propagation_ns, link.rate_bps)
    };
    assert!(flow.route.iter().map(attrs).eq(hops));
    assert!(flow.reverse_route.iter().rev().map(attrs).eq(hops));
    for channel in &image.channels {
        let link = image.links[channel.link.0 as usize];
        let bytes = if flow.route.contains(&link.id) { 1 } else { 40 };
        assert_eq!(channel.min_delay_ns, link.delay_ns(bytes).unwrap());
    }
    let run = run_scalar_rounds(&image, None).unwrap();
    assert_eq!(run.result, run_scalar(&image, None).unwrap());
    assert_eq!(run.rounds[0].exclusive_horizon_ns, 2_000_080);
    assert!(
        run.rounds
            .iter()
            .all(|r| r.exclusive_horizon_ns - u128::from(r.frontier_ns) == 2_000_080)
    );
    let reversed = GRAPH.replace("[2, 1], [0, 1]", "[1, 2], [1, 0]");
    assert_eq!(image, lower(&format!("{reversed}{ATTRS}")).unwrap());
}

#[test]
fn uniform_edges_and_display_keep_the_original_image() {
    let original = lower(GRAPH).unwrap();
    let frozen = image_fnv::fingerprint(&original);
    // Updated for P21's `TcpCubic::w_est_scaled` field (+53 bytes in `{:#?}`).
    assert_eq!(
        (frozen.debug_bytes, frozen.debug_fnv1a64),
        (15_063, 0x595a5fc084099930)
    );
    let rows = "edge_attributes = [{propagation_ns=4000000}, {propagation_ns=4000000, rate_bps=1000000000}]";
    for text in [format!("{GRAPH}{rows}"), format!("{NODES}\n{GRAPH}")] {
        let new = lower(&text).unwrap();
        assert_eq!(
            image_fnv::fingerprint(&new),
            image_fnv::fingerprint(&original)
        );
        assert_eq!(new, original);
    }
}

#[test]
fn zero_propagation_is_valid_only_as_the_link_default() {
    for row in [
        "{propagation_ns=0}",
        "{propagation_ns=0, rate_bps=100000000}",
    ] {
        let rows = format!("[{{propagation_ns=3000000}}, {row}]");
        assert!(
            lower(&format!("{GRAPH}edge_attributes = {rows}")).is_err(),
            "{row}"
        );
    }

    let omitted = GRAPH.replace("propagation_ns = 4000000", "");
    let zero = GRAPH.replace("propagation_ns = 4000000", "propagation_ns = 0");
    for (attrs, expected) in [("", [0; 4]), (ATTRS, [0, 2_000_000, 3_000_000, 0])] {
        let image = lower(&format!("{omitted}{attrs}")).unwrap();
        assert_eq!(image, lower(&format!("{zero}{attrs}")).unwrap());
        let hops: Vec<_> = image.flows[0]
            .route
            .iter()
            .map(|link| image.links[link.0 as usize].propagation_ns)
            .collect();
        assert_eq!(hops, expected);
    }
}

#[test]
fn edge_attributes_require_a_table_for_every_edge() {
    for rows in [
        "[[3000000,1000000000], [2000000,100000000]]",
        "[{propagation_ns=3000000}, [2000000,100000000]]",
        "[[3000000,1000000000], [2000000,100000000,42]]",
        "[{propagation_ns=3000000}, [2000000,100000000,{rate_bps=-1}]]",
    ] {
        assert!(
            lower(&format!("{GRAPH}edge_attributes = {rows}")).is_err(),
            "{rows}"
        );
    }
}

#[test]
fn refuses_invalid_edge_attributes() {
    for rows in [
        "[]",
        "[{propagation_ns=5}]",
        "[{}, {}]",
        "[{propagation_ns=5}, {propagation_ns=1, rate_bps=0}]",
        "[{propagation_ns=5}, {propagation_ns=1, speed=2}]",
    ] {
        assert!(
            lower(&format!("{GRAPH}edge_attributes = {rows}")).is_err(),
            "{rows}"
        );
    }
    let torus = GRAPH.replace(
        "edges = [[2, 1], [0, 1]]\nhosts = [2, 0]",
        "[topology]\ncategory = \"Torus\"\n[topology.torus]\ndim = 1\nn = 3",
    );
    lower(&torus).unwrap();
    let rows = "[{propagation_ns=1}, {propagation_ns=2}, {propagation_ns=3}]";
    assert!(lower(&format!("{torus}edge_attributes = {rows}")).is_err());
}

#[test]
fn refuses_invalid_display_even_for_image_only_callers() {
    for row in [
        "id=0, lat=91, lon=0",
        "id=0, lat=0, lon=-181",
        "id=2, lat=nan, lon=3",
        "id=2, lat=0",
        "id=2, x=0, y=0",
        "id=2, x=0, y=inf, z=1",
        "id=2, lat=0, lon=0, x=0, y=0, z=0",
        "id=2, label='x'",
        "id=0, name='switch-2'",
        "id=2, name='host-0'",
        "id=0, name='one'}, {id=2, name='one'",
        "id=0, lat=90, lon=180}, {id=2, x=0, y=0, z=0",
        "id=3, name='missing'",
        "name='missing'",
        "host=0, id=0, name='both'",
        "id=2, name=''",
        r#"id=2, name="a\u0000b""#,
        "id=2, kind='host', name='ambiguous'",
        "id=2, name='one'}, {id=2, name='two'",
    ] {
        assert!(
            lower(&format!("nodes = [{{{row}}}]\n{GRAPH}")).is_err(),
            "{row}"
        );
    }
}

#[test]
#[cfg(target_pointer_width = "64")]
fn no_extra_image_or_per_link_storage() {
    assert_eq!(std::mem::size_of::<SimulationImage>(), 280);
    assert_eq!(std::mem::size_of::<LinkDescriptor>(), 40);
    assert_eq!(std::mem::size_of::<RemoteChannel>(), 40);
}

#[test]
fn recorder_gets_original_physical_ids_and_names() {
    use days::scenario::{
        Coordinates,
        PhysicalNodeKey::{Host, Switch},
        compile_config_with_display,
    };
    use days::topos::route::RouteWorkers;
    let input = scenario(&format!("{NODES}\n{GRAPH}"));
    let compiled = compile_config_with_display(
        input.path(),
        RouteWorkers::serial(),
        days_executor::Backend::Scalar,
    )
    .unwrap();
    assert_eq!(compiled.nodes.len(), 5);
    assert_eq!(compiled.nodes[&Switch(2)].name, "Montréal");
    assert_eq!(
        compiled.nodes[&Switch(2)].coordinates,
        Some(Coordinates::Geo {
            lat: 45.5,
            lon: -73.56
        })
    );
    assert_eq!(compiled.nodes[&Host(2)], compiled.nodes[&Switch(2)]);
    assert_eq!(compiled.nodes[&Switch(1)].name, "switch-1");
    assert_eq!(compiled.nodes[&Host(0)].name, "host-0");
    assert_eq!(compiled.nodes[&Host(0)].coordinates, None);
    assert_eq!(compiled.image.into_image(), lower(GRAPH).unwrap());

    let label = format!("{}a", "é".repeat(127));
    let xyz = format!("nodes = [{{ id=0, name='{label}', x=-1, y=2, z=3 }}]\n{GRAPH}");
    let input = scenario(&xyz);
    let compiled = compile_config_with_display(
        input.path(),
        RouteWorkers::serial(),
        days_executor::Backend::Scalar,
    )
    .unwrap();
    assert_eq!(compiled.nodes[&Host(0)].name, label);
    assert_eq!(
        compiled.nodes[&Host(0)].coordinates,
        Some(Coordinates::Xyz {
            x: -1.,
            y: 2.,
            z: 3.
        })
    );
    assert!(lower(&xyz.replace(&label, &"é".repeat(128))).is_err());
}

#[test]
fn generated_topologies_use_distinct_host_and_switch_ids() {
    let text = include_str!("../configs/p16/rail_mini_roce.toml");
    let rows = r#"nodes = [{kind="host", id=0, name="same"}, {kind="switch", id=0, name="same"}]"#;
    assert_eq!(
        lower(text).unwrap(),
        lower(&format!("{rows}\n{text}")).unwrap()
    );
}

#[test]
fn both_overlays_supply_every_name_and_wan_lookahead() {
    use days::scenario::compile_config_with_display;
    use days::topos::route::RouteWorkers;
    for (name, sites, edges, lookahead) in [
        ("abilene", 11, 14, 1_317_537),
        ("globe", 512, 1365, 1_256_079),
    ] {
        let compiled = compile_config_with_display(
            format!("configs/viz/{name}.toml"),
            RouteWorkers::serial(),
            days_executor::Backend::Scalar,
        )
        .unwrap();
        assert_eq!(compiled.nodes.len(), 2 * sites);
        assert!(
            compiled
                .nodes
                .values()
                .all(|n| !n.name.is_empty() && n.coordinates.is_some())
        );
        let image = compiled.image;
        assert_eq!(image.links.len(), 2 * (sites + edges));
        assert_eq!(
            image.channels.iter().map(|c| c.min_delay_ns).min(),
            Some(lookahead)
        );
    }
}

#[test]
fn ecn_uses_the_custom_egress_rate() {
    let text = format!("{GRAPH}{ATTRS}").replace(
        "[switch]",
        r#"[switch]
ecn_capacity_bytes = 100000
ecn_by_rate = [
    {rate_bps=1000000000, kmin_bytes=5000, kmax_bytes=5000, pmax=1},
]"#,
    );
    assert!(
        lower(&text)
            .unwrap_err()
            .to_string()
            .contains("100000000 b/s egress")
    );
    let both = text.replace(
        "ecn_by_rate = [",
        "ecn_by_rate = [\n    {rate_bps=100000000, kmin_bytes=500, kmax_bytes=500, pmax=1},",
    );
    let image = lower(&both).unwrap();
    for switch in &image.switch_states {
        let queue = &switch.queues[0];
        let link = image.links[queue.egress_link.unwrap().0 as usize];
        let days_executor::DropMarkPolicy::EcnRamp(ramp) = queue.drop_mark else {
            panic!("no ECN ramp")
        };
        assert_eq!(ramp.kmin_bytes, link.rate_bps / 200_000);
    }
}

// Full endpoint comparison for the two committed workloads. Run in release on Apple silicon.
#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
#[ignore = "release Scalar, CPU-16 and Metal overlay gate"]
fn overlay_summary_bytes_match_on_all_three_engines() {
    use days_executor::{CpuConfig, MetalConfig, run_cpu, run_metal};
    for name in ["abilene", "globe"] {
        let image = compile_config(format!("configs/viz/{name}.toml")).unwrap();
        let scalar = run_scalar(&image, None).unwrap();
        let cpu = run_cpu(
            &image,
            None,
            CpuConfig {
                workers: 16,
                ..Default::default()
            },
        )
        .unwrap();
        let metal = run_metal(
            &image,
            None,
            MetalConfig {
                capacity_caps: days::STOCK_CAPACITY_CAPS,
                ..Default::default()
            },
        )
        .unwrap();
        assert!(scalar.pending_events.is_empty());
        assert!(scalar.summary.dropped_packets > 0);
        let bytes = format!("{scalar:#?}");
        assert!(format!("{:#?}", cpu.result) == bytes, "{name} CPU");
        assert!(format!("{:#?}", metal.result) == bytes, "{name} Metal");
        assert_eq!(cpu.totals.rounds, metal.rounds);
        assert_eq!(cpu.totals.events, u128::from(metal.transitions));
        println!(
            "{name} rounds={} events={} summary_bytes={}",
            metal.rounds,
            metal.transitions,
            bytes.len()
        );
    }
}
