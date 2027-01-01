//! Validate topology dimensions, host counts and link bounds before running a scenario.

use std::path::Path;

use days::scenario::{CompileError, compile_config, compile_config_with_workload};
use days::topos::build::build_graph_with_profile_from_str;
use days::topos::route::RouteWorkers;
use days::workload::aicb;
use days_executor::FlowGeneratorKind;

/// Return the host count of the validated image so a silent resize is visible.
fn lower(topology: &str, target: u64) -> Result<usize, CompileError> {
    let file = tempfile::NamedTempFile::new().unwrap();
    let text = format!(
        r#"seed = 7
duration = 0.001
{topology}

[switch]
port_rate = 100_000_000_000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"

[[flow]]
flow_type = "TCP"
graph = [[0, {target}]]

[flow.traffic]
initial_delay = 0.0
size = 3000
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}

[flow.traffic.tcp]
cc_algorithm = "Reno"
"#
    );
    std::fs::write(file.path(), text).unwrap();
    compile_config(file.path()).map(|image| image.host_states.len())
}

#[test]
fn custom_edges_and_hosts_cannot_be_combined_with_generated_topology() {
    let topology = r#"
edges = [[0, 1]]
hosts = [0, 1]
[topology]
category = "FatTree"
[topology.fat_tree]
k = 4
"#;
    lower(topology, 1).expect_err("the two incompatible graph declarations must be refused");
}

#[test]
fn torus_parameters_must_not_truncate_before_validation() {
    let topology = r#"
[topology]
category = "Torus"
[topology.torus]
dim = 4294967297
n = 4294967299
"#;
    lower(topology, 1).expect_err("a dimension larger than three must be rejected");
}

#[test]
fn two_by_two_torus_lowers_all_four_hosts() {
    // network/topologies.mdx, "Torus", permits positive n in each of dimensions 1, 2 and 3.
    let topology = r#"
[topology]
category = "Torus"
[topology.torus]
dim = 2
n = 2
"#;
    assert_eq!(lower(topology, 3).expect("a 2x2 torus must lower"), 4);
}

#[test]
fn fat_tree_size_overflow_is_a_configuration_error() {
    let text = "[topology]\ncategory = \"FatTree\"\n[topology.fat_tree]\nk = 65536";
    assert!(build_graph_with_profile_from_str(text).is_err());
}

#[test]
fn torus_size_overflow_is_a_configuration_error() {
    let text = "[topology]\ncategory = \"Torus\"\n[topology.torus]\ndim = 2\nn = 65536";
    assert!(build_graph_with_profile_from_str(text).is_err());
}

#[test]
fn pfc_tiers_require_a_rail_even_without_switch_to_switch_traffic() {
    // Hosts 0 and 8 share edge switch 0. With host_links off no monitor is created.
    let topology = r#"
[topology]
category = "FatTree"
[topology.fat_tree]
k = 4
hosts_per_edge = 2

[link]
mode = "Pfc"
[link.pfc]
by_tier = [
    { tier = "asw", xoff = [60000,0,0,0,0,0,0,0], xon = [50000,0,0,0,0,0,0,0] },
    { tier = "psw", xoff = [50000,0,0,0,0,0,0,0], xon = [40000,0,0,0,0,0,0,0] },
]
buffer_capacity = [100000,0,0,0,0,0,0,0]
"#;
    lower(topology, 8).expect_err("link.pfc.by_tier is only valid on SpectrumX");
}

fn dense_fixture() -> &'static Path {
    Path::new(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/aicb/reduced-dense-simai.toml"
    ))
}

#[test]
fn oversized_pfc_headroom_returns_an_error_instead_of_panicking() {
    let path = dense_fixture();
    // The four-hop BDP still fits u64. A single 400 Gb/s uplink's headroom does not.
    let text = std::fs::read_to_string(path)
        .unwrap()
        .replace("link_delay_ns = 500", "link_delay_ns = 130000000000000000");
    assert!(aicb::prepare(path, &text).is_err());
}

fn dense_scenario(gpus_per_server: u32, nics_per_asw: u32) -> aicb::PreparedScenario {
    let path = dense_fixture();
    let text = std::fs::read_to_string(path)
        .unwrap()
        .replace(
            "gpus_per_server = 8",
            &format!("gpus_per_server = {gpus_per_server}"),
        )
        .replace(
            "nics_per_asw = 2",
            &format!("nics_per_asw = {nics_per_asw}"),
        );
    aicb::prepare(path, &text).unwrap()
}

#[test]
fn max_bdp_excludes_nvlink_when_each_server_has_one_gpu() {
    // SimAI common.h:953-972 takes a maximum over actual GPU pairs. All 32 GPUs
    // use one leaf. Two 100 Gb/s NIC links give RTT = 4*500 + 2*720 ns.
    let scenario = dense_scenario(1, 32);
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(file.path(), scenario.text).unwrap();
    let image =
        compile_config_with_workload(file.path(), &scenario.workload, RouteWorkers::serial())
            .unwrap();
    let window = image.host_states[0]
        .generators
        .iter()
        .find_map(|generator| match generator.kind {
            FlowGeneratorKind::Roce(qp) => Some(qp.window_bytes),
            _ => None,
        });
    assert_eq!(window, Some(43_000));
}

#[test]
fn max_bdp_excludes_the_spine_when_all_gpus_share_one_server() {
    // All GPU pairs cross two 2400 Gb/s NVLinks. RTT = 4*25 + 2*30 ns.
    assert_eq!(dense_scenario(32, 1).manifest.window_bytes, 48_000);
}
