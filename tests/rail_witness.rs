//! Bind the Lean SimAI ECMP proof to the routes lowered from a fresh rail config.

use std::collections::BTreeMap;
use std::process::Command;

use days::scenario::{
    EcmpManifestPolicy, EcmpPhysicalEndpoint, EcmpTopologyParams, compile_config_with_witnesses,
};
use days::topos::build::{TopologyProfile, build_graph_with_profile};
use days_executor::run_scalar;
use serde_json::json;

const FIXTURE: &str = "tests/fixtures/rail_witness.toml";

fn endpoint(e: EcmpPhysicalEndpoint) -> [u64; 2] {
    match e {
        EcmpPhysicalEndpoint::Host(id) => [0, id],
        EcmpPhysicalEndpoint::Switch(id) => [1, id],
    }
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn simai_routes() {
    let text = std::fs::read_to_string(FIXTURE).unwrap();
    let table: toml::Value = toml::from_str(&text).unwrap();
    let rail_config = &table["topology"]["spectrum_x"];
    let config = [
        "gpus",
        "gpus_per_server",
        "nics_per_asw",
        "psws",
        "nic_rate_bps",
        "uplink_rate_bps",
        "nvlink_rate_bps",
        "link_delay_ns",
        "nvlink_delay_ns",
    ]
    .map(|key| rail_config[key].as_integer().unwrap() as u64);

    let (_, _, profile) = build_graph_with_profile(FIXTURE).unwrap();
    let TopologyProfile::Rail(rail) = profile else {
        panic!("a rail fabric")
    };
    let (image, inputs) = compile_config_with_witnesses(FIXTURE).unwrap();
    let run = run_scalar(&image, None).unwrap();
    assert!(run.pending_events.is_empty());
    assert_eq!(run.summary.dropped_packets, 0);
    let m = inputs.routing;
    assert_eq!(m.policy, EcmpManifestPolicy::SimAiEcmp);
    assert_eq!(
        m.topology,
        EcmpTopologyParams::SpectrumX {
            gpus: rail.gpus,
            gpus_per_server: rail.gpus_per_server,
            nics_per_asw: rail.nics_per_asw,
            asws: rail.asws,
            psws: rail.psws,
        }
    );

    // Every directed physical link by its dense ID.
    let links = m
        .links
        .iter()
        .map(|link| (link.link_id, (endpoint(link.source), endpoint(link.target))))
        .collect::<BTreeMap<_, _>>();
    let route = |ids: &[days_executor::LinkId]| {
        ids.iter()
            .map(|id| {
                let ([a, b], [c, d]) = links[id];
                [a, b, c, d]
            })
            .collect::<Vec<_>>()
    };
    let mut cables = m
        .links
        .iter()
        .filter_map(|link| match (link.source, link.target) {
            (EcmpPhysicalEndpoint::Switch(a), EcmpPhysicalEndpoint::Switch(b)) if a < b => {
                Some([a, b])
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    cables.sort_unstable();
    let hosts = m
        .hosts
        .iter()
        .map(|h| [h.host_id, h.switch_id])
        .collect::<Vec<_>>();
    let mut flows = Vec::new();
    let mut routes = Vec::new();
    for (index, (flow, descriptor)) in m.flows.iter().zip(&image.flows).enumerate() {
        assert_eq!(flow.flow_id, index as u64);
        assert_eq!(descriptor.id.0, index as u64);
        flows.push([u64::from(flow.routed), flow.source_host, flow.target_host]);
        routes.push([route(&descriptor.route), route(&descriptor.reverse_route)]);
    }
    assert_eq!(flows.len(), image.flows.len());

    let input = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(
        input.as_file(),
        &json!({
            "config": config,
            "profile": [rail.gpus, rail.gpus_per_server, rail.nics_per_asw, rail.asws, rail.psws],
            "hosts": hosts,
            "cables": cables,
            "flows": flows,
            "routes": routes,
        }),
    )
    .unwrap();
    if std::env::var_os("RAIL_WITNESS_PRINT").is_some() {
        println!("{}", std::fs::read_to_string(input.path()).unwrap());
    }
    let check = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "CheckRail.lean"])
        .arg(input.path())
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&check.stdout);
    assert!(
        check.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&check.stderr)
    );
    assert!(stdout.contains("PASS 14 SimAI flows"), "{stdout}");
    print!("{stdout}");
}
