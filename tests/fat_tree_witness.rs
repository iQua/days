//! Bind the Lean fat-tree ECMP proof to the topology and routes lowered from a fresh FatTree config.

use std::collections::BTreeMap;
use std::process::Command;

use days::scenario::{
    EcmpDcqcnInputs, EcmpFlowKeyInputs, EcmpManifestPolicy, EcmpPhysicalEndpoint,
    EcmpTerminationInputs, EcmpTopologyParams, EcmpTrafficKindInputs,
    compile_config_with_witnesses,
};
use days::topos::build::{PairingPolicy, build_graph_with_profile};
use days_executor::run_scalar;
use petgraph::visit::EdgeRef;
use serde_json::json;

const FIXTURE: &str = "tests/fixtures/fat_tree_witness.toml";

fn endpoint(e: EcmpPhysicalEndpoint) -> [u64; 2] {
    match e {
        EcmpPhysicalEndpoint::Host(id) => [0, id],
        EcmpPhysicalEndpoint::Switch(id) => [1, id],
    }
}

fn dcqcn(d: &EcmpDcqcnInputs) -> [u64; 14] {
    [
        d.initial_rate_bps,
        d.minimum_rate_bps,
        d.maximum_rate_bps,
        d.additive_rate_bps,
        d.hyper_rate_bps,
        d.g_q63,
        d.alpha_interval_ns,
        d.decrease_interval_ns,
        d.increase_interval_ns,
        u64::from(d.fast_recovery_steps),
        u64::from(d.clamp_target_rate),
        d.cnp_interval_ns,
        d.pacing_interval_ns,
        u64::from(d.cnp_priority),
    ]
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn fat_tree_routes() {
    let text = std::fs::read_to_string(FIXTURE).unwrap();
    let table: toml::Value = toml::from_str(&text).unwrap();
    let tree = &table["topology"]["fat_tree"];
    let k = tree["k"].as_integer().unwrap() as u64;
    let hosts_per_edge = tree["hosts_per_edge"].as_integer().unwrap() as u64;

    // The builder's graph, cables in build order, and its host attachments in builder order.
    let (graph, attachments, _) = build_graph_with_profile(FIXTURE).unwrap();
    let cables = graph
        .edge_references()
        .map(|e| [e.source().index() as u64, e.target().index() as u64])
        .collect::<Vec<_>>();
    let hosts = attachments
        .iter()
        .map(|a| [a.host_id as u64, a.switch_id as u64])
        .collect::<Vec<_>>();

    let (image, inputs) = compile_config_with_witnesses(FIXTURE).unwrap();
    let run = run_scalar(&image, None).unwrap();
    assert!(run.pending_events.is_empty());
    let m = inputs.routing;
    assert_eq!(m.policy, EcmpManifestPolicy::FatTreeEcmp);
    assert_eq!(m.topology, EcmpTopologyParams::FatTree { k });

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
    let mut flows = Vec::new();
    let mut traffic = Vec::new();
    let mut routes = Vec::new();
    for (index, (flow, descriptor)) in m.flows.iter().zip(&image.flows).enumerate() {
        assert_eq!(flow.flow_id, index as u64);
        assert_eq!(descriptor.id.0, index as u64);
        let mut row = vec![u64::from(flow.routed), flow.source_host, flow.target_host];
        match flow.key {
            EcmpFlowKeyInputs::NonRouted => row.push(0),
            EcmpFlowKeyInputs::Explicit {
                priority,
                duplicate_ordinal,
            } => row.extend([1, u64::from(priority), duplicate_ordinal]),
            EcmpFlowKeyInputs::SetMember {
                flow_count,
                priority,
                pairing,
                duplicate_ordinal,
                member_ordinal,
            } => row.extend([
                2,
                flow_count,
                u64::from(priority),
                match pairing {
                    PairingPolicy::Random => 0,
                    PairingPolicy::SwitchOffsetHalf => 1,
                    PairingPolicy::SameSwitchNext => 2,
                },
                duplicate_ordinal,
                member_ordinal,
            ]),
            EcmpFlowKeyInputs::CollectiveStage {
                flow_count,
                duplicate_ordinal,
                phase,
                channel,
                rank,
                step,
            } => row.extend([
                3,
                flow_count,
                duplicate_ordinal,
                u64::from(phase),
                u64::from(channel),
                u64::from(rank),
                u64::from(step),
            ]),
        }
        flows.push(row);
        let words = flow.traffic.map_or_else(Vec::new, |t| {
            let mut words = vec![t.initial_delay_ns, t.interval_ns, t.packet_size_bytes];
            match t.termination {
                EcmpTerminationInputs::Bytes(n) => words.extend([0, n]),
                EcmpTerminationInputs::DurationNs(n) => words.extend([1, n]),
            }
            match t.kind {
                EcmpTrafficKindInputs::Constant => words.push(0),
                EcmpTrafficKindInputs::TcpReno => words.push(1),
                EcmpTrafficKindInputs::TcpCubic => words.push(2),
                EcmpTrafficKindInputs::TcpDctcp => words.push(6),
                EcmpTrafficKindInputs::Dcqcn { dcqcn: d } => {
                    words.push(3);
                    words.extend(dcqcn(&d));
                }
                EcmpTrafficKindInputs::RoceDcqcn {
                    dcqcn: d,
                    retransmit_timeout_ns,
                    ack_every_packets,
                    nack_interval_ns,
                    duplicate_ack,
                    ack_size_bytes,
                    window_bytes,
                    variable_window,
                } => {
                    words.push(4);
                    words.extend(dcqcn(&d));
                    words.extend([
                        retransmit_timeout_ns,
                        ack_every_packets,
                        nack_interval_ns,
                        u64::from(duplicate_ack),
                        ack_size_bytes,
                        window_bytes,
                        u64::from(variable_window),
                    ]);
                }
                EcmpTrafficKindInputs::RoceLineRate {
                    feedback_priority,
                    retransmit_timeout_ns,
                    ack_every_packets,
                    nack_interval_ns,
                    duplicate_ack,
                    ack_size_bytes,
                    window_bytes,
                    variable_window,
                } => words.extend([
                    5,
                    u64::from(feedback_priority),
                    retransmit_timeout_ns,
                    ack_every_packets,
                    nack_interval_ns,
                    u64::from(duplicate_ack),
                    ack_size_bytes,
                    window_bytes,
                    u64::from(variable_window),
                ]),
                EcmpTrafficKindInputs::RoceSwift {
                    swift: s,
                    retransmit_timeout_ns,
                    ack_every_packets,
                    nack_interval_ns,
                    duplicate_ack,
                    ack_size_bytes,
                } => words.extend([
                    6,
                    s.base_target_ns,
                    s.hop_ns,
                    s.flow_scale_ns,
                    s.min_cwnd_q16,
                    s.max_cwnd_packets,
                    s.initial_cwnd_q16,
                    u64::from(s.ai_q16),
                    u64::from(s.beta_q16),
                    u64::from(s.max_cut_q16),
                    u64::from(s.ema_q16),
                    s.rx_packets,
                    s.rx_bytes,
                    s.rx_service_bps,
                    u64::from(s.rx_target),
                    u64::from(s.feedback_priority),
                    retransmit_timeout_ns,
                    ack_every_packets,
                    nack_interval_ns,
                    u64::from(duplicate_ack),
                    ack_size_bytes,
                ]),
                EcmpTrafficKindInputs::RoceHpcc {
                    base_rtt_ns,
                    target_ppm,
                    ai_bytes,
                    max_stage,
                    min_rate_bps,
                    max_rate_bps,
                    int_bytes_per_hop,
                    feedback_priority,
                    retransmit_timeout_ns,
                    ack_every_packets,
                    nack_interval_ns,
                    duplicate_ack,
                    ack_size_bytes,
                } => words.extend([
                    7,
                    base_rtt_ns,
                    u64::from(target_ppm),
                    ai_bytes,
                    u64::from(max_stage),
                    min_rate_bps.unwrap_or(0),
                    max_rate_bps.unwrap_or(0),
                    int_bytes_per_hop,
                    u64::from(feedback_priority),
                    retransmit_timeout_ns,
                    ack_every_packets,
                    nack_interval_ns,
                    u64::from(duplicate_ack),
                    ack_size_bytes,
                ]),
            }
            words
        });
        traffic.push(words);
        routes.push([route(&descriptor.route), route(&descriptor.reverse_route)]);
    }
    assert_eq!(flows.len(), image.flows.len());

    let input = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(
        input.as_file(),
        &json!({
            "config": [k, hosts_per_edge, m.seed],
            "nodes": graph.node_count(),
            "hosts": hosts,
            "cables": cables,
            "flows": flows,
            "traffic": traffic,
            "routes": routes,
        }),
    )
    .unwrap();
    if std::env::var_os("FAT_TREE_WITNESS_PRINT").is_some() {
        println!("{}", std::fs::read_to_string(input.path()).unwrap());
    }
    let check = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "CheckFatTree.lean"])
        .arg(input.path())
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&check.stdout);
    assert!(
        check.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&check.stderr)
    );
    assert!(stdout.contains("PASS 72 fat-tree flows"), "{stdout}");
    print!("{stdout}");
}
