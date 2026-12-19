//! Bind the Lean endpoint proof to a full-population shuffle from the fingerprint corpus.

use std::process::Command;

use days::scenario::{
    EcmpFlowKeyInputs, EcmpManifestPolicy, EcmpTerminationInputs, EcmpTopologyParams,
    EcmpTrafficInputs, EcmpTrafficKindInputs, compile_config_with_witnesses,
};
use days::topos::build::PairingPolicy;
use days_executor::run_scalar;
use serde_json::json;

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn cubic_endpoints() {
    let path = "configs/benchmarks/tcp/fattree_k4_tcp_cubic_f16_smoke.toml";
    // Empty structural declarations leave no member or random-draw marker in the manifest.
    let config: toml::Value = toml::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
    assert_eq!(config["flow_set"].as_array().unwrap().len(), 1);
    for extra in ["flow", "collective", "collective_set", "compute"] {
        assert!(config.get(extra).is_none(), "unexpected {extra} in witness");
    }
    let (image, inputs) = compile_config_with_witnesses(path).unwrap();
    let result = run_scalar(&image, None).unwrap();
    assert!(result.pending_events.is_empty());
    assert_eq!(result.summary.received_bytes, 16 * 23_360);
    assert_eq!(result.summary.dropped_packets, 0);

    let m = inputs.routing;
    assert_eq!(m.seed, 2404);
    assert_eq!(m.policy, EcmpManifestPolicy::ShortestPath);
    assert_eq!(m.topology, EcmpTopologyParams::Graph { switches: 20 });
    assert_eq!(m.empty_random_sets, 0);
    assert_eq!(m.hosts.len(), m.flows.len());
    assert_eq!(m.flows.len(), image.flows.len());
    for host in &m.hosts {
        assert_eq!(host.host_lp.0, host.host_id);
    }
    for (ordinal, (flow, descriptor)) in m.flows.iter().zip(&image.flows).enumerate() {
        assert!(flow.routed);
        assert_eq!(flow.flow_id, ordinal as u64);
        assert_eq!(flow.flow_id, descriptor.id.0);
        assert_eq!(flow.source_host, descriptor.source.0);
        assert_eq!(flow.target_host, descriptor.target.0);
        assert_eq!(
            flow.key,
            EcmpFlowKeyInputs::SetMember {
                flow_count: m.flows.len() as u64,
                priority: 0,
                pairing: PairingPolicy::Random,
                duplicate_ordinal: 0,
                member_ordinal: ordinal as u64,
            }
        );
        assert_eq!(
            flow.traffic,
            Some(EcmpTrafficInputs {
                initial_delay_ns: 0,
                interval_ns: 0,
                packet_size_bytes: 1460,
                termination: EcmpTerminationInputs::Bytes(23_360),
                kind: EcmpTrafficKindInputs::TcpCubic,
            })
        );
    }

    // Every host sends once. In member order the sources reveal the entire shuffle.
    let input = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(
        input.as_file(),
        &json!({
            "hosts": m.hosts.iter().map(|h| h.host_id).collect::<Vec<_>>(),
            "switches": m.hosts.iter().map(|h| h.switch_id).collect::<Vec<_>>(),
            "count": m.flows.len(),
            "order": m.flows.iter().map(|f| f.source_host).collect::<Vec<_>>(),
            "targets": m.flows.iter().map(|f| f.target_host).collect::<Vec<_>>(),
        }),
    )
    .unwrap();
    let result = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "CheckEndpoints.lean"])
        .arg(input.path())
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&result.stdout);
    assert!(
        result.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert!(stdout.contains("PASS 16 CUBIC endpoints"), "{stdout}");
    print!("{stdout}");
}
