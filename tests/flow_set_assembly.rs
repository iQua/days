//! Semantic ordering across explicit flows, flow sets and their shared RoCE key table.

use days::scenario::{
    EcmpFlowKeyInputs, EcmpTrafficKindInputs, LoweringWitnesses, compile_config_with_witnesses,
};
use days::topos::build::PairingPolicy;
use days_executor::SimulationImage;

fn lower(text: &str) -> (SimulationImage, LoweringWitnesses) {
    let file = tempfile::Builder::new().suffix(".toml").tempfile().unwrap();
    std::fs::write(file.path(), text).unwrap();
    compile_config_with_witnesses(file.path()).unwrap()
}

#[test]
fn tcp_modes_have_distinct_canonical_keys_and_matching_receivers() {
    let (prefix, flow) = include_str!("../configs/dctcp.toml")
        .split_once("[[flow]]")
        .unwrap();
    let dctcp = format!("[[flow]]{flow}");
    let reno = dctcp.replace("DCTCP", "Reno");
    let cubic = dctcp.replace("DCTCP", "CUBIC");
    let (image, witness) = lower(&format!("{prefix}{dctcp}{cubic}{reno}"));
    let traffic: Vec<_> = witness
        .routing
        .flows
        .iter()
        .map(|f| f.traffic.unwrap().kind)
        .collect();
    assert_eq!(
        traffic,
        [
            EcmpTrafficKindInputs::TcpReno,
            EcmpTrafficKindInputs::TcpCubic,
            EcmpTrafficKindInputs::TcpDctcp,
        ]
    );
    assert!(witness.routing.to_csv().contains("tcp_dctcp"));
    assert_eq!(
        image.flows.iter().map(|f| f.dctcp).collect::<Vec<_>>(),
        [false, false, true]
    );
    let sender = image
        .host_states
        .iter()
        .flat_map(|host| &host.generators)
        .find(|g| g.flow == image.flows[2].id)
        .unwrap();
    // SplitMix64 over the explicit 0 → 1 flow with the eight-byte TPC_DCTC tag.
    assert_eq!(sender.rng_state, 0x26a8_a16d_1ff0_8a75);
    assert_eq!(
        lower(&format!("{prefix}{reno}{cubic}{dctcp}\necn = true\n")),
        (image, witness)
    );
}

#[test]
fn canonical_order_resolves_roce_keys_before_assigning_duplicate_and_member_ids() {
    let base = include_str!("../configs/roce/roce_ring_lossy.toml");
    let (_, fields) = base.split_once("[collective.traffic]").unwrap();
    let traffic = format!(
        "[flow_set.traffic]{}",
        fields.replace("collective.", "flow_set.")
    );
    let random = format!("\n[[flow_set]]\nflow_type = \"RoCE\"\nflow_count = 2\n{traffic}");
    let first = random.replace(
        "retransmit_timeout_ns = 1000000",
        "retransmit_timeout_ns = 500000",
    );
    let empty = first
        .replace(
            "flow_count = 2",
            "flow_count = 0\npairing = \"SwitchOffsetHalf\"",
        )
        .replace("500000", "250000");
    let explicit = random
        .replace("flow_set", "flow")
        .replace("flow_count = 2", "graph = [[2, 1]]");
    let (common, _) = random.split_once("[flow_set.traffic.dcqcn]").unwrap();
    let line = format!(
        "{common}[flow_set.traffic.roce]\ncongestion_control = \"none\"\nretransmit_timeout_ns = 2000000\n"
    );

    let prefix = format!("{base}{explicit}{explicit}");
    let (image, witness) = lower(&format!("{prefix}{random}{empty}{first}{line}{random}"));
    let (reordered, other) = lower(&format!("{prefix}{line}{first}{random}{random}{empty}"));
    assert_eq!(witness, other);
    assert_eq!(image, reordered);
    // The empty structural declaration contributes a distinct, smaller queue-pair key.
    // It shifts ranks without consuming a draw or changing a flow's seed.
    let (without, remaining) = lower(&format!("{prefix}{line}{first}{random}{random}"));
    assert_eq!(witness, remaining);
    assert_eq!(image, without);

    let flows = witness.routing.flows;
    assert_eq!(flows.len(), 2 + 8 + 24);
    for (i, flow) in flows[..2].iter().enumerate() {
        assert_eq!(
            flow.key,
            EcmpFlowKeyInputs::Explicit {
                priority: 0,
                duplicate_ordinal: i as u64
            }
        );
    }
    for (i, flow) in flows[2..10].iter().enumerate() {
        assert_eq!(flow.flow_id, 2 + i as u64);
        assert_eq!(
            flow.key,
            EcmpFlowKeyInputs::SetMember {
                flow_count: 2,
                priority: 0,
                pairing: PairingPolicy::Random,
                duplicate_ordinal: u64::from(i >= 6),
                member_ordinal: i as u64 % 2,
            }
        );
        let kind = flow.traffic.unwrap().kind;
        let timeout = match kind {
            EcmpTrafficKindInputs::RoceLineRate {
                retransmit_timeout_ns,
                ..
            } if i < 2 => retransmit_timeout_ns,
            EcmpTrafficKindInputs::RoceDcqcn {
                retransmit_timeout_ns,
                ..
            } if i >= 2 => retransmit_timeout_ns,
            _ => panic!("unexpected queue-pair key {kind:?} for member {i}"),
        };
        assert_eq!(timeout, [2_000_000, 500_000, 1_000_000, 1_000_000][i / 2]);
    }
    assert!(
        flows[10..]
            .iter()
            .all(|f| matches!(f.key, EcmpFlowKeyInputs::CollectiveStage { .. }))
    );
}

#[test]
fn canonical_sampling_uses_sorted_sparse_ids_and_checks_empty_requests() {
    let scenario = r#"
seed = 484
duration = 0.001
edges = [[0,1],[1,2],[2,3],[3,4],[4,5],[5,6],[6,7],[7,8],[8,9]]
hosts = [7, 2, 9, 4]

[switch]
port_rate = 1000000000
capacity = 128
discipline = "FIFO"
drop = "TailDrop"

[link]
propagation_ns = 1000

[[flow_set]]
flow_type = "PacketDistribution"
flow_count = 9
pairing = "Random"

[flow_set.traffic]
initial_delay = 0.0
size = 6000
arr_dist = { type = "Uniform", low = 0.000002, high = 0.000002 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
"#;
    let sorted = scenario.replace("[7, 2, 9, 4]", "[2, 4, 7, 9]");
    assert_eq!(lower(scenario), lower(&sorted));
    let empty = scenario.replace("flow_count = 9", "flow_count = 0");
    let refused = |text: &str, expected: &str| {
        let file = tempfile::Builder::new().suffix(".toml").tempfile().unwrap();
        std::fs::write(file.path(), text).unwrap();
        let error = compile_config_with_witnesses(file.path())
            .unwrap_err()
            .to_string();
        assert!(error.contains(expected), "{error}");
    };
    refused(
        &empty.replace("[7, 2, 9, 4]", "[2]"),
        "flow sets require at least two",
    );
    refused(
        &empty.replace("Random", "SameSwitchNext"),
        "requires at least two hosts per attachment",
    );
    refused(
        &empty
            .replace("[7, 2, 9, 4]", "[2, 4, 7]")
            .replace("Random", "SwitchOffsetHalf"),
        "requires an even attachment-switch count",
    );
}
