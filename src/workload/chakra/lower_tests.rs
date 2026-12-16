use super::*;
use crate::topos::rail::{NvlinkDelayModel, RailProfile};
use crate::workload::chakra::{Attribute, Metadata, decode_et};

fn collective(pg: u32, kind: i64, bytes: i64) -> Node {
    Node {
        node_type: 7,
        attributes: [
            ("comm_type", AttributeValue::Int64(kind)),
            ("comm_size", AttributeValue::Int64(bytes)),
            ("pg_name", AttributeValue::String(pg.to_string())),
        ]
        .map(|(name, value)| Attribute {
            name: name.into(),
            value: Some(value),
        })
        .into(),
        ..Node::default()
    }
}

fn compute() -> Node {
    Node {
        node_type: 4,
        ..Node::default()
    }
}

// Four single-GPU servers. Each pair of subgroups partitions the world.
fn compile(chain: impl Fn(u32) -> Vec<Node>) -> Result<Workload, ChakraError> {
    let traces = (0..4)
        .map(|rank| {
            let mut nodes = chain(rank);
            for (i, node) in nodes.iter_mut().enumerate() {
                node.id = i as u64;
                node.data_deps.extend(node.id.checked_sub(1));
            }
            Trace {
                nodes,
                metadata: Metadata::default(),
            }
        })
        .collect::<Vec<_>>();
    let groups = BTreeMap::from([
        (1, vec![0, 2]),
        (2, vec![1, 3]),
        (3, vec![0, 1]),
        (4, vec![2, 3]),
    ]);
    let locality = ServerLocality::new(RailProfile {
        gpus: 4,
        gpus_per_server: 1,
        nics_per_asw: 4,
        asws: 1,
        psws: 1,
        nic_rate_bps: 400_000_000_000,
        uplink_rate_bps: 400_000_000_000,
        nvlink_rate_bps: 2_400_000_000_000,
        link_delay_ns: 500,
        nvlink_delay_ns: 25,
        nvlink_delay_model: NvlinkDelayModel::Port,
    });
    lower(
        &traces,
        &groups,
        &locality,
        9_000,
        Transport {
            flow_type: "RoCE".into(),
            priority: 3,
            traffic: String::new(),
        },
    )
}

#[test]
fn model_chain_keeps_only_host_matched_predecessors_and_its_compute_anchor() {
    let workload = compile(|rank| {
        let a = 1 + rank % 2;
        let b = 3 + rank / 2;
        vec![
            collective(0, 0, 4096),
            compute(),
            collective(a, 0, 4096),
            collective(a, 0, 4096),
            collective(b, 0, 4096),
            collective(0, 0, 4096),
            compute(),
        ]
    })
    .unwrap();
    let after = workload
        .operations
        .iter()
        .map(|op| op.after.as_slice())
        .collect::<Vec<_>>();
    assert_eq!(
        after,
        [
            &[][..],
            &[0],
            &[1],
            &[1],
            &[1, 2],
            &[1, 3],
            &[1, 4, 5],
            &[1, 4, 5],
            &[1, 6, 7],
            &[8]
        ]
    );
}

#[test]
fn consecutive_collectives_without_a_compute_ancestor_are_unrepresentable() {
    let error =
        compile(|_| vec![collective(0, 0, 4096), collective(0, 0, 4096), compute()]).unwrap_err();
    assert_eq!(error.kind, DEPENDENCIES);
    assert!(error.message.contains("shared compute ancestor"));
}

#[test]
fn astra_matches_source_sizes_before_the_one_split_minimum() {
    let err = compile(|rank| vec![compute(), collective(0, 0, 1 + i64::from(rank))]).unwrap_err();
    assert_eq!(err.kind, MISMATCH);

    // AllGather takes the per-rank contribution. All other sizes are whole payloads.
    for (kind, size, expected) in [
        (0, 1, 4),
        (2, 1, 2),
        (6, 3, 4),
        (7, 1, 4),
        (7, i64::MAX, i64::MAX as u64),
    ] {
        let workload =
            compile(|rank| vec![compute(), collective(1 + rank % 2, kind, size)]).unwrap();
        for op in &workload.operations[1..] {
            let OperationKind::Collective(c) = &op.kind else {
                panic!()
            };
            assert_eq!(c.bytes, expected);
        }
    }
}

#[test]
fn collective_checks_placement_and_packed_or_unpacked_dimensions() {
    let check = |suffix: &[u8]| {
        let mut wire = vec![0, (suffix.len() + 2) as u8, 0x52, suffix.len() as u8];
        wire.extend_from_slice(suffix);
        let trace = decode_et(&wire)?;
        compile(|_| {
            let mut node = collective(0, 0, 4096);
            node.attributes
                .extend_from_slice(&trace.nodes[0].attributes);
            vec![compute(), node]
        })
    };
    for attr in [
        &b"\x0a\x09is_cpu_op\xd8\x01\x00"[..],
        b"\x0a\x0cinvolved_dim\xe2\x01\x03\x0a\x01\x01",
        b"\x0a\x0cinvolved_dim\xe2\x01\x02\x08\x01",
    ] {
        check(attr).unwrap();
    }
    for attr in [
        &b"\x0a\x09is_cpu_op\x48\x00"[..],
        b"\x0a\x0cinvolved_dim\xd8\x01\x01",
        b"\x0a\x0cinvolved_dim\xe2\x01\x00",
        b"\x0a\x0cinvolved_dim\xe2\x01\x02\x08\x00",
        // Repeated occurrences of the same protobuf message merge their values.
        b"\x0a\x0cinvolved_dim\xe2\x01\x02\x08\x00\xe2\x01\x03\x0a\x01\x01",
    ] {
        assert!(check(attr).is_err(), "accepted {attr:?}");
    }
    let malformed = b"\x0a\x0cinvolved_dim\xe2\x01\x03\x0a\x01\x80";
    assert_eq!(check(malformed).unwrap_err().kind, "InvalidChakraEt");
}

#[test]
fn dimension_lists_do_not_grow_unrelated_attributes() {
    assert!(size_of::<Attribute>() <= 48);
}

#[test]
fn zero_byte_all_reduce_replays_two_one_byte_steps_on_each_rank() {
    use std::fs;

    // An empty header, COMP, AllReduce with an explicit int64 zero, then COMP.
    let et = b"\x00\x02\x18\x04\
               \x24\x08\x01\x18\x07\x28\x00\
               \x52\x0d\x0a\x09comm_type\x48\x00\
               \x52\x0d\x0a\x09comm_size\x48\x00\
               \x06\x08\x02\x18\x04\x28\x01";
    let dir = tempfile::tempdir().unwrap();
    for rank in 0..2 {
        fs::write(dir.path().join(format!("rank.{rank}.et")), et).unwrap();
    }
    let conf = include_bytes!("../../../tests/fixtures/aicb/SimAI.conf");
    fs::write(dir.path().join("SimAI.conf"), conf).unwrap();
    let (topology, _) = include_str!("../../../tests/fixtures/aicb/gpt13b-simai.toml")
        .split_once("[workload.aicb]")
        .unwrap();
    let topology = topology
        .replace("gpus = 128", "gpus = 2")
        .replace("gpus_per_server = 8", "gpus_per_server = 1")
        .replace("nics_per_asw = 64", "nics_per_asw = 2")
        .replace("psws = 64", "psws = 1");
    let path = dir.path().join("case.toml");
    let digest = crate::utils::sha256::sha256_hex(conf);
    fs::write(
        &path,
        format!(
            "{topology}[workload.chakra]\net_prefix = 'rank'\n\
             simai_conf = 'SimAI.conf'\nsimai_conf_sha256 = '{digest}'\n"
        ),
    )
    .unwrap();
    let image = crate::scenario::compile_config(path).unwrap();
    let run = days_executor::run_scalar(&image, None).unwrap();
    assert_eq!(run.summary.received_bytes, 4);
}

#[test]
fn zero_is_matched_before_padding_non_all_gather_collectives() {
    let mismatch =
        compile(|rank| vec![compute(), collective(0, 0, i64::from(rank % 2))]).unwrap_err();
    assert_eq!(mismatch.kind, MISMATCH);
    assert!(mismatch.message.contains("disagrees in kind or bytes"));

    for kind in [0, 6, 7] {
        let result = compile(|_| vec![compute(), collective(0, kind, 0)]).unwrap();
        let OperationKind::Collective(c) = &result.operations[1].kind else {
            panic!("expected a collective");
        };
        assert_eq!(c.bytes, 4);
    }
}

#[test]
fn missing_negative_and_zero_all_gather_sizes_are_rejected() {
    let mut missing = collective(0, 0, 0);
    missing.attributes.retain(|attr| attr.name != "comm_size");
    for invalid in [missing, collective(0, 0, -1), collective(0, 2, 0)] {
        let err = compile(|_| vec![compute(), invalid.clone()]).unwrap_err();
        assert_eq!(err.kind, MISMATCH);
        assert!(err.message.contains("comm_size"));
    }
}
