use super::*;
use crate::topos::rail::RailProfile;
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
