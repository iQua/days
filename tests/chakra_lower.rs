use std::collections::BTreeMap;

use days::scenario::workload::{
    Algorithm, Collective, Operation, OperationKind, Transport, Workload,
};
use days::topos::rail::{RailProfile, ServerLocality};
use days::workload::chakra::{Attribute, AttributeValue, Metadata, Node, Trace, lower};

const MTU: u64 = 9_000;

fn locality(gpus: u32, gpus_per_server: u32) -> ServerLocality {
    ServerLocality::new(RailProfile {
        gpus,
        gpus_per_server,
        nics_per_asw: 8,
        asws: gpus_per_server,
        psws: 2,
        nic_rate_bps: 400_000_000_000,
        uplink_rate_bps: 400_000_000_000,
        nvlink_rate_bps: 2_400_000_000_000,
        link_delay_ns: 500,
        nvlink_delay_ns: 25,
    })
}

fn transport() -> Transport {
    Transport {
        flow_type: "RoCE".into(),
        priority: 3,
        traffic: String::new(),
    }
}

fn node(id: u64, node_type: u64, after: &[u64]) -> Node {
    Node {
        id,
        name: format!("rank-local node {id}"),
        node_type,
        data_deps: after.to_vec(),
        ctrl_deps: Vec::new(),
        start_time_micros: 0,
        duration_micros: 0,
        attributes: Vec::new(),
    }
}

fn compute(id: u64, us: u64, after: &[u64]) -> Node {
    Node {
        duration_micros: us,
        ..node(id, 4, after)
    }
}

fn collective(id: u64, kind: i64, pg: u32, bytes: i64, after: &[u64]) -> Node {
    let attributes = [
        ("comm_type", AttributeValue::Int64(kind)),
        ("pg_name", AttributeValue::String(pg.to_string())),
        ("comm_size", AttributeValue::Int64(bytes)),
    ]
    .into_iter()
    .map(|(name, value)| Attribute {
        name: name.into(),
        value: Some(value),
    })
    .collect();
    Node {
        attributes,
        ..node(id, 7, after)
    }
}

fn trace(nodes: Vec<Node>) -> Trace {
    Trace {
        metadata: Metadata {
            version: String::new(),
            attributes: Vec::new(),
        },
        nodes,
    }
}

#[test]
fn rank_local_ids_and_comm_membership_do_not_identify_an_occurrence() {
    let traces = [0, 100].map(|base| {
        let mut anchor = compute(base + 2, 2, &[]);
        anchor.ctrl_deps.push(base + 3);
        trace(vec![
            collective(base + 1, 7, 2, 32_768, &[base + 2]),
            anchor,
            collective(base + 3, 2, 1, 8_192, &[base + 4]),
            compute(base + 4, 0, &[]),
        ])
    });
    let groups = BTreeMap::from([(1, vec![1, 0]), (2, vec![0, 1])]);
    let workload = lower(&traces, &groups, &locality(2, 1), MTU, transport()).unwrap();
    assert_eq!(workload.groups, vec![vec![0, 1]]);
    assert_eq!(workload.operations.len(), 4);
    assert_eq!(
        workload.operations[0].kind,
        OperationKind::Compute { duration_ns: 1 }
    );
    assert_eq!(
        workload.operations[2].kind,
        OperationKind::Compute { duration_ns: 2_000 }
    );
    for (index, algorithm, bytes, stream, ordinal) in [
        (1, Algorithm::AllGather, 16_384, 0, 0),
        (3, Algorithm::ReduceScatter, 32_768, 1, 1),
    ] {
        let op = &workload.operations[index];
        let OperationKind::Collective(collective) = &op.kind else {
            panic!("expected a collective")
        };
        assert_eq!(op.after, [index - 1]);
        assert_eq!(op.stream, stream);
        assert_eq!(collective.algorithm, algorithm);
        assert_eq!(collective.bytes, bytes);
        assert_eq!(collective.issue_ordinal, Some(ordinal));
        assert!(collective.channels.is_none() && collective.uniform_floor);
    }
}

#[test]
fn refuses_shared_compute_predecessor_across_communication_streams() {
    // The review input lists records backwards and uses independent rank-local IDs.
    let traces = [0, 100].map(|base| {
        trace(vec![
            collective(base + 3, 7, 2, 4_096, &[base]),
            compute(base + 2, 2, &[base + 1]),
            collective(base + 1, 2, 1, 8_192, &[base]),
            compute(base, 0, &[]),
        ])
    });
    let groups = BTreeMap::from([(1, vec![1, 0]), (2, vec![0, 1])]);
    let error = lower(&traces, &groups, &locality(2, 1), MTU, transport())
        .unwrap_err()
        .to_string();
    assert!(error.contains("UnsupportedChakraDependencies"), "{error}");
    assert!(
        error.contains("model and terminal collectives share a compute predecessor"),
        "{error}"
    );
    assert!(error.contains("rank 0 node 3"), "{error}");
}

#[test]
fn accepts_shared_compute_predecessor_when_queue_is_transitively_ordered() {
    let traces = [0, 100].map(|base| {
        trace(vec![
            collective(base + 4, 7, 2, 4_096, &[base, base + 3]),
            collective(base + 3, 7, 2, 4_096, &[base + 2]),
            compute(base + 2, 2, &[base + 1]),
            collective(base + 1, 2, 1, 8_192, &[base]),
            compute(base, 0, &[]),
        ])
    });
    let groups = BTreeMap::from([(1, vec![1, 0]), (2, vec![0, 1])]);
    let workload = lower(&traces, &groups, &locality(2, 1), MTU, transport()).unwrap();

    let operation = |stream, after: &[usize], kind| Operation {
        group: 0,
        after: after.to_vec(),
        stream,
        kind,
    };
    let communication = |algorithm, bytes, ordinal| {
        OperationKind::Collective(Collective {
            algorithm,
            bytes,
            transport: 0,
            channels: None,
            uniform_floor: true,
            seeded: None,
            issue_ordinal: Some(ordinal),
        })
    };
    assert_eq!(
        workload,
        Workload {
            groups: vec![vec![0, 1]],
            transports: vec![transport()],
            operations: vec![
                operation(0, &[], OperationKind::Compute { duration_ns: 1 }),
                operation(0, &[0], communication(Algorithm::AllGather, 16_384, 0)),
                operation(0, &[1], OperationKind::Compute { duration_ns: 2_000 }),
                operation(1, &[2], communication(Algorithm::ReduceScatter, 4_096, 1)),
                operation(
                    1,
                    &[0, 3],
                    communication(Algorithm::ReduceScatter, 4_096, 2)
                ),
            ],
        }
    );
}

#[test]
fn folds_server_local_operations_and_preserves_data_queue_anchors() {
    let traces = [0, 1, 2, 3].map(|rank| {
        let base = u64::from(rank) * 100;
        trace(vec![
            compute(base, 0, &[]),
            collective(base + 1, 0, 1 + rank / 2, 4_096, &[base]),
            compute(base + 2, 1, &[base + 1]),
            compute(base + 3, 2, &[base + 2]),
            compute(base + 4, 3, &[base + 3]),
            collective(base + 5, 7, 3 + rank % 2, 8_192, &[base + 2]),
            collective(base + 6, 7, 0, 8_192, &[base + 4, base + 5]),
            collective(base + 7, 2, 3 + rank % 2, 4_096, &[base + 3, base + 6]),
        ])
    });
    let groups = BTreeMap::from([
        (1, vec![0, 1]),
        (2, vec![2, 3]),
        (3, vec![0, 2]),
        (4, vec![1, 3]),
    ]);
    let locality = locality(4, 2);
    let workload = lower(&traces, &groups, &locality, MTU, transport()).unwrap();
    let local_delay = locality
        .single_server_collective_delay_ns(2, 1_024, 2, MTU)
        .unwrap();
    assert_eq!(workload.groups, [vec![0, 1, 2, 3], vec![0, 2], vec![1, 3]]);
    assert_eq!(
        workload.operations[0].kind,
        OperationKind::Compute {
            duration_ns: 1_001 + local_delay
        }
    );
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
            &[0],
            &[0],
            &[2, 3, 4],
            &[1, 5],
            &[1, 5]
        ]
    );
    assert!(workload.operations[3..].iter().all(|op| op.stream == 1));
}

#[test]
fn rejects_ambiguous_and_inconsistent_collectives() {
    let ambiguous = trace(vec![
        compute(0, 0, &[]),
        collective(1, 7, 0, 4_096, &[0]),
        collective(2, 7, 0, 4_096, &[0]),
    ]);
    assert!(
        lower(
            &[ambiguous.clone(), ambiguous],
            &BTreeMap::new(),
            &locality(2, 1),
            MTU,
            transport()
        )
        .unwrap_err()
        .to_string()
        .contains("AmbiguousChakraCollectiveOrder")
    );

    let mismatched = [4_096, 8_192]
        .map(|bytes| trace(vec![compute(0, 0, &[]), collective(1, 7, 0, bytes, &[0])]));
    assert!(
        lower(
            &mismatched,
            &BTreeMap::new(),
            &locality(2, 1),
            MTU,
            transport()
        )
        .unwrap_err()
        .to_string()
        .contains("ChakraCollectiveMismatch")
    );
}

#[test]
fn refuses_model_joins_and_unsupported_node_kinds() {
    let join = trace(vec![
        compute(0, 0, &[]),
        compute(1, 0, &[]),
        compute(2, 0, &[0, 1]),
    ]);
    assert!(
        lower(&[join], &BTreeMap::new(), &locality(1, 1), MTU, transport())
            .unwrap_err()
            .to_string()
            .contains("UnsupportedChakraDependencies")
    );
    for kind in [1, 2, 3, 5, 6] {
        assert!(
            lower(
                &[trace(vec![node(0, kind, &[])])],
                &BTreeMap::new(),
                &locality(1, 1),
                MTU,
                transport()
            )
            .unwrap_err()
            .to_string()
            .contains("UnsupportedChakraNode")
        );
    }
    for kind in [5, 9] {
        let trace = trace(vec![
            compute(0, 0, &[]),
            collective(1, kind, 0, 1_024, &[0]),
        ]);
        assert!(
            lower(
                &[trace],
                &BTreeMap::new(),
                &locality(1, 1),
                MTU,
                transport()
            )
            .unwrap_err()
            .to_string()
            .contains("UnsupportedChakraCollective")
        );
    }
}
