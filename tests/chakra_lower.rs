use std::collections::BTreeMap;

use days::scenario::workload::{
    Algorithm, Collective, Operation, OperationKind, Transport, Workload,
};
use days::topos::rail::{NvlinkDelayModel, RailProfile, ServerLocality};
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
        nvlink_delay_model: NvlinkDelayModel::Port,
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

fn assert_unordered(error: &str, pairs: &[(u64, u64)]) {
    assert!(
        error.starts_with("UnsupportedChakraDependencies:"),
        "{error}"
    );
    assert!(
        pairs.iter().any(|&(a, b)| {
            error.contains(&format!(
                "rank 0 communication nodes {a} and {b} are unordered"
            )) || error.contains(&format!(
                "rank 0 communication nodes {b} and {a} are unordered"
            ))
        }),
        "{error}"
    );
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
    // List the records in reverse order and number each rank's operations independently.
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
    assert_unordered(&error, &[(1, 3)]);
}

#[test]
fn refuses_unordered_server_local_and_cross_server_collectives() {
    let traces = [0, 1, 2, 3].map(|rank| {
        let base = u64::from(rank) * 100;
        trace(vec![
            collective(base + 3, 7, 0, 4_096, &[base]),
            compute(base + 2, 2, &[base + 1]),
            collective(base + 1, 0, 1 + rank / 2, 4_096, &[base]),
            compute(base, 0, &[]),
        ])
    });
    let groups = BTreeMap::from([(1, vec![0, 1]), (2, vec![2, 3])]);
    let error = lower(&traces, &groups, &locality(4, 2), MTU, transport())
        .unwrap_err()
        .to_string();
    assert_unordered(&error, &[(1, 3)]);
}

fn assert_refuses_unordered_later_model_collective(c2_us: u64, extra_computes: u64, q0_bytes: i64) {
    // The delta-2 inputs vary C2 and Q0 so the unsequenced operations either
    // start together or start at different times and remain in flight together.
    let traces = [0, 100].map(|base| {
        let c2_end = if extra_computes == 0 {
            base + 3
        } else {
            base + 999 + extra_computes
        };
        let mut nodes = vec![
            collective(base + 7, 7, 2, 2_048, &[base, base + 6]),
            collective(base + 6, 7, 2, q0_bytes, &[base + 2]),
            compute(base + 5, 2, &[base + 4]),
            collective(base + 4, 2, 3, 4_096, &[c2_end]),
        ];
        let mut predecessor = base + 3;
        for id in base + 1000..base + 1000 + extra_computes {
            nodes.push(compute(id, 0, &[predecessor]));
            predecessor = id;
        }
        nodes.extend([
            compute(base + 3, c2_us, &[base + 2]),
            compute(base + 2, 2, &[base + 1]),
            collective(base + 1, 2, 1, 8_192, &[base]),
            compute(base, 0, &[]),
        ]);
        trace(nodes)
    });
    let groups = BTreeMap::from([(1, vec![1, 0]), (2, vec![0, 1]), (3, vec![1, 0])]);
    let error = lower(&traces, &groups, &locality(2, 1), MTU, transport())
        .unwrap_err()
        .to_string();
    // AG2 (4) is unordered with both Q0 (6) and Q1 (7).
    assert_unordered(&error, &[(4, 6), (4, 7)]);
}

#[test]
fn refuses_later_model_and_terminal_collectives_ready_on_same_tick() {
    assert_refuses_unordered_later_model_collective(2, 338, 4_096);
}

#[test]
fn refuses_later_model_and_terminal_collectives_with_overlapping_execution() {
    assert_refuses_unordered_later_model_collective(0, 0, 1_048_576);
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
            rendezvous: None,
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
fn preserves_ordered_terminal_queue_with_multiple_model_anchors() {
    let traces = [0, 100].map(|base| {
        trace(vec![
            collective(base + 7, 7, 2, 2_048, &[base, base + 6]),
            collective(base + 6, 7, 3, 3_072, &[base + 2, base + 5]),
            collective(base + 5, 7, 2, 4_096, &[base + 4]),
            compute(base + 4, 2, &[base + 3]),
            collective(base + 3, 2, 1, 4_096, &[base + 2]),
            compute(base + 2, 2, &[base + 1]),
            collective(base + 1, 2, 1, 8_192, &[base]),
            compute(base, 0, &[]),
        ])
    });
    let groups = BTreeMap::from([(1, vec![1, 0]), (2, vec![0, 1]), (3, vec![1, 0])]);
    let workload = lower(&traces, &groups, &locality(2, 1), MTU, transport()).unwrap();
    let schedule = workload
        .operations
        .iter()
        .map(|op| (op.stream, op.after.as_slice()))
        .collect::<Vec<_>>();
    assert_eq!(
        schedule,
        [
            (0, &[][..]),
            (0, &[0]),
            (0, &[1]),
            (0, &[2]),
            (0, &[3]),
            (1, &[4]),
            (1, &[2, 5]),
            (1, &[0, 6]),
        ]
    );
}

#[test]
fn preserves_model_anchor_through_multiple_serialized_terminal_collectives() {
    let traces = [0, 100].map(|base| {
        trace(vec![
            collective(base + 6, 7, 2, 3_072, &[base, base + 5]),
            collective(base + 5, 7, 3, 8_192, &[base, base + 4]),
            collective(base + 4, 7, 2, 4_096, &[base + 2]),
            compute(base + 2, 2, &[base + 1]),
            collective(base + 1, 2, 1, 8_192, &[base]),
            compute(base, 0, &[]),
        ])
    });
    let groups = BTreeMap::from([(1, vec![1, 0]), (2, vec![0, 1]), (3, vec![1, 0])]);
    let workload = lower(&traces, &groups, &locality(2, 1), MTU, transport()).unwrap();
    let schedule = workload
        .operations
        .iter()
        .map(|op| (op.stream, op.after.as_slice()))
        .collect::<Vec<_>>();
    assert_eq!(
        schedule,
        [
            (0, &[][..]),
            (0, &[0]),
            (0, &[1]),
            (1, &[2]),
            (1, &[0, 3]),
            (1, &[0, 4]),
        ]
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
fn folds_server_local_all_to_all_with_peer_port_concurrency() {
    let traces = [0_u64, 1, 2, 3].map(|rank| {
        let base = rank * 100;
        trace(vec![
            compute(base, 1, &[]),
            collective(base + 1, 6, 0, 32_768, &[base]),
            compute(base + 2, 2, &[base + 1]),
        ])
    });
    let locality = locality(4, 4);
    let workload = lower(&traces, &BTreeMap::new(), &locality, MTU, transport()).unwrap();
    // Four co-located ranks: 8,192 B per peer across n - 1 = 3 concurrent sends
    // -> 50 + ceil(24,576 / 300) + ceil(8,192 / 300) = 160 ns.
    let expected_a2a = locality
        .single_server_collective_delay_ns(1, 8_192, 3, MTU)
        .unwrap();
    assert_eq!(expected_a2a, 160);
    assert_eq!(workload.groups, [vec![0, 1, 2, 3]]);
    assert_eq!(workload.operations.len(), 1);
    assert_eq!(
        workload.operations[0].kind,
        OperationKind::Compute {
            duration_ns: 1_000 + expected_a2a + 2_000,
        }
    );
}

#[test]
fn folds_two_rank_local_all_to_all_and_four_rank_local_ring_controls() {
    let a2a_traces = [0_u64, 1].map(|rank| {
        let base = rank * 100;
        trace(vec![
            compute(base, 1, &[]),
            collective(base + 1, 6, 0, 16_384, &[base]),
            compute(base + 2, 2, &[base + 1]),
        ])
    });
    let loc2 = locality(2, 2);
    let workload2 = lower(&a2a_traces, &BTreeMap::new(), &loc2, MTU, transport()).unwrap();
    let expected_ep2 = loc2
        .single_server_collective_delay_ns(1, 8_192, 1, MTU)
        .unwrap();
    assert_eq!(expected_ep2, 106);
    assert_eq!(
        workload2.operations[0].kind,
        OperationKind::Compute {
            duration_ns: 1_000 + expected_ep2 + 2_000,
        }
    );

    let ring_traces = [0_u64, 1, 2, 3].map(|rank| {
        let base = rank * 100;
        trace(vec![
            compute(base, 1, &[]),
            collective(base + 1, 0, 0, 32_768, &[base]),
            compute(base + 2, 2, &[base + 1]),
        ])
    });
    let loc4 = locality(4, 4);
    let workload4 = lower(&ring_traces, &BTreeMap::new(), &loc4, MTU, transport()).unwrap();
    let expected_ring = loc4
        .single_server_collective_delay_ns(6, 2_048, 4, MTU)
        .unwrap();
    assert_eq!(expected_ring, 510);
    assert_eq!(
        workload4.operations[0].kind,
        OperationKind::Compute {
            duration_ns: 1_000 + expected_ring + 2_000,
        }
    );
}

fn mixed_local_groups() -> BTreeMap<u32, Vec<u64>> {
    BTreeMap::from([(1, vec![0, 1, 2]), (2, vec![3, 4, 5, 6, 7])])
}

fn mixed_local_all_to_all_inputs() -> (Vec<Trace>, BTreeMap<u32, Vec<u64>>) {
    let traces = (0_u64..8)
        .map(|rank| {
            let base = rank * 100;
            let pg = if rank < 3 { 1 } else { 2 };
            trace(vec![
                compute(base, 1, &[]),
                collective(base + 1, 6, pg, 5, &[base]),
                compute(base + 2, 2, &[base + 1]),
            ])
        })
        .collect();
    (traces, mixed_local_groups())
}

fn slow_single_server_locality() -> ServerLocality {
    ServerLocality::new(RailProfile {
        gpus: 8,
        gpus_per_server: 8,
        nics_per_asw: 8,
        asws: 8,
        psws: 2,
        nic_rate_bps: 400_000_000_000,
        uplink_rate_bps: 400_000_000_000,
        nvlink_rate_bps: 8_000_000_000,
        link_delay_ns: 500,
        nvlink_delay_ns: 25,
        nvlink_delay_model: NvlinkDelayModel::Port,
    })
}

fn assert_unequal_local_all_to_all_refusal(error: &str) {
    assert!(
        error.starts_with("UnsupportedChakraUnequalLocalAllToAll:"),
        "{error}"
    );
    assert!(
        error.contains("3 ranks")
            && error.contains("53 ns")
            && error.contains("5 ranks")
            && error.contains("55 ns"),
        "refusal must include both communicator sizes and delays: {error}"
    );
}

#[test]
fn folds_mixed_size_local_all_to_all_when_delays_match() {
    let (traces, groups) = mixed_local_all_to_all_inputs();
    let loc = locality(8, 8);
    assert_eq!(loc.nvlink_message_delay_ns(1, 2, MTU), Some(52));
    assert_eq!(loc.nvlink_message_delay_ns(1, 4, MTU), Some(52));

    let workload = lower(&traces, &groups, &loc, MTU, transport()).unwrap();
    assert_eq!(workload.groups, [vec![0, 1, 2, 3, 4, 5, 6, 7]]);
    assert_eq!(workload.operations.len(), 1);
    assert_eq!(
        workload.operations[0].kind,
        OperationKind::Compute { duration_ns: 3_052 }
    );
}

#[test]
fn refuses_mixed_size_local_all_to_all_when_delays_differ() {
    let (traces, groups) = mixed_local_all_to_all_inputs();
    let loc = slow_single_server_locality();
    assert_eq!(loc.nvlink_message_delay_ns(1, 2, MTU), Some(53));
    assert_eq!(loc.nvlink_message_delay_ns(1, 4, MTU), Some(55));

    let error = lower(&traces, &groups, &loc, MTU, transport())
        .unwrap_err()
        .to_string();
    assert_unequal_local_all_to_all_refusal(&error);
}

#[test]
fn refuses_root_unequal_local_all_to_all() {
    let loc = slow_single_server_locality();
    let groups = mixed_local_groups();
    let traces: Vec<_> = (0_u64..8)
        .map(|rank| {
            let base = rank * 100;
            let pg = if rank < 3 { 1 } else { 2 };
            trace(vec![
                collective(base, 6, pg, 5, &[]),
                compute(base + 1, 2, &[base]),
            ])
        })
        .collect();
    let error = lower(&traces, &groups, &loc, MTU, transport())
        .unwrap_err()
        .to_string();
    assert_unequal_local_all_to_all_refusal(&error);
}

#[test]
fn refuses_consecutive_unequal_local_all_to_all() {
    let loc = slow_single_server_locality();
    let groups = mixed_local_groups();
    let traces: Vec<_> = (0_u64..8)
        .map(|rank| {
            let base = rank * 100;
            let pg = if rank < 3 { 1 } else { 2 };
            trace(vec![
                compute(base, 1, &[]),
                collective(base + 1, 6, pg, 5, &[base]),
                collective(base + 2, 6, pg, 5, &[base + 1]),
                compute(base + 3, 2, &[base + 2]),
            ])
        })
        .collect();
    let error = lower(&traces, &groups, &loc, MTU, transport())
        .unwrap_err()
        .to_string();
    assert_unequal_local_all_to_all_refusal(&error);
}

#[test]
fn refuses_split_to_world_unequal_local_all_to_all() {
    let loc = slow_single_server_locality();
    let groups = mixed_local_groups();
    let traces: Vec<_> = (0_u64..8)
        .map(|rank| {
            let base = rank * 100;
            let pg = if rank < 3 { 1 } else { 2 };
            trace(vec![
                compute(base, 1, &[]),
                collective(base + 1, 6, pg, 5, &[base]),
                compute(base + 2, 1, &[base + 1]),
                collective(base + 3, 6, 0, 8, &[base + 2]),
                compute(base + 4, 2, &[base + 3]),
            ])
        })
        .collect();
    let error = lower(&traces, &groups, &loc, MTU, transport())
        .unwrap_err()
        .to_string();
    assert_unequal_local_all_to_all_refusal(&error);
}

#[test]
fn rejects_ambiguous_and_inconsistent_collectives() {
    let ambiguous = trace(vec![
        compute(0, 0, &[]),
        collective(1, 7, 0, 4_096, &[0]),
        collective(2, 7, 0, 4_096, &[0]),
    ]);
    let error = lower(
        &[ambiguous.clone(), ambiguous],
        &BTreeMap::new(),
        &locality(2, 1),
        MTU,
        transport(),
    )
    .unwrap_err()
    .to_string();
    assert_unordered(&error, &[(1, 2)]);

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
