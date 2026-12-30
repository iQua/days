use days::scenario::workload::{
    Algorithm, Collective, Operation, OperationKind, Transport, Workload,
};

pub const MINI: &str = "configs/serving/mini.toml";

pub fn transport() -> Transport {
    Transport {
        flow_type: "RoCE".into(),
        priority: 3,
        traffic: r#"
initial_delay = 0.0
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 9000, high = 9000 }
[dcqcn]
max_rate_gbps = 400.0
[roce]
retransmit_timeout_ns = 0
feedback_priority = 3
ack_size_bytes = 60
window_bytes = 236000
variable_window = true
"#
        .into(),
    }
}

pub fn kv(src: u64, dst: u64, bytes: u64, stream: u32) -> Workload {
    Workload {
        groups: vec![vec![src], vec![src, dst], vec![dst]],
        transports: vec![transport()],
        operations: vec![
            Operation {
                group: 0,
                after: vec![],
                stream: 0,
                kind: OperationKind::Compute { duration_ns: 100 },
            },
            Operation {
                group: 1,
                after: vec![0],
                stream,
                kind: OperationKind::Collective(Collective {
                    algorithm: Algorithm::SendRecv,
                    bytes,
                    transport: 0,
                    channels: None,
                    uniform_floor: false,
                    seeded: None,
                    issue_ordinal: Some(0),
                    rendezvous: None,
                }),
            },
            Operation {
                group: 2,
                after: vec![1],
                stream,
                kind: OperationKind::Compute { duration_ns: 1 },
            },
        ],
    }
}
