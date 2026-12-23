use days::scenario::workload::{
    Algorithm, Collective, Operation, OperationKind, Transport, Workload,
};

pub const MINI: &str = "configs/serving/mini.toml";

/// The transport tables of an HPCC queue pair.
pub const HPCC: &str = r#"
[roce]
congestion_control = "hpcc"
retransmit_timeout_ns = 0
[hpcc]
base_rtt_ns = 10000
max_rate_bps = 400000000000
"#;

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
pacing_interval_ns = 180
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
