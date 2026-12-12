//! Edited checkpoints must fail at admission on all backends. The neighboring
//! unmodified prefix must stay executable, including at a zero-event cut.
#[path = "../executor/tests/support/l7_admission.rs"]
mod admission;

use admission::{checkpoint, reject, resume};
use days::scenario::compile_config;
use days_executor::{EventKind, FlowGeneratorKind, GeneratorStatus, PacketKind, SimulationImage};

#[test]
fn both_unreliable_endpoints_use_the_wire_cnp_size() {
    let fresh = compile_config("configs/p14/dcqcn_t26.toml").unwrap();
    for (sender, receiver) in [(80, 64), (64, 80), (80, 80)] {
        let mut edited = fresh.clone();
        let FlowGeneratorKind::Dcqcn(ref mut dcqcn) = edited.host_states[0].generators[0].kind
        else {
            unreachable!()
        };
        dcqcn.cnp_size_bytes = sender;
        edited.host_states[1].dcqcn_receivers[0].cnp_size_bytes = receiver;
        reject(&edited, "64-byte CNP");
    }
    resume(&fresh, None);
}

#[test]
fn tcp_and_roce_keep_distinct_active_timeouts_on_one_host() {
    let file = tempfile::NamedTempFile::new().unwrap();
    let config = include_str!("../configs/p15/hostpfc_multi_qp_tcp.toml").replace(
        "retransmit_timeout_ns = 0",
        "retransmit_timeout_ns = 1000000",
    );
    std::fs::write(file.path(), config).unwrap();
    let live = checkpoint(compile_config(file.path()).unwrap(), 7500);
    let mut shared = live.clone();
    let host = shared
        .host_states
        .iter_mut()
        .find(|host| {
            host.generators
                .iter()
                .any(|g| matches!(g.kind, FlowGeneratorKind::Tcp(_)))
        })
        .unwrap();
    let qp = host
        .generators
        .iter()
        .find_map(|g| match g.kind {
            FlowGeneratorKind::Roce(qp) if g.bytes_emitted > 0 => Some(qp),
            _ => None,
        })
        .unwrap();
    let tcp = host
        .generators
        .iter_mut()
        .find_map(|g| match &mut g.kind {
            FlowGeneratorKind::Tcp(tcp) => tcp.active_timer.as_mut(),
            _ => None,
        })
        .unwrap();
    shared
        .initial_events
        .retain(|e| e.kind != EventKind::RetransmissionTimeout || e.payload != tcp.attempt);
    tcp.attempt = qp.pacing_timer_payload;
    tcp.deadline_ns = qp.rto_deadline_ns;
    reject(&shared, "share an active timeout");
    resume(&live, Some(8001));
}

fn retransmitting_pair() -> SimulationImage {
    // Three 64 ns hops each way. RTO 200 makes duplicates outlive the first ACK.
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(
        file.path(),
        r#"
seed = 21
duration = 0.000002
edges = [[0, 1]]
hosts = [0, 1]
[switch]
port_rate = 8000000000
capacity = 100
discipline = "FIFO"
drop = "TailDrop"
ecn_capacity_bytes = 100000
ecn = { kmin_bytes = 1, kmax_bytes = 1, pmax = 1 }
[[flow]]
flow_type = "RoCE"
graph = [[0, 1]]
[flow.traffic]
initial_delay = 0.0
size = 64
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 64, high = 64 }
[flow.traffic.roce]
congestion_control = "none"
retransmit_timeout_ns = 200
"#,
    )
    .unwrap();
    compile_config(file.path()).unwrap()
}

#[test]
fn completed_pair_still_needs_feedback_for_a_late_marked_duplicate() {
    let original = retransmitting_pair();
    let finished = checkpoint(original, 385);
    assert_eq!(
        finished.host_states[0].generators[0].next_emission.status,
        GeneratorStatus::Finished
    );
    assert!(
        finished
            .initial_packets
            .iter()
            .any(|p| matches!(p.kind, PacketKind::RoceData(_)) && p.ecn_marked)
    );
    let mut missing = finished.clone();
    let link = missing.flows[0].reverse_route.last().unwrap();
    missing.channels.retain(|channel| channel.link != *link);
    reject(&missing, "no channel is declared");
    let drained = resume(&finished, None);
    assert!(drained.summary.feedback_packets > 0);
    assert!(drained.pending_events.is_empty());
}
