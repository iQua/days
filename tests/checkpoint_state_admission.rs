//! Edited checkpoints must fail at admission on all backends. The neighboring
//! unmodified prefix must stay executable, including at a zero-event cut.
#[path = "../executor/tests/support/checkpoint_admission.rs"]
mod admission;

use admission::{checkpoint, reject, resume};
use days::scenario::compile_config;
use days_executor::{
    EventKind, FlowGeneratorKind, GeneratorStatus, PacketKind, PayloadId, SimulationImage,
};

#[test]
fn compute_deadline_allows_a_nonnegative_release_time() {
    let original = compile_config("configs/roce/roce_compute_dag.toml").unwrap();
    let mut early = original.clone();
    let event = &mut early.initial_events[0];
    assert_eq!(event.key.time_ns, 5000);
    event.key.time_ns -= 1;
    let owner = &mut early.host_states[early.nodes[event.target.0 as usize].state_slot as usize];
    owner
        .generators
        .iter_mut()
        .find(|g| {
            g.next_emission.status == GeneratorStatus::Scheduled
                && g.next_emission.payload == event.payload
        })
        .unwrap()
        .next_emission
        .departure_time_ns -= 1;
    reject(&early, "compute deadline precedes its duration");
    assert!(days_executor::run_scalar(&early, Some(5000)).is_err());
    resume(&original, Some(5001));
}

#[test]
fn a_resident_notification_has_exactly_one_lane_delay() {
    let fresh = compile_config("configs/rail/rail_mini_roce.toml").unwrap();
    let sent = checkpoint(fresh.clone(), 100);
    let packet = sent
        .initial_packets
        .iter()
        .find(|p| p.kind == PacketKind::StageNotify)
        .unwrap();
    let arrival = sent
        .initial_events
        .iter()
        .find(|e| e.payload == packet.id)
        .unwrap();
    assert_eq!(arrival.kind, EventKind::RemoteArrival);
    let deadline = arrival.key.time_ns;
    for time in [deadline - 1, deadline + 1] {
        let mut mistimed = sent.clone();
        mistimed
            .initial_events
            .iter_mut()
            .find(|e| e.payload == packet.id)
            .unwrap()
            .key
            .time_ns = time;
        mistimed.initial_events.sort_by_key(|event| event.key);
        reject(&mistimed, "notify arrival does not match its lane delay");
    }
    // Even with the original arrival intact, no second payload can deliver
    // this stage's bytes before the lane delay elapses.
    let mut extra = sent.clone();
    let source = arrival.key.origin_node;
    let host = &mut extra.host_states[extra.nodes[source.0 as usize].state_slot as usize];
    let mut duplicate = *packet;
    duplicate.id =
        PayloadId::from_node_sequence(source, extra.nodes.len() as u64, host.next_payload_seq)
            .unwrap();
    host.next_payload_seq += 1;
    let mut early = *arrival;
    early.payload = duplicate.id;
    early.key.time_ns = 100;
    early.key.origin_seq = host.next_origin_seq;
    host.next_origin_seq += 1;
    extra.initial_packets.push(duplicate);
    extra.initial_packets.sort_by_key(|p| p.id);
    extra.initial_events.push(early);
    extra.initial_events.sort_by_key(|e| e.key);
    reject(&extra, "StageNotify has no matching emission");
    let resumed = resume(&sent, Some(deadline + 1));
    assert!(!resumed.resident_packets.iter().any(|p| p.id == packet.id));
    resume(&checkpoint(fresh, deadline + 1), Some(deadline + 1));
}

#[test]
fn unissued_tokens_are_pristine_even_when_scheduled() {
    let fresh = compile_config("configs/dcqcn/dcqcn_single_flow.toml").unwrap();
    let mut marked = fresh.clone();
    assert_eq!(
        marked.host_states[0].generators[0].next_emission.status,
        GeneratorStatus::Scheduled
    );
    marked.initial_packets[0].ecn_marked = true;
    reject(&marked, "unissued pacing token is ECN-marked");
    resume(&fresh, Some(1));
}

#[test]
fn both_unreliable_endpoints_use_the_wire_cnp_size() {
    let fresh = compile_config("configs/dcqcn/dcqcn_single_flow.toml").unwrap();
    for (sender, receiver) in [(80, 64), (64, 80), (80, 80)] {
        let mut edited = fresh.clone();
        let FlowGeneratorKind::Dcqcn(ref mut dcqcn) = edited.host_states[0].generators[0].kind
        else {
            unreachable!()
        };
        dcqcn.cnp_size_bytes = sender;
        edited.host_states[1].dcqcn_receivers_slice_mut()[0].cnp_size_bytes = receiver;
        reject(&edited, "64-byte CNP");
    }
    resume(&fresh, None);
}

#[test]
fn extra_tick_cannot_share_an_armed_qp_pacing_token() {
    let fresh = compile_config("configs/host_priority/roce_ack_first.toml").unwrap();
    let mut edited = fresh.clone();
    let mut tick = edited.initial_events[0];
    let host = &mut edited.host_states[edited.nodes[tick.target.0 as usize].state_slot as usize];
    tick.key.origin_seq = host.next_origin_seq;
    host.next_origin_seq += 1;
    tick.key.time_ns += 1;
    edited.initial_events.push(tick);
    edited.initial_events.sort_by_key(|event| event.key);
    reject(&edited, "does not own one pending tick");
    // A sender without a tick keeps its token.
    let parked = checkpoint(fresh, 1_120_001);
    let FlowGeneratorKind::Roce(qp) = parked.host_states[0].generators[0].kind else {
        unreachable!()
    };
    assert!(!qp.pacer_armed);
    resume(&parked, Some(1_135_001));
}

#[test]
fn tcp_and_roce_keep_distinct_active_timeouts_on_one_host() {
    let file = tempfile::NamedTempFile::new().unwrap();
    let config = include_str!("../configs/host_pfc/host_pfc_multi_qp_tcp.toml").replace(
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

fn tcp_rearm_checkpoint() -> SimulationImage {
    // The first ACK at 57,280 ns rearms TCP without a new send. Its next deadline is then that
    // of the queue pair on the same host, which an ACK at 42,048 ns set.
    let file = tempfile::NamedTempFile::new().unwrap();
    let config = include_str!("../configs/host_pfc/host_pfc_multi_qp_tcp.toml")
        .replace("size = 400000", "size = 2000")
        .replace(
            "retransmit_timeout_ns = 0",
            "retransmit_timeout_ns = 1000015232",
        );
    std::fs::write(file.path(), config).unwrap();
    checkpoint(compile_config(file.path()).unwrap(), 7500)
}

fn check_tcp_rearm(live: SimulationImage) {
    let mut shared = live.clone();
    let host = &mut shared.host_states[2];
    let FlowGeneratorKind::Roce(qp) = host.generators[1].kind else {
        unreachable!()
    };
    let FlowGeneratorKind::Tcp(ref mut tcp) = host.generators[0].kind else {
        unreachable!()
    };
    assert_eq!(tcp.active_timer.unwrap().attempt, tcp.last_attempt);
    tcp.last_attempt = qp.pacing_timer_payload;
    reject(&shared, "TCP last attempt belongs to another flow");

    // Admit the intact checkpoint before and after each sender replaces or
    // cancels its timer, even when an unrelated imported timeout is pending.
    for end in [57_281, 60_001, 96_001] {
        let run = resume(&live, Some(end));
        if end == 57_281 {
            let FlowGeneratorKind::Tcp(tcp) = run.host_states[2].generators[0].kind else {
                unreachable!()
            };
            let FlowGeneratorKind::Roce(qp) = run.host_states[2].generators[1].kind else {
                unreachable!()
            };
            let timer = tcp.active_timer.unwrap();
            assert_eq!(timer.deadline_ns, qp.rto_deadline_ns);
            assert_ne!(timer.attempt, qp.pacing_timer_payload);
        }
    }
}

#[test]
fn tcp_rearm_cannot_take_a_queue_pairs_token() {
    check_tcp_rearm(tcp_rearm_checkpoint());
}

#[test]
fn tcp_rearm_with_imported_residue_cannot_take_a_queue_pairs_token() {
    let mut live = tcp_rearm_checkpoint();
    let host = &mut live.host_states[2];
    let FlowGeneratorKind::Tcp(tcp) = host.generators[0].kind else {
        unreachable!()
    };
    let mut residue = *live
        .initial_events
        .iter()
        .find(|e| e.kind == EventKind::RetransmissionTimeout && e.payload == tcp.last_attempt)
        .unwrap();
    residue.key.origin_seq = host.next_origin_seq;
    host.next_origin_seq += 1;
    residue.key.time_ns = 1_000_050_000;
    live.initial_events.push(residue);
    live.initial_events.sort_by_key(|e| e.key);
    check_tcp_rearm(live);
}

#[test]
fn tcp_rearm_requires_an_allocated_attempt() {
    let live = tcp_rearm_checkpoint();
    let mut edited = live.clone();
    let host = &mut edited.host_states[2];
    let FlowGeneratorKind::Tcp(ref mut tcp) = host.generators[0].kind else {
        unreachable!()
    };
    tcp.last_attempt = PayloadId::from_node_sequence(
        edited.nodes[2].id,
        edited.nodes.len() as u64,
        host.next_payload_seq,
    )
    .unwrap();
    reject(&edited, "TCP last attempt was not allocated");
    resume(&live, Some(40_281));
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
