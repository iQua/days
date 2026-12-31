#![cfg(feature = "serving")]

mod serving_helpers;

use days::scenario::{
    compile_config_with_workload,
    workload::{Operation, OperationKind, Workload},
};
use days::serving::graft::{Graft, Instance};
use days::topos::route::RouteWorkers;
use days_executor::{
    Backend, FlowGeneratorKind, GeneratorStatus, PacketKind, PayloadId, SimulationImage, StageRole,
    run_scalar, validate,
};
use serving_helpers::{MINI, kv};

fn advance(run: &mut Graft) {
    run.advance(|image, stop| run_scalar(image, Some(stop)).map_err(|e| e.to_string()))
        .unwrap();
    validate(run.image(), Backend::Scalar).unwrap();
}

fn compute(duration_ns: u64) -> Workload {
    Workload {
        groups: vec![vec![0]],
        operations: vec![Operation {
            group: 0,
            stream: 0,
            after: vec![],
            kind: OperationKind::Compute { duration_ns },
        }],
        ..Default::default()
    }
}

fn timer(image: &SimulationImage, id: u64) -> (GeneratorStatus, u64) {
    let (g, _) = image.host_states[0]
        .generators_with_stages()
        .find(|(_, s)| matches!(s.map(|s|s.role), Some(StageRole::Compute(c)) if c.compute_id==id))
        .unwrap();
    (g.next_emission.status, g.next_emission.departure_time_ns)
}

#[test]
fn before_rewrites_matches_the_workload_compiler() {
    let run = Graft::new(MINI, None, &[], 9000, 1000).unwrap();
    let w = kv(0, 4, 9040, 1);
    let lowered = run.lower_fragment(&w).unwrap();
    let mut reference = compile_config_with_workload(MINI, &w, RouteWorkers::serial()).unwrap();
    // Put the standalone workload under the same control prefix and decision 812.
    let base = run.image();
    let fabric = reference
        .channels
        .iter()
        .take_while(|ch| reference.links[ch.link.0 as usize].source == ch.source)
        .map(|ch| {
            days_executor::RemoteChannel::for_packet_link_to(
                reference.links[ch.link.0 as usize],
                ch.target,
                1,
            )
            .unwrap()
        })
        .collect::<Vec<_>>();
    assert!(!fabric.is_empty());
    reference.channels = base.channels.clone();
    reference.channels.extend(fabric);
    reference.switch_states.clone_from(&base.switch_states);
    for (h, b) in reference.host_states.iter_mut().zip(&base.host_states) {
        h.pfc.clone_from(&b.pfc);
    }
    assert_eq!(lowered, reference);
    let groups = &[Instance {
        ranks: vec![0, 1],
        min_ep_message_bytes: 1,
    }];
    let w = kv(0, 1, 18000, 1);
    let declared = Graft::new(MINI, Some(&w), groups, 9000, 1000).unwrap();
    let run = Graft::new(MINI, None, groups, 9000, 1000).unwrap();
    assert_eq!(&run.lower_fragment(&w).unwrap(), declared.image());
}

#[test]
fn stops_are_exclusive_and_deadlines_are_unrounded() {
    assert!(Graft::new(MINI, None, &[], 9000, 0).is_err());
    let mut run = Graft::new(MINI, None, &[], 9000, 3000).unwrap();
    advance(&mut run);
    assert_eq!(run.next_stop_ns(), Some(6000));
    assert!(run.graft(2999, &compute(1)).is_err());
    for (start, duration) in [
        (3247, 499),
        (3900, 2100),
        (49999, 1),
        (49999, 2),
        (50001, 5),
    ] {
        let fragment = run.graft(start, &compute(duration)).unwrap();
        let id = fragment.compute_id(0).unwrap();
        validate(run.image(), Backend::Scalar).unwrap();
        let status = if start + duration > 50_000 {
            GeneratorStatus::Stopped
        } else {
            GeneratorStatus::Scheduled
        };
        assert_eq!(timer(run.image(), id), (status, start + duration));
    }
    assert_eq!(run.image().initial_packets.len(), 3);
    assert_eq!(run.image().initial_events.len(), 3);
    assert_eq!(run.image().host_states[0].next_payload_seq, 3);
    assert_eq!(run.image().host_states[0].next_origin_seq, 3);
    advance(&mut run);
    assert_eq!(timer(run.image(), 0), (GeneratorStatus::Finished, 3746));
    assert_eq!(timer(run.image(), 1), (GeneratorStatus::Scheduled, 6000));
    advance(&mut run);
    assert_eq!(timer(run.image(), 1), (GeneratorStatus::Finished, 6000));
    while let Some(t) = run.next_stop_ns() {
        assert!(t % 3000 == 0 || t == 50000);
        advance(&mut run);
    }
    assert_eq!(timer(run.image(), 2), (GeneratorStatus::Scheduled, 50000));
}

#[test]
fn live_cursors_cover_blocked_roce_tokens_and_reordered_roots() {
    let mut run = Graft::new(MINI, Some(&kv(0, 4, 180000, 1)), &[], 9000, 1000).unwrap();
    advance(&mut run);
    let before = run.image().clone();
    assert!(!before.initial_events.is_empty());
    let host = &before.host_states[0];
    assert!(host.next_payload_seq > 2);
    let added = run.graft(1234, &kv(0, 4, 9040, 2)).unwrap();
    let image = run.image();
    validate(image, Backend::Scalar).unwrap();
    let h = &image.host_states[0];
    assert_eq!(h.next_payload_seq, host.next_payload_seq + 2);
    assert_eq!(h.next_origin_seq, host.next_origin_seq + 1);
    assert_eq!(&h.generators[..host.generators.len()], &host.generators);
    let pair = &h.generators[host.generators.len()];
    let FlowGeneratorKind::Roce(roce) = pair.kind else {
        panic!()
    };
    let token = PayloadId::from_node_sequence(
        image.flows[added.flows.start].source,
        image.nodes.len() as u64,
        host.next_payload_seq,
    )
    .unwrap();
    assert_eq!(roce.pacing_timer_payload, token);
    assert_eq!(pair.next_emission.payload, token);
    assert!(
        image
            .initial_packets
            .iter()
            .any(|p| p.id == token && p.kind == PacketKind::RocePacingTimer)
    );
    assert!(
        image
            .initial_events
            .iter()
            .any(|e| e.key.time_ns == 1334 && e.key.origin_seq == host.next_origin_seq)
    );
    assert!(
        before
            .initial_packets
            .iter()
            .all(|p| image.initial_packets.contains(p))
    );
    assert!(
        before
            .initial_events
            .iter()
            .all(|e| image.initial_events.contains(e))
    );
    assert_eq!(image.switch_states, before.switch_states);
    assert_eq!(added.compute_id(0), Some(2));
    assert_eq!(added.compute_id(2), Some(3));
    advance(&mut run);
    assert_eq!(timer(run.image(), 2), (GeneratorStatus::Finished, 1334));
}

#[test]
fn repeated_transfers_pay_for_each_channel_once() {
    let mut run = Graft::new(MINI, None, &[], 9000, 1000).unwrap();
    let controls = run.image().channels.len();
    for stream in 1..=64 {
        run.graft(1000, &kv(0, 4, 9040, stream)).unwrap();
    }
    let image = run.image();
    validate(image, Backend::Scalar).unwrap();
    // Per direction there are two PSWs and at most four hops per path.
    assert!(image.channels.len() <= controls + 16);
    assert_eq!(image.initial_events.len(), 64);
    assert_eq!(image.initial_packets.len(), 128);
    assert_eq!(image.stage_streams.len(), 128);
    assert_eq!(image.flows.len(), 192);
}

#[test]
fn ecmp_ordinals_include_training_but_never_previews_or_refusals() {
    // One compilation supplies the reference route at every successive per-pair port.
    let mut series = kv(0, 4, 9040, 1);
    series.operations.clear();
    for ordinal in 0..8 {
        let mut w = kv(0, 4, 9040, ordinal + 1);
        for op in &mut w.operations {
            op.stream = ordinal + 1;
            for after in &mut op.after {
                *after += series.operations.len();
            }
            if let OperationKind::Collective(c) = &mut op.kind {
                c.issue_ordinal = Some(u64::from(ordinal));
            }
        }
        series.operations.extend(w.operations);
    }
    let reference = compile_config_with_workload(MINI, &series, RouteWorkers::serial()).unwrap();
    assert!(
        reference.flows[..8]
            .iter()
            .any(|f| f.route != reference.flows[0].route)
    );
    let mut run = Graft::new(MINI, Some(&kv(0, 4, 9040, 1)), &[], 9000, 1000).unwrap();
    for (i, expected) in reference.flows[1..8].iter().enumerate() {
        let workload = kv(0, 4, 9040, i as u32 + 2);
        let before = run.image().clone();
        assert!(run.graft(u64::MAX, &workload).is_err());
        assert_eq!(run.image(), &before);
        let preview = run.lower_fragment(&workload).unwrap();
        let grafted = run.graft(1000, &workload).unwrap();
        for actual in [&preview.flows[0], &run.image().flows[grafted.flows.start]] {
            assert_eq!(actual.route, expected.route);
            assert_eq!(actual.reverse_route, expected.reverse_route);
        }
        validate(run.image(), Backend::Scalar).unwrap();
    }
}

#[test]
fn multiple_root_tokens_at_one_host_follow_the_live_cursors() {
    let mut run = Graft::new(MINI, None, &[], 9000, 1000).unwrap();
    let mut w = compute(500);
    for (i, duration_ns) in [200, 99, 400, 8, 6, 17, 3, 19, 26, 20, 100]
        .into_iter()
        .enumerate()
    {
        w.operations.push(Operation {
            group: 0,
            after: vec![],
            stream: i as u32 + 1,
            kind: OperationKind::Compute { duration_ns },
        });
    }
    run.graft(1000, &compute(400)).unwrap();
    let ids = run.graft(49_900, &w).unwrap();
    validate(run.image(), Backend::Scalar).unwrap();
    let live = &run.image().host_states[0];
    assert_eq!(live.next_payload_seq, 10);
    assert_eq!(live.next_origin_seq, 10);
    for (i, op) in w.operations.iter().enumerate() {
        let OperationKind::Compute { duration_ns } = op.kind else {
            unreachable!()
        };
        let expected = if duration_ns > 100 {
            GeneratorStatus::Stopped
        } else {
            GeneratorStatus::Scheduled
        };
        assert_eq!(
            timer(run.image(), ids.compute_id(i).unwrap()),
            (expected, 49_900 + duration_ns)
        );
    }
}

#[test]
fn plain_generators_keep_their_slots_when_the_first_stage_arrives() {
    let mut run = Graft::new("configs/roce/roce_gbn_lossy.toml", None, &[], 1000, 1000).unwrap();
    let original = run.image().host_states[2].generators.clone();
    assert!(!original.is_empty());
    assert!(run.image().host_states[2].stages.is_empty());
    let mut w = compute(100);
    w.groups[0] = vec![2];
    run.graft(1000, &w).unwrap();
    let host = &run.image().host_states[2];
    assert_eq!(&host.generators[..original.len()], &original);
    assert!(host.stages[..original.len()].iter().all(Option::is_none));
    assert!(host.stages[original.len()].is_some());
    validate(run.image(), Backend::Scalar).unwrap();
}

/// `kv` over another transport: `tables` replaces the DCQCN and RoCE tables.
fn kv_over(flow_type: &str, tables: &str, src: u64, stream: u32) -> Workload {
    let mut w = kv(src, 4, 90_000, stream);
    let t = &mut w.transports[0];
    t.flow_type = flow_type.into();
    t.traffic = format!("{}{tables}", t.traffic.split_once("[dcqcn]").unwrap().0);
    w
}

/// State of a host that a graft would lose. Without the refusal BBR goes on as SACK with Reno, and
/// Falcon loses both ends.
#[test]
fn a_protocol_whose_host_state_a_graft_does_not_carry_is_refused() {
    let bbr = "[tcp]\ncc_algorithm = \"BBR\"\nsack = true\n";
    let falcon = r#"
[roce]
congestion_control = "falcon"
retransmit_timeout_ns = 100000
[falcon]
base_target_ns = 9000
hop_ns = 0
"#;
    let swift = r#"
[roce]
congestion_control = "swift"
retransmit_timeout_ns = 100000
[swift]
base_target_ns = 9000
hop_ns = 0
flow_scale_ns = 0
min_cwnd_packets = 1
max_cwnd_packets = 4
initial_cwnd_packets = 1
ai = 1
beta = 0.8
max_cut = 0.5
ema_alpha = 1
rx_packets = 8
rx_bytes = 72000
rx_service_gbps = 400
rx_target = 16
"#;
    let started = || {
        let mut run = Graft::new(MINI, None, &[], 9000, 1000).unwrap();
        run.graft(1000, &kv(2, 4, 90_000, 1)).unwrap();
        advance(&mut run);
        run
    };
    let mut run = started();
    for (flow_type, tables, why) in [
        ("TCP", bbr, "serving grafts do not support BBR"),
        ("RoCE", falcon, "serving grafts do not support Falcon"),
        // Refused for every stage of a collective, in a graft or not.
        ("RoCE", swift, "Swift collective stages are not supported"),
    ] {
        let w = kv_over(flow_type, tables, 0, 2);
        for error in [
            run.lower_fragment(&w).unwrap_err(),
            run.graft(1000, &w).unwrap_err(),
        ] {
            assert!(error.to_string().contains(why), "{error}");
        }
    }
    let mut fresh = started();
    assert_eq!(run.image(), fresh.image());
    // The refusals have used no ID and no port either.
    for run in [&mut run, &mut fresh] {
        run.graft(1000, &kv(0, 4, 90_000, 2)).unwrap();
    }
    assert_eq!(run.image(), fresh.image());
}

/// Graft a transfer to host 4 while an earlier one to the same host is under way. `rows` renders
/// the host's per-flow tables, one entry per flow.
fn receivers_survive_a_graft(
    flow_type: &str,
    tables: &str,
    rows: impl Fn(&SimulationImage) -> Vec<(u64, String)>,
) {
    let mut run = Graft::new(MINI, None, &[], 9000, 1000).unwrap();
    let first = kv_over(flow_type, tables, 0, 1);
    run.graft(1000, &first).unwrap();
    let fresh = rows(run.image());
    for _ in 0..5 {
        advance(&mut run);
    }
    let live = rows(run.image());
    assert_eq!(live.len(), 1);
    assert_ne!(live, fresh, "the first transfer must be under way");
    let second = run.graft(5000, &kv_over(flow_type, tables, 2, 2)).unwrap();
    let both = rows(run.image());
    assert_eq!(both.len(), 2);
    assert_eq!(both[..1], live);
    assert!(second.flows.contains(&(both[1].0 as usize)));
    validate(run.image(), Backend::Scalar).unwrap();
    // The marker on host 4 finishes only if both receivers complete.
    while run.next_stop_ns().is_some() {
        advance(&mut run);
    }
    let host = &run.image().host_states[4];
    assert_eq!(host.generators.len(), 2);
    for g in &host.generators {
        assert_eq!(g.next_emission.status, GeneratorStatus::Finished);
    }
}

#[test]
fn tcp_receivers_keep_their_state_and_order_across_a_graft() {
    receivers_survive_a_graft("TCP", "[tcp]\ncc_algorithm = \"TCPReno\"\n", |image| {
        let receivers = image.host_states[4].tcp_receivers.iter();
        receivers.map(|r| (r.flow.0, format!("{r:?}"))).collect()
    });
}

#[test]
fn selective_receivers_keep_their_state_and_order_across_a_graft() {
    let tables = r#"
[roce]
congestion_control = "none"
recovery = "selective"
reorder_packets = 32
retry_limit = 16
retransmit_timeout_ns = 100000
ack_size_bytes = 64
"#;
    receivers_survive_a_graft("RoCE", tables, |image| {
        let selective = image.host_states[4].roce_selective.as_ref().unwrap();
        let receivers = selective.receivers.iter();
        receivers.map(|r| (r.flow.0, format!("{r:?}"))).collect()
    });
}

#[test]
fn an_hpcc_transport_is_refused_before_it_is_lowered() {
    let mut run = Graft::new(MINI, None, &[], 9000, 1000).unwrap();
    let before = run.image().clone();
    let tables = r#"
[roce]
congestion_control = "hpcc"
retransmit_timeout_ns = 0
[hpcc]
base_rtt_ns = 10000
max_rate_bps = 400000000000
"#;
    for ai in ["", "ai_bytes = 80"] {
        let w = kv_over("RoCE", &format!("{tables}{ai}\n"), 0, 1);
        for error in [
            run.lower_fragment(&w).unwrap_err(),
            run.graft(1000, &w).unwrap_err(),
        ] {
            assert!(error.to_string().contains("HPCC"), "{error}");
        }
    }
    assert_eq!(run.image(), &before);
}

#[test]
fn a_custom_fabric_rejects_a_pause_cycle_across_fragments_atomically() {
    // Each shortest route takes two clockwise links. The fifth closes the cycle,
    // though none of the five individual transfer workloads is cyclic.
    let scenario = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(
        scenario.path(),
        r#"
seed = 7
duration = 0.000050
edges = [[0,1],[1,2],[2,3],[3,4],[4,0]]
hosts = [0,1,2,3,4]
[switch]
port_rate = 400000000000
capacity = 3729
discipline = "FIFO"
drop = "TailDrop"
[link]
mode = "Pfc"
[link.pfc]
xoff = [0,0,0,90000,0,0,0,0]
xon = [0,0,0,80000,0,0,0,0]
buffer_capacity = [0,0,0,180000,0,0,0,0]
"#,
    )
    .unwrap();
    let mut run = Graft::new(scenario.path(), None, &[], 9000, 1000).unwrap();
    for host in 0..4 {
        run.graft(1000, &kv(host, (host + 2) % 5, 9000, host as u32 + 1))
            .unwrap();
        validate(run.image(), Backend::Scalar).unwrap();
    }
    let before = run.image().clone();
    let last = kv(4, 1, 9000, 5);
    run.lower_fragment(&last).unwrap();
    let err = run.graft(1000, &last).unwrap_err();
    assert!(err.to_string().contains("PFC circular pause dependency"));
    assert_eq!(&before, run.image());
    run.graft(1000, &kv(4, 0, 9000, 5)).unwrap();
    validate(run.image(), Backend::Scalar).unwrap();
}

#[test]
fn consumption_timers_follow_the_collective_across_grafts() {
    let mut run = Graft::new(MINI, None, &[], 9000, 1000).unwrap();
    let mut transfer = kv(0, 4, 9040, 1);
    let OperationKind::Collective(c) = &mut transfer.operations[1].kind else {
        unreachable!()
    };
    c.rendezvous = Some(Box::new(days::scenario::workload::Rendezvous {
        consume_ns: Some(10),
        ..Default::default()
    }));
    run.graft(0, &compute(10)).unwrap();
    // Live fragments schedule only compute roots. Cover the receiver too.
    let err = run.graft(1, &transfer).expect_err("ungated CTS");
    assert!(err.to_string().contains("rendezvous"));
    transfer.operations[0].group = 1;
    run.graft(1, &transfer).unwrap();
    run.graft(2, &transfer).unwrap();
    validate(run.image(), Backend::Scalar).unwrap();
}

#[test]
fn graft_keeps_live_sack_tables_and_installs_new_flow_ids() {
    let mut run = Graft::new(MINI, None, &[], 9000, 1000).unwrap();
    let transport = "[tcp]\ncc_algorithm = \"TCPReno\"\nsack = true\n";
    for (i, (src, suffix)) in [
        (0, transport),
        (2, "[tcp]\ncc_algorithm = \"TCPReno\"\n"),
        (3, transport),
    ]
    .iter()
    .enumerate()
    {
        let w = kv_over("TCP", suffix, *src, i as u32 + 1);
        let before = run.image().host_states[4].tcp_receivers.clone();
        assert_eq!(run.lower_fragment(&w).unwrap().has_sack(), i != 1);
        run.graft(1000 * (i as u64 + 1), &w).unwrap();
        validate(run.image(), Backend::Scalar).unwrap();
        let after = &run.image().host_states[4].tcp_receivers;
        assert_eq!(before[..], after[..before.len()]);
        assert_eq!(
            after.sack().unwrap().receivers.len(),
            if i < 2 { 1 } else { 2 }
        );
        advance(&mut run);
    }
    while run.next_stop_ns().is_some() {
        advance(&mut run);
    }
}

#[test]
fn nscc_counts_and_controllers_keep_their_flow_ids_across_a_graft() {
    let tables = r#"
[roce]
congestion_control = "nscc"
recovery = "selective"
reorder_packets = 32
retry_limit = 16
retransmit_timeout_ns = 100000
ack_size_bytes = 64
[nscc]
base_rtt_ns = 8000
"#;
    receivers_survive_a_graft("RoCE", tables, |image| {
        let table = image.host_states[4].nscc().unwrap();
        table
            .received
            .iter()
            .map(|(id, bytes)| (id.0, bytes.to_string()))
            .collect()
    });
}
