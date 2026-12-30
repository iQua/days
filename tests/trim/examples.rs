//! Engine versions of Proof/Trim/Examples.lean. Start from sent, in-flight
//! packets so every checkpoint also goes through the usual admission checks.
use super::*;
use ArrivalDisposition::{Admitted, Dropped, Trimmed};

fn schedule(
    image: &mut SimulationImage,
    time_ns: u64,
    kind: EventKind,
    origin_node: NodeId,
    target: NodeId,
    payload: PayloadId,
) {
    let owner = image.nodes[origin_node.0 as usize];
    let seq = match owner.kind {
        NodeKind::Switch => &mut image.switch_states[owner.state_slot as usize].next_origin_seq,
        NodeKind::Host => &mut image.host_states[owner.state_slot as usize].next_origin_seq,
    };
    let key = EventKey {
        time_ns,
        phase: event_phase(kind),
        origin_node,
        origin_seq: *seq,
    };
    *seq += 1;
    image.initial_events.push(Event {
        key,
        target,
        kind,
        payload,
    });
    image.initial_events.sort_by_key(|e| e.key);
}

#[derive(Clone, Copy)]
enum Frame {
    Data(u64),
    Marked,
    Header(u64),
    Other,
    Ack,
}
use Frame::*;

const STEP: &str =
    "ecn_capacity_bytes = 8192\necn = { kmin_bytes = 5000, kmax_bytes = 5000, pmax = 1.0 }\n";

struct Port {
    image: SimulationImage,
    slot: usize,
    ids: Vec<PayloadId>,
}

impl Port {
    fn queue<'r>(&self, run: &'r RunResult) -> &'r SwitchQueueState {
        &run.switch_states[self.slot].queues[0]
    }

    fn start(&self) -> RunResult {
        check(&self.image, Some(1001), ObservationMode::Full)
    }
}

// Seed one flow per frame. The last frame arrives as the port is about to
// serve, after all the others have joined their class.
fn port(frames: &[Frame], last: bool, ramp: &str) -> Port {
    setup_port(frames, last, ramp, true)
}

fn setup_port(frames: &[Frame], last: bool, ramp: &str, trim: bool) -> Port {
    let n = frames.len() + 2;
    let mut scenario = star(n, "FIFO", if ramp.is_empty() { 2 } else { 0 })
        .replace("[switch.trim]", &format!("{ramp}[switch.trim]"))
        .replace(
            "trimmed_capacity_bytes = 4096",
            "trimmed_capacity_bytes = 200\ncontrol_capacity_bytes = 264",
        );
    if !trim {
        scenario.truncate(scenario.find("[switch.trim]").unwrap());
    }
    for (i, frame) in frames.iter().enumerate() {
        let size = match frame {
            Data(s) | Header(s) => *s,
            Other => 1000,
            _ => 4096,
        };
        let mut text = match frame {
            Ack => pair(0, i + 1, 0, 4096, 4096),
            _ => pair(i + 1, 0, 0, size.max(4096), size),
        };
        if matches!(frame, Other) {
            text = text.replace(
                "recovery = \"selective\"\nreorder_packets = 64\nretry_limit = 2\n",
                "",
            );
        }
        scenario += &text;
    }
    scenario += &pair(n - 1, 0, 0, 4096, 4096);
    let original = lower(&scenario).unwrap();
    let mut image = checkpoint(&original, &run_scalar(&original, Some(500)).unwrap());
    image
        .initial_events
        .retain(|e| e.kind == EventKind::RetransmissionTimeout);
    let mut ids = Vec::new();
    let mut slot = None;
    for (i, &frame) in frames.iter().enumerate() {
        let reply = matches!(frame, Ack);
        let flow = image
            .flows
            .iter()
            .find(|f| {
                if reply {
                    f.target.0 == i as u64 + 1
                } else {
                    f.source.0 == i as u64 + 1
                }
            })
            .unwrap();
        let route = if reply {
            &flow.reverse_route
        } else {
            &flow.route
        };
        let hop = route.len() - if last { 1 } else { 2 };
        let node = image.links[route[hop].0 as usize].source;
        let upstream = image.links[route[hop - 1].0 as usize].source;
        let index = image.nodes[node.0 as usize].state_slot as usize;
        assert_eq!(*slot.get_or_insert(index), index);
        let packet = image
            .initial_packets
            .iter_mut()
            .find(|p| p.flow == flow.id && p.kind.is_data())
            .unwrap();
        let PacketKind::RoceData(data) = packet.kind else {
            unreachable!()
        };
        match frame {
            Header(size) => {
                packet.kind = PacketKind::RoceTrimmed(trim::trimmed_header(data, false));
                packet.size_bytes = size;
            }
            Ack => {
                let host =
                    &mut image.host_states[image.nodes[flow.target.0 as usize].state_slot as usize];
                packet.id = PayloadId::from_node_sequence(
                    flow.target,
                    image.nodes.len() as u64,
                    host.next_payload_seq,
                )
                .unwrap();
                host.next_payload_seq += 1;
                packet.kind = PacketKind::RoceSelectiveAck(RoceSelectiveAckHeader {
                    acknowledgment: 0,
                    sack_bitmap: 0,
                    trigger_offset: 0,
                    sack_offset: 0,
                    ce_echo: false,
                });
                packet.size_bytes = 64;
            }
            Marked => packet.ecn_marked = true,
            _ => {}
        }
        let id = packet.id;
        ids.push(id);
        let queue = &mut image.switch_states[index].queues[0];
        if i + 1 == frames.len() {
            schedule(
                &mut image,
                1000,
                EventKind::RemoteArrival,
                upstream,
                node,
                id,
            );
        } else {
            if !trim || packet.kind.is_data() {
                queue.queue.push_back(id);
            } else {
                let Some(SwitchLinkControl::Trim(high)) = &mut queue.pfc else {
                    unreachable!()
                };
                high.high.push_back(id);
                high.high_bytes += packet.size_bytes;
            }
        }
    }
    // A real completion and its remote sibling wake the queue after the arrival.
    let flow = image
        .flows
        .iter()
        .find(|f| f.source.0 == (n - 1) as u64)
        .unwrap();
    let id = image
        .initial_packets
        .iter()
        .find(|p| p.flow == flow.id && p.kind.is_data())
        .unwrap()
        .id;
    let hop = flow.route.len() - if last { 1 } else { 2 };
    let node = image.links[flow.route[hop].0 as usize].source;
    let target = if last {
        flow.target
    } else {
        image.links[flow.route[hop + 1].0 as usize].source
    };
    image.switch_states[slot.unwrap()].queues[0].in_service = Some(id);
    schedule(&mut image, 1000, EventKind::TxComplete, node, node, id);
    schedule(&mut image, 1500, EventKind::RemoteArrival, node, target, id);
    image.initial_packets.sort_by_key(|p| p.id);
    Port {
        image,
        slot: slot.unwrap(),
        ids,
    }
}

const D: Frame = Data(4096);
const H: Frame = Header(64);

#[test]
fn cases_1_to_9_arrival_and_both_limits() {
    for (frames, last, disposition, wire, high_bytes) in [
        (vec![D, D], false, Admitted, 4096, 0),
        (vec![D, D, Marked], false, Trimmed, 64, 0),
        (vec![D, D, D], true, Trimmed, 64, 0),
        (vec![D, D, H, H, H, D], false, Dropped, 64, 128),
        (vec![H, H, Header(8), H], false, Admitted, 64, 136),
        (vec![H, H, Header(9), H], false, Dropped, 64, 73),
        (vec![D, D, H, H, H, Ack], true, Admitted, 64, 192),
        (vec![D, D, H], true, Admitted, 64, 0),
        (vec![D, D, Other], false, Dropped, 4096, 0),
        (vec![D, D, Data(40)], false, Trimmed, 40, 0),
    ] {
        let p = port(&frames, last, "");
        let run = p.start();
        let q = p.queue(&run);
        let high = q.trim_state().unwrap();
        assert_eq!(run.arrivals[0].disposition, disposition);
        assert_eq!(high.trimmed_packets, u64::from(disposition == Trimmed));
        assert_eq!(high.high_bytes, high_bytes);
        let packet = run
            .resident_packets
            .iter()
            .find(|pkt| Some(pkt.id) == q.in_service)
            .unwrap();
        assert_eq!(packet.size_bytes, wire);
        assert_eq!(packet.ecn_marked, matches!(frames.last(), Some(Marked)));
        if disposition == Trimmed || matches!(frames.as_slice(), [Data(_), Data(_), Header(_)]) {
            assert!(
                matches!(packet.kind,PacketKind::RoceTrimmed(h) if h.last_hop==(last && disposition==Trimmed))
            );
            assert_eq!(q.queue.iter().copied().collect::<Vec<_>>(), p.ids[..2]);
        }
        if matches!(frames.last(), Some(Ack)) {
            assert_eq!(high.high.back(), p.ids.last());
        }
    }
}

#[test]
fn case_10_capacity_counts_only_waiting_data() {
    for (frames, action) in [
        (vec![D, H, H, H, D], AqmTransitionAction::Mark),
        (vec![Data(4097), D], AqmTransitionAction::Trim),
    ] {
        let p = port(&frames, false, STEP);
        let run = p.start();
        let row = run.diagnostics.as_ref().unwrap().aqm_transitions[0];
        assert_eq!(row.action, action);
        assert_eq!(row.ecn_after, action == AqmTransitionAction::Mark);
        assert_eq!(
            row.queued_bytes_before,
            if row.ecn_after { 4096 } else { 4097 }
        );
    }
}

#[test]
fn cases_11_and_12_nonpreemptive_service_and_propagation() {
    for (frames, end) in [(vec![D, D, D], 1006), (vec![D, D], 1328)] {
        let p = port(&frames, false, "");
        let run = p.start();
        let serving = p.queue(&run).in_service.unwrap();
        for (kind, time) in [
            (EventKind::TxComplete, end),
            (EventKind::RemoteArrival, end + 500),
        ] {
            assert!(
                run.pending_events
                    .iter()
                    .any(|e| e.kind == kind && e.payload == serving && e.key.time_ns == time)
            );
        }
        if end == 1006 {
            assert_eq!(serving, p.ids[2]);
            let later = check(&p.image, Some(1007), ObservationMode::Full);
            assert_eq!(p.queue(&later).in_service, Some(p.ids[0]));
        } else {
            assert_eq!(serving, p.ids[0]);
        }
    }
    let mut p = port(&[D, D, H], false, "");
    let busy = p.image.switch_states[p.slot].queues[0].in_service.unwrap();
    for e in &mut p.image.initial_events {
        if e.payload == busy {
            e.key.time_ns += 2;
        }
    }
    let run = p.start();
    assert_eq!(p.queue(&run).in_service, Some(busy));
    assert_eq!(
        p.queue(&run).trim_state().unwrap().high.front(),
        Some(&p.ids[2])
    );
}

// Sender has emitted ordinals 0..5. Both frontiers are 2 and bit 3 is set.
fn window(spray: bool) -> SimulationImage {
    let header = if spray {
        SPRAY
            .replace("nic_rate_bps = 8000000000", "nic_rate_bps = 100000000000")
            .replace("hold_ns = 20000", "hold_ns = 1000")
            .replace("size_bytes = 80", "size_bytes = 64")
    } else {
        star(2, "FIFO", 2)
    };
    let config = header
        + &pair(0, if spray { 9 } else { 1 }, 0, 4000, 40000)
            .replace("reorder_packets = 64", "reorder_packets = 4")
            .replace(
                "retransmit_timeout_ns = 100000",
                "retransmit_timeout_ns = 50000",
            );
    let original = lower(&config).unwrap();
    let mut image = checkpoint(&original, &run_scalar(&original, Some(1281)).unwrap());
    image
        .initial_events
        .retain(|e| e.kind == EventKind::RetransmissionTimeout);
    assert_eq!(image.initial_events.len(), 1);
    image.initial_events[0].key.time_ns = 60000;
    image
        .initial_packets
        .retain(|p| p.kind == PacketKind::RocePacingTimer);
    for sw in &mut image.switch_states {
        for q in &mut sw.queues {
            q.queue.clear();
            q.in_service = None;
            q.tx_ready_pending = false;
        }
    }
    let f = &image.flows[0];
    let src = &mut image.host_states[image.nodes[f.source.0 as usize].state_slot as usize];
    src.next_payload_seq = 7;
    src.sourced_packets = 6;
    let generator = &mut src.generators[0];
    let FlowGeneratorKind::Roce(pair) = &mut generator.kind else {
        unreachable!()
    };
    pair.next_psn = 24000;
    pair.snd_una = 8000;
    pair.pacer.first_pacing_time_ns = 9000;
    pair.rto_deadline_ns = 60000;
    generator.packets_emitted = 6;
    generator.bytes_emitted = 24000;
    generator.feedback.outstanding_bytes = 16000;
    generator.feedback.unacknowledged_bytes = 16000;
    let sender = &mut src.roce_selective.as_mut().unwrap().senders[0];
    sender.una_ord = 2;
    sender.high_ord = 6;
    sender.repair_cursor = 2;
    sender.timer_generation = 4;
    sender.active_timer_generation = 4;
    roce_selective::ring_set(&mut sender.acked, 3);
    let dst = &mut image.host_states[image.nodes[f.target.0 as usize].state_slot as usize];
    let receiver = &mut dst.roce_selective.as_mut().unwrap().receivers[0];
    receiver.expected_ord = 2;
    receiver.expected_psn = 8000;
    receiver.high_ord = 4;
    roce_selective::ring_set(&mut receiver.received, 3);
    if let Some(s) = &mut image.spray {
        s.packet_choices.clear();
        s.flows[0].send_ordinal = 6;
    }
    image
}

fn at_host(image: &mut SimulationImage, time: u64, kind: PacketKind, marked: bool) {
    let f = &image.flows[0];
    let (source, target, route) = if kind.is_feedback() {
        (f.target, f.source, &f.reverse_route)
    } else {
        (f.source, f.target, &f.route)
    };
    let origin = image.links[route.last().unwrap().0 as usize].source;
    let owner = &mut image.host_states[image.nodes[source.0 as usize].state_slot as usize];
    let id =
        PayloadId::from_node_sequence(source, image.nodes.len() as u64, owner.next_payload_seq)
            .unwrap();
    owner.next_payload_seq += 1;
    image.initial_packets.push(PacketDescriptor {
        id,
        flow: f.id,
        size_bytes: 64,
        kind,
        ecn_marked: marked,
    });
    image.initial_packets.sort_by_key(|p| p.id);
    if let Some(s) = &mut image.spray {
        s.packet_choices.push(SprayPacketChoice {
            payload: id,
            value: 5,
        });
        s.packet_choices.sort_by_key(|e| e.payload);
    }
    schedule(image, time, EventKind::RemoteArrival, origin, target, id);
}

fn header(ord: u64, last_hop: bool) -> PacketKind {
    PacketKind::RoceTrimmed(RoceTrimmedHeader {
        psn: ord * 4000,
        sent_time_ns: 9000,
        retransmission: last_hop,
        last_hop,
    })
}

fn nack(ord: u64, last: bool, ce_echo: bool) -> PacketKind {
    PacketKind::RoceSelectiveNack(RoceSelectiveNackHeader {
        acknowledgment: ord * 4000,
        acknowledged_bytes: 4000,
        echoed_sent_time_ns: 9000,
        ce_echo,
        retransmission: last,
        reason: if last {
            RoceNackReason::TrimmedLastHop
        } else {
            RoceNackReason::Trimmed
        },
    })
}

#[test]
fn cases_13_to_16_headers_do_not_advance_the_receiver() {
    for (expected, ord, repeated, answer) in [
        (2, 2, false, true),
        (2, 2, true, true),
        (2, 3, false, true),
        (2, 0, false, true),
        (2, 5, false, true),
        (6, 2, false, true),
        (6, 1, false, false),
    ] {
        let mut image = window(true);
        let slot = image.nodes[image.flows[0].target.0 as usize].state_slot as usize;
        let receiver = &mut image.host_states[slot]
            .roce_selective
            .as_mut()
            .unwrap()
            .receivers[0];
        if expected == 6 {
            receiver.high_ord = 6;
            receiver.expected_ord = 6;
            receiver.expected_psn = 24000;
            receiver.received.fill(0);
        }
        let before = receiver.clone();
        at_host(&mut image, 20000, header(ord, repeated), repeated);
        let run = check(&image, Some(20001), ObservationMode::Full);
        assert_eq!(
            run.host_states[slot].selective_receiver(FlowId(0)),
            Some(&before)
        );
        assert_eq!(run.summary.received_packets, 0);
        assert_eq!(run.summary.feedback_packets, 0);
        assert_eq!(run.summary.sourced_packets, u128::from(answer));
        assert_eq!(run.arrivals[0].disposition, Trimmed);
        if answer {
            let reply = run
                .observed_packets
                .iter()
                .find(|p| p.kind.is_feedback())
                .unwrap();
            assert_eq!(reply.kind, nack(ord, repeated, repeated));
            assert_eq!(reply.size_bytes, 64);
            assert!(
                run.spray
                    .unwrap()
                    .packet_choices
                    .iter()
                    .any(|e| e.payload == reply.id && e.value == 5)
            );
        }
    }
    // The first ordinal beyond the window cannot have been emitted.
    let mut forged = window(true);
    at_host(&mut forged, 20000, header(6, false), false);
    invalid(&forged);
}

fn tx(run: &RunResult) -> &RoceSelectiveSenderState {
    run.host_states
        .iter()
        .find_map(|h| h.selective_sender(FlowId(0)))
        .unwrap()
}

fn after_nack(run: &RunResult) -> RoceSelectiveSenderView {
    run.diagnostics
        .as_ref()
        .unwrap()
        .mechanism_transitions
        .iter()
        .find_map(|r| {
            if let MechanismTransitionRecord::RoceSelective(record) = r {
                if let RoceSelectiveTransitionRecord::Sender(s) = record.as_ref() {
                    if s.kind == RoceSelectiveSenderKind::Nack {
                        return Some(s.after);
                    }
                }
            }
            None
        })
        .unwrap()
}

#[test]
fn cases_17_18_and_21_repairs_restart_the_timer_without_spending_retries() {
    for (now, ord, retries, deadline) in [
        (20000, 4, 0, 70000),
        (20000, 2, 0, 70000),
        (40000, 2, 2, 240000),
    ] {
        let mut image = window(false);
        image.host_states[0]
            .roce_selective
            .as_mut()
            .unwrap()
            .senders[0]
            .retry_count = retries;
        at_host(&mut image, now, nack(ord, false, false), false);
        let run = check(&image, Some(now + 1), ObservationMode::Full);
        let view = after_nack(&run);
        assert_eq!(
            (
                view.pending_repair_count,
                view.retry_count,
                view.timer_generation
            ),
            (1, retries, 5)
        );
        assert_eq!(view.rto_deadline_ns, Some(deadline));
        assert!(!tx(&run).exhausted);
        assert_eq!(tx(&run).retry_count, retries);
        assert!(run.observed_packets.iter().any(
            |p| matches!(p.kind,PacketKind::RoceData(h) if h.psn==ord*4000&&h.retransmission)
                && p.size_bytes == 4000
        ));
        let timers: Vec<_> = run
            .pending_events
            .iter()
            .filter(|e| e.kind == EventKind::RetransmissionTimeout)
            .map(|e| e.key.time_ns)
            .collect();
        assert_eq!(timers, [deadline]);
    }
}

#[test]
fn cases_19_22_and_23_only_outstanding_nonlast_or_marked_nacks_block_a_choice() {
    for (ord, last, ce, block) in [
        (3, false, true, false),
        (1, false, false, false),
        (4, false, false, true),
        (4, false, true, true),
        (4, true, true, true),
        (4, true, false, false),
    ] {
        let mut image = window(true);
        at_host(&mut image, 20000, nack(ord, last, ce), false);
        let run = check(&image, Some(20001), ObservationMode::Full);
        let fb = run.spray.as_ref().unwrap().flows[0]
            .feedback
            .as_ref()
            .unwrap();
        assert_eq!(fb.blocked_until[5], if block { 21000 } else { 0 });
        assert_eq!(fb.blocked_until[4], 0);
        if ord != 4 {
            assert_eq!(
                tx(&run),
                image.host_states[0].selective_sender(FlowId(0)).unwrap()
            );
            assert_eq!(run.summary.sourced_packets, 0);
        }
    }
}

#[test]
fn case_20_an_ack_can_cancel_a_pending_repair() {
    let mut image = window(false);
    // At 21,000 the next pacing turn has not come yet.
    let FlowGeneratorKind::Roce(pair) = &mut image.host_states[0].generators[0].kind else {
        unreachable!()
    };
    pair.pacer.first_pacing_time_ns = 20900;
    at_host(&mut image, 20950, nack(4, false, false), false);
    at_host(
        &mut image,
        21000,
        PacketKind::RoceSelectiveAck(RoceSelectiveAckHeader {
            acknowledgment: 8000,
            trigger_offset: 2,
            sack_offset: 0,
            sack_bitmap: 6,
            ce_echo: false,
        }),
        false,
    );
    let run = check(&image, Some(21001), ObservationMode::Full);
    assert_eq!(after_nack(&run).pending_repair_count, 1);
    assert_eq!(tx(&run).pending_repair_count, 0);
    assert_eq!(tx(&run).acked[0], (1 << 3) | (1 << 4));
    assert_eq!(run.summary.sourced_packets, 0);
}

#[track_caller]
fn refuses(text: &str, message: &str) {
    let err = lower(text).unwrap_err().to_string();
    assert!(err.contains(message), "expected {message} in {err}");
}

#[test]
fn case_24_refusals_name_the_unsupported_setting() {
    let base = star(3, "FIFO", 2).replace(
        "trimmed_capacity_bytes = 4096",
        "trimmed_capacity_bytes = 200\ncontrol_capacity_bytes = 264",
    );
    let flow = pair(1, 0, 0, 4096, 4096);
    let ok = base.clone() + &flow;
    let go_back_n = flow.replace(
        "recovery = \"selective\"\nreorder_packets = 64\nretry_limit = 2\n",
        "",
    );
    let dcqcn = flow.replace("congestion_control = \"none\"\n", "")
        + "\n[flow.traffic.dcqcn]\nmax_rate_gbps = 100\n";
    for (input, why) in [
        (ok.replace("\"FIFO\"", "\"WFQ\""), "WFQ"),
        (base.clone() + &go_back_n, "selective"),
        (base.clone() + &dcqcn, "DCQCN"),
        (
            ok.replace("[switch.trim]", "[switch.trim]\nsize_bytes = 63"),
            "at least 64",
        ),
        (ok.clone() + &pair(2, 0, 0, 64, 64), "smallest is 64"),
        (
            ok.replace("capacity = 2\n", "capacity = 0\n"),
            "switch.capacity",
        ),
        (
            base.replace("[switch.trim]", &format!("{STEP}[switch.trim]"))
                + &pair(1, 0, 0, 8193, 8193),
            "at least 8193",
        ),
        (
            ok.replace(
                "trimmed_capacity_bytes = 200",
                "trimmed_capacity_bytes = 63",
            ),
            "trimmed_capacity_bytes",
        ),
        (
            ok.replace(
                "control_capacity_bytes = 264",
                "control_capacity_bytes = 199",
            ),
            "control_capacity_bytes",
        ),
        (
            ok.replace("ack_size_bytes = 64", "ack_size_bytes = 265"),
            "control_capacity_bytes",
        ),
    ] {
        refuses(&input, why);
    }
    refuses(
        &ok.replace(
            "control_capacity_bytes = 264",
            "control_capacity_bytes = 18446744073709551616",
        ),
        "18446744073709551616",
    );
    for (text, name) in [
        (include_str!("../accept/Selective.toml"), "link.pfc"),
        (include_str!("../accept/Credits.toml"), "link credits"),
        (include_str!("../accept/StagesSwift.toml"), "Swift"),
        (include_str!("../accept/Hpcc.toml"), "HPCC"),
    ] {
        refuses(
            &format!("{text}\n[switch.trim]\ntrimmed_capacity_bytes = 200\n"),
            name,
        );
    }
    let image = lower(&(ok + &pair(2, 0, 0, 65, 65))).unwrap();
    let run = check(&image, None, ObservationMode::Full);
    assert_eq!(run.summary.received_bytes, 4096 + 65);
    let err =
        days::scenario::compile_config_with_ecmp_manifest("configs/roce/trim.toml").unwrap_err();
    assert!(err.to_string().contains("switch.trim"));
}

#[test]
fn ecn_by_rate_and_a_nonselective_dcqcn_pair_can_share_a_trim_port() {
    let mut text = star(3, "FIFO", 0).replace(
        "[switch.trim]",
        r#"ecn_capacity_bytes = 4096
ecn_by_rate = [{ rate_bps = 100000000000, kmin_bytes = 1000, kmax_bytes = 2000, pmax = 0.5 }]
[switch.trim]"#,
    );
    text += &pair(2, 0, 0, 4096, 8192);
    text+=&pair(1,0,0,4096,8192).replace("congestion_control = \"none\"\nrecovery = \"selective\"\nreorder_packets = 64\nretry_limit = 2\n","");
    text += "\n[flow.traffic.dcqcn]\nmax_rate_gbps = 100\n";
    let image = lower(&text).unwrap();
    let run = check(&image, None, ObservationMode::Full);
    assert!(ports(&run).any(|p| p.trimmed_packets > 0));
    assert_eq!(run.summary.received_bytes, 16384);
}

#[path = "departure.rs"]
mod departure;
