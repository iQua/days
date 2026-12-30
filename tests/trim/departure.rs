//! Queue/MarkAtDeparture and the two joint examples from Trim/Examples.
use super::*;
use days_executor::ecn_ramp::{ECN_RAMP_DOMAIN, ecn_draw, ecn_queue_key};

const RAMP: &str =
    "ecn_capacity_bytes = 10000\necn = { kmin_bytes = 2000, kmax_bytes = 6000, pmax = 0.5 }\n";
const DEPARTURE: &str = "ecn_mark = \"departure\"\n";

fn queue(frames: &[Frame], leaving: bool) -> Port {
    setup_port(
        frames,
        true,
        &format!("{RAMP}{}", if leaving { DEPARTURE } else { "" }),
        false,
    )
}

fn aqm(run: &RunResult) -> &[AqmTransitionRecord] {
    &run.diagnostics.as_ref().unwrap().aqm_transitions
}

fn resident(run: &RunResult, id: PayloadId) -> PacketDescriptor {
    *run.resident_packets.iter().find(|p| p.id == id).unwrap()
}

// The four SplitMix64 steps are permutations. Choose the scenario seed so
// that the real draw for one service hits a specified one-bit boundary.
fn draw(p: &mut Port, index: usize, u: u64) {
    fn unmix(y: u64) -> u64 {
        let y = (y ^ (y >> 31) ^ (y >> 62)).wrapping_mul(0x3196_42b2_d24d_8ec3);
        let y = (y ^ (y >> 27) ^ (y >> 54)).wrapping_mul(0x96de_1b17_3f11_9089);
        (y ^ (y >> 30) ^ (y >> 60)).wrapping_sub(0x9e37_79b9_7f4a_7c15)
    }
    let link = p.image.switch_states[p.slot].queues[0].egress_link.unwrap();
    let node = p.image.links[link.0 as usize].source.0;
    let id = p.ids[index].0;
    p.image.seed = unmix(unmix(unmix(unmix(u) ^ id)) ^ node) ^ ECN_RAMP_DOMAIN;
    assert_eq!(ecn_draw(ecn_queue_key(p.image.seed, node, 0), id), u);
}

fn delay_service(p: &mut Port) {
    let id = p.image.switch_states[p.slot].queues[0].in_service.unwrap();
    for e in &mut p.image.initial_events {
        if e.payload == id {
            e.key.time_ns += 100;
        }
    }
}

#[test]
fn cases_1_and_2_admission_has_no_draw_and_only_drops_write_a_row() {
    for leaving in [false, true] {
        let mut p = queue(&[Data(6000), Data(1000)], leaving);
        draw(&mut p, 1, u64::MAX);
        delay_service(&mut p);
        let run = p.start();
        assert_eq!(resident(&run, p.ids[1]).ecn_marked, !leaving);
        assert_eq!(aqm(&run).len(), usize::from(!leaving));
    }
    for (size, drop) in [(1000, false), (1001, true)] {
        let mut p = queue(&[Data(4500), Data(4500), Data(size)], true);
        delay_service(&mut p);
        let run = p.start();
        assert_eq!(run.summary.dropped_packets, u128::from(drop));
        assert_eq!(aqm(&run).len(), usize::from(drop));
        if drop {
            let r = aqm(&run)[0];
            assert_eq!(
                (
                    r.queued_bytes_before,
                    r.packet_size_bytes,
                    r.key.phase,
                    r.action
                ),
                (9000, 1001, 0, AqmTransitionAction::Drop)
            );
        }
    }
}

#[test]
fn cases_3_to_6_and_11_the_packet_leaves_before_counting_and_drawing() {
    for (frames, u, behind, mark) in [
        (vec![Data(6000)], 0, 0, false),
        (vec![Data(1000), Data(4000)], 1 << 62, 4000, false),
        (vec![Data(1000), Data(4000)], (1 << 62) - 1, 4000, true),
        (vec![Data(1000), Data(2000)], 0, 2000, false),
        (vec![Data(1000), Data(6000)], u64::MAX, 6000, true),
        (vec![Data(1000), Data(5999)], u64::MAX, 5999, false),
        (
            vec![Data(1000), Data(5000), Data(1000)],
            u64::MAX,
            6000,
            true,
        ),
        (vec![Data(1000), Data(5000)], u64::MAX, 5000, false),
    ] {
        let mut p = queue(&frames, true);
        draw(&mut p, 0, u);
        let run = p.start();
        let id = p.ids[0];
        assert_eq!(p.queue(&run).in_service, Some(id));
        assert_eq!(resident(&run, id).ecn_marked, mark);
        assert_eq!(
            run.observed_packets
                .iter()
                .find(|r| r.id == id)
                .unwrap()
                .ecn_marked,
            mark
        );
        let [r] = aqm(&run) else {
            panic!("expected one service decision")
        };
        assert_eq!(
            (r.payload, r.queued_bytes_before, r.key.phase, r.ecn_after),
            (id, behind, 2, mark)
        );
        assert_eq!(
            r.action,
            if mark {
                AqmTransitionAction::Mark
            } else {
                AqmTransitionAction::Enqueue
            }
        );
    }
    for (frames, marked) in [
        (vec![Data(6000)], true),
        (vec![Data(1000), Data(6000)], false),
    ] {
        let mut p = queue(&frames, false);
        draw(&mut p, 0, 0);
        let run = p.start();
        assert_eq!(resident(&run, p.ids[0]).ecn_marked, marked);
        assert_eq!(aqm(&run)[0].key.phase, 0);
    }
}

#[test]
fn case_7_three_packets_arrive_together() {
    for leaving in [false, true] {
        let mut p = queue(&[Data(3000); 3], leaving);
        draw(&mut p, usize::from(leaving), u64::MAX);
        let q = &mut p.image.switch_states[p.slot].queues[0];
        q.queue.clear();
        let incoming = p
            .image
            .initial_events
            .iter()
            .find(|e| e.payload == p.ids[2])
            .copied()
            .unwrap();
        p.image
            .initial_events
            .retain(|e| e.payload != incoming.payload);
        for &id in &p.ids {
            schedule(
                &mut p.image,
                1000,
                EventKind::RemoteArrival,
                incoming.key.origin_node,
                incoming.target,
                id,
            );
        }
        let run = check(&p.image, Some(1481), ObservationMode::Full);
        assert_eq!(p.queue(&run).in_service, Some(p.ids[2]));
        let marks: Vec<_> = aqm(&run).iter().map(|r| (r.payload, r.ecn_after)).collect();
        assert_eq!(
            marks,
            [
                (p.ids[0], leaving),
                (p.ids[1], !leaving),
                (p.ids[2], !leaving)
            ]
        );
    }
}

#[test]
fn cases_8_and_10_ack_bytes_count_and_existing_marks_stay() {
    for (frames, behind, before, after) in [
        (vec![Ack, Data(6000)], 6000, false, false),
        (vec![Data(1000), Data(5936), Ack], 6000, false, true),
        (vec![Marked], 0, true, true),
    ] {
        let mut p = queue(&frames, true);
        draw(&mut p, 0, u64::MAX);
        let run = p.start();
        assert_eq!(resident(&run, p.ids[0]).ecn_marked, after);
        let [r] = aqm(&run) else {
            panic!("expected one row")
        };
        assert_eq!(
            (r.queued_bytes_before, r.ecn_before, r.ecn_after),
            (behind, before, after)
        );
    }
}

fn plain(n: usize, discipline: &str) -> String {
    star(n, discipline, 0)
        .split_once("[switch.trim]")
        .unwrap()
        .0
        .to_string()
}

#[test]
fn case_12_mark_point_defaults_and_refusals() {
    let base = plain(3, "FIFO");
    let flow = pair(1, 0, 0, 1000, 4000);
    let text = base.clone() + RAMP;
    let credits = include_str!("../accept/Credits.toml");
    refuses(&(base + DEPARTURE + &flow), "needs `switch.ecn`");
    refuses(
        &credits.replace("[switch]", &format!("[switch]\n{RAMP}{DEPARTURE}")),
        "link credits",
    );
    refuses(
        &(text.clone()
            + DEPARTURE
            + &flow.replace(
                "recovery = \"selective\"\nreorder_packets = 64\nretry_limit = 2\n",
                "",
            )),
        "selective",
    );
    refuses(
        &(text.clone() + "ecn_mark = \"other\"\n" + &flow),
        "switch.ecn_mark",
    );
    let image = lower(&(text.clone() + &flow)).unwrap();
    assert_eq!(
        image,
        lower(&(text.clone() + "ecn_mark = \"arrival\"\n" + &flow)).unwrap()
    );
    assert_eq!(
        lower(credits).unwrap(),
        lower(&credits.replace("[switch]", "[switch]\necn_mark = \"arrival\"")).unwrap()
    );
    let departed = lower(&(text + DEPARTURE + &flow)).unwrap();
    assert!(matches!(
        image.switch_states[0].queues[0].drop_mark,
        DropMarkPolicy::EcnRamp(_)
    ));
    assert!(matches!(
        departed.switch_states[0].queues[0].drop_mark,
        DropMarkPolicy::EcnRampAtDeparture(_)
    ));
    check(&departed, None, ObservationMode::Full);
}

#[test]
fn trim_case_25_only_waiting_data_counts_and_headers_leave_first() {
    let exact = format!("{STEP}{DEPARTURE}");
    let large = exact.replace("8192", "9096");
    invalid(&port(&[D, D, Data(904), H], true, &exact).image);
    for (frames, behind, mark, high) in [
        (vec![D, D], 4096, false, 0),
        (vec![D, D, Data(904)], 5000, true, 0),
        (vec![D, D, Data(904), H], 5000, true, 1),
        (vec![D, Data(4900), H, H, H], 4900, false, 3),
    ] {
        let p = port(&frames, true, if behind == 4096 { &exact } else { &large });
        if high > 0 {
            let start = p.start();
            let first = p.ids[frames.len() - high];
            assert_eq!(p.queue(&start).in_service, Some(first));
            assert!(!resident(&start, first).ecn_marked);
            assert!(aqm(&start).is_empty());
        }
        let run = check(
            &p.image,
            Some(1001 + high as u64 * 6),
            ObservationMode::Full,
        );
        assert_eq!(p.queue(&run).in_service, Some(p.ids[0]));
        let [r] = aqm(&run) else {
            panic!("expected one data decision")
        };
        assert_eq!((r.queued_bytes_before, r.ecn_after), (behind, mark));
    }
}

#[test]
fn trim_case_26_compare_all_twenty_one_marks_on_the_wire() {
    let ramp = "ecn_capacity_bytes = 110000\necn = { kmin_bytes = 20000, kmax_bytes = 80000, pmax = 1.0 }\n";
    let mut frames = vec![Data(4000); 20];
    frames.push(D);
    for leaving in [false, true] {
        let mut p = port(
            &frames,
            true,
            &format!("{ramp}{}", if leaving { DEPARTURE } else { "" }),
        );
        // Distinct payloads. With this seed all intermediate draws miss the ramp.
        p.image.seed = 814266;
        let run = check(&p.image, Some(7401), ObservationMode::Full);
        assert_eq!(p.queue(&run).in_service, Some(p.ids[20]));
        let rows: Vec<_> = aqm(&run)
            .iter()
            .filter(|r| p.ids.contains(&r.payload))
            .collect();
        if leaving {
            assert_eq!(rows.len(), 21);
            assert_eq!(rows[0].queued_bytes_before, 80096);
            assert_eq!(rows[1].queued_bytes_before, 76096);
            assert_eq!(rows[20].queued_bytes_before, 0);
        } else {
            assert_eq!(rows.len(), 1);
            assert_eq!(rows[0].queued_bytes_before, 80000);
        }
        let marked: Vec<_> = run
            .observed_packets
            .iter()
            .filter(|r| r.ecn_marked && p.ids.contains(&r.id))
            .map(|r| r.id)
            .collect();
        assert_eq!(marked, [p.ids[if leaving { 0 } else { 20 }]]);
    }
}

// Use the real downstream controller. The last two ports on every path
// share a single link, so the pause and queued bytes have the same owner.
fn pfc(port_frames: &[(usize, u64)], xoff: u64, capacity: u64, delay: u64, cut: u64) -> Port {
    let mut scenario = plain(port_frames.len() + 1, "FIFO").replace(
        "propagation_ns = 500",
        &format!(
            r#"propagation_ns = {delay}
mode = "Pfc"
[link.pfc]
xoff = [0,{xoff},0,0,0,0,0,0]
xon = [0,0,0,0,0,0,0,0]
buffer_capacity = [0,{capacity},0,0,0,0,0,0]"#
        ),
    ) + RAMP
        + DEPARTURE;
    for (i, &(class, size)) in port_frames.iter().enumerate() {
        scenario += &pair(i + 1, 0, class, size, size);
    }
    let original = lower(&scenario).unwrap();
    let mut image = checkpoint(&original, &run_scalar(&original, Some(cut)).unwrap());
    image
        .initial_events
        .retain(|e| e.kind == EventKind::RetransmissionTimeout);
    let ids = image
        .initial_packets
        .iter()
        .filter(|p| p.kind.is_data())
        .map(|p| p.id)
        .collect();
    let route = &image.flows[0].route;
    let node = image.links[route[route.len() - 2].0 as usize].source;
    Port {
        slot: image.nodes[node.0 as usize].state_slot as usize,
        image,
        ids,
    }
}

fn pause(p: &mut Port, queued: &[PayloadId], busy: PayloadId, depth: u64) -> (NodeId, NodeId) {
    let image = &mut p.image;
    let link = image.switch_states[p.slot].queues[0].egress_link.unwrap();
    let upstream = image.links[link.0 as usize].source;
    let route = &image.flows[0].route;
    let node = image.links[route.last().unwrap().0 as usize].source;
    let slot = image.nodes[node.0 as usize].state_slot as usize;
    let q = &mut image.switch_states[slot].queues[0];
    q.in_service = Some(busy);
    q.queue.extend(queued);
    let ingress = q
        .pfc_state_mut()
        .unwrap()
        .ingresses
        .iter_mut()
        .find(|i| i.controlled_link == link)
        .unwrap();
    ingress.occupancy_bytes[1] = depth;
    ingress.pause_asserted[1] = true;
    image.switch_states[p.slot].queues[0]
        .pfc_state_mut()
        .unwrap()
        .paused_by_controller[1]
        .insert(node);
    let delay = image.links[link.0 as usize].propagation_ns;
    schedule(image, 1200, EventKind::TxComplete, node, node, busy);
    schedule(
        image,
        1200 + delay,
        EventKind::RemoteArrival,
        node,
        NodeId(0),
        busy,
    );
    (upstream, node)
}

#[test]
fn case_9_paused_bytes_count_when_the_next_class_starts() {
    let mut p = pfc(
        &[(1, 6000), (0, 1000), (1, 6000), (0, 1000), (0, 1000)],
        7000,
        40000,
        500,
        500,
    );
    let [paused, next, waiting, busy, other] = p.ids[..] else {
        panic!()
    };
    let (upstream, controller) = pause(&mut p, &[waiting], other, 6000);
    let route = &p
        .image
        .flows
        .iter()
        .find(|f| f.source.0 == 1)
        .unwrap()
        .route;
    let incoming = route[route.len() - 3];
    let q = &mut p.image.switch_states[p.slot].queues[0];
    q.in_service = Some(busy);
    q.queue.extend([paused, next]);
    let ingress = q
        .pfc_state_mut()
        .unwrap()
        .ingresses
        .iter_mut()
        .find(|i| i.controlled_link == incoming)
        .unwrap();
    ingress.occupancy_bytes[1] = 6000;
    schedule(
        &mut p.image,
        1000,
        EventKind::TxComplete,
        upstream,
        upstream,
        busy,
    );
    schedule(
        &mut p.image,
        1500,
        EventKind::RemoteArrival,
        upstream,
        controller,
        busy,
    );
    draw(&mut p, 1, u64::MAX);
    let run = p.start();
    let [r] = aqm(&run) else { panic!() };
    assert_eq!(
        (r.payload, r.queued_bytes_before, r.ecn_after),
        (next, 6000, true)
    );
    assert_eq!(p.queue(&run).queue, [paused]);
    assert_eq!(p.queue(&run).in_service, Some(next));
}

#[test]
fn case_2_a_full_pfc_buffer_vetoes_before_aqm() {
    let mut p = pfc(
        &[
            (1, 1000),
            (1, 1000),
            (1, 1000),
            (1, 1000),
            (1, 1000),
            (0, 1000),
        ],
        1000,
        4000,
        20,
        81,
    );
    let ids = p.ids.clone();
    let (upstream, controller) = pause(&mut p, &ids[..4], ids[5], 4000);
    schedule(
        &mut p.image,
        1000,
        EventKind::RemoteArrival,
        upstream,
        controller,
        ids[4],
    );
    let run = p.start();
    assert_eq!(run.summary.dropped_packets, 1);
    assert!(aqm(&run).is_empty());
}

#[test]
fn departure_uses_the_service_chosen_by_each_discipline() {
    for discipline in ["FIFO", "SP", "DRR", "WRR", "WFQ"] {
        let mut scenario = plain(7, discipline) + RAMP + DEPARTURE;
        for src in 1..7 {
            scenario += &pair(src, 0, src % 2, 1000, 2000);
        }
        let image = lower(&scenario).unwrap();
        let run = if discipline == "WFQ" {
            for backend in [Backend::Metal, Backend::Cuda] {
                assert!(
                    validate(&image, backend)
                        .unwrap_err()
                        .to_string()
                        .contains("WFQ")
                );
            }
            check_hosts(&image, None, ObservationMode::Full)
        } else {
            check(&image, None, ObservationMode::Full)
        };
        assert!(
            aqm(&run)
                .iter()
                .all(|r| r.key.phase == 2 || r.action == AqmTransitionAction::Drop)
        );
        assert!(
            aqm(&run)
                .iter()
                .any(|r| r.action == AqmTransitionAction::Mark)
        );
        assert_eq!(run.summary.received_bytes, 12000);
    }
}

#[test]
fn a_rate_dependent_ramp_can_mark_swift_beside_selective() {
    let swift = include_str!("../accept/StagesSwift.toml")
        .split_once("[[flow]]")
        .unwrap()
        .1;
    let scenario = plain(3, "FIFO")
        + DEPARTURE
        + "ecn_capacity_bytes = 10000\necn_by_rate = [{ rate_bps = 100000000000, kmin_bytes = 1, kmax_bytes = 1, pmax = 1.0 }]\n"
        + &pair(0, 2, 0, 1000, 4000)
        + "\n[[flow]]"
        + swift;
    let image = lower(&scenario).unwrap();
    let run = check(&image, None, ObservationMode::Full);
    assert!(
        run.observed_packets
            .iter()
            .any(|p| matches!(p.kind, PacketKind::SwiftData(_)) && p.ecn_marked)
    );
}

#[test]
fn a_trimmed_mark_survives_spraying_and_a_cut() {
    let mut scenario = SPRAY
        .replace("[switch.trim]", &format!("{DEPARTURE}[switch.trim]"))
        .replace(
            "kmin_bytes = 3000, kmax_bytes = 4000, pmax = 0.5",
            "kmin_bytes = 1, kmax_bytes = 1, pmax = 1.0",
        );
    for (src, dst) in [(0, 9), (4, 13), (1, 13), (5, 13)] {
        scenario += &pair(src, dst, 0, 1000, 30000);
    }
    let image = lower(&scenario).unwrap();
    let cut = (3..=40)
        .map(|i| i * 1000)
        .find(|&t| {
            let run = run_scalar(&image, Some(t)).unwrap();
            ports(&run).any(|q| !q.high.is_empty())
                && run
                    .resident_packets
                    .iter()
                    .any(|p| p.ecn_marked && matches!(p.kind, PacketKind::RoceTrimmed(_)))
        })
        .unwrap();
    let run = check_resume(&image, cut);
    assert!(
        aqm(&run)
            .iter()
            .any(|r| r.action == AqmTransitionAction::Trim && r.ecn_before && r.ecn_after)
    );
}

#[cfg(feature = "viz")]
#[test]
fn the_viewer_counts_at_service_and_refuses_two_fifos() {
    use days_executor::viz::{self, Record, VizObserver};
    let mut scenario = plain(5, "FIFO") + RAMP + DEPARTURE;
    for i in 1..5 {
        scenario += &pair(i, 0, 0, 2000, 2000);
    }
    let image = lower(&scenario).unwrap();
    let end = Some(5000);
    let expected = run_scalar_with_observations(&image, end, ObservationMode::Full).unwrap();
    let count = aqm(&expected)
        .iter()
        .filter(|r| r.action == AqmTransitionAction::Mark)
        .count();
    assert!(count > 0);
    let trimmed = lower(INCAST).unwrap();
    for metal in [false, cfg!(all(feature = "metal", target_vendor = "apple"))] {
        let (tap, mut rx) = VizObserver::channel(vec![], 128);
        let mut tap = tap.with_host_headroom(16 << 20);
        let run = |img: &SimulationImage, tap: &mut VizObserver| -> Result<RunResult, String> {
            #[cfg(all(feature = "metal", target_vendor = "apple"))]
            if metal {
                return viz::run_metal(img, end, MetalConfig::default(), Some(tap))
                    .map(|r| r.result)
                    .map_err(|e| e.to_string());
            }
            viz::run_cpu(
                img,
                end,
                CpuConfig {
                    workers: 1,
                    ..Default::default()
                },
                Some(tap),
            )
            .map(|r| r.result)
            .map_err(|e| e.to_string())
        };
        let result = run(&image, &mut tap).unwrap();
        assert_eq!(result, run_scalar(&image, end).unwrap());
        tap.confirm(&result);
        let mut marks = 0;
        while let Some(record) = rx.try_recv() {
            if let Record::Round(round) = record {
                marks += round.rows.iter().map(|r| r.marks as usize).sum::<usize>();
            }
        }
        assert_eq!(marks, count, "Metal {metal}");
        let (mut tap, _) = VizObserver::channel(vec![], 4);
        assert!(run(&trimmed, &mut tap).unwrap_err().contains("switch.trim"));
        if !cfg!(all(feature = "metal", target_vendor = "apple")) {
            break;
        }
    }
}
