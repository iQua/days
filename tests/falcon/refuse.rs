//! What Falcon does not support is refused by name, and an inconsistent image too.
use super::*;

const ENGINES: [Backend; 2] = [Backend::Scalar, Backend::Cpu { workers: 4 }];

#[track_caller]
fn refused(image: &SimulationImage, why: &str) {
    for backend in ENGINES {
        let message = validate(image, backend).unwrap_err().to_string();
        assert!(message.contains(why), "{backend:?}: {message}");
    }
}

fn single() -> String {
    format!("{BASE}{}", flow(0, 1, 9_500, ""))
}

#[test]
fn a_configuration_without_support_is_refused_by_name() {
    let text = single();
    let falcon = "[flow.traffic.falcon]";
    let swap = |from: &str, to: &str| {
        assert!(text.contains(from), "{from}");
        text.replace(from, to)
    };
    let routing = "\n[routing]\npolicy = \"Spray\"\nspray = \"random\"\n[link]";
    let credit = "[link]\nmode = \"Credit\"\n[link.credit]\ninitial_credits = 4\nunit_bytes = 1000\ncoalesce_units = 2\n[link]";
    for (bad, why) in [
        (swap("\"falcon\"", "\"none\""), "`[flow.traffic.falcon]`"),
        (swap("\"falcon\"", "\"dcqcn\""), "`[flow.traffic.falcon]`"),
        (text.split(falcon).next().unwrap().to_owned(), falcon),
        (
            format!("{text}[flow.traffic.hpcc]\nbase_rtt_ns = 1\n"),
            "hpcc",
        ),
        (format!("{text}[flow.traffic.swift]\n"), "swift"),
        (
            format!("{text}[flow.traffic.nscc]\nbase_rtt_ns = 1\n"),
            "nscc",
        ),
        (
            swap("feedback_priority = 2", "ack_size_bytes = 64"),
            "ack_size_bytes",
        ),
        (
            swap("feedback_priority = 2", "recovery = \"selective\""),
            "recovery",
        ),
        (
            swap("retransmit_timeout_ns = 100000", ""),
            "retransmit_timeout_ns",
        ),
        (
            swap("hop_ns = 0", "hop_ns = 0\nooo_threshold = 128"),
            "ooo_threshold",
        ),
        (swap("duration = 0.01", "duration = 5000000000.0"), "Falcon"),
        (swap("[link]", routing), "spraying"),
        (
            swap("[link]\n", &credit.replace("\n[link]", "\n"))
                .replace("propagation_ns = 1000\n", ""),
            "credits",
        ),
        (format!("{text}[flow.traffic.falcon.plb]\n"), "PLB"),
        (
            format!("{text}[flow.traffic.falcon.plb]\nattempt_threshold = 0\n"),
            "`flow.traffic.falcon.plb.attempt_threshold`",
        ),
    ] {
        let message = lower(&bad).unwrap_err().to_string();
        assert!(message.contains(why), "{why}: {message}");
    }
    lower(&text).unwrap();
    // The same flows without Falcon.
    let hpcc = include_str!("../../configs/roce/hpcc_int.toml");
    let hpcc = format!("[[flow]]{}", hpcc.split("[[flow]]").nth(1).unwrap());
    let both = format!("{text}\n{}", hpcc.replace("[[0, 1]]", "[[2, 1]]"));
    let message = lower(&both).unwrap_err().to_string();
    assert!(message.contains("HPCC"), "{message}");
    lower(&format!("{BASE}{hpcc}")).unwrap();
}

#[test]
fn a_manifest_and_partitions_are_refused() {
    use days::scenario::compile_config_with_ecmp_manifest;
    use days_executor::partition::{PartitionPolicy, PartitionedConfig, run_partitioned};
    let tree = PLB
        .replace("[flow.traffic.falcon.plb]", "")
        .replace("attempt_threshold = 2", "")
        .replace("[switch]", "[routing]\npolicy = \"FatTreeEcmp\"\n[switch]");
    let error = compile_config_with_ecmp_manifest(file_for(&tree).path())
        .unwrap_err()
        .to_string();
    assert!(error.contains("Falcon"), "{error}");
    let image = lower(&tree).unwrap();
    finished(&check(&image, None));
    let config = PartitionedConfig::cpu(2, PartitionPolicy::Lpt, CpuConfig::default());
    let error = run_partitioned(&image, None, &config, ObservationMode::Summary)
        .unwrap_err()
        .to_string();
    assert!(error.contains("Falcon"), "{error}");
}

fn falcon_ends(image: &mut SimulationImage) -> impl Iterator<Item = &mut FalconHost> {
    image
        .host_states
        .iter_mut()
        .filter_map(|host| host.falcon_mut())
}

fn first_sender(image: &mut SimulationImage) -> &mut falcon::FalconSender {
    falcon_ends(image)
        .find_map(|host| host.senders.values_mut().next())
        .unwrap()
}

fn first_receiver(image: &mut SimulationImage) -> &mut falcon::FalconReceiver {
    falcon_ends(image)
        .find_map(|host| host.receivers.values_mut().next())
        .unwrap()
}

/// A cut in which an extended ACK is on its way, with the text of its scenario.
fn with_extended_ack() -> SimulationImage {
    let image = lower(INCAST).unwrap();
    (10_000..200_000)
        .step_by(500)
        .find_map(|cut| {
            let run = run_scalar(&image, Some(cut)).unwrap();
            let mut packets = run.resident_packets.iter();
            packets
                .any(|p| matches!(p.kind, PacketKind::FalconExtendedAck(_)))
                .then(|| cut::checkpoint(&image, &run))
        })
        .unwrap()
}

#[test]
fn generic_feedback_cannot_target_a_falcon_sender() {
    let image = lower(&single()).unwrap();
    let mut saved = (4_000..30_000)
        .step_by(500)
        .find_map(|cut| {
            let run = run_scalar(&image, Some(cut)).unwrap();
            run.resident_packets
                .iter()
                .any(|p| matches!(p.kind, PacketKind::FalconAck(_)))
                .then(|| cut::checkpoint(&image, &run))
        })
        .unwrap();
    for backend in ENGINES {
        validate(&saved, backend).unwrap();
    }
    let ack = saved
        .initial_packets
        .iter_mut()
        .find(|packet| matches!(packet.kind, PacketKind::FalconAck(_)))
        .unwrap();
    ack.kind = PacketKind::Feedback;
    refused(&saved, "generic feedback on Falcon flow");
}

#[test]
fn a_held_ack_requires_its_reverse_channel() {
    let image = lower(&single()).unwrap();
    let mut saved = cut::checkpoint(&image, &run_scalar(&image, None).unwrap());
    assert!(saved.initial_events.is_empty());
    assert_eq!(
        saved.host_states[0].generators[0].next_emission.status,
        GeneratorStatus::Finished
    );
    let flow = &image.flows[0];
    let target = flow.target;
    let host = &mut saved.host_states[image.nodes[target.0 as usize].state_slot as usize];
    let key = EventKey {
        time_ns: saved.stop_time_ns - 100_000,
        phase: event_phase(EventKind::PacingTimer),
        origin_node: target,
        origin_seq: host.next_origin_seq,
    };
    host.next_origin_seq += 1;
    let receiver = host
        .falcon_mut()
        .unwrap()
        .receivers
        .get_mut(&flow.id)
        .unwrap();
    receiver.ack_timer_armed = true;
    receiver.ack_due_ns = Some(key.time_ns);
    saved.initial_events.push(Event {
        key,
        target,
        kind: EventKind::PacingTimer,
        payload: receiver.ack_timer_payload,
    });
    for backend in ENGINES {
        validate(&saved, backend).unwrap();
    }
    saved.channels.retain(|c| c.link != flow.reverse_route[0]);
    refused(&saved, "but no channel is declared");
}

#[test]
fn a_clamped_timeout_cannot_follow_a_pending_tick() {
    let keys = "min_cwnd_packets = 0.25\ninitial_fcwnd_packets = 0.5";
    let image = lower(&format!("{BASE}{}", flow(0, 1, 9_500, keys))).unwrap();
    let run = run_scalar(&image, Some(100)).unwrap();
    let mut saved = cut::checkpoint(&image, &run);
    // An armed tick can outlive the last frame that fit in the window.
    let host = &mut saved.host_states[0];
    let generator = &mut host.generators[0];
    let FlowGeneratorKind::Falcon(handle) = &mut generator.kind else {
        unreachable!()
    };
    handle.pacer_armed = true;
    generator.next_emission.status = GeneratorStatus::Scheduled;
    generator.next_emission.departure_time_ns = 100;
    let mut tick = image.initial_events[0];
    tick.key.time_ns = 100;
    tick.key.origin_seq = host.next_origin_seq;
    host.next_origin_seq += 1;
    saved.initial_events.insert(0, tick);
    for backend in ENGINES {
        validate(&saved, backend).unwrap();
    }

    // Moving both copies preserves the event count but forces the tick to replace a timeout.
    let FlowGeneratorKind::Falcon(handle) = &mut saved.host_states[0].generators[0].kind else {
        unreachable!()
    };
    let deadline = handle.timer_ns.as_mut().unwrap();
    let timeout = saved
        .initial_events
        .iter_mut()
        .find(|e| {
            e.kind == EventKind::RetransmissionTimeout && e.payload == handle.pacing_timer_payload
        })
        .unwrap();
    assert_eq!(timeout.key.time_ns, *deadline);
    *deadline += 1;
    timeout.key.time_ns = *deadline;
    refused(&saved, "pending timeout disagrees");
}

#[test]
fn saved_fabric_window_must_fit_the_configured_maximum() {
    let keys = "max_cwnd_packets = 4\ninitial_fcwnd_packets = 4\ninitial_ncwnd_packets = 4\nack_request_cwnd_packets = 4";
    let image = lower(&format!("{BASE}{}", flow(0, 1, 9_500, keys))).unwrap();
    let mut saved = cut::checkpoint(&image, &run_scalar(&image, Some(1)).unwrap());
    for backend in ENGINES {
        validate(&saved, backend).unwrap();
    }
    let sender = first_sender(&mut saved);
    assert_eq!(sender.window.next, 1);
    assert_eq!(sender.window.repeats.len(), 4);
    sender.control.fcwnd_q16 = 5 * swift::SWIFT_Q16;
    refused(&saved, "Falcon queue pair sender state is inconsistent");
}

#[test]
fn an_inconsistent_state_is_refused() {
    let image = lower(&single()).unwrap();
    let run = run_scalar(&image, Some(5_500)).unwrap();
    let image = cut::checkpoint(&image, &run);
    for backend in ENGINES {
        validate(&image, backend).unwrap();
    }
    let senders: &[fn(&mut falcon::FalconSender)] = &[
        |s| s.config.tx_window = 0,
        |s| s.config.max_early = 0,
        |s| s.packets += 1,
        |s| s.window.unacknowledged += 1,
        |s| s.window.lost += 1,
        |s| s.window.repeated += 1,
        |s| s.window.next += 1,
        |s| s.window.departures[1] = 12_345,
        |s| s.window.repeats = Box::default(),
        |s| s.control.fcwnd_q16 = 0,
        |s| s.control.rto_ns = 1,
        |s| s.last_activity_ns = u64::MAX,
    ];
    for (i, change) in senders.iter().enumerate() {
        println!("sender {i}");
        let mut bad = image.clone();
        change(first_sender(&mut bad));
        refused(&bad, "Falcon");
    }
    let receivers: &[fn(&mut falcon::FalconReceiver)] = &[
        |r| r.config.ack_timeout_ns += 1,
        |r| r.base += 100,
        |r| r.arrived[7] = 1,
        |r| r.pool.used_bytes += 1,
        |r| r.pool.ring = Box::default(),
        |r| r.t1_ns = u64::MAX,
        |r| r.ack_timer_armed = !r.ack_timer_armed,
        |r| r.ack_timer_payload = PayloadId(0),
    ];
    for (i, change) in receivers.iter().enumerate() {
        println!("receiver {i}");
        let mut bad = image.clone();
        change(first_receiver(&mut bad));
        refused(&bad, "Falcon");
    }
    let handles: &[fn(&mut FalconHandle)] = &[
        |h| h.timer_ns = None,
        |h| h.timer_ns = Some(1),
        |h| h.pacer_armed = !h.pacer_armed,
        |h| h.mtu_bytes += 1,
        |h| h.total_bytes += 1,
    ];
    for (i, change) in handles.iter().enumerate() {
        println!("handle {i}");
        let mut bad = image.clone();
        let mut generators = bad.host_states.iter_mut().flat_map(|h| &mut h.generators);
        let FlowGeneratorKind::Falcon(handle) = &mut generators.next().unwrap().kind else {
            unreachable!()
        };
        change(handle);
        refused(&bad, "");
    }
    // An end is missing.
    let mut bad = image.clone();
    falcon_ends(&mut bad).for_each(|host| host.receivers.clear());
    refused(&bad, "Falcon");
    let mut bad = image.clone();
    falcon_ends(&mut bad).for_each(|host| host.senders.clear());
    refused(&bad, "");
}

/// A pair that has sent nothing is as the compiler made it, also when its tick has come.
#[test]
fn an_unreleased_falcon_stage_is_blocked() {
    let mut image = lower(ALL_TO_ALL).unwrap();
    let (host, place) = image
        .host_states
        .iter()
        .enumerate()
        .find_map(|(i, h)| {
            h.generators
                .iter()
                .zip(&h.stages)
                .position(|(g, stage)| {
                    matches!(g.kind, FlowGeneratorKind::Falcon(_))
                        && stage.is_some_and(|s| !s.activated)
                })
                .map(|p| (i, p))
        })
        .unwrap();
    for status in [
        GeneratorStatus::Scheduled,
        GeneratorStatus::Stopped,
        GeneratorStatus::Finished,
    ] {
        image.host_states[host].generators[place]
            .next_emission
            .status = status;
        refused(&image, "before its release");
    }
}

#[test]
fn a_falcon_reply_requires_a_first_frame() {
    let mut image = lower(&single()).unwrap();
    let receiver = &mut image.host_states[1];
    let id = PayloadId::from_node_sequence(
        NodeId(1),
        image.nodes.len() as u64,
        receiver.next_payload_seq,
    )
    .unwrap();
    receiver.next_payload_seq += 1;
    image.initial_packets.push(PacketDescriptor {
        id,
        flow: FlowId(0),
        size_bytes: falcon::reply_bytes(falcon::FalconReplyKind::Ack),
        ecn_marked: false,
        kind: PacketKind::FalconAck(SwiftAckHeader {
            acknowledgment: 0,
            t1_ns: 0,
            meta: swift::pack_ack_meta(0, 0, true),
        }),
    });
    refused(&image, "inconsistent with its queue pair");
}

#[test]
fn a_pair_that_has_sent_nothing_is_that_of_the_start() {
    let image = lower(&single()).unwrap();
    let stages = lower(ALL_TO_ALL).unwrap();
    assert!(handles(&stages.host_states).any(|(_, handle)| !handle.pacer_armed));
    for backend in ENGINES {
        validate(&image, backend).unwrap();
        validate(&stages, backend).unwrap();
    }
    let changes: &[fn(&mut SimulationImage)] = &[
        |i| first_sender(i).departures = 1,
        |i| first_sender(i).rack_limit = 1,
        |i| first_sender(i).tlp_pto_ns = 1,
        |i| first_sender(i).probed = true,
        |i| first_sender(i).control.has_sent = true,
        |i| first_sender(i).control.nic_marker_ns = 1,
        |i| first_sender(i).control.fcwnd_q16 += 1,
        |i| first_sender(i).window.repeats[1].early = 1,
        |i| first_receiver(i).label = 1,
        |i| first_receiver(i).own = true,
        |i| first_receiver(i).pool.packets_ema_q16 = 1,
        |i| first_receiver(i).ack_due_ns = Some(u64::MAX),
    ];
    let accepted: Vec<_> = (0..changes.len())
        .filter(|&i| {
            let mut bad = image.clone();
            changes[i](&mut bad);
            ENGINES.iter().any(|&b| validate(&bad, b).is_ok())
        })
        .collect();
    assert!(accepted.is_empty(), "accepted: {accepted:?}");
}

#[test]
fn a_bitmap_belongs_to_its_extended_ack() {
    let image = with_extended_ack();
    for backend in ENGINES {
        validate(&image, backend).unwrap();
    }
    let rows = |image: &mut SimulationImage, change: &mut dyn FnMut(&mut SackReplies)| {
        falcon_ends(image).for_each(|host| change(&mut host.live));
        for queue in image.switch_states.iter_mut().flat_map(|s| &mut s.queues) {
            if let Some(SwitchLinkControl::Sack(port)) = &mut queue.pfc {
                change(&mut port.live);
            }
        }
    };
    let mut bad = image.clone();
    rows(&mut bad, &mut |live| live.clear());
    refused(&bad, "bitmap");
    let mut bad = image.clone();
    rows(&mut bad, &mut |live| {
        for row in live.values_mut() {
            // The bits of packets that have never left.
            *row = SackReply::of_bitmap([u64::MAX; 2]);
        }
    });
    refused(&bad, "bitmap");
    let mut bad = image.clone();
    for packet in &mut bad.initial_packets {
        if let PacketKind::FalconExtendedAck(header) = packet.kind {
            packet.kind = PacketKind::FalconAck(header);
        }
    }
    refused(&bad, "");
}

#[test]
fn a_run_without_falcon_has_no_trace_of_it() {
    let swift = include_str!("../../configs/roce/swift_example.toml");
    let image = lower(swift).unwrap();
    assert!(!format!("{image:?}").contains("alcon"));
    let run = check(&image, None);
    assert!(!format!("{run:?}").contains("alcon"));
    let image = lower(&single()).unwrap();
    assert!(format!("{image:?}").contains("falcon: FalconHost"));
}

#[cfg(feature = "viz")]
#[test]
fn the_viewer_refuses_falcon() {
    use days_executor::viz::{self, VizObserver};
    let image = lower(&single()).unwrap();
    let cpu = CpuConfig {
        workers: 1,
        ..CpuConfig::default()
    };
    let (tap, _rx) = VizObserver::channel(vec![], 128);
    let mut tap = tap.with_host_headroom(16 << 20);
    let error = viz::run_cpu(&image, None, cpu, Some(&mut tap)).unwrap_err();
    assert!(error.to_string().contains("Falcon"), "{error}");
    viz::run_cpu(&image, None, cpu, None).unwrap();
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    {
        let (tap, _rx) = VizObserver::channel(vec![], 128);
        let mut tap = tap.with_host_headroom(16 << 20);
        let error = viz::run_metal(&image, None, MetalConfig::default(), Some(&mut tap));
        let error = error.unwrap_err().to_string();
        assert!(error.contains("Falcon"), "{error}");
    }
}

/// The marking and TailDrop records, and the packets of the witnesses, have a name for each kind.
#[test]
fn the_certificates_name_the_packets_of_falcon() {
    let image = lower(INCAST).unwrap();
    let request = CaptureRequest::taildrop_only();
    let (result, capture) = run_scalar_with_certificate_capture(&image, None, request).unwrap();
    let csv = taildrop_transitions_csv(&capture, &result, &image).unwrap();
    let (witnessed, witness) = run_scalar_with_witnesses(&image, None).unwrap();
    same(&result, &witnessed);
    for text in [&csv, &witness.packets] {
        for kind in [",falcon_data,", ",falcon_ack,", ",falcon_eack,"] {
            assert!(text.contains(kind), "{kind}");
        }
    }
    let run = run_scalar(&image, Some(50_000)).unwrap();
    let resumed = cut::checkpoint(&image, &run);
    let error = run_scalar_with_certificate_capture(&resumed, None, request).unwrap_err();
    assert!(error.to_string().contains("from-zero"), "{error}");
}
