//! NSCC in the event engines. The pure controller vectors live in executor/tests/nscc.rs.
use days::scenario::{CompileError, compile_config};
use days_executor::*;
use std::num::NonZeroUsize;

fn lower(text: &str) -> Result<SimulationImage, CompileError> {
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(file.path(), text).unwrap();
    compile_config(file.path())
}

fn same(expected: &RunResult, actual: &RunResult) {
    assert_eq!(expected.summary, actual.summary);
    assert_eq!(
        state_digest(expected, NonZeroUsize::MIN),
        state_digest(actual, NonZeroUsize::MIN)
    );
    assert_eq!(expected, actual);
    assert_eq!(format!("{expected:?}"), format!("{actual:?}"));
}

fn check(image: &SimulationImage, cut: Option<u64>) -> RunResult {
    for mode in [ObservationMode::Summary, ObservationMode::Full] {
        let mut result = run_scalar_with_observations(image, cut, mode).unwrap();
        for workers in [1, 4] {
            let cpu = run_cpu_with_observations(
                image,
                cut,
                CpuConfig {
                    workers,
                    ..Default::default()
                },
                mode,
            )
            .unwrap();
            same(&result, &cpu.result);
        }
        result.diagnostics = None;
        #[cfg(all(feature = "metal", target_vendor = "apple"))]
        same(
            &result,
            &run_metal_with_observations(image, cut, MetalConfig::default(), mode)
                .unwrap()
                .result,
        );
        #[cfg(feature = "cuda")]
        same(
            &result,
            &run_cuda_with_observations(image, cut, CudaConfig::default(), mode)
                .unwrap()
                .result,
        );
        if mode == ObservationMode::Full {
            return result;
        }
    }
    unreachable!()
}

const BASE: &str = r#"
seed = 42
edges = [[0, 3], [1, 3], [2, 3]]
hosts = [0, 1, 2]
duration = 0.001
[switch]
port_rate = 100000000000
capacity = 32
discipline = "FIFO"
drop = "TailDrop"
[link]
propagation_ns = 1000
"#;

const PAIR: &str = r#"
[[flow]]
flow_type = "RoCE"
graph = [[0, 1]]
priority = 1
[flow.traffic]
initial_delay = 0.0
size = 9000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 4000, high = 4000 }
[flow.traffic.roce]
congestion_control = "nscc"
recovery = "selective"
reorder_packets = 128
retry_limit = 7
retransmit_timeout_ns = 20000
feedback_priority = 2
ack_size_bytes = 64
[flow.traffic.nscc]
base_rtt_ns = 12000
"#;

const TRIM: &str = "\n[switch.trim]\ntrimmed_capacity_bytes = 4096\n";

#[test]
fn no_room_added_to_ordinary_hosts_or_packets() {
    assert_eq!(size_of::<HostSelectiveRoceState>(), 32);
    assert_eq!(size_of::<RoceSelectiveSenderState>(), 120);
    assert_eq!(size_of::<RoceSelectiveReceiverState>(), 80);
    assert_eq!(size_of::<HostState>(), 208);
    assert_eq!(size_of::<PacketKind>(), 32);
    assert_eq!(size_of::<PacketDescriptor>(), 64);
    assert_eq!(size_of::<RunResult>(), 432);
}

#[test]
fn one_flow_counts_the_short_tail_and_returns_the_feedback_class() {
    for trim in ["", TRIM] {
        let image = lower(&format!("{BASE}{trim}{PAIR}")).unwrap();
        let run = check(&image, None);
        assert_eq!(run.summary.received_bytes, 9000);
        let mut acks = 0;
        for p in &run.observed_packets {
            if let PacketKind::RoceNsccAck(_) = p.kind {
                assert_eq!(p.size_bytes, 64);
                assert!(p.kind.is_roce_control());
                assert_eq!(image.flows[0].packet_priority(p.kind), 2);
                acks += 1;
            }
        }
        assert_eq!(acks, 3);
    }
}

#[test]
fn rejects_invalid_combinations_by_name() {
    let config = format!("{BASE}{PAIR}");
    let other = config.replace("\"nscc\"", "\"none\"");
    for (bad, why) in [
        (other.clone(), "flow.traffic.nscc"),
        (config.replace("selective", "go_back_n"), "selective"),
        (
            config.replace("feedback_priority", "window_bytes = 1\nfeedback_priority"),
            "window_bytes",
        ),
        (
            config.replace(
                "feedback_priority",
                "variable_window = true\nfeedback_priority",
            ),
            "variable_window",
        ),
        (config.replace("12000", "0"), "base_rtt_ns"),
        (config.replace("12000", "4294967296"), "base_rtt_ns"),
        (config.replace("0.001", "2200.0"), "stop time"),
        (config.replace("0.0\nsize", "2200.0\nsize"), "delay"),
        (config.replace("9000", "1099511627776"), "NSCC"),
        (
            config
                .split("[flow.traffic.nscc]")
                .next()
                .unwrap()
                .to_owned(),
            "flow.traffic.nscc",
        ),
        (format!("{config}\n[flow.traffic.hpcc]\n"), "hpcc"),
        (format!("{config}\n[flow.traffic.swift]\n"), "swift"),
        (
            format!("{config}\ntarget_qdelay_ns = 0\n"),
            "target_qdelay_ns",
        ),
        (
            format!("{config}\nqa_threshold_ns = 0\n"),
            "qa_threshold_ns",
        ),
    ] {
        let message = lower(&bad).unwrap_err().to_string();
        assert!(message.contains(why), "{why} missing from {message}");
    }
    let plain = other.split("[flow.traffic.nscc]").next().unwrap();
    assert_eq!(
        check(&lower(plain).unwrap(), None).summary.received_bytes,
        9000
    );
}

fn checkpoint(image: &SimulationImage, run: &RunResult) -> SimulationImage {
    let mut next = image.clone();
    next.host_states.clone_from(&run.host_states);
    next.switch_states.clone_from(&run.switch_states);
    next.initial_packets.clone_from(&run.resident_packets);
    next.initial_events.clone_from(&run.pending_events);
    if let Some(s) = &mut next.spray {
        let cut = run.spray.as_ref().unwrap();
        s.flows.clone_from(&cut.flows);
        s.packet_choices.clone_from(&cut.packet_choices);
    }
    next
}

fn sender(hosts: &[HostState], id: u64) -> &nscc::NsccSender {
    hosts
        .iter()
        .find_map(|h| h.roce_selective.as_ref()?.nscc()?.senders.get(&FlowId(id)))
        .unwrap()
}

fn control_mut(image: &mut SimulationImage) -> &mut nscc::NsccSender {
    image
        .host_states
        .iter_mut()
        .find_map(|h| {
            h.roce_selective
                .as_mut()?
                .parts_mut()
                .1?
                .senders
                .get_mut(&FlowId(0))
        })
        .unwrap()
}

fn rejected(image: &SimulationImage, reason: &str) {
    for backend in [
        Backend::Scalar,
        Backend::Cpu { workers: 4 },
        Backend::Metal,
        Backend::Cuda,
    ] {
        let err = validate(image, backend).unwrap_err().to_string();
        assert!(err.contains(reason), "{backend}: {err} (wanted {reason})");
    }
}

#[test]
fn nscc_config_and_rings_are_checked_at_import() {
    let image = lower(&format!("{BASE}{PAIR}")).unwrap();
    let c = sender(&image.host_states, 0);
    assert_eq!(
        c.config,
        nscc::NsccConfig::new(100_000_000_000, 4000, 12000, 12000, 48000).unwrap()
    );
    assert_eq!(c.state, nscc::NsccState::new(&c.config, 0));
    let corruptions: &[fn(&mut nscc::NsccSender)] = &[
        |c| c.resent = Box::default(),
        |c| c.resent_often = Box::default(),
        |c| c.resent_often[0] = 1,
        |c| c.resent[0] = 1,
        |c| c.config.link_bps += 1,
        |c| c.config.bdp_bytes += 1,
        |c| c.config.mtu_bytes = 0,
        |c| c.state.avg_delay_q16 = u64::MAX,
        |c| c.state.inc_bytes = 1,
        |c| c.state.bytes_ignored = u64::MAX,
        |c| c.state.prev_rcvd_units = 1,
        |c| c.state.inflight = i64::MAX,
        |c| c.state.cwnd = 0,
        |c| c.state.max_wnd = u64::MAX,
    ];
    for change in corruptions {
        let mut bad = image.clone();
        change(control_mut(&mut bad));
        rejected(&bad, "NSCC");
    }
    let mut bad = image.clone();
    bad.stop_time_ns = nscc::MAX_TIME_NS + 1;
    rejected(&bad, "NSCC");
    let mut bad = image.clone();
    let g = &mut bad.host_states[0].generators[0];
    let FlowGeneratorKind::Roce(pair) = &mut g.kind else {
        unreachable!()
    };
    pair.window_bytes = 4000;
    rejected(&bad, "NSCC");
    let result = check(&image, None);
    let state = sender(&result.host_states, 0).state;
    assert_eq!(state.prev_rcvd_units, 36);
    assert_eq!(state.inflight, -216);
    assert_eq!(result.summary.feedback_packets, 3);
}

#[test]
fn closed_window_and_an_ack_on_the_wire_resume() {
    let image = lower(&format!("{BASE}{}", PAIR.replace("12000", "240"))).unwrap();
    let done = check(&image, None);
    let run = check(&image, Some(5500));
    let sender = sender(&run.host_states, 0);
    assert!(!nscc::can_send(&sender.config, &sender.state));
    assert_eq!(sender.state.inflight, 4000);
    let next = checkpoint(&image, &run);
    let ack = next
        .initial_packets
        .iter()
        .position(|p| matches!(p.kind, PacketKind::RoceNsccAck(_)))
        .unwrap();
    let PacketKind::RoceNsccAck(header) = next.initial_packets[ack].kind else {
        unreachable!()
    };
    assert!(header.departed());
    assert_eq!(header.time_ns(), 0);
    assert_eq!(header.rcvd_units, 16);
    let resumed = check(&next, None);
    assert_eq!(resumed.host_states, done.host_states);
    assert_eq!(resumed.switch_states, done.switch_states);
    assert_eq!(resumed.pending_events, done.pending_events);
    assert_eq!(resumed.resident_packets, done.resident_packets);
    let mut bad = next.clone();
    for corrupt in [
        RoceNsccAckHeader {
            stamp: header.stamp ^ (1 << 41),
            ..header
        },
        RoceNsccAckHeader {
            stamp: header.stamp | (1 << 44),
            ..header
        },
        RoceNsccAckHeader {
            stamp: header.stamp | 10000,
            ..header
        },
        RoceNsccAckHeader {
            rcvd_units: 17,
            ..header
        },
        RoceNsccAckHeader {
            expected_ord: 2,
            ..header
        },
        RoceNsccAckHeader {
            stamp: header.stamp - (1 << 48),
            ..header
        },
    ] {
        bad.initial_packets[ack].kind = PacketKind::RoceNsccAck(corrupt);
        rejected(&bad, "RoCE");
    }
    bad.initial_packets[ack].kind = PacketKind::RoceSelectiveAck(header.selective(4000, 9000));
    rejected(&bad, "RoCE");
    bad.initial_packets[ack].kind = PacketKind::RoceNsccAck(header);
    bad.initial_packets[ack].size_bytes += 1;
    rejected(&bad, "ack_size_bytes");
}

#[test]
fn future_data_timestamp_cannot_be_subtracted_at_the_receiver() {
    let image = lower(&format!("{BASE}{PAIR}")).unwrap();
    let cut = check(&image, Some(100));
    let mut next = checkpoint(&image, &cut);
    check(&next, None);
    let data = next
        .initial_packets
        .iter_mut()
        .find(|p| matches!(p.kind, PacketKind::RoceData(_)))
        .unwrap();
    let PacketKind::RoceData(h) = &mut data.kind else {
        unreachable!()
    };
    h.sent_time_ns = u64::MAX;
    rejected(&next, "RoCE");
}

fn blocker(from: u64, start: &str) -> String {
    PAIR.split("[flow.traffic.nscc]")
        .next()
        .unwrap()
        .replace("[[0, 1]]", &format!("[[{from}, 2]]"))
        .replace("nscc", "none")
        .replace("0.0\nsize", &format!("{start}\nsize"))
        .replace("9000", "16000")
        .replace("4000", "16000")
}

#[test]
fn a_queued_ack_is_stamped_when_selected_even_after_resume() {
    let config = format!(
        "{BASE}{}{}",
        PAIR.replace("12000", "240"),
        blocker(1, "0.000005")
    );
    let image = lower(&config).unwrap();
    let done = check(&image, None);
    let run = check(&image, Some(5500));
    let mut next = checkpoint(&image, &run);
    let ix = next
        .initial_packets
        .iter()
        .position(|p| matches!(p.kind, PacketKind::RoceNsccAck(_)))
        .unwrap();
    let p = next.initial_packets[ix];
    let PacketKind::RoceNsccAck(header) = p.kind else {
        unreachable!()
    };
    assert!(run.host_states[1].queue.contains(&p.id));
    assert!(!header.departed());
    assert_eq!(header.time_ns(), 5280);
    assert!(!nscc::can_send(
        &sender(&run.host_states, 0).config,
        &sender(&run.host_states, 0).state
    ));
    let resumed = check(&next, None);
    assert_eq!(resumed.host_states, done.host_states);
    assert_eq!(resumed.switch_states, done.switch_states);
    assert_eq!(resumed.pending_events, done.pending_events);
    let stamped = header.depart(6280).unwrap();
    assert_eq!(stamped.time_ns(), 1000);
    // A departure record cannot yet supply the stamped descriptor during service.
    let busy = check(&next, Some(6281));
    let in_service = busy.resident_packets.iter().find(|a| a.id == p.id).unwrap();
    assert_eq!(in_service.kind, PacketKind::RoceNsccAck(stamped));
    let finished = check(&checkpoint(&next, &busy), None);
    assert_eq!(finished.host_states, done.host_states);
    assert_eq!(finished.switch_states, done.switch_states);
    assert_eq!(finished.pending_events, done.pending_events);
    for r in [&done, &resumed, &busy, &finished] {
        let observed = r.observed_packets.iter().find(|a| a.id == p.id).unwrap();
        assert_eq!(observed.kind, PacketKind::RoceNsccAck(stamped));
    }
    next.initial_packets[ix].kind = PacketKind::RoceNsccAck(stamped);
    rejected(&next, "RoCE");
}

#[test]
fn producer_records_the_controller_and_ack_words() {
    let mut image = lower(&format!("{BASE}{PAIR}")).unwrap();
    let (result, witnesses) = run_scalar_with_witnesses(&image, None).unwrap();
    assert!(witnesses.transport.sources.contains(",nscc\n"));
    assert!(
        witnesses
            .packets
            .lines()
            .any(|row| row.contains(",roce_nscc_ack,64,0,16,,0,4000,0,")),
        "{}",
        witnesses.packets
    );
    let (_, capture) =
        run_scalar_with_certificate_capture(&image, None, CaptureRequest::taildrop_only()).unwrap();
    assert!(
        taildrop_transitions_csv(&capture, &result, &image)
            .unwrap()
            .contains("roce_nscc_ack")
    );
    let err =
        run_scalar_with_certificate_capture(&image, None, CaptureRequest::ecmp_only()).unwrap_err();
    assert!(err.to_string().contains("NSCC"));
    control_mut(&mut image).state.inflight = 1;
    assert!(
        ensure_from_zero_image(&image)
            .unwrap_err()
            .to_string()
            .contains("NSCC")
    );
}

#[path = "nscc/examples.rs"]
mod examples;

#[path = "nscc/network.rs"]
mod network;

#[test]
fn imported_report_cannot_claim_an_unsent_packet_or_forget_the_cumulative_prefix() {
    let image = lower(&format!("{BASE}{PAIR}")).unwrap();
    let r = check(&image, Some(5500));
    let mut next = checkpoint(&image, &r);
    let at = next
        .initial_packets
        .iter()
        .position(|p| matches!(p.kind, PacketKind::RoceNsccAck(_)))
        .unwrap();
    let PacketKind::RoceNsccAck(h) = next.initial_packets[at].kind else {
        unreachable!()
    };
    for bad in [
        RoceNsccAckHeader { rcvd_units: 1, ..h },
        RoceNsccAckHeader {
            sack_bitmap: 1,
            ..h
        },
        RoceNsccAckHeader {
            sack_bitmap: 1 << 63,
            ..h
        },
        RoceNsccAckHeader {
            stamp: h.stamp & ((1 << 48) - 1),
            ..h
        },
    ] {
        next.initial_packets[at].kind = PacketKind::RoceNsccAck(bad);
        rejected(&next, "RoCE");
    }
}

#[test]
fn a_checkpoint_keeps_the_arrival_time_in_range() {
    let image = lower(&format!("{BASE}{PAIR}")).unwrap();
    let r = check(&image, Some(800));
    let mut next = checkpoint(&image, &r);
    let event = next
        .initial_events
        .iter_mut()
        .find(|e| e.kind == EventKind::RemoteArrival)
        .unwrap();
    event.key.time_ns = nscc::MAX_TIME_NS + 1;
    next.initial_events.sort_unstable_by_key(|e| e.key);
    rejected(&next, "NSCC");
}

#[test]
fn a_timeout_only_charges_new_repairs_and_two_resends_saturate_the_ring() {
    let image = lower(&format!("{BASE}{}", PAIR.replace("20000", "800"))).unwrap();
    let early = check(&image, Some(3000));
    let c = sender(&early.host_states, 0);
    assert_eq!(c.resends(0), 2);
    let mut next = checkpoint(&image, &early);
    let whole = check(&image, None);
    let resumed = check(&next, None);
    assert_eq!(resumed.host_states, whole.host_states);
    assert_eq!(sender(&whole.host_states, 0).resends(0), 2);
    let c = control_mut(&mut next);
    c.resent[0] = 0;
    rejected(&next, "NSCC");
}

#[test]
fn byte_budget_includes_repairs_even_at_extreme_rates() {
    let text = format!("{BASE}{PAIR}")
        .replace("100000000000", "5000000000000000")
        .replace("4000", "525000")
        .replace("9000", "525000")
        .replace("12000", "1");
    let image = lower(&text).unwrap();
    assert_eq!(check(&image, None).summary.received_bytes, 525000);
    let mut extreme = image;
    extreme.stop_time_ns = nscc::MAX_TIME_NS;
    rejected(&extreme, "NSCC");
}
