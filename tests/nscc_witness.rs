//! A selective pair with one short tail. Its first two frames were trimmed.
//! Take every cut from a fresh Scalar run, with no synthetic events or state.

use days::scenario::compile_config;
use days_executor::{
    ArrivalDisposition, Backend, FlowGeneratorKind, FlowId, HostState, MechanismTransitionRecord,
    ObservationMode, PacketKind, RoceNackReason, RoceSelectiveSenderKind as Kind,
    RoceSelectiveTransitionRecord as Transition, RunResult, SimulationImage,
    run_scalar_with_observations, validate,
};
use serde_json::{Value, json};

const FLOW: FlowId = FlowId(2);

fn run(image: &SimulationImage, stop: Option<u64>) -> RunResult {
    run_scalar_with_observations(image, stop, ObservationMode::Full).unwrap()
}

// A checkpoint carries only the image's live state and future work.
fn checkpoint(image: &SimulationImage, now: u64, whole: &RunResult) -> SimulationImage {
    let mut next = image.clone();
    let cut = run(image, Some(now + 1));
    next.host_states = cut.host_states;
    next.switch_states = cut.switch_states;
    next.initial_events = cut.pending_events;
    next.initial_packets = cut.resident_packets;
    validate(&next, Backend::Scalar).unwrap();
    let resumed = run(&next, None);
    assert_eq!(resumed.host_states, whole.host_states);
    assert_eq!(resumed.switch_states, whole.switch_states);
    assert_eq!(resumed.pending_events, whole.pending_events);
    assert_eq!(resumed.resident_packets, whole.resident_packets);
    next
}

fn sender(hosts: &[HostState]) -> Value {
    let host = hosts
        .iter()
        .find(|h| h.nscc().is_some_and(|n| n.senders.contains_key(&FLOW)))
        .unwrap();
    let n = &host.nscc().unwrap().senders[&FLOW];
    let c = n.state;
    let q = host
        .roce_selective
        .as_ref()
        .unwrap()
        .senders
        .iter()
        .find(|s| s.flow == FLOW)
        .unwrap();
    let generator = host.generators.iter().find(|g| g.flow == FLOW).unwrap();
    let FlowGeneratorKind::Roce(pair) = &generator.kind else {
        panic!("expected RoCE")
    };
    assert_eq!(q.reorder_packets, 64);
    assert_eq!(q.pending_repair_count, q.pending_repairs[0].count_ones());
    assert!(!q.exhausted);
    json!({
        "una": q.una_ord, "high": q.high_ord, "acked": q.acked[0], "pending": q.pending_repairs[0],
        "generation": q.active_timer_generation, "deadline": pair.rto_deadline_ns,
        "retry": q.retry_count, "resent": n.resent[0], "often": n.resent_often[0],
        "control": {
            "cwnd": c.cwnd, "inflight": c.inflight, "baseRttNs": c.base_rtt_ns,
            "maxWnd": c.max_wnd, "achievedBytes": c.achieved_bytes, "receivedBytes": c.received_bytes,
            "fiCount": c.fi_count, "triggerQa": c.trigger_qa, "qaEndNs": c.qa_end_ns,
            "bytesToIgnore": c.bytes_to_ignore, "bytesIgnored": c.bytes_ignored,
            "incBytes": c.inc_bytes, "lastAdjustNs": c.last_adjust_ns, "increaseMode": c.increase_mode,
            "lastDecNs": c.last_dec_ns, "avgDelayQ16": c.avg_delay_q16, "prevRcvdUnits": c.prev_rcvd_units,
        },
    })
}

fn capture() -> Value {
    let image = compile_config("tests/nscc/witness.toml").unwrap();
    let whole = run(&image, None);
    let mut states = vec![sender(&image.host_states)];
    let mut times = Vec::new();
    let mut frames = Vec::new();
    let mut acks = Vec::new();
    let mut nacks = Vec::new();
    let mut restart = None;
    let mut resume = None;
    let packets = || whole.observed_packets.iter().filter(|p| p.flow == FLOW);
    let feedback = |id| {
        whole
            .arrivals
            .iter()
            .find(|a| a.disposition == ArrivalDisposition::Feedback && a.payload == id)
            .unwrap()
            .time_ns
    };

    for event in &whole.diagnostics.as_ref().unwrap().mechanism_transitions {
        let MechanismTransitionRecord::RoceSelective(step) = event else {
            continue;
        };
        if step.flow() != FLOW {
            continue;
        }
        let now = step.key().time_ns;
        let cut = checkpoint(&image, now, &whole);
        match **step {
            Transition::Receiver(r) => {
                let id = r.feedback_payload.unwrap();
                let packet = cut.initial_packets.iter().find(|p| p.id == id).unwrap();
                let PacketKind::RoceNsccAck(h) = packet.kind else {
                    panic!("expected NSCC ACK")
                };
                assert!(h.departed());
                assert_eq!(
                    Some(h.selective(r.mtu_bytes, r.total_bytes)),
                    r.feedback_ack
                );
                assert_eq!(packets().find(|p| p.id == id).unwrap().kind, packet.kind);
                let received = cut
                    .host_states
                    .iter()
                    .find_map(|s| s.nscc()?.received.get(&FLOW))
                    .unwrap();
                acks.push(json!({
                    "arrival": now, "feedback": feedback(id), "psn": r.packet_psn,
                    "bytes": r.packet_bytes, "sent": r.packet_sent_time_ns,
                    "again": r.packet_retransmission, "ce": r.packet_ce, "received": received,
                    "expected": h.expected_ord, "bitmap": h.sack_bitmap, "units": h.rcvd_units,
                    "stamp": h.stamp,
                }));
            }
            Transition::Sender(r) => {
                let state = sender(&cut.host_states);
                match r.kind {
                    Kind::Tick => {
                        assert_eq!(now, 0);
                        continue;
                    }
                    Kind::Frame => {
                        let frame = r.emitted.unwrap();
                        frames.push(json!({"now":now, "stop":r.end_ns.unwrap(), "psn":frame.psn,
                            "bytes":frame.bytes, "again":frame.retransmission}));
                        if let Some(prior) = restart.take() {
                            resume = Some(sender(&run(&prior, Some(now + 1)).host_states));
                        }
                    }
                    Kind::Timeout => assert_eq!(r.before.rto_deadline_ns, Some(now)),
                    Kind::Nack => {
                        let h = packets()
                            .find_map(|p| match p.kind {
                                PacketKind::RoceSelectiveNack(h) if feedback(p.id) == now => {
                                    Some(h)
                                }
                                _ => None,
                            })
                            .unwrap();
                        assert_eq!(h.reason, RoceNackReason::Trimmed);
                        assert_eq!(r.input_nack_psn, Some(h.acknowledgment));
                        nacks.push(
                            json!({"now":now, "psn":h.acknowledgment, "sent":h.echoed_sent_time_ns,
                            "bytes":h.acknowledged_bytes, "again":h.retransmission}),
                        );
                        if r.after.pending_repair_count > r.before.pending_repair_count {
                            restart = Some(cut);
                        }
                    }
                    Kind::Ack => assert!(acks.iter().any(|a| a["feedback"] == now)),
                }
                assert!(times.last().is_none_or(|&t| t < now));
                times.push(now);
                states.push(state);
            }
        }
    }
    json!({"flow":FLOW.0, "times":times, "states":states, "frames":frames,
        "nacks":nacks, "acks":acks, "resume":resume.unwrap()})
}

#[test]
fn nscc_capture() {
    let row = capture();
    let states = row["states"].as_array().expect("sender cuts");
    assert_eq!(states.len(), 14);
    assert_eq!(states[0]["control"]["inflight"], 0);
    assert_eq!(states[4]["pending"], 7);
    assert_eq!(states[5], states[4]); // The first NACK finds the packet waiting.
    assert_eq!(states[7]["pending"], 4);
    assert_eq!(states[8]["pending"], 6); // The second NACK adds ordinal one.
    assert_eq!(row["resume"], states[9]);
    assert_eq!(states[9]["often"], 2);
    assert_eq!(states[9]["pending"], 4);
    assert_eq!(states[10]["pending"], 0); // The late ACK cancels the short tail.
    assert_eq!(states[10]["control"]["inflight"], 7976);
    assert_eq!(states[13]["control"]["inflight"], -216);
    assert_eq!(row["acks"][3]["received"], 9000); // The last arrival is a duplicate.
    println!("capture={row}");
}

fn check(row: &Value) -> std::process::Output {
    let input = tempfile::NamedTempFile::new_in(env!("CARGO_TARGET_TMPDIR")).unwrap();
    serde_json::to_writer(input.as_file(), row).unwrap();
    std::process::Command::new("lake")
        .env("CI", "true")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "../tests/CheckNscc.lean"])
        .arg(input.path())
        .output()
        .unwrap()
}

#[test]
#[ignore = "run with the Lean proof package"]
fn nscc_witness() {
    let row = capture();
    println!("capture={row}");
    let result = check(&row);
    let stdout = String::from_utf8_lossy(&result.stdout);
    assert!(
        result.status.success()
            && stdout.lines().any(|s| s == "PASS NSCC witness: timeout, both NACKs, late ACK, repair and resume"),
        "{stdout}\n{}",
        String::from_utf8_lossy(&result.stderr)
    );
    print!("{stdout}");
    let fields = [
        "/states/0/control/cwnd",
        "/states/3/deadline",
        "/states/4/pending",
        "/states/5/control/bytesIgnored",
        "/nacks/1/sent",
        "/states/8/control/cwnd",
        "/frames/5/psn",
        "/resume/resent",
        "/states/9/often",
        "/acks/0/bitmap",
        "/acks/0/stamp",
        "/acks/0/units",
        "/states/10/control/inflight",
        "/acks/3/received",
    ];
    for path in fields {
        let mut bad = row.clone();
        let field = bad.pointer_mut(path).unwrap();
        *field = json!(field.as_u64().unwrap() + 1);
        let result = check(&bad);
        assert!(
            !result.status.success()
                && String::from_utf8_lossy(&result.stderr).contains("NSCC capture mismatch"),
            "expected a capture mismatch at {path}: {result:?}"
        );
    }
    let n = fields.len();
    println!("PASS NSCC negative corruption checks: {n} of {n} rejected");
}
