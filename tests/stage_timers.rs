//! A gate, a same-server transfer, a two-parent join, and two inclusive-stop cases.
use std::process::Command;

use days::scenario::compile_config;
use days_executor::{
    Backend, EventKind, FlowGeneratorKind, GeneratorStatus, MechanismTransitionRecord,
    ObservationMode, PacketKind, collective_transitions_csv, run_scalar_with_observations,
    validate,
};

const FIXTURE: &str = "tests/fixtures/stage_timers.toml";

#[test]
fn local_and_remote_successors_use_different_completion_instants() {
    let image = compile_config(FIXTURE).unwrap();
    validate(&image, Backend::Scalar).unwrap();
    let run = |cut| run_scalar_with_observations(&image, cut, ObservationMode::Full).unwrap();
    let armed = run(Some(11));
    let [timer] = armed.pending_events.as_slice() else {
        panic!("expected just the lead timer")
    };
    assert_eq!(timer.kind, EventKind::PacingTimer);
    let flight = run(Some(12));
    let children = &flight.pending_events;
    assert_eq!(children.len(), 3);
    // FEL order is by time. Origin sequence retains the actual emission order.
    let mut emitted = children.clone();
    emitted.sort_by_key(|e| e.key.origin_seq);
    assert_eq!(emitted[0].kind, EventKind::RemoteArrival);
    assert_eq!(emitted[0].payload, timer.payload);
    assert_eq!(emitted[0].target.0, 1);
    assert_eq!(
        emitted.iter().map(|e| e.key.time_ns).collect::<Vec<_>>(),
        [120, 91, 92]
    );
    assert_eq!(emitted[1].kind, EventKind::PacingTimer);
    assert_eq!(emitted[2].kind, EventKind::PacingTimer);
    let packet = flight
        .resident_packets
        .iter()
        .find(|p| p.id == timer.payload)
        .unwrap();
    assert_eq!(
        (packet.kind, packet.size_bytes),
        (PacketKind::StageNotify, 9000)
    );
    let join = run(Some(92));
    assert!(
        join.host_states[0]
            .stages
            .iter()
            .flatten()
            .any(|s| s.dependencies.local_completed == 1 && !s.activated)
    );
    let end = run(None);
    let mut at_stop = vec![];
    for g in &end.host_states[1].generators {
        at_stop.push((g.next_emission.departure_time_ns, g.next_emission.status));
    }
    assert_eq!(
        at_stop,
        [
            (200, GeneratorStatus::Finished),
            (201, GeneratorStatus::Stopped)
        ]
    );
    assert!(end.pending_events.is_empty() && end.resident_packets.is_empty());
}

#[test]
#[ignore = "run by the proof checker with the freshly built Lean modules"]
fn stage_witness() {
    let image = compile_config(FIXTURE).unwrap();
    validate(&image, Backend::Scalar).unwrap();
    let run = |cut| run_scalar_with_observations(&image, cut, ObservationMode::Full).unwrap();
    let result = run(None);
    let records = &result.diagnostics.unwrap().mechanism_transitions;
    let csv = collective_transitions_csv(records, &image).unwrap();
    let mut starts = vec![];
    for record in records {
        let MechanismTransitionRecord::Collective(row) = record else {
            continue;
        };
        if !row.activated {
            continue;
        }
        let cut = run(Some(row.key.time_ns + 1));
        let host = &cut.host_states[image.nodes[row.node.0 as usize].state_slot as usize];
        let generator = host.generators.iter().find(|g| g.flow == row.flow).unwrap();
        let FlowGeneratorKind::Constant(clock) = generator.kind else {
            panic!("timer expected")
        };
        let next = generator.next_emission;
        assert_eq!(
            (row.after_status, row.after_next_time_ns),
            (next.status, next.departure_time_ns)
        );
        let scheduled = next.status == GeneratorStatus::Scheduled;
        if scheduled {
            let e = cut
                .pending_events
                .iter()
                .find(|e| e.payload == next.payload)
                .unwrap();
            assert_eq!(
                (e.target, e.kind, e.key.time_ns),
                (row.node, EventKind::PacingTimer, next.departure_time_ns)
            );
            let p = cut
                .resident_packets
                .iter()
                .find(|p| p.id == e.payload)
                .unwrap();
            assert_eq!(
                (p.flow, p.size_bytes, p.ecn_marked),
                (row.flow, clock.packet_size_bytes, false)
            );
            assert_eq!(
                p.kind,
                if clock.packet_size_bytes == 0 {
                    PacketKind::Data
                } else {
                    PacketKind::StageNotify
                }
            );
        }
        starts.push([
            row.flow.0,
            row.node.0,
            image.nodes.len() as u64,
            row.key.time_ns,
            image.stop_time_ns,
            clock.interval_ns,
            clock.first_departure_ns,
            clock.packet_size_bytes,
            host.next_payload_seq,
            next.payload.0,
            next.departure_time_ns,
            u64::from(scheduled),
        ]);
    }
    let inputs = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(inputs.as_file(), &starts).unwrap();
    let trace = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(trace.path(), csv).unwrap();
    let proof = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "../tests/CheckStage.lean"])
        .arg(inputs.path())
        .arg(trace.path())
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&proof.stdout);
    assert!(
        proof.status.success(),
        "{starts:?}\n{stdout}\n{}",
        String::from_utf8_lossy(&proof.stderr)
    );
    print!("{stdout}");
}
