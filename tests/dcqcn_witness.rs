//! Bind the Lean DCQCN host proofs to real steps of an unreliable DCQCN flow.
//!
//! The run is `configs/dcqcn/dcqcn_single_flow.toml`: one 20,000-byte flow whose receiver sends
//! two CNPs. The transport capture records the sender after every transition and the full trace
//! records each controller transition. `CheckDcqcn.lean` requires the exact captured steps, and
//! the Lean instance proves that every tick and feedback meets the step theorems' premises, that
//! each tick's pacer is the specification's rate tick at the controller's rate with its next
//! emission, and that a feedback re-predicts the pending tick at the new rate.

use std::collections::HashMap;
use std::process::Command;

use days::scenario::compile_config;
use days_executor::{
    Backend, DcqcnController, DcqcnReceiverState, DcqcnTransitionKind, FlowGeneratorKind, FlowId,
    GeneratorStatus, MechanismTransitionRecord, NodeId, ObservationMode, PacketDescriptor,
    PacketKind, PayloadId, SimulationImage, run_scalar_with_observations,
    run_scalar_with_witnesses, validate,
};
use serde_json::json;

fn rows(csv: &str) -> Vec<HashMap<String, String>> {
    csv::Reader::from_reader(csv.as_bytes())
        .deserialize()
        .map(Result::unwrap)
        .collect()
}

fn number(row: &HashMap<String, String>, field: &str) -> u128 {
    row[field].parse().unwrap()
}

fn status(row: &HashMap<String, String>) -> u128 {
    match row["status"].as_str() {
        "scheduled" => 0,
        "blocked" => 1,
        "finished" => 2,
        "stopped" => 3,
        other => panic!("unknown status {other}"),
    }
}

fn controller(c: &DcqcnController) -> Vec<u128> {
    vec![
        c.alpha_q63.into(),
        c.current_rate_bps.into(),
        c.target_rate_bps.into(),
        c.next_alpha_ns.into(),
        c.next_decrease_ns.into(),
        c.next_increase_ns.into(),
        c.stage.into(),
        c.armed.into(),
        c.alpha_pending.into(),
        c.decrease_pending.into(),
        c.increase_armed.into(),
    ]
}

// The two inventory instances in Proof/Dcqcn/CutWitness.lean. Revalidate each
// checkpoint, including the frozen sender with a marked packet still on the wire.
fn inventory_cuts(image: &SimulationImage) {
    assert_eq!(image.nodes.len(), 6);
    assert_eq!(image.flows[0].target, NodeId(1));
    let data = |id, ecn_marked| PacketDescriptor {
        id: PayloadId(id),
        flow: FlowId(0),
        size_bytes: 1_000,
        ecn_marked,
        kind: PacketKind::Data,
    };
    for (cut, status, token, packets, seq, last) in [
        (
            1,
            GeneratorStatus::Scheduled,
            6,
            vec![data(0, false), data(6, false)],
            0,
            None,
        ),
        (
            19_200,
            GeneratorStatus::Finished,
            114,
            vec![data(114, true)],
            2,
            Some(10_540),
        ),
    ] {
        let prefix = run_scalar_with_observations(image, Some(cut), ObservationMode::Full).unwrap();
        let checkpoint = SimulationImage {
            initial_packets: prefix.resident_packets,
            initial_events: prefix.pending_events,
            host_states: prefix.host_states,
            switch_states: prefix.switch_states,
            ..image.clone()
        };
        validate(&checkpoint, Backend::Scalar).unwrap();
        let next = checkpoint.host_states[0].generators[0].next_emission;
        assert_eq!((next.status, next.payload), (status, PayloadId(token)));
        assert_eq!(checkpoint.initial_packets, packets);
        let host = &checkpoint.host_states[1];
        assert_eq!(host.next_payload_seq, seq);
        assert_eq!(
            host.dcqcn_receivers,
            [DcqcnReceiverState {
                flow: FlowId(0),
                cnp_interval_ns: 10_000,
                cnp_size_bytes: 64,
                last_cnp_time_ns: last,
            }]
        );
    }
    println!("PASS 2 DCQCN inventory cuts");
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn dcqcn_steps() {
    let image = compile_config("configs/dcqcn/dcqcn_single_flow.toml").unwrap();
    inventory_cuts(&image);
    let generator = &image.host_states[0].generators[0];
    let FlowGeneratorKind::Dcqcn(dcqcn) = generator.kind else {
        unreachable!("the fixture's one flow is DCQCN")
    };
    let (result, trace) = run_scalar_with_witnesses(&image, None).unwrap();
    let config = dcqcn.controller.config;
    let records = result
        .diagnostics
        .as_ref()
        .unwrap()
        .mechanism_transitions
        .iter()
        .filter_map(|record| match record {
            MechanismTransitionRecord::Dcqcn(r) => Some(*r),
            _ => None,
        })
        .collect::<Vec<_>>();

    // The distinct sender states of the flow, in capture order: each change is one transition.
    let mut states: Vec<Vec<u128>> = Vec::new();
    for row in rows(&trace.transport.senders) {
        let state = vec![
            number(&row, "packets_emitted"),
            number(&row, "bytes_emitted"),
            status(&row),
            number(&row, "next_time_ns"),
            number(&row, "credit_quanta"),
            number(&row, "feedback_arrivals"),
            number(&row, "rate_numerator_bps"),
        ];
        if states.last() != Some(&state) {
            states.push(state);
        }
    }

    let mut next = records.iter();
    let mut steps = Vec::new();
    for pair in states.windows(2) {
        let (before, after) = (&pair[0], &pair[1]);
        let feedback = after[5] == before[5] + 1;
        let pending = before[2] <= 1;
        let record = if !feedback || pending {
            let r = next
                .next()
                .expect("a controller record for every tick and live CNP");
            let kind = match r.kind {
                DcqcnTransitionKind::Feedback => 1,
                DcqcnTransitionKind::Tick => 0,
                DcqcnTransitionKind::Advance => unreachable!("no queue pair here"),
            };
            assert_eq!(kind, u128::from(feedback));
            let mut fields = vec![
                u128::from(r.bound_ns),
                u128::from(r.frozen),
                u128::from(r.advance.alpha_ticks),
                u128::from(r.advance.increase_fires),
                u128::from(r.advance.decrease_cuts),
            ];
            fields.extend(controller(&r.before));
            fields.extend(controller(&r.after));
            fields
        } else {
            Vec::new()
        };
        steps.push(json!({ "feedback": feedback, "record": record, "s": before, "t": after }));
    }
    assert!(
        next.next().is_none(),
        "every controller record joins a step"
    );

    let input = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(
        input.as_file(),
        &json!({
            "stop": image.stop_time_ns,
            "config": [
                config.initial_rate_bps,
                config.minimum_rate_bps,
                config.maximum_rate_bps,
                config.additive_rate_bps,
                config.hyper_rate_bps,
                config.g_q63,
                config.alpha_interval_ns,
                config.decrease_interval_ns,
                config.increase_interval_ns,
                u64::from(config.fast_recovery_steps),
                u64::from(config.clamp_target_rate),
            ],
            "pacer": [
                dcqcn.rate.first_pacing_time_ns,
                dcqcn.rate.pacing_interval_ns,
                dcqcn.rate.packet_size_bytes,
                dcqcn.rate.total_bytes,
                dcqcn.rate.rate_denominator,
            ],
            "steps": steps,
        }),
    )
    .unwrap();
    if std::env::var_os("DCQCN_WITNESS_PRINT").is_some() {
        println!("{}", std::fs::read_to_string(input.path()).unwrap());
    }
    let check = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "CheckDcqcn.lean"])
        .arg(input.path())
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&check.stdout);
    assert!(
        check.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&check.stderr)
    );
    print!("{stdout}");
}
