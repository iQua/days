//! Bind the Lean record proofs to single steps of a real ramp run.
//!
//! The run is cut just before and just after the time of each step, which shows every record
//! written at that time: the first enqueue, mark and drop of the ramp at a switch, the marked
//! packet's next departure, and the mark again with summary observation.

use std::process::Command;

use days::scenario::compile_config;
use days_executor::{
    AqmTransitionAction, ArrivalDisposition, ObservationMode, RunResult, SimulationImage,
    run_scalar_with_observations,
};
use serde_json::{Value, json};

const FIXTURE: &str = "configs/leanguard/aqm_roce_acks_ramp.toml";

fn cut(image: &SimulationImage, time: u64, mode: ObservationMode) -> RunResult {
    run_scalar_with_observations(image, Some(time), mode).unwrap()
}

fn totals(run: &RunResult) -> Vec<u64> {
    let s = run.summary;
    [
        s.sourced_packets,
        s.sourced_bytes,
        s.departed_packets,
        s.departed_bytes,
        s.admitted_packets,
        s.admitted_bytes,
        s.received_packets,
        s.received_bytes,
        s.dropped_packets,
        s.dropped_bytes,
        s.feedback_packets,
        s.feedback_bytes,
    ]
    .map(|t| u64::try_from(t).unwrap())
    .to_vec()
}

/// The retained CE bit: 0 or 1, or 2 when the payload has no retained descriptor.
fn retained(run: &RunResult, payload: u64) -> u64 {
    run.observed_packets
        .iter()
        .find(|p| p.id.0 == payload)
        .map_or(2, |p| u64::from(p.ecn_marked))
}

fn disposition(d: ArrivalDisposition) -> u64 {
    match d {
        ArrivalDisposition::Admitted => 0,
        ArrivalDisposition::Dropped => 1,
        ArrivalDisposition::Delivered => 2,
        ArrivalDisposition::Feedback => 3,
        days_executor::ArrivalDisposition::Trimmed => 4,
    }
}

/// The records at `time`, focused on one step of `payload`: `action` 0, 1 and 2 are a switch
/// arrival's enqueue, mark and drop, and 3 is a departure. Every arrival, departure and newly
/// sourced packet at that time is listed, so the totals can be checked against all of them.
fn step(
    image: &SimulationImage,
    time: u64,
    payload: u64,
    ce: bool,
    action: u64,
    mode: ObservationMode,
) -> Value {
    let full = cut(image, time, ObservationMode::Full);
    let next = cut(image, time + 1, ObservationMode::Full);
    assert_eq!(next.arrivals[..full.arrivals.len()], full.arrivals[..]);
    assert_eq!(
        next.departures[..full.departures.len()],
        full.departures[..]
    );
    let sizes = next
        .observed_packets
        .iter()
        .map(|p| (p.id.0, p.size_bytes))
        .collect::<std::collections::BTreeMap<_, _>>();
    let size = |id: u64| sizes[&id];
    let arrivals = next.arrivals[full.arrivals.len()..]
        .iter()
        .map(|a| {
            assert_eq!(a.time_ns, time);
            [a.payload.0, size(a.payload.0), disposition(a.disposition)]
        })
        .collect::<Vec<_>>();
    let departures = next.departures[full.departures.len()..]
        .iter()
        .map(|d| {
            assert_eq!(d.time_ns, time);
            [d.payload.0, size(d.payload.0)]
        })
        .collect::<Vec<_>>();
    let known = full
        .observed_packets
        .iter()
        .map(|p| p.id)
        .collect::<std::collections::BTreeSet<_>>();
    let sourced = next
        .observed_packets
        .iter()
        .filter(|p| !known.contains(&p.id))
        .map(|p| p.size_bytes)
        .collect::<Vec<_>>();
    // A departing descriptor carries the store's mark, which its last observation retained.
    let ce = if action == 3 {
        retained(&full, payload) == 1
    } else {
        ce
    };
    let (before, after) = if mode == ObservationMode::Full {
        (full, next)
    } else {
        let before = cut(image, time, mode);
        let after = cut(image, time + 1, mode);
        assert!(after.arrivals.is_empty() && after.departures.is_empty());
        assert!(after.observed_packets.is_empty());
        (before, after)
    };
    json!({
        "action": action,
        "full": mode == ObservationMode::Full,
        "packet": [payload, size(payload), u64::from(ce)],
        "before": totals(&before),
        "after": totals(&after),
        "retained": [retained(&before, payload), retained(&after, payload)],
        "arrivals": arrivals,
        "departures": departures,
        "sourced": sourced,
    })
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn record_steps() {
    let image = compile_config(FIXTURE).unwrap();
    let run = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    let mut aqm = run.diagnostics.unwrap().aqm_transitions;
    aqm.sort_by_key(|r| r.key);

    // The first enqueue, mark and drop of the ramp and the first departure, in canonical order,
    // and the mark again under summary observation.
    let first = |action: AqmTransitionAction| aqm.iter().find(|r| r.action == action).unwrap();
    let full = ObservationMode::Full;
    let mut steps = Vec::new();
    for (code, action) in [
        (0, AqmTransitionAction::Enqueue),
        (1, AqmTransitionAction::Mark),
        (2, AqmTransitionAction::Drop),
    ] {
        let r = first(action);
        steps.push(step(
            &image,
            r.key.time_ns,
            r.payload.0,
            r.ecn_before,
            code,
            full,
        ));
    }
    // The marked packet's next departure carries its mark.
    let r = first(AqmTransitionAction::Mark);
    let d = run
        .departures
        .iter()
        .find(|d| d.payload == r.payload && d.time_ns > r.key.time_ns)
        .unwrap();
    steps.push(step(&image, d.time_ns, d.payload.0, false, 3, full));
    let summary = ObservationMode::Summary;
    steps.push(step(
        &image,
        r.key.time_ns,
        r.payload.0,
        r.ecn_before,
        1,
        summary,
    ));

    let input = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(input.as_file(), &json!({ "steps": steps })).unwrap();
    if std::env::var_os("RECORD_WITNESS_PRINT").is_some() {
        println!("{}", std::fs::read_to_string(input.path()).unwrap());
    }
    let check = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "CheckRecord.lean"])
        .arg(input.path())
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&check.stdout);
    assert!(
        check.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&check.stderr)
    );
    assert!(stdout.contains("PASS 5 record steps"), "{stdout}");
    print!("{stdout}");
}
