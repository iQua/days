//! Pending events at a real TCP cut, including an armed sender's timeout.
use std::process::Command;

use days::scenario::compile_config;
use days_executor::{Event, ExecutionError, FlowGeneratorKind, run_scalar};
use serde_json::json;

const RENO: &str = "configs/benchmarks/evaluation/tcp_loss_k4.toml";
const CUBIC: &str = "configs/benchmarks/tcp/fattree_k16_tcp_cubic_f1024.toml";

fn fields(event: &Event) -> [u64; 7] {
    [
        event.key.time_ns,
        event.key.phase.into(),
        event.key.origin_node.0,
        event.key.origin_seq,
        event.target.0,
        event.kind as u64,
        event.payload.0,
    ]
}

#[test]
fn full_key_repetition_is_refused_before_the_first_dispatch() {
    for (path, radix) in [(RENO, false), (CUBIC, true)] {
        let mut image = compile_config(path).unwrap();
        assert_eq!(image.initial_events.len() > 512, radix);
        let mut first = image.initial_events[0];
        let cut = Some(first.key.time_ns);
        let before = run_scalar(&image, cut).unwrap();
        let mut sorted = image.initial_events.clone();
        sorted.sort_unstable_by_key(|event| event.key);
        assert_eq!(before.pending_events, sorted);
        first.payload.0 ^= 1;
        image.initial_events.push(first);
        assert!(matches!(
            run_scalar(&image, cut),
            Err(ExecutionError::DuplicateEventKey(key)) if key == first.key
        ));
    }
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn scalar_timer_cut() {
    let image = compile_config(RENO).unwrap();
    let cut = image.initial_events[0].key.time_ns + 1;
    let run = run_scalar(&image, Some(cut)).unwrap();
    let (flow, timer) = run
        .host_states
        .iter()
        .flat_map(|host| &host.generators)
        .find_map(|g| match g.kind {
            FlowGeneratorKind::Tcp(tcp) => tcp.active_timer.map(|timer| (g.flow, timer)),
            _ => None,
        })
        .expect("the first sends arm a timeout");
    let capture = json!({
        "cut": cut,
        "stop": image.stop_time_ns,
        "source": image.flows[flow.0 as usize].source.0,
        "attempt": timer.attempt.0,
        "deadline": timer.deadline_ns,
        "pending": run.pending_events.iter().map(fields).collect::<Vec<_>>(),
    });
    let input = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(input.as_file(), &capture).unwrap();
    let check = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "../tests/CheckFel.lean"])
        .arg(input.path())
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&check.stdout);
    assert!(
        check.status.success(),
        "capture = {capture}\n{stdout}\n{}",
        String::from_utf8_lossy(&check.stderr)
    );
    print!("{stdout}");
}
