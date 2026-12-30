//! Bind the Lean ECN admission proof to decisions from a real ramp run.

use std::collections::BTreeMap;
use std::process::Command;

use days::scenario::compile_config;
use days_executor::{
    AqmTransitionAction, DropMarkPolicy, ObservationMode, run_scalar_with_observations,
};
use serde_json::json;

const FIXTURE: &str = "configs/leanguard/aqm_roce_acks_ramp.toml";

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn ecn_decisions() {
    let image = compile_config(FIXTURE).unwrap();
    let run = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    let kinds = run
        .observed_packets
        .iter()
        .map(|packet| (packet.id, packet.kind))
        .collect::<BTreeMap<_, _>>();
    let mut records = run.diagnostics.unwrap().aqm_transitions;
    records.sort_by_key(|record| record.key);
    assert!(!records.is_empty());

    // Every queue of the fixture carries the same ramp.
    let policy = records[0].policy;
    for state in &image.switch_states {
        for queue in &state.queues {
            assert_eq!(queue.drop_mark, DropMarkPolicy::EcnRamp(policy));
        }
    }

    // The first decision of each branch of the ramp, in canonical event order.
    let mut first = BTreeMap::new();
    for record in &records {
        assert_eq!(record.policy, policy);
        let data = kinds[&record.payload].is_data();
        let depth = record.queued_bytes_before + record.packet_size_bytes;
        let branch = match record.action {
            AqmTransitionAction::Drop => 0,
            AqmTransitionAction::Trim => panic!("fixture has no trimming"),
            _ if !data => 1,
            _ if depth < policy.kmin_bytes => 2,
            _ if depth >= policy.kmax_bytes => 3,
            AqmTransitionAction::Enqueue => 4,
            AqmTransitionAction::Mark => 5,
        };
        first.entry(branch).or_insert(record);
    }
    assert_eq!(
        first.len(),
        6,
        "the run must exercise every branch: {first:?}"
    );
    let rows = first
        .values()
        .map(|record| {
            [
                record.node.0,
                record.queue_id,
                record.payload.0,
                u64::from(kinds[&record.payload].is_data()),
                record.queued_bytes_before,
                record.packet_size_bytes,
                u64::from(record.ecn_before),
                u64::from(record.ecn_after),
                match record.action {
                    AqmTransitionAction::Enqueue => 0,
                    AqmTransitionAction::Mark => 1,
                    AqmTransitionAction::Drop => 2,
                    AqmTransitionAction::Trim => panic!("fixture has no trimming"),
                },
            ]
        })
        .collect::<Vec<_>>();

    let input = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(
        input.as_file(),
        &json!({
            "seed": image.seed,
            "policy": [
                policy.capacity_bytes,
                policy.kmin_bytes,
                policy.kmax_bytes,
                policy.pmax_numerator,
                policy.pmax_denominator,
            ],
            "rows": rows,
        }),
    )
    .unwrap();
    if std::env::var_os("QUEUE_WITNESS_PRINT").is_some() {
        println!("{}", std::fs::read_to_string(input.path()).unwrap());
    }
    let check = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "CheckQueue.lean"])
        .arg(input.path())
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&check.stdout);
    assert!(
        check.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&check.stderr)
    );
    assert!(
        stdout.contains(&format!("PASS {} ECN decisions", rows.len())),
        "{stdout}"
    );
    print!("{stdout}");
}
