//! The packet starting service need not be the token that woke the switch.
#[path = "support/pfc_role.rs"]
mod pfc_role;

use days::scenario::compile_config;
use days_executor::ecn_ramp::{ecn_draw, ecn_queue_key};
use days_executor::{AqmTransitionAction, run_scalar_with_witnesses};
use pfc_role::{descriptor, dispatches, packet};
use serde_json::json;

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn draw_for_the_selected_payload() {
    let config = include_str!("../configs/roce/trim.toml")
        .replace("capacity = 1", "capacity = 0")
        .replace(
            r#"discipline = "FIFO""#,
            r#"discipline = "SP"
priorities = [1, 2]"#,
        )
        .replace(
            "[switch.trim]\ntrimmed_capacity_bytes = 4096",
            r#"ecn_capacity_bytes = 12288
ecn = { kmin_bytes = 2048, kmax_bytes = 12288, pmax = 1.0 }
ecn_mark = "departure""#,
        )
        .replace("graph = [[0, 1]]", "graph = [[0, 1]]\npriority = 2")
        .replace("graph = [[2, 1]]", "graph = [[2, 1]]\npriority = 2")
        .replace("graph = [[3, 1]]", "graph = [[3, 1]]\npriority = 1");
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(file.path(), config).unwrap();
    let image = compile_config(file.path()).unwrap();
    assert!(image.trim_config().is_none());
    let (busy, trace) = run_scalar_with_witnesses(&image, Some(1657)).unwrap();
    let rows = &busy.diagnostics.as_ref().unwrap().aqm_transitions;
    let row = rows.iter().find(|r| r.queued_bytes_before == 8192).unwrap();
    let events = dispatches(&trace.events, row.node.0, row.key.time_ns);
    let wake = events.iter().find(|e| e.key() == row.key).unwrap();
    let slot = image.nodes[row.node.0 as usize].state_slot as usize;
    let queue = &busy.switch_states[slot].queues[row.queue_id as usize];
    assert_eq!(queue.in_service, Some(row.payload));
    assert_ne!(wake.payload, row.payload.0);
    let selected = packet(&busy, row.payload.0);
    assert_eq!(selected.ecn_marked, row.ecn_after);
    assert_eq!(row.action, AqmTransitionAction::Mark);
    assert_eq!(selected.size_bytes, row.packet_size_bytes);
    assert!(selected.kind.is_data());
    let policy = row.policy;
    let key = ecn_queue_key(image.seed, row.node.0, row.queue_id);
    let frame = |id| {
        let pkt = packet(&busy, id);
        json!([
            id,
            pkt.size_bytes,
            descriptor(&image.flows[pkt.flow.0 as usize])["data"]
        ])
    };
    let capture = json!({
        "seed":image.seed,
        "policy":[policy.capacity_bytes,policy.kmin_bytes,policy.kmax_bytes,policy.pmax_numerator,policy.pmax_denominator],
        "event":[row.key.time_ns,row.key.phase as u64,row.node.0,row.queue_id,wake.payload],
        "selected":frame(row.payload.0),
        "waiting":queue.queue.iter().map(|id|frame(id.0)).collect::<Vec<_>>(),
        "draws":[ecn_draw(key,wake.payload),ecn_draw(key,row.payload.0)],
        "row":[row.payload.0,row.queued_bytes_before,row.packet_size_bytes,u64::from(row.ecn_before),
            u64::from(row.ecn_after),u64::from(row.action==AqmTransitionAction::Mark)]
    });
    pfc_role::check(
        "../tests/CheckDeparture.lean",
        "PASS 1 selected-payload departure",
        &capture,
    );
}
