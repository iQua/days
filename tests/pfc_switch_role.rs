//! Bind the switch role proof to the first PAUSE, its RESUME and a bypass.

#[path = "support/pfc_role.rs"]
mod pfc_role;

#[path = "support/pfc_switch.rs"]
mod pfc_switch;

use days::scenario::compile_config;
use days_executor::{
    Backend, EventKind, NodeKind, SchedulerKind, SimulationImage, run_scalar,
    run_scalar_with_witnesses, validate,
};
use pfc_role::{check, descriptor, dispatches};
use pfc_switch::{OWNER, capture};
use serde_json::{Value, json};

fn sample(image: &SimulationImage, time: u64) -> Value {
    let node = image.nodes[OWNER as usize];
    assert_eq!(node.kind, NodeKind::Switch);
    let slot = node.state_slot as usize;
    let before = run_scalar(image, Some(time)).unwrap();
    let (after, trace) = run_scalar_with_witnesses(image, Some(time + 1)).unwrap();

    // Re-enter from the unedited cut too. This rebuilds the private FIFO
    // index when a controller is already present.
    let cut = SimulationImage {
        host_states: before.host_states.clone(),
        switch_states: before.switch_states.clone(),
        initial_events: before.pending_events.clone(),
        initial_packets: before.resident_packets.clone(),
        ..image.clone()
    };
    validate(&cut, Backend::Scalar).unwrap();
    let replay = run_scalar(&cut, Some(time + 1)).unwrap();
    assert_eq!(replay.switch_states, after.switch_states);
    assert_eq!(replay.pending_events, after.pending_events);
    assert_eq!(replay.resident_packets, after.resident_packets);

    let parents = dispatches(&trace.events, OWNER, time);
    for run in [&before, &after] {
        assert!(matches!(
            run.switch_states[slot].queues[0].scheduler,
            SchedulerKind::Fifo
        ));
    }
    capture(time, slot, &before, &after, &parents)
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn switch_role() {
    let image = compile_config("configs/leanguard/fifo_pfc.toml").unwrap();
    let channels: Vec<_> = image
        .channels
        .iter()
        .map(|c| {
            assert_eq!(c.event_kind, EventKind::RemoteArrival);
            [c.source.0, c.target.0, c.link.0, c.min_delay_ns]
        })
        .collect();
    let links: Vec<_> = image
        .links
        .iter()
        .map(|l| [l.id.0, l.source.0, l.target.0, l.rate_bps, l.propagation_ns])
        .collect();
    let cuts = [6_000, 10_000, 12_000].map(|t| sample(&image, t));
    let capture = json!({
        "nodes": image.nodes.len(), "slot": image.nodes[OWNER as usize].state_slot,
        "flows": image.flows[..2].iter().map(descriptor).collect::<Vec<_>>(),
        "channels": channels, "links": links,
        "cuts": cuts,
    });
    check("CheckSwitchRole.lean", "PASS PFC switch role", &capture);
}
