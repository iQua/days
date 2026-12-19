//! Read the actual scalar event stream, including each dispatch's ordered children.

use std::process::Command;

use days_executor::{EventKey, FlowDescriptor, NodeId, PacketDescriptor, RunResult};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

#[derive(Deserialize, Serialize)]
pub(super) struct EventRow {
    #[serde(skip_serializing)]
    at: String,
    #[serde(skip)]
    pub(super) children: Vec<EventRow>,
    action: String,
    pub(super) time_ns: u64,
    event_phase: u16,
    event_origin_node: u64,
    event_origin_sequence: u64,
    pub(super) kind: String,
    pub(super) target: u64,
    pub(super) payload: u64,
}

impl EventRow {
    pub(super) fn key(&self) -> EventKey {
        EventKey {
            time_ns: self.time_ns,
            phase: self.event_phase,
            origin_node: NodeId(self.event_origin_node),
            origin_seq: self.event_origin_sequence,
        }
    }
}

pub(super) fn dispatches(events: &str, node: u64, first: u64) -> Vec<EventRow> {
    let mut result = Vec::new();
    for row in csv::Reader::from_reader(events.as_bytes()).deserialize::<EventRow>() {
        let event = row.unwrap();
        if event.action == "dispatch" && event.target == node && event.time_ns >= first {
            result.push(event);
        } else if let Some(parent) = result
            .last_mut()
            .filter(|p| event.action == "child" && p.at == event.at)
        {
            parent.children.push(event);
        }
    }
    result
}

pub(super) fn descriptor(f: &FlowDescriptor) -> Value {
    json!({
        "id": f.id.0, "source": f.source.0, "target": f.target.0,
        "data": f.priority, "feedback": f.feedback_priority,
        "route": f.route.iter().map(|l| l.0).collect::<Vec<_>>(),
        "reverse": f.reverse_route.iter().map(|l| l.0).collect::<Vec<_>>(),
    })
}

pub(super) fn packet(run: &RunResult, id: u64) -> &PacketDescriptor {
    run.resident_packets.iter().find(|p| p.id.0 == id).unwrap()
}

pub(super) fn check(script: &str, expected: &str, capture: &Value) {
    let input = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(input.as_file(), capture).unwrap();
    let result = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", script])
        .arg(input.path())
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&result.stdout);
    assert!(
        result.status.success() && stdout.lines().any(|line| line == expected),
        "{stdout}\n{}",
        String::from_utf8_lossy(&result.stderr)
    );
    print!("{stdout}");
}
