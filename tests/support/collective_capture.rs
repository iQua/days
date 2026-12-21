//! Project a real compiled image, then require a complete scalar run.
use std::collections::BTreeMap;
use std::process::Command;

use days::scenario::compile_config_with_witnesses;
use days_executor::{
    FlowGeneratorKind, GeneratorStatus, StageRole, collective_transitions_csv, run_scalar,
    run_scalar_with_witnesses,
};
use serde_json::json;

pub fn capture(fixture: &str, expected: usize, replay: bool) -> serde_json::Value {
    let (image, inputs) = compile_config_with_witnesses(fixture).unwrap();
    let (result, tables) = if replay {
        let (result, witnesses) = run_scalar_with_witnesses(&image, None).unwrap();
        (result, Some(witnesses))
    } else {
        (run_scalar(&image, None).unwrap(), None)
    };
    assert!(result.pending_events.is_empty());
    let mut finished = 0;
    for host in &result.host_states {
        for (generator, stage) in host.generators_with_stages() {
            assert_eq!(generator.next_emission.status, GeneratorStatus::Finished);
            let stage = stage.unwrap();
            assert!(stage.activated && stage.dependencies.prerequisites_complete());
            finished += 1;
        }
    }
    assert_eq!(finished, expected);
    let host_of = inputs
        .routing
        .hosts
        .iter()
        .map(|host| (host.host_lp, host.host_id))
        .collect::<BTreeMap<_, _>>();
    let mut rows = BTreeMap::new();
    for host in &image.host_states {
        for (generator, stage) in host.generators_with_stages() {
            let stage = stage.unwrap();
            let id = generator.flow;
            let flow = &image.flows[id.0 as usize];
            assert_eq!(id, flow.id);
            let role = match stage.role {
                StageRole::Collective(s) => vec![
                    0,
                    s.collective_id,
                    s.group_size.into(),
                    s.rank.into(),
                    s.algorithm as u64,
                    s.declared_total_bytes,
                    s.phase as u64,
                    s.channel.into(),
                    s.step.into(),
                    s.chunk_policy as u64,
                    s.channel_policy as u64,
                    s.chunk_offset_bytes,
                    s.chunk_bytes,
                ],
                StageRole::Compute(s) => vec![
                    1,
                    s.compute_id,
                    s.group_size.into(),
                    s.rank.into(),
                    s.duration_ns,
                ],
            };
            let carrier = match generator.kind {
                FlowGeneratorKind::Tcp(t) => vec![0, t.total_bytes, t.mss_bytes],
                FlowGeneratorKind::Roce(r) => vec![1, r.pacer.total_bytes, r.pacer.mtu_bytes],
                FlowGeneratorKind::Constant(c) => match stage.role {
                    StageRole::Compute(_) => vec![2, 0, 0],
                    StageRole::Collective(_) => {
                        vec![3, c.packet_size_bytes, c.interval_ns, c.first_departure_ns]
                    }
                },
                other => panic!("unexpected carrier {other:?}"),
            };
            let d = stage.dependencies;
            let row = json!({
                "role": role,
                "flow": [id.0, host_of[&flow.source], host_of[&flow.target], flow.source.0,
                    flow.target.0, flow.priority, flow.feedback_priority, u8::from(!flow.route.is_empty())],
                "carrier": carrier,
                "acks": d.local.iter(&image.stage_joins).map(|f| f.0).collect::<Vec<_>>(),
                "inbound": d.inbound.iter(&image.stage_joins).map(|f| f.0).collect::<Vec<_>>(),
                "progress": [d.inbound_predecessor_bytes, d.inbound_bytes_received, d.local_completed,
                    u8::from(stage.activated)],
            });
            assert!(rows.insert(id, row).is_none());
        }
    }
    assert_eq!(rows.len(), image.flows.len());
    assert_eq!(rows.len(), expected);
    let mut groups = inputs.groups_csv.lines();
    let header = groups.next().unwrap();
    let mut value = json!({"groups": groups.collect::<Vec<_>>(), "rows": rows.into_values().collect::<Vec<_>>()});
    if let Some(tables) = tables {
        let transitions = result.diagnostics.unwrap().mechanism_transitions;
        value["progress_csv"] = collective_transitions_csv(&transitions, &image)
            .unwrap()
            .into();
        value["stage_joins"] = image
            .stage_joins
            .iter()
            .map(|id| id.0)
            .collect::<Vec<_>>()
            .into();
        value["groups_header"] = header.into();
        value["messages_csv"] = inputs.stages_csv.into();
        value["rail_csv"] = inputs.rail_csv.into();
        value["routing_csv"] = inputs.routing.to_csv().into();
        value["channels_csv"] = tables.channels.into();
        value["flows_csv"] = tables.flows.into();
        value["links_csv"] = tables.links.into();
        value["stages_csv"] = tables.stages.into();
        value["seed"] = image.seed.into();
        value["stop_time_ns"] = image.stop_time_ns.into();
    }
    value
}

pub fn check(script: &str, value: &serde_json::Value, save: Option<&str>) -> std::process::Output {
    let input = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(std::fs::File::create(input.path()).unwrap(), value).unwrap();
    if let Some(path) = save.and_then(|name| std::env::var(name).ok()) {
        std::fs::copy(input.path(), path).unwrap();
    }
    Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", script])
        .arg(input.path())
        .output()
        .unwrap()
}
