//! The first and last chunks, their timers and rank zero's successor in the shipped ring.
use days::scenario::compile_config;
use days_executor::{Backend, StagePredecessors, StageRole, validate};
use serde_json::json;
use std::process::Command;

#[test]
#[ignore = "run with the freshly built proof package"]
fn ring_and_finish() {
    let image = compile_config("configs/collective_rendezvous.toml").unwrap();
    validate(&image, Backend::Scalar).unwrap();
    assert_eq!(image.flows.len(), 111);
    let ids = |p: StagePredecessors| p.iter(&image.stage_joins).map(|i| i.0).collect::<Vec<_>>();
    let rows = [0, 35, 36, 71, 72, 107, 108].map(|i| {
        let f = &image.flows[i];
        let stage = image.host_states[f.source.0 as usize]
            .generators_with_stages()
            .find(|(g, _)| g.flow == f.id)
            .unwrap()
            .1
            .unwrap();
        let role = match stage.role {
            StageRole::Collective(c) => {
                let p = c.rendezvous.unwrap();
                json!([
                    p.task as u8,
                    p.connection,
                    p.chunk,
                    p.slots,
                    u8::from(p.consumes),
                    c.chunk_offset_bytes,
                    c.chunk_bytes
                ])
            }
            StageRole::Compute(c) => json!([c.compute_id, c.group_size, c.rank, c.duration_ns]),
        };
        let d = stage.dependencies;
        json!([
            [
                f.id.0,
                f.source.0,
                f.target.0,
                f.priority,
                d.inbound_predecessor_bytes
            ],
            role,
            ids(d.local),
            ids(d.inbound)
        ])
    });
    let check = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "../tests/CheckRendezvous.lean"])
        .arg(json!(rows).to_string())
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
