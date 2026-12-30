//! Source declarations for LeanGuard. The group rows precede stage expansion, so
//! they include ungated roots, all-local collectives and ranks that send nothing.

use std::collections::BTreeMap;
use std::fmt::{Display, Write};

use days_executor::collective_csv::{
    chunk_policy, collective_algorithm, flow_phase, seeded_matrix,
};

use super::{
    AfterGroups, CollectiveKey, ComputeKey, FlowInput, NotifyLowering, Termination,
    TopologyProfile, TrafficKind, after_names,
};
use crate::scenario::EcmpInputManifest;
use crate::topos::rail::NvlinkDelayModel;

/// Sidecars for a single lowering. Physical host ids map to LPs via `routing.hosts`.
#[derive(Debug, Eq, PartialEq)]
pub struct LoweringWitnesses {
    /// Directed packet links and canonical flow inputs, before path selection.
    pub routing: EcmpInputManifest,
    /// Original ordered ranks, channels (rank indices), issue order and named dependencies.
    /// A folded ring retains its original parameters and uses the resulting compute id.
    pub groups_csv: String,
    /// Every lowered message or timer in flow id order, including ungated roots.
    pub stages_csv: String,
    /// One NVLink profile on rail topologies, header only elsewhere.
    pub rail_csv: String,
}

// Names are arbitrary TOML strings. Hex keeps commas, separators and newlines
// out of the CSV. An empty name ("0x") remains distinct from an unnamed group.
fn label(name: &str) -> String {
    let mut encoded = String::from("0x");
    for byte in name.bytes() {
        write!(encoded, "{byte:02x}").unwrap();
    }
    encoded
}

fn after(groups: Option<&AfterGroups>) -> String {
    after_names(groups)
        .iter()
        .map(|name| label(name))
        .collect::<Vec<_>>()
        .join(";")
}

fn list<T: Display>(values: &[T]) -> String {
    let mut out = String::new();
    for value in values {
        if !out.is_empty() {
            out.push(';');
        }
        write!(out, "{value}").unwrap();
    }
    out
}

fn transport(kind: TrafficKind) -> &'static str {
    match kind {
        TrafficKind::Tcp(..) => "tcp",
        TrafficKind::Roce(_) => "roce",
        _ => unreachable!("collectives require reliable transport"),
    }
}

pub(super) fn groups_csv(
    collectives: &[CollectiveKey],
    computes: &[ComputeKey],
    streams: &BTreeMap<String, u32>,
    folded: &BTreeMap<String, CollectiveKey>,
) -> String {
    let mut out = String::from(
        "group_kind,group_id,name_hex,after_hex,hosts,sinks,channels,algorithm,chunk,transport,issue,stream,start_ns,duration_ns,total_bytes,mtu,seeded\n",
    );
    let empty = if collectives.iter().any(|g| g.rendezvous.is_some()) {
        out.pop();
        out.push_str(",slots,chunk_bytes,cts_bytes,cts_priority,consume_ns\n");
        ",,,,,"
    } else {
        ""
    };
    let write_group = |out: &mut String,
                       kind: &str,
                       id: usize,
                       group: &CollectiveKey,
                       duration: u64| {
        let Termination::Bytes(total) = group.traffic.termination else {
            unreachable!("collectives require byte termination")
        };
        let channels = match group.shape.as_deref() {
            Some(super::CollectiveShapeKey::Trees { channels, .. }) => channels.to_string(),
            Some(super::CollectiveShapeKey::Nvls(plan)) => {
                format!("{}|{}|{}", list(&plan.heads), plan.chunk, plan.reduce)
            }
            Some(super::CollectiveShapeKey::Broadcast { root, lanes }) => {
                let mut fields = root.to_string();
                for lane in lanes {
                    write!(fields, "|{}", list(&lane.order)).unwrap();
                }
                fields
            }
            Some(super::CollectiveShapeKey::Hierarchy(grid)) => {
                format!("{};{}", grid.local, grid.servers)
            }
            _ => group
                .channels()
                .iter()
                .map(|ranks| list(ranks))
                .collect::<Vec<_>>()
                .join("|"),
        };
        let issue = group
            .issue_order
            .checked_sub(1)
            .map(|n| n.to_string())
            .unwrap_or_default();
        let stream = group
            .name
            .as_ref()
            .and_then(|name| streams.get(name))
            .copied()
            .unwrap_or(0);
        let table = group.rendezvous.as_ref().map(|c| {
            let priority = c.cts_priority.unwrap_or(group.priority);
            format!(
                ",{},{},{},{priority},{}",
                c.slots, c.chunk_bytes, c.cts_bytes, c.consume_ns
            )
        });
        writeln!(
            out,
            "{kind},{id},{},{},{},{},{channels},{},{},{},{issue},{stream},{},{duration},{total},{},{}{}",
            group.name.as_deref().map(label).unwrap_or_default(),
            after(group.after.as_ref()),
            list(&group.sources),
            list(&group.sinks),
            collective_algorithm(group.algorithm),
            chunk_policy(group.chunk),
            transport(group.traffic.kind),
            group.traffic.initial_delay_ns,
            group.traffic.packet_size_bytes,
            group.seeded().map(seeded_matrix).unwrap_or_default(),
            table.as_deref().unwrap_or(empty)
        ).unwrap();
    };
    for (id, group) in collectives.iter().enumerate() {
        write_group(&mut out, "collective", id, group, 0);
    }
    for (id, group) in computes.iter().enumerate() {
        if let Some(original) = folded.get(&group.name) {
            write_group(&mut out, "folded", id, original, group.duration_ns);
            continue;
        }
        writeln!(
            out,
            "compute,{id},{},{},{},,,,,compute,,{},0,{},0,0,{empty}",
            label(&group.name),
            after(group.after.as_ref()),
            list(&group.hosts),
            streams.get(&group.name).copied().unwrap_or(0),
            group.duration_ns
        )
        .unwrap();
    }
    out
}

pub(super) fn stages_csv(flows: &[FlowInput], notify: &NotifyLowering) -> String {
    let mut out = String::from(
        "flow_id,group_kind,group_id,rank,phase,channel,step,src,dst,carrier,offset_bytes,chunk_bytes,lead_ns,lane_ns\n",
    );
    for (id, flow) in flows.iter().enumerate() {
        let (src, dst) = (flow.source, flow.target);
        if let Some(stage) = flow.collective.as_deref() {
            let (carrier, lead, lane) = match stage.notify_delay_ns {
                Some(delay) => {
                    let lane = notify.lanes[&(src, dst)];
                    ("notify", delay - lane, lane)
                }
                None => (transport(flow.traffic.kind), 0, 0),
            };
            let super::FlowKey::CollectiveStage { stage: key, .. } = flow.key else {
                unreachable!()
            };
            let (phase, channel, rank, step) = key.seed_fields();
            writeln!(
                out,
                "{id},collective,{},{},{},{},{},{src},{dst},{carrier},{},{},{lead},{lane}",
                stage.collective_id,
                rank,
                flow_phase(phase),
                channel,
                step,
                stage.chunk_offset_bytes,
                stage.chunk_bytes
            )
            .unwrap();
        } else if let Some(stage) = flow.compute.as_deref() {
            writeln!(
                out,
                "{id},compute,{},{},,0,0,{src},{dst},compute,0,0,{},0",
                stage.compute_id, stage.rank, stage.duration_ns
            )
            .unwrap();
        }
    }
    out
}

pub(super) fn rail_csv(profile: TopologyProfile) -> String {
    if let TopologyProfile::Rail(rail) = profile {
        if rail.nvlink_delay_model == NvlinkDelayModel::Load {
            return format!(
                "gpus_per_server,nvlink_rate_bps,nvlink_delay_ns,nvlink_delay_model\n{},{},{},load\n",
                rail.gpus_per_server, rail.nvlink_rate_bps, rail.nvlink_delay_ns
            );
        }
        return format!(
            "gpus_per_server,nvlink_rate_bps,nvlink_delay_ns\n{},{},{}\n",
            rail.gpus_per_server, rail.nvlink_rate_bps, rail.nvlink_delay_ns
        );
    }
    String::from("gpus_per_server,nvlink_rate_bps,nvlink_delay_ns\n")
}
