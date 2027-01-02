//! Execute serving decisions on a live packet checkpoint.

use std::collections::BTreeMap;
use std::path::Path;

use days_executor::{GeneratorStatus, RunResult, RunSummary, SimulationImage, StageRole};

use super::graft::{Graft, Instance};
use super::{Config, Fabric, Fragment, Marker, Observation};
use crate::scenario::workload::{OperationKind, Transport};
use crate::scenario::workload_transport_mtu;

/// A fixed-grid packet fabric for [`super::run`]. The caller supplies the
/// backend's run-to-exclusive-stop function. Backend errors propagate directly.
pub struct PacketFabric<R> {
    checkpoint: Graft,
    execute: R,
    pending: Vec<Watch>,
    summary: RunSummary,
}

struct Watch {
    marker: Marker,
    // Host slot and generator position are stable across append-only grafts.
    ranks: Vec<(usize, usize)>,
}

impl Watch {
    fn finish(&self, image: &SimulationImage) -> Option<u64> {
        let mut last = 0;
        for &(host, position) in &self.ranks {
            let emission = &image.host_states[host].generators[position].next_emission;
            if emission.status != GeneratorStatus::Finished {
                return None;
            }
            last = last.max(emission.departure_time_ns);
        }
        Some(last)
    }
}

impl<R: FnMut(&SimulationImage, u64) -> Result<RunResult, String>> PacketFabric<R> {
    /// Use the same configuration for construction and scheduling. The scenario
    /// duration must equal the serving window, including any partial final cell.
    pub fn new(path: impl AsRef<Path>, cfg: &Config, execute: R) -> Result<Self, String> {
        let mtu = |t: &Transport| {
            workload_transport_mtu(&t.flow_type, t.priority, &t.traffic).map_err(|e| e.to_string())
        };
        let mut max_frame = mtu(&cfg.kv_transport)?;
        let prefill = cfg.prefill.ranks.iter().flatten().copied();
        let decode = cfg.decode.ranks.iter().flatten().copied();
        let mut instances = Vec::new();
        if let Some(moe) = &cfg.moe {
            let ep_mtu = mtu(&moe.transport)?;
            max_frame = max_frame.max(ep_mtu);
            // A nonzero pair carries at least one copy. Cap the declaration at
            // one EP frame so a larger KV MTU cannot overstate its lane delay.
            instances.extend(cfg.decode.ranks.iter().map(|ranks| Instance {
                ranks: ranks.clone(),
                min_ep_message_bytes: moe.bytes_per_copy.min(ep_mtu),
            }));
            // Any decode rank can serve a request. Declare KV pairs separately
            // so the one-byte floor never overrides a decode group's EP floor.
            for src in prefill {
                instances.extend(decode.clone().map(|dst| Instance {
                    ranks: vec![src, dst],
                    min_ep_message_bytes: 1,
                }));
            }
        } else {
            // All colocated KV endpoints need notify lanes before link IDs are assigned.
            instances.push(Instance {
                ranks: prefill.chain(decode).collect(),
                min_ep_message_bytes: 1,
            });
        }
        let checkpoint = Graft::new(path, None, &instances, max_frame, cfg.decision_ns)
            .map_err(|e| e.to_string())?;
        if checkpoint.image().stop_time_ns != cfg.stop_ns {
            return Err("scenario duration and serving window disagree".into());
        }
        Ok(Self {
            checkpoint,
            execute,
            pending: Vec::new(),
            summary: RunSummary::default(),
        })
    }

    /// Live checkpoint, including decisions installed after the latest stop.
    pub fn image(&self) -> &SimulationImage {
        self.checkpoint.image()
    }

    /// Packet and byte counters accumulated across all completed segments.
    pub fn summary(&self) -> RunSummary {
        self.summary
    }
}

impl<R: FnMut(&SimulationImage, u64) -> Result<RunResult, String>> Fabric for PacketFabric<R> {
    fn advance(&mut self, stop_ns: u64) -> Result<Vec<Observation>, String> {
        if self.checkpoint.next_stop_ns() != Some(stop_ns) {
            return Err("packet fabric requires the next fixed-grid stop".into());
        }
        let delta = self.checkpoint.advance(&mut self.execute)?;
        let total = &mut self.summary;
        total.sourced_packets += delta.sourced_packets;
        total.sourced_bytes += delta.sourced_bytes;
        total.departed_packets += delta.departed_packets;
        total.departed_bytes += delta.departed_bytes;
        total.admitted_packets += delta.admitted_packets;
        total.admitted_bytes += delta.admitted_bytes;
        total.received_packets += delta.received_packets;
        total.received_bytes += delta.received_bytes;
        total.dropped_packets += delta.dropped_packets;
        total.dropped_bytes += delta.dropped_bytes;
        total.feedback_packets += delta.feedback_packets;
        total.feedback_bytes += delta.feedback_bytes;

        let image = self.checkpoint.image();
        let mut observations = Vec::new();
        self.pending.retain(|watch| {
            let Some(time_ns) = watch.finish(image) else {
                return true;
            };
            observations.push(Observation {
                time_ns,
                marker: watch.marker,
            });
            false
        });
        Ok(observations)
    }

    fn graft(&mut self, f: &Fragment) -> Result<(), String> {
        let markers: BTreeMap<_, _> = std::iter::once((f.step_marker, Marker::Step(f.id)))
            .chain(f.kv_markers.iter().map(|&(id, op)| (op, Marker::Kv(id))))
            .collect();
        if markers.len() != 1 + f.kv_markers.len() {
            return Err("duplicate compute marker".into());
        }
        for &op in markers.keys() {
            if !matches!(
                f.workload.operations.get(op).map(|op| &op.kind),
                Some(OperationKind::Compute { .. })
            ) {
                return Err(format!("operation {op} is not a compute marker"));
            }
        }
        let added = self
            .checkpoint
            .graft(f.start_ns, &f.workload)
            .map_err(|e| e.to_string())?;
        let mut watches = BTreeMap::new();
        for (op, marker) in markers {
            let id = added.compute_id(op).expect("validated compute marker");
            let group = f.workload.operations[op].group;
            let ranks = Vec::with_capacity(f.workload.groups[group].len());
            watches.insert(id, Watch { marker, ranks });
        }

        // Compute flows are local to their source. Resolve each new one once,
        // without walking historical stages or assuming host IDs are slots.
        let image = self.checkpoint.image();
        for flow in &image.flows[added.flows] {
            if flow.source != flow.target {
                continue;
            }
            let slot = image.nodes[flow.source.0 as usize].state_slot as usize;
            let host = &image.host_states[slot];
            let pos = host
                .generators
                .binary_search_by_key(&flow.id, |g| g.flow)
                .expect("grafted source generator");
            if let Some(StageRole::Compute(c)) = host.stages[pos].as_ref().map(|s| &s.role) {
                if let Some(watch) = watches.get_mut(&c.compute_id) {
                    watch.ranks.push((slot, pos));
                }
            }
        }
        debug_assert!(watches.values().all(|w| !w.ranks.is_empty()));
        self.pending.extend(watches.into_values());
        Ok(())
    }
}
