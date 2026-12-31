//! Append a typed workload to a stopped packet simulation without disturbing live LP state.
//! The stop grid is part of the simulation. Labels come from the cursors at that stop.

use std::collections::BTreeSet;
use std::ops::Range;
use std::path::Path;

use days_executor::{
    Backend, FlowGeneratorKind, FlowId, GeneratorStatus, HostState, LinkId, NodeId, PayloadId,
    RunResult, RunSummary, SimulationImage, StageOperation, StagePredecessors, StageRole, validate,
};

use crate::scenario::{CompileError, fragment::Compiler, workload::Workload};

pub use crate::scenario::fragment::Instance;

/// Positions of a decision's stages in the append-only checkpoint.
#[derive(Debug)]
pub struct Grafted {
    pub flows: Range<usize>,
    computes: Vec<Option<u64>>,
}

impl Grafted {
    /// The compute group to watch for this local workload operation, across all its ranks.
    pub fn compute_id(&self, operation: usize) -> Option<u64> {
        self.computes.get(operation).copied().flatten()
    }
}

/// A base fabric, its per-pair ECMP ordinals, and the latest checkpoint.
pub struct Graft {
    compiler: Compiler,
    image: SimulationImage,
    channels: BTreeSet<(LinkId, NodeId)>,
    decision_ns: u64,
    stop_ns: u64,
}

impl Graft {
    /// Lower the base scenario and optional training job once. `max_frame_bytes` bounds
    /// PFC traffic and is the MTU used to derive the minimum NVLink message delay.
    pub fn new(
        path: impl AsRef<Path>,
        training: Option<&Workload>,
        instances: &[Instance],
        max_frame_bytes: u64,
        decision_ns: u64,
    ) -> Result<Self, CompileError> {
        if decision_ns == 0 {
            return Err(CompileError::Invalid(
                "decision latency must be positive".into(),
            ));
        }
        let (compiler, image) = Compiler::new(path.as_ref(), training, instances, max_frame_bytes)?;
        let channels = image.channels[compiler.controls..]
            .iter()
            .map(|c| (c.link, c.target))
            .collect();
        Ok(Self {
            compiler,
            image,
            channels,
            decision_ns,
            stop_ns: 0,
        })
    }

    pub fn image(&self) -> &SimulationImage {
        &self.image
    }

    /// Next exclusive stop on the fixed D grid, clipping the final cell to the window.
    pub fn next_stop_ns(&self) -> Option<u64> {
        (self.stop_ns < self.image.stop_time_ns).then(|| {
            self.stop_ns
                .saturating_add(self.decision_ns)
                .min(self.image.stop_time_ns)
        })
    }

    /// Run the caller's backend to the next exclusive stop. Move the four resume tables
    /// back into the image, preserving queued packets, timers, and all transport state.
    pub fn advance(
        &mut self,
        run: impl FnOnce(&SimulationImage, u64) -> Result<RunResult, String>,
    ) -> Result<RunSummary, String> {
        let stop = self.next_stop_ns().ok_or("serving window has ended")?;
        let result = run(&self.image, stop)?;
        self.image.host_states = result.host_states;
        self.image.switch_states = result.switch_states;
        self.image.initial_packets = result.resident_packets;
        self.image.initial_events = result.pending_events;
        self.stop_ns = stop;
        Ok(result.summary)
    }

    /// Inspect a validated fragment with local IDs and time origin, without consuming any
    /// counters. Its physical declarations and initial routing state match the next graft.
    pub fn lower_fragment(&self, workload: &Workload) -> Result<SimulationImage, CompileError> {
        refuse_hpcc(workload)?;
        let image = self.compiler.preview(workload)?;
        refuse_uncarried(&image)?;
        Ok(image)
    }

    /// Schedule compute roots at their exact absolute release time (observation + D).
    /// All fallible work precedes mutation of the checkpoint and routing state.
    pub fn graft(&mut self, start_ns: u64, workload: &Workload) -> Result<Grafted, CompileError> {
        if start_ns < self.stop_ns {
            return Err(CompileError::Invalid(
                "fragment starts before the current stop".into(),
            ));
        }
        refuse_hpcc(workload)?;
        let mut fragment = self.compiler.lower(workload)?;
        refuse_uncarried(&fragment.image)?;
        let first = self.image.flows.len();
        // Reinstall each fresh table under its final flow ID on the live ports.
        let sack: Vec<_> = fragment
            .image
            .host_states
            .iter()
            .filter_map(|h| h.tcp_receivers.sack())
            .flat_map(|table| table.senders.keys())
            .map(|id| days_executor::FlowId(first as u64 + id.0))
            .collect();
        rewrite(&mut fragment.image, &self.image, &self.compiler, start_ns)?;
        let mut trial = (self.compiler.check_combined_routes() || !sack.is_empty())
            .then(|| (self.image.clone(), self.channels.clone()));
        let (image, channels) = match &mut trial {
            Some((image, channels)) => (image, channels),
            None => (&mut self.image, &mut self.channels),
        };
        let incoming = &mut fragment.image;
        for (host, new) in image
            .host_states
            .iter_mut()
            .zip(incoming.host_states.drain(..))
        {
            append_host(host, new);
        }
        image.flows.append(&mut incoming.flows);
        image.stage_joins.append(&mut incoming.stage_joins);
        image
            .seeded_all_to_alls
            .append(&mut incoming.seeded_all_to_alls);
        if !incoming.stage_streams.is_empty() {
            let mut streams = std::mem::take(&mut image.stage_streams).into_vec();
            merge(&mut streams, &incoming.stage_streams, |s| s.operation);
            image.stage_streams = streams.into_boxed_slice();
        }
        merge(&mut image.initial_events, &incoming.initial_events, |e| {
            e.key
        });
        merge(&mut image.initial_packets, &incoming.initial_packets, |p| {
            p.id
        });
        for &channel in &incoming.channels[self.compiler.controls..] {
            if channels.insert((channel.link, channel.target)) {
                image.channels.push(channel);
            }
        }
        for id in sack {
            image
                .enable_sack(id)
                .map_err(|e| CompileError::Invalid(e.into()))?;
        }
        if let Some((image, channels)) = trial {
            validate(&image, Backend::Scalar).map_err(|e| CompileError::Invalid(e.to_string()))?;
            self.image = image;
            self.channels = channels;
        }
        Ok(Grafted {
            flows: first..self.image.flows.len(),
            computes: self.compiler.accept(fragment),
        })
    }
}

/// HPCC keeps INT state at every switch port on its routes. The live switches have none for a
/// flow that was not in the base scenario, so an HPCC fragment cannot even be lowered. An HPCC
/// transport always names its `hpcc` table.
fn refuse_hpcc(workload: &Workload) -> Result<(), CompileError> {
    if workload
        .transports
        .iter()
        .any(|t| t.traffic.contains("hpcc"))
    {
        return Err(CompileError::Unsupported(
            "serving grafts do not support HPCC transports".into(),
        ));
    }
    Ok(())
}

/// `append_host` does not move the host state of these protocols.
fn refuse_uncarried(fragment: &SimulationImage) -> Result<(), CompileError> {
    let protocol = if fragment.has_bbr() {
        "BBR"
    } else if fragment.has_falcon() {
        "Falcon"
    } else {
        return Ok(());
    };
    Err(CompileError::Unsupported(format!(
        "serving grafts do not support {protocol}"
    )))
}

fn rewrite(
    fragment: &mut SimulationImage,
    base: &SimulationImage,
    compiler: &Compiler,
    start_ns: u64,
) -> Result<(), CompileError> {
    let flow_offset = base.flows.len() as u64;
    base.flows
        .len()
        .checked_add(fragment.flows.len())
        .ok_or(CompileError::Id)?;
    let joins = u32::try_from(base.stage_joins.len()).map_err(|_| CompileError::Id)?;
    let node_count = base.nodes.len() as u64;
    // Fresh tokens are emitted in host generator order. Payload zero is itself a valid
    // token. Keep absence explicit for blocked stages and roots beyond the endpoint.
    let mut tokens = vec![None; fragment.flows.len()];
    for (host, live) in fragment.host_states.iter_mut().zip(&base.host_states) {
        host.next_origin_seq = live.next_origin_seq;
        let mut sequence = live.next_payload_seq;
        for (generator, stage) in host.generators_with_stages_mut() {
            let stage = stage.expect("workload generators have stage metadata");
            let local = generator.flow.0 as usize;
            let emission = &mut generator.next_emission;
            let root = match &mut stage.role {
                StageRole::Compute(c) => {
                    c.compute_id += if c.consumption_of().is_some() {
                        compiler.next_collective
                    } else {
                        compiler.next_compute
                    };
                    if stage.activated {
                        emission.departure_time_ns =
                            start_ns.checked_add(c.duration_ns).ok_or_else(|| {
                                CompileError::Invalid("root compute deadline overflows".into())
                            })?;
                        if emission.departure_time_ns > base.stop_time_ns {
                            emission.status = GeneratorStatus::Stopped;
                            emission.payload = PayloadId(0);
                        }
                    }
                    stage.activated && emission.status == GeneratorStatus::Scheduled
                }
                StageRole::Collective(c) => {
                    if stage.activated && c.rendezvous.is_some() {
                        return Err(CompileError::Unsupported(
                            "grafting rendezvous requires compute roots at both ends".into(),
                        ));
                    }
                    c.collective_id += compiler.next_collective;
                    false
                }
            };
            if root || matches!(generator.kind, FlowGeneratorKind::Roce(_)) {
                let token = PayloadId::from_node_sequence(
                    fragment.flows[local].source,
                    node_count,
                    sequence,
                )
                .ok_or(CompileError::Id)?;
                sequence += 1;
                tokens[local] = Some(token);
                emission.payload = token;
                if let FlowGeneratorKind::Roce(roce) = &mut generator.kind {
                    roce.pacing_timer_payload = token;
                }
            }
            for predecessor in [
                &mut stage.dependencies.local,
                &mut stage.dependencies.inbound,
            ] {
                match predecessor {
                    StagePredecessors::None => {}
                    StagePredecessors::One(flow) => flow.0 += flow_offset,
                    StagePredecessors::Join { first, .. } => {
                        *first = first.checked_add(joins).ok_or(CompileError::Id)?
                    }
                }
            }
            generator.flow.0 += flow_offset;
        }
        host.next_payload_seq = sequence;
        for rx in &mut host.tcp_receivers {
            rx.flow.0 += flow_offset;
        }
        for rx in host.roce_receivers.iter_mut().flatten() {
            rx.flow.0 += flow_offset;
        }
        if let Some(sel) = host.roce_selective.as_deref_mut() {
            for s in sel.senders.iter_mut() {
                s.flow.0 += flow_offset;
            }
            for rx in sel.receivers.iter_mut() {
                rx.flow.0 += flow_offset;
            }
            if let Some(t) = sel.parts_mut().1 {
                t.senders = std::mem::take(&mut t.senders)
                    .into_values()
                    .map(|mut sender| {
                        sender.flow.0 += flow_offset;
                        (sender.flow, sender)
                    })
                    .collect();
                t.received = std::mem::take(&mut t.received)
                    .into_iter()
                    .map(|(id, bytes)| (FlowId(id.0 + flow_offset), bytes))
                    .collect();
            }
        }
    }
    // Local events are already sorted by time and host origin sequence. Surviving
    // roots form a prefix for each host, so no cursor is spent on a stopped root.
    fragment
        .initial_events
        .retain(|e| e.key.time_ns <= base.stop_time_ns.saturating_sub(start_ns));
    for event in &mut fragment.initial_events {
        let slot = base.nodes[event.key.origin_node.0 as usize].state_slot as usize;
        let host = &mut fragment.host_states[slot];
        let index = fragment
            .initial_packets
            .binary_search_by_key(&event.payload, |p| p.id)
            .expect("validated root token");
        let flow = fragment.initial_packets[index].flow;
        event.payload = tokens[flow.0 as usize].expect("scheduled compute token");
        event.key.origin_seq = host.next_origin_seq;
        host.next_origin_seq = host
            .next_origin_seq
            .checked_add(1)
            .ok_or(CompileError::Id)?;
        event.key.time_ns += start_ns;
    }
    fragment.initial_packets.retain_mut(|packet| {
        let Some(id) = tokens[packet.flow.0 as usize] else {
            return false;
        };
        packet.id = id;
        packet.flow.0 += flow_offset;
        true
    });
    fragment.initial_packets.sort_unstable_by_key(|p| p.id);
    for flow in &mut fragment.flows {
        flow.id.0 += flow_offset;
    }
    for predecessor in &mut fragment.stage_joins {
        predecessor.0 += flow_offset;
    }
    for entry in &mut fragment.seeded_all_to_alls {
        entry.collective_id += compiler.next_collective;
    }
    for entry in &mut fragment.stage_streams {
        match &mut entry.operation {
            StageOperation::Collective(id) => *id += compiler.next_collective,
            StageOperation::Compute(id) => *id += compiler.next_compute,
        }
    }
    Ok(())
}

fn append_host(host: &mut HostState, mut new: HostState) {
    host.next_origin_seq = new.next_origin_seq;
    host.next_payload_seq = new.next_payload_seq;
    if !new.stages.is_empty() {
        host.stages.resize(host.generators.len(), None);
        host.stages.append(&mut new.stages);
        host.generators.append(&mut new.generators);
    }
    // The first RoCE sender of a host brings the state of its card. A live card stays: the new
    // senders do not wait yet, and appending them moves no place in `waiting` or `next`.
    if host.pfc.is_none() {
        host.pfc = new.pfc;
    }
    // New flow IDs follow every live one, so appending keeps the table in ascending order.
    if !new.tcp_receivers.is_empty() {
        let all = host.tcp_receivers.iter().chain(&new.tcp_receivers);
        let rows = all.cloned().collect::<Vec<_>>();
        if let Some(table) = host.tcp_receivers.sack_mut() {
            table.rows = rows.into_boxed_slice();
        } else {
            host.tcp_receivers = rows.into();
        }
    }
    if let Some(receivers) = new.roce_receivers {
        let mut all = host.roce_receivers.take().unwrap_or_default().into_vec();
        all.reserve_exact(receivers.len());
        all.extend(receivers.into_vec());
        host.roce_receivers = Some(all.into_boxed_slice());
    }
    if let Some(new_sel) = new.roce_selective {
        let (rows, mut table) = host
            .roce_selective
            .take()
            .map(|s| s.into_parts())
            .unwrap_or_default();
        let (added, controls) = new_sel.into_parts();
        let mut senders = rows.senders.into_vec();
        senders.reserve_exact(added.senders.len());
        senders.extend(added.senders.into_vec());
        let mut receivers = rows.receivers.into_vec();
        receivers.reserve_exact(added.receivers.len());
        receivers.extend(added.receivers.into_vec());
        if let Some(mut added) = controls {
            let live = table.get_or_insert_default();
            live.senders.append(&mut added.senders);
            live.received.append(&mut added.received);
        }
        let rows = days_executor::roce_selective::SelectiveRows {
            senders: senders.into_boxed_slice(),
            receivers: receivers.into_boxed_slice(),
        };
        host.roce_selective = Some(Box::new(days_executor::HostSelectiveRoceState::new(
            rows, table,
        )));
    }
}

/// Merge disjoint sorted runs from the back, moving just the overlapping suffix.
fn merge<T: Copy, K: Ord>(live: &mut Vec<T>, new: &[T], key: impl Fn(&T) -> K) {
    let Some(&first) = new.first() else { return };
    let mut i = live.len();
    let mut j = new.len();
    live.resize(i + j, first);
    while j > 0 {
        if i > 0 && key(&live[i - 1]) > key(&new[j - 1]) {
            i -= 1;
            live[i + j] = live[i];
        } else {
            j -= 1;
            live[i + j] = new[j];
        }
    }
}
