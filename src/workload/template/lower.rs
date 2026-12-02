//! Place a serial step on Megatron rank groups. Server-local delays accumulate
//! until the next network collective. Each rank waits for the previous
//! collective's instance at that same rank through the world compute group.

use crate::workload::expert_tp::{ExpertDelays, predecessors};
use std::{collections::BTreeMap, ops::Range};

use crate::scenario::collective_shapes::CollectiveShape;
use crate::scenario::workload::{Algorithm, Operation, OperationKind, Workload};
use crate::topos::rail::ServerLocality;
use crate::workload::aicb::{self, ExpertRouting, Fidelity, ImbalanceParams, WireCollective};
use crate::workload::fusion::{PendingSegment, fused_duration_ns, local_port_concurrency};

use super::config::{Config, ScheduleKind};
use super::records::{self, Event, Family, Sizing, Step};

/// Logical collective instances in serial issue order. Production lowering
/// specializes CAPTURE to false and never constructs these rows.
#[allow(
    dead_code,
    reason = "the observation fields are read by test-feature callers"
)]
pub struct Row {
    pub label: String,
    pub phase: &'static str,
    pub microbatch: Option<usize>,
    pub layer_id: Option<usize>,
    pub dtype: &'static str,
    pub reduction: Option<String>,
    pub algorithm: Algorithm,
    pub group: Vec<u32>,
    pub raw_bytes: u64,
    pub effective_bytes: u64,
    pub message_bytes: u64,
    pub channels: u32,
    pub stream: u32,
    pub compute_ns: u64,
    pub process_time_ns: u64,
}

pub struct Inspection {
    pub workload: Workload,
    pub rows: Vec<Row>,
}

pub(super) struct RankFamily {
    // An index into Workload::groups per group, in the original rank order.
    pub groups: Vec<usize>,
    pub size: u32,
    pub per_server: Option<u32>,
}

pub(super) struct Families {
    pub tp: RankFamily,
    pub ep: RankFamily,
    pub dp: RankFamily,
    pub expert_dp: RankFamily,
    pub joint: RankFamily,
    pub world: RankFamily,
}

// Register rank membership once, including overlaps between entire families
// (e.g. a single replica of TP x EP is also the entire world). SimAI ring
// sizing requires equal membership on every server and in every instance.
fn register<'a>(
    groups: impl Iterator<Item = &'a [u32]>,
    gpus_per_server: u32,
    ranks: &mut Vec<Vec<u64>>,
    index: &mut BTreeMap<&'a [u32], usize>,
) -> RankFamily {
    let mut ids = Vec::new();
    let mut size = 0;
    let mut per_server = None;
    let mut regular = true;
    for group in groups {
        size = group.len() as u32;
        let runs = group.chunk_by(|a, b| a / gpus_per_server == b / gpus_per_server);
        for run in runs {
            let count = run.len() as u32;
            regular &= *per_server.get_or_insert(count) == count;
        }
        let id = index.entry(group).or_insert_with(|| {
            let id = ranks.len();
            ranks.push(group.iter().copied().map(u64::from).collect());
            id
        });
        ids.push(*id);
    }
    RankFamily {
        groups: ids,
        size,
        per_server: per_server.filter(|_| regular),
    }
}

impl Families {
    pub(super) fn new(cfg: &Config, workload: &mut Workload) -> Result<Self, String> {
        let unit = cfg.rail.gpus_per_server;
        let placed = aicb::form_groups(&cfg.header, Fidelity::Megatron, unit)
            .map_err(|error| error.to_string())?;
        let world: Vec<_> = (0..cfg.header.all_gpus).collect();
        let joint = cfg
            .header
            .tp
            .checked_mul(cfg.header.ep)
            .ok_or("TP x EP overflows")?;
        let mut index = BTreeMap::new();
        Ok(Self {
            tp: register(placed.tp.groups(), unit, &mut workload.groups, &mut index),
            ep: register(placed.ep.groups(), unit, &mut workload.groups, &mut index),
            dp: register(placed.dp.groups(), unit, &mut workload.groups, &mut index),
            expert_dp: register(
                placed.dp_ep.groups(),
                unit,
                &mut workload.groups,
                &mut index,
            ),
            joint: register(
                world.chunks_exact(joint as usize),
                unit,
                &mut workload.groups,
                &mut index,
            ),
            world: register(
                std::iter::once(world.as_slice()),
                unit,
                &mut workload.groups,
                &mut index,
            ),
        })
    }

    pub(super) fn get(&self, family: Family) -> &RankFamily {
        match family {
            Family::Tp => &self.tp,
            Family::Ep => &self.ep,
            Family::Dp => &self.dp,
            Family::ExpertDp => &self.expert_dp,
            Family::Joint => &self.joint,
            Family::World => &self.world,
        }
    }
}

pub(super) enum StepOutcome {
    Skip,
    RoutedTp,
    Local {
        steps: u32,
        message: u64,
        channels: u32,
    },
    Wire {
        bytes: u64,
        fallback: bool,
        matrix: Option<(ImbalanceParams, u64, bool, u64)>,
    },
}

#[allow(clippy::too_many_arguments)]
#[inline]
pub(super) fn prepare_step<const CAPTURE: bool>(
    cfg: &Config,
    step: &Step,
    families: &Families,
    expert: &mut ExpertDelays,
    result: &mut Inspection,
    locality: &ServerLocality,
    mtu: u64,
    wire_stream: u32,
) -> Result<StepOutcome, String> {
    let family = families.get(step.family);
    if family.size < 2 {
        return Ok(StepOutcome::Skip);
    }
    let ordinary = family
        .per_server
        .ok_or_else(|| format!("{}: unequal group ranks per server", step.label))?;
    let shape = match step.algorithm {
        Algorithm::AllGather => CollectiveShape::AllGather,
        Algorithm::ReduceScatter => CollectiveShape::ReduceScatter,
        Algorithm::AllReduce => CollectiveShape::AllReduce,
        Algorithm::AllToAll => CollectiveShape::AllToAll,
        Algorithm::SendRecv => return Err("SendRecv needs a pipeline schedule".into()),
    };
    let bytes = match step.sizing {
        Sizing::Forward | Sizing::Control => step.bytes.max(aicb::FP_CLAMP_BYTES),
        Sizing::Exact | Sizing::Bulk => step.bytes,
    };
    let (mut channels, steps, mut message) = aicb::bulk_shape(shape, bytes, family.size, ordinary);
    let fallback = matches!(step.sizing, Sizing::Control) && message == 0;
    if fallback {
        (channels, _, message) = aicb::bulk_shape(shape, bytes, family.size, 1);
        if message == 0 {
            return Err(format!(
                "{}: 4096-byte control ring floors to zero even on one channel over {} ranks",
                step.label, family.size
            ));
        }
    }
    let routed_tp = match (cfg.routing, step.matrix, step.family) {
        (ExpertRouting::Imbalanced(params), Some((matrix, _)), Family::Tp) => {
            let copies = params
                .tokens_per_rank
                .checked_mul(u64::from(params.topk))
                .and_then(|v| v.checked_mul(u64::from(family.size)))
                .ok_or("expert TP copies overflow")?;
            let width = step.bytes / copies;
            let groups = &result.workload.groups;
            let received = expert.charge(
                (params, matrix),
                families.ep.groups.iter().map(|&id| groups[id].as_slice()),
                0..cfg.header.all_gpus as usize,
                (width, steps as u32, channels),
                locality,
                mtu,
            )?;
            Some((received, width))
        }
        _ => None,
    };
    let matrix = match (cfg.routing, step.matrix, step.family) {
        (ExpertRouting::Imbalanced(p), Some((matrix, transpose)), Family::Ep) => {
            let copies = p
                .tokens_per_rank
                .checked_mul(u64::from(p.topk))
                .ok_or("expert routing copies overflow")?;
            if copies == 0
                || !bytes.is_multiple_of(copies)
                || !p.experts.is_multiple_of(family.size)
            {
                return Err(format!(
                    "{}: seeded bytes or experts do not divide evenly",
                    step.label
                ));
            }
            Some((p, matrix, transpose, bytes / copies))
        }
        _ => None,
    };
    // Seeded pairs carry whole routed copies even when their
    // nominal equal split is fractional or smaller than a byte.
    let exact = matches!(step.sizing, Sizing::Exact);
    if message == 0 && routed_tp.is_none() && matrix.is_none() {
        if exact {
            return Err(format!(
                "{}: exact {}-byte collective over {} ranks and {channels} channels floors to zero bytes per message",
                step.label, bytes, family.size
            ));
        }
        // Keep Megatron's elision only for ordinary AICB-shaped bulk traffic.
        return Ok(StepOutcome::Skip);
    }
    if exact
        && routed_tp.is_none()
        && matrix.is_none()
        && !bytes.is_multiple_of(u64::from(family.size) * u64::from(channels))
    {
        return Err(format!(
            "{}: exact {bytes}-byte collective over {} ranks and {channels} channels leaves a partial chunk",
            step.label, family.size
        ));
    }
    // Seeded EP uses the shared per-pair NVLink timing even on one server.
    let fuse_local = family.size == ordinary && matrix.is_none();
    let row_stream = if routed_tp.is_some() || fuse_local {
        0
    } else {
        wire_stream
    };
    if CAPTURE {
        for &id in &family.groups {
            let ranks = &result.workload.groups[id];
            let (raw_bytes, effective_bytes, message_bytes) =
                if let Some((received, width)) = routed_tp {
                    let sum = ranks
                        .iter()
                        .try_fold(0_u64, |total, &rank| {
                            total.checked_add(received[rank as usize])
                        })
                        .ok_or("expert TP group count overflow")?
                        .checked_mul(width)
                        .ok_or("expert TP group bytes overflow")?;
                    (sum, sum, sum / u64::from(family.size) / u64::from(channels))
                } else {
                    (step.bytes, bytes, message)
                };
            let group = ranks.iter().map(|&r| r as u32).collect();
            result.rows.push(Row {
                label: step.label.to_owned(),
                phase: step.phase,
                microbatch: step.microbatch,
                layer_id: step.layer_id,
                dtype: step.dtype,
                reduction: step.reduction.map(str::to_owned),
                algorithm: step.algorithm,
                group,
                raw_bytes,
                effective_bytes,
                message_bytes,
                channels,
                stream: row_stream,
                compute_ns: step.compute_ns,
                process_time_ns: 100,
            });
        }
    }
    if routed_tp.is_some() {
        Ok(StepOutcome::RoutedTp)
    } else if fuse_local {
        Ok(StepOutcome::Local {
            steps: u32::try_from(steps).map_err(|_| "too many local ring steps")?,
            message,
            channels,
        })
    } else {
        Ok(StepOutcome::Wire {
            bytes,
            fallback,
            matrix,
        })
    }
}

struct Emitter {
    expert: ExpertDelays,
    result: Inspection,
    pending: PendingSegment,
    local_shapes: Vec<(u32, u64, u32)>,
    after: Vec<usize>,
    ordinal: u64,
    locality: ServerLocality,
    mtu: u64,
    world: usize,
}

impl Emitter {
    fn delay(&mut self, ns: u64) -> Result<(), String> {
        self.pending
            .add_delay(ns)
            .ok_or_else(|| "fused compute duration overflows".into())
    }

    fn compute(&mut self) -> Result<Range<usize>, String> {
        let (delay, locals) = self
            .pending
            .take()
            .ok_or("network collective has no compute predecessor")?;
        let duration_ns = fused_duration_ns(
            delay,
            locals.iter().map(|&id| self.local_shapes[id]),
            &self.locality,
            self.mtu,
        )
        .map_err(|_| "fused local collective duration overflows")?;
        self.local_shapes.clear();
        let ir = &mut self.result.workload;
        if self.expert.pending() {
            let n = ir.groups[self.world].len();
            return self.expert.push_segment(
                ir,
                0..n,
                &std::mem::take(&mut self.after),
                duration_ns,
            );
        }
        let id = ir.operations.len();
        ir.operations.push(Operation {
            group: self.world,
            after: std::mem::take(&mut self.after),
            stream: 0,
            kind: OperationKind::Compute { duration_ns },
        });
        Ok(id..id + 1)
    }

    fn issue<const CAPTURE: bool>(
        &mut self,
        cfg: &Config,
        step: Step,
        families: &Families,
    ) -> Result<(), String> {
        match prepare_step::<CAPTURE>(
            cfg,
            &step,
            families,
            &mut self.expert,
            &mut self.result,
            &self.locality,
            self.mtu,
            0,
        )? {
            StepOutcome::Skip => return Ok(()),
            StepOutcome::RoutedTp => return self.delay(100),
            StepOutcome::Local {
                steps,
                message,
                channels,
            } => {
                let family = families.get(step.family);
                let shape = match step.algorithm {
                    Algorithm::AllGather => CollectiveShape::AllGather,
                    Algorithm::ReduceScatter => CollectiveShape::ReduceScatter,
                    Algorithm::AllReduce => CollectiveShape::AllReduce,
                    Algorithm::AllToAll => CollectiveShape::AllToAll,
                    Algorithm::SendRecv => {
                        return Err("SendRecv needs a pipeline schedule".into());
                    }
                };
                self.pending.add_local(self.local_shapes.len());
                self.local_shapes.push((
                    steps,
                    message,
                    local_port_concurrency(shape, family.size, channels),
                ));
            }
            StepOutcome::Wire {
                bytes,
                fallback,
                matrix,
            } => {
                let family = families.get(step.family);
                let compute = self.compute()?;
                let ir = &mut self.result.workload;
                for (instance, &group) in family.groups.iter().enumerate() {
                    let seeded = matrix.map(|(params, matrix, transpose, per_copy)| {
                        params.matrix(matrix, instance, transpose, per_copy)
                    });
                    let kind = WireCollective {
                        algorithm: step.algorithm,
                        bytes,
                        single_ring: fallback,
                        seeded,
                    }
                    .operation(&ir.groups[group], cfg.rail.gpus_per_server, self.ordinal)
                    .ok_or_else(|| {
                        format!("{} group {instance} is not SimAI-regular", step.label)
                    })?;
                    self.after.push(ir.operations.len());
                    ir.operations.push(Operation {
                        group,
                        stream: 0,
                        after: predecessors(&compute, 0, &ir.groups[group]),
                        kind,
                    });
                }
                self.ordinal += 1;
            }
        }
        self.delay(100)
    }
}

pub(super) fn lower<const CAPTURE: bool>(cfg: &Config) -> Result<Inspection, String> {
    if cfg.schedule == ScheduleKind::Overlap {
        return super::schedule::lower::<CAPTURE>(cfg);
    }
    let mut workload = Workload {
        transports: vec![cfg.transport.clone()],
        ..Workload::default()
    };
    let families = Families::new(cfg, &mut workload)?;
    let mut emitter = Emitter {
        expert: ExpertDelays::default(),
        result: Inspection {
            workload,
            rows: Vec::new(),
        },
        pending: PendingSegment::default(),
        local_shapes: Vec::new(),
        after: Vec::new(),
        ordinal: 0,
        locality: ServerLocality::new(cfg.rail),
        mtu: cfg.mtu,
        world: families.world.groups[0],
    };
    records::schedule(cfg, &mut |event| match event {
        Event::Delay(ns) => emitter.delay(ns),
        Event::Collective(step) => emitter.issue::<CAPTURE>(cfg, step, &families),
    })?;
    // Local collectives after the last network boundary still execute. A bare
    // loop bookkeeping delay after the last issue creates no further stage.
    if !emitter.local_shapes.is_empty() || emitter.expert.pending() {
        emitter.compute()?;
    }
    Ok(emitter.result)
}
