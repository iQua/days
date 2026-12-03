//! PP1 compute/communication overlap schedule:
//! - Stream 0: single compute resource per rank (including fused local TP delays).
//! - Stream 1: model communication (`Count`, `Dispatch`, `RouterProbsEp`, `Combine`).
//! - Stream 2: DP and optimizer synchronization (early `expert_grad_rs`, ordinary
//!   `dense_grad_rs`, world controls, child parameter gathers, and loss report).
//!
//! For `M` microbatches: execute `F(0)` alone, pair `(B(i), F(i+1))` in a deterministic
//! alternating order starting with backward (draining both passes before advancing),
//! then execute `B(M-1)` alone. Early `expert_grad_rs` launches on Stream 2 at the end
//! of the last contributing MoE backward visit across all microbatches and joins before
//! `rerun_vote`.

use std::ops::Range;

use crate::scenario::workload::{Algorithm, Operation, OperationKind, Workload};
use crate::topos::rail::ServerLocality;
use crate::workload::aicb::WireCollective;
use crate::workload::expert_tp::ExpertDelays;
use crate::workload::fusion::{PendingSegment, fused_duration_ns};

use super::config::{Config, Durations, GradientSyncProfile, LayerKind};
use super::lower::{Families, Inspection, StepOutcome, prepare_step};
use super::records::{
    DENSE, Family, LOSS, MOE, Role, Sizing, Step, Visit, is_family_active, optimizer_buckets,
    role_step,
};

const STREAM_COMPUTE: u32 = 0;
const STREAM_MODEL_COMM: u32 = 1;
const STREAM_DP_SYNC: u32 = 2;

/// Operations produced by one collective issue across all instances of a rank family,
/// partitioning `0..world`. Stored as `(first_op_id..end_op_id)` plus an O(1) per-rank
/// family lookup.
#[derive(Clone, Copy)]
struct IssuedOps {
    family: Family,
    first: usize,
    len: usize,
}

impl IssuedOps {
    fn range(self) -> Range<usize> {
        self.first..self.first + self.len
    }
}

/// Precomputed rank -> group-instance index for every rank family (O(world) total).
struct RankMaps {
    tp: Vec<usize>,
    ep: Vec<usize>,
    dp: Vec<usize>,
    expert_dp: Vec<usize>,
    joint: Vec<usize>,
}

impl RankMaps {
    fn new(world: usize, families: &Families, groups: &[Vec<u64>]) -> Self {
        let map_family = |family: &[usize]| -> Vec<usize> {
            let mut map = vec![0; world];
            for (instance, &group_id) in family.iter().enumerate() {
                for &rank in &groups[group_id] {
                    map[rank as usize] = instance;
                }
            }
            map
        };
        Self {
            tp: map_family(&families.tp.groups),
            ep: map_family(&families.ep.groups),
            dp: map_family(&families.dp.groups),
            expert_dp: map_family(&families.expert_dp.groups),
            joint: map_family(&families.joint.groups),
        }
    }

    #[inline]
    fn op_for(&self, issued: IssuedOps, rank: usize) -> usize {
        let instance = match issued.family {
            Family::Tp => self.tp[rank],
            Family::Ep => self.ep[rank],
            Family::Dp => self.dp[rank],
            Family::ExpertDp => self.expert_dp[rank],
            Family::Joint => self.joint[rank],
            Family::World => 0,
        };
        issued.first + instance
    }
}

struct OverlapEmitter {
    world: usize,
    expert: ExpertDelays,
    result: Inspection,
    pending: PendingSegment,
    local_shapes: Vec<(u32, u64, u32)>,
    ordinal: u64,
    locality: ServerLocality,
    mtu: u64,
    world_group: usize,
    stream_tail: [Vec<Option<usize>>; 3],
    stream0_uniform: Option<usize>,
    stream0_is_singletons: bool,
    rank_maps: RankMaps,
}

impl OverlapEmitter {
    fn new(cfg: &Config, workload: Workload, families: &Families) -> Self {
        let world = cfg.header.all_gpus as usize;
        let rank_maps = RankMaps::new(world, families, &workload.groups);
        let world_group = families.world.groups[0];
        Self {
            world,
            expert: ExpertDelays::default(),
            result: Inspection {
                workload,
                rows: Vec::new(),
            },
            pending: PendingSegment::default(),
            local_shapes: Vec::new(),
            ordinal: 0,
            locality: ServerLocality::new(cfg.rail),
            mtu: cfg.mtu,
            world_group,
            stream_tail: [vec![None; world], vec![None; world], vec![None; world]],
            stream0_uniform: None,
            stream0_is_singletons: false,
            rank_maps,
        }
    }

    fn delay(&mut self, ns: u64) -> Result<(), String> {
        self.pending
            .add_delay(ns)
            .ok_or_else(|| "fused compute duration overflows".into())
    }

    fn push_unique_tail(tail: &[Option<usize>], ranks: &[u64], out: &mut Vec<usize>) {
        for &rank in ranks {
            if let Some(op) = tail[rank as usize] {
                if out.last() != Some(&op) {
                    out.push(op);
                }
            }
        }
    }

    fn flush_compute(
        &mut self,
        waiting: Option<IssuedOps>,
        families: &Families,
    ) -> Result<(), String> {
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

        if self.expert.pending() {
            let s0 = &self.stream_tail[STREAM_COMPUTE as usize];
            let maps = &self.rank_maps;
            let ops = self.expert.push_segment_per_rank(
                &mut self.result.workload,
                0..self.world,
                |_, host| {
                    let mut after = Vec::with_capacity(2);
                    if let Some(prev) = s0[host] {
                        after.push(prev);
                    }
                    if let Some(w) = waiting {
                        let op = maps.op_for(w, host);
                        if !after.contains(&op) {
                            after.push(op);
                        }
                    }
                    after
                },
                duration_ns,
            )?;
            for (rank, op) in ops.enumerate() {
                self.stream_tail[STREAM_COMPUTE as usize][rank] = Some(op);
            }
            self.stream0_uniform = None;
            self.stream0_is_singletons = true;
            return Ok(());
        }

        // Fan in from per-rank singletons through EP groups before merging back to a
        // single world compute op, keeping `after` lists O(sqrt(world)) instead of O(world).
        if self.stream0_is_singletons && families.ep.groups.len() > 1 && families.ep.size > 1 {
            let s0 = &self.stream_tail[STREAM_COMPUTE as usize];
            let mut new_ops = Vec::with_capacity(families.ep.groups.len());
            for &group in &families.ep.groups {
                let ranks = &self.result.workload.groups[group];
                let mut after = Vec::with_capacity(ranks.len() + 2);
                Self::push_unique_tail(s0, ranks, &mut after);
                if let Some(w) = waiting {
                    for &rank in ranks {
                        let op = self.rank_maps.op_for(w, rank as usize);
                        if after.last() != Some(&op) {
                            after.push(op);
                        }
                    }
                }
                after.sort_unstable();
                after.dedup();
                let id = self.result.workload.operations.len();
                self.result.workload.operations.push(Operation {
                    group,
                    after,
                    stream: STREAM_COMPUTE,
                    kind: OperationKind::Compute { duration_ns },
                });
                new_ops.push((group, id));
            }
            for (group, id) in new_ops {
                for &rank in &self.result.workload.groups[group] {
                    self.stream_tail[STREAM_COMPUTE as usize][rank as usize] = Some(id);
                }
            }
            self.stream0_uniform = None;
            self.stream0_is_singletons = false;
            return Ok(());
        }

        let mut after = Vec::with_capacity(1 + waiting.map_or(0, |w| w.len));
        if let Some(prev) = self.stream0_uniform {
            after.push(prev);
        } else {
            for &prev in &self.stream_tail[STREAM_COMPUTE as usize] {
                if let Some(op) = prev {
                    if after.last() != Some(&op) {
                        after.push(op);
                    }
                }
            }
        }
        if let Some(w) = waiting {
            after.extend(w.range());
        }
        if after.len() > 1 {
            after.sort_unstable();
            after.dedup();
        }
        let id = self.result.workload.operations.len();
        self.result.workload.operations.push(Operation {
            group: self.world_group,
            after,
            stream: STREAM_COMPUTE,
            kind: OperationKind::Compute { duration_ns },
        });
        self.stream_tail[STREAM_COMPUTE as usize].fill(Some(id));
        self.stream0_uniform = Some(id);
        self.stream0_is_singletons = false;
        Ok(())
    }

    /// Issue a collective. Returns `Some(IssuedOps)` when wire/seeded operations were
    /// emitted on `wire_stream` (leaving `pending` empty; caller owns the post-collective
    /// 100 ns delay), or `None` when skipped/fused locally (100 ns delay already applied).
    fn issue<const CAPTURE: bool>(
        &mut self,
        cfg: &Config,
        step: Step,
        families: &Families,
        wire_stream: u32,
        waiting: &mut Option<IssuedOps>,
    ) -> Result<Option<IssuedOps>, String> {
        match prepare_step::<CAPTURE>(
            cfg,
            &step,
            families,
            &mut self.expert,
            &mut self.result,
            &self.locality,
            self.mtu,
            wire_stream,
        )? {
            StepOutcome::Skip => Ok(None),
            StepOutcome::RoutedTp => {
                self.delay(100)?;
                Ok(None)
            }
            StepOutcome::Local {
                steps,
                message,
                port_concurrency,
            } => {
                self.pending.add_local(self.local_shapes.len());
                self.local_shapes.push((steps, message, port_concurrency));
                self.delay(100)?;
                Ok(None)
            }
            StepOutcome::Wire {
                bytes,
                fallback,
                matrix,
            } => {
                self.flush_compute(waiting.take(), families)?;
                let family = families.get(step.family);
                let first_op = self.result.workload.operations.len();
                let s0 = &self.stream_tail[STREAM_COMPUTE as usize];
                let s0_uniform = self.stream0_uniform;
                let sw = &self.stream_tail[wire_stream as usize];
                for (instance, &group) in family.groups.iter().enumerate() {
                    let ranks = &self.result.workload.groups[group];
                    let mut after = Vec::with_capacity(4);
                    if let Some(op) = s0_uniform {
                        after.push(op);
                    } else {
                        Self::push_unique_tail(s0, ranks, &mut after);
                    }
                    Self::push_unique_tail(sw, ranks, &mut after);
                    if after.len() > 1 {
                        after.sort_unstable();
                        after.dedup();
                    }
                    let seeded = matrix.map(|(params, matrix, transpose, per_copy)| {
                        params.matrix(matrix, instance, transpose, per_copy)
                    });
                    let kind = WireCollective {
                        algorithm: step.algorithm,
                        bytes,
                        single_ring: fallback,
                        seeded,
                    }
                    .operation(ranks, cfg.rail.gpus_per_server, self.ordinal)
                    .ok_or_else(|| {
                        format!("{} group {instance} is not SimAI-regular", step.label)
                    })?;
                    self.result.workload.operations.push(Operation {
                        group,
                        stream: wire_stream,
                        after,
                        kind,
                    });
                }
                let end_op = self.result.workload.operations.len();
                for (instance, &group) in family.groups.iter().enumerate() {
                    let op_id = first_op + instance;
                    for &rank in &self.result.workload.groups[group] {
                        self.stream_tail[wire_stream as usize][rank as usize] = Some(op_id);
                    }
                }
                self.ordinal += 1;
                Ok(Some(IssuedOps {
                    family: step.family,
                    first: first_op,
                    len: end_op - first_op,
                }))
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Section {
    Start,
    Layers,
    End,
    Done,
}

enum StepResult {
    Forked,
    EarlyExpertReady,
    Done,
}

/// O(1)-memory lazy cursor advancing one forward or backward microbatch pass to its next
/// network collective boundary, early expert-RS readiness point, or pass completion.
struct PassCursor {
    batch: usize,
    forward: bool,
    section: Section,
    // Forward layer indices: range_idx in 0..ranges.len(), repeat_idx in 0..repeat, layer_offset in 0..count.
    // Backward layer indices: rem_ranges in ranges.len()..=1, rem_repeats in repeat..=1, rem_layers in count..=1.
    range_idx: usize,
    repeat_idx: u32,
    layer_offset: u32,
    role_offset: usize,
    batch_moe_offset: u64,
    moe_index: u64,
    current_visit: Option<(Visit, LayerKind)>,
    waiting_on: Option<IssuedOps>,
    post_comm_delay: u64,
    trigger_early_expert_rs: bool,
}

impl PassCursor {
    fn new(
        cfg: &Config,
        batch: usize,
        forward: bool,
        moe_per_batch: u64,
        waiting_on: Option<IssuedOps>,
        trigger_early_expert_rs: bool,
    ) -> Result<Self, String> {
        let batch_moe_offset = (batch as u64)
            .checked_mul(moe_per_batch)
            .ok_or("MoE visit count overflow")?;
        let ranges = cfg.layer_ranges();
        let (range_idx, repeat_idx, layer_offset) = if forward {
            (0, 0, 0)
        } else {
            let last = &ranges[ranges.len() - 1];
            (ranges.len(), last.repeat, last.count)
        };
        Ok(Self {
            batch,
            forward,
            section: Section::Start,
            range_idx,
            repeat_idx,
            layer_offset,
            role_offset: 0,
            batch_moe_offset,
            moe_index: if forward { 0 } else { moe_per_batch },
            current_visit: None,
            waiting_on,
            post_comm_delay: 0,
            trigger_early_expert_rs,
        })
    }

    fn is_done(&self) -> bool {
        self.section == Section::Done
    }

    fn enter_next_layer(&mut self, cfg: &Config) -> Result<bool, String> {
        let ranges = cfg.layer_ranges();
        let (layer_id, kind) = if self.forward {
            if self.range_idx >= ranges.len() {
                self.current_visit = None;
                return Ok(false);
            }
            let r = &ranges[self.range_idx];
            let id = (r.first + self.layer_offset) as usize;
            let kind = r.kind;
            self.layer_offset += 1;
            if self.layer_offset == r.count {
                self.layer_offset = 0;
                self.repeat_idx += 1;
                if self.repeat_idx == r.repeat {
                    self.repeat_idx = 0;
                    self.range_idx += 1;
                }
            }
            (id, kind)
        } else {
            if self.range_idx == 0 {
                self.current_visit = None;
                return Ok(false);
            }
            let r = &ranges[self.range_idx - 1];
            let id = (r.first + self.layer_offset - 1) as usize;
            let kind = r.kind;
            self.layer_offset -= 1;
            if self.layer_offset == 0 {
                self.repeat_idx -= 1;
                if self.repeat_idx == 0 {
                    self.range_idx -= 1;
                    if self.range_idx > 0 {
                        let prev = &ranges[self.range_idx - 1];
                        self.repeat_idx = prev.repeat;
                        self.layer_offset = prev.count;
                    }
                } else {
                    self.layer_offset = r.count;
                }
            }
            (id, kind)
        };
        let matrix = match kind {
            LayerKind::Dense => None,
            LayerKind::Moe => {
                if !self.forward {
                    self.moe_index -= 1;
                }
                let id = self
                    .batch_moe_offset
                    .checked_add(self.moe_index)
                    .ok_or("MoE visit count overflow")?;
                if self.forward {
                    self.moe_index += 1;
                }
                Some(id)
            }
        };
        self.current_visit = Some((
            Visit {
                batch: self.batch,
                layer: Some(layer_id),
                matrix,
            },
            kind,
        ));
        self.role_offset = 0;
        Ok(true)
    }

    fn current_slice(&self, cfg: &Config) -> (&'static [Role], Visit, Option<Durations>) {
        let boundary = Visit {
            batch: self.batch,
            layer: None,
            matrix: None,
        };
        match self.section {
            Section::Start => (
                if self.forward {
                    &[Role::Embedding]
                } else {
                    LOSS
                },
                boundary,
                None,
            ),
            Section::Layers => {
                let (visit, kind) = self.current_visit.expect("active layer visit");
                let roles = match kind {
                    LayerKind::Dense => DENSE,
                    LayerKind::Moe => MOE,
                };
                (roles, visit, cfg.compute.application(kind))
            }
            Section::End => (
                if self.forward {
                    LOSS
                } else {
                    &[Role::Embedding]
                },
                boundary,
                None,
            ),
            Section::Done => (&[], boundary, None),
        }
    }

    /// Advance this pass until it forks a wire collective on Stream 1, finishes the last
    /// contributing MoE backward visit (for early `expert_grad_rs`), or finishes the pass.
    fn advance<const CAPTURE: bool>(
        &mut self,
        cfg: &Config,
        families: &Families,
        emitter: &mut OverlapEmitter,
    ) -> Result<StepResult, String> {
        if self.post_comm_delay > 0 {
            let delay = std::mem::take(&mut self.post_comm_delay);
            emitter.delay(delay)?;
        }

        loop {
            if self.section == Section::Done {
                return Ok(StepResult::Done);
            }
            let (roles, visit, durations) = self.current_slice(cfg);
            if self.role_offset >= roles.len() {
                match self.section {
                    Section::Start => {
                        self.section = Section::Layers;
                        if !self.enter_next_layer(cfg)? {
                            self.section = Section::End;
                            self.role_offset = 0;
                        }
                    }
                    Section::Layers => {
                        let finished_moe_last = self.trigger_early_expert_rs
                            && !self.forward
                            && self.moe_index == 0
                            && matches!(self.current_visit, Some((_, LayerKind::Moe)));
                        if !self.enter_next_layer(cfg)? {
                            self.section = Section::End;
                            self.role_offset = 0;
                        }
                        if finished_moe_last {
                            self.trigger_early_expert_rs = false;
                            return Ok(StepResult::EarlyExpertReady);
                        }
                    }
                    Section::End => {
                        self.section = Section::Done;
                        return Ok(StepResult::Done);
                    }
                    Section::Done => return Ok(StepResult::Done),
                }
                continue;
            }

            let offset = self.role_offset;
            self.role_offset += 1;
            let role = roles[if self.forward {
                offset
            } else {
                roles.len() - 1 - offset
            }];
            let (compute, wg) = match &durations {
                Some(d) if offset == 0 => (if self.forward { d.fwd } else { d.ig }, d.wg),
                Some(_) => (0, 0),
                None if role.is_ce() || role.is_router_probability() => (0, 0),
                None => (cfg.compute.per_record(), cfg.compute.per_record()),
            };

            if matches!(role, Role::RouterProbsEp) && !is_family_active(cfg, Family::Ep) {
                continue;
            }
            emitter.delay(compute)?;
            let tail_delay = if !self.forward && !role.is_router_probability() {
                1_u64
                    .checked_add(wg)
                    .and_then(|v| v.checked_add(1))
                    .ok_or("fused compute duration overflows")?
            } else {
                1
            };
            if let Some(step) = role_step(cfg, role, visit, self.forward, compute) {
                if let Some(issued) = emitter.issue::<CAPTURE>(
                    cfg,
                    step,
                    families,
                    STREAM_MODEL_COMM,
                    &mut self.waiting_on,
                )? {
                    self.waiting_on = Some(issued);
                    self.post_comm_delay = 100_u64
                        .checked_add(tail_delay)
                        .ok_or("fused compute duration overflows")?;
                    return Ok(StepResult::Forked);
                }
            }
            emitter.delay(tail_delay)?;
        }
    }
}

struct UpdateSpec {
    label: &'static str,
    algorithm: Algorithm,
    family: Family,
    bytes: u64,
    dtype: &'static str,
    reduction: Option<&'static str>,
    sizing: Sizing,
}

impl UpdateSpec {
    fn into_step(self) -> Step {
        Step {
            label: self.label,
            algorithm: self.algorithm,
            family: self.family,
            bytes: self.bytes,
            dtype: self.dtype,
            reduction: self.reduction,
            sizing: self.sizing,
            matrix: None,
            phase: "update",
            microbatch: None,
            layer_id: None,
            compute_ns: 0,
        }
    }
}

fn issue_update<const CAPTURE: bool>(
    cfg: &Config,
    families: &Families,
    emitter: &mut OverlapEmitter,
    spec: UpdateSpec,
    waiting: &mut Option<IssuedOps>,
    wait_on_result: bool,
) -> Result<(), String> {
    if spec.bytes == 0 || !is_family_active(cfg, spec.family) {
        return Ok(());
    }
    let step = spec.into_step();
    if let Some(issued) = emitter.issue::<CAPTURE>(cfg, step, families, STREAM_DP_SYNC, waiting)? {
        if wait_on_result {
            *waiting = Some(issued);
        }
        emitter.delay(100)?;
    }
    emitter.delay(1)
}

fn emit_optimizer<const CAPTURE: bool>(
    cfg: &Config,
    families: &Families,
    emitter: &mut OverlapEmitter,
    expert_rs_issued: bool,
    mut bwd_waiting: Option<IssuedOps>,
) -> Result<(), String> {
    use Algorithm::{AllGather as AG, AllReduce as AR, ReduceScatter as RS};
    use Family::{Dp, ExpertDp, Tp, World};
    use Sizing::{Control, Exact};

    let s = &cfg.sizes;
    let grad = if cfg.gradient_bytes == 4 {
        "fp32"
    } else {
        "bf16"
    };
    let (dense_rs, dense_ag, expert_rs, expert_ag) = optimizer_buckets(cfg)?;

    // Ordinary gradient RS launches at the end of local backward on Stream 2 (after any
    // early expert_grad_rs on Stream 2). Its completion feeds the subsequent TP SUM/AVG
    // gradient reductions on every participating rank before `rerun_vote`.
    issue_update::<CAPTURE>(
        cfg,
        families,
        emitter,
        UpdateSpec {
            label: "dense_grad_rs",
            algorithm: RS,
            family: Dp,
            bytes: dense_rs,
            dtype: grad,
            reduction: Some("sum"),
            sizing: Exact,
        },
        &mut bwd_waiting,
        true,
    )?;
    if !expert_rs_issued {
        issue_update::<CAPTURE>(
            cfg,
            families,
            emitter,
            UpdateSpec {
                label: "expert_grad_rs",
                algorithm: RS,
                family: ExpertDp,
                bytes: expert_rs,
                dtype: grad,
                reduction: Some("sum"),
                sizing: Exact,
            },
            &mut bwd_waiting,
            true,
        )?;
    }
    issue_update::<CAPTURE>(
        cfg,
        families,
        emitter,
        UpdateSpec {
            label: "tp_grad_sum",
            algorithm: AR,
            family: Tp,
            bytes: s.tp_sum,
            dtype: grad,
            reduction: Some("sum"),
            sizing: Exact,
        },
        &mut bwd_waiting,
        true,
    )?;
    issue_update::<CAPTURE>(
        cfg,
        families,
        emitter,
        UpdateSpec {
            label: "tp_grad_avg",
            algorithm: AR,
            family: Tp,
            bytes: s.tp_average,
            dtype: grad,
            reduction: Some("avg"),
            sizing: Exact,
        },
        &mut bwd_waiting,
        true,
    )?;

    // World rerun vote joins all remaining backward work and Stream-2 gradient RS.
    // From here onward the optimizer tail executes synchronously on Stream 2.
    let mut tail_waiting = bwd_waiting;
    issue_update::<CAPTURE>(
        cfg,
        families,
        emitter,
        UpdateSpec {
            label: "rerun_vote",
            algorithm: AR,
            family: World,
            bytes: 4,
            dtype: "int32",
            reduction: Some("sum"),
            sizing: Control,
        },
        &mut tail_waiting,
        true,
    )?;
    issue_update::<CAPTURE>(
        cfg,
        families,
        emitter,
        UpdateSpec {
            label: "grad_norm_sum",
            algorithm: AR,
            family: World,
            bytes: 4,
            dtype: "fp32",
            reduction: Some("sum"),
            sizing: Control,
        },
        &mut tail_waiting,
        true,
    )?;

    // Retain the exact counts and order of post-update child gathers (ruling 2).
    let children = if expert_ag > 0 { 2 } else { 1 };
    for _ in 0..children {
        emitter.delay(1)?;
        issue_update::<CAPTURE>(
            cfg,
            families,
            emitter,
            UpdateSpec {
                label: "dense_param_ag",
                algorithm: AG,
                family: Dp,
                bytes: dense_ag,
                dtype: "bf16",
                reduction: None,
                sizing: Exact,
            },
            &mut tail_waiting,
            true,
        )?;
        issue_update::<CAPTURE>(
            cfg,
            families,
            emitter,
            UpdateSpec {
                label: "expert_param_ag",
                algorithm: AG,
                family: ExpertDp,
                bytes: expert_ag,
                dtype: "bf16",
                reduction: None,
                sizing: Exact,
            },
            &mut tail_waiting,
            true,
        )?;
    }
    for (label, algorithm, family, bytes, dtype, reduction) in [
        ("update_success", AR, Tp, 4, "int32", "min"),
        ("grad_norm_report", AR, Tp, 4, "fp32", "max"),
        ("loss_report", AR, Dp, 8, "fp32", "sum"),
    ] {
        issue_update::<CAPTURE>(
            cfg,
            families,
            emitter,
            UpdateSpec {
                label,
                algorithm,
                family,
                bytes,
                dtype,
                reduction: Some(reduction),
                sizing: Control,
            },
            &mut tail_waiting,
            true,
        )?;
    }
    if !emitter.local_shapes.is_empty() || emitter.expert.pending() {
        emitter.flush_compute(tail_waiting.take(), families)?;
    }
    Ok(())
}

fn run_pass_alone<const CAPTURE: bool>(
    cfg: &Config,
    families: &Families,
    emitter: &mut OverlapEmitter,
    cursor: &mut PassCursor,
    expert_rs_issued: &mut bool,
) -> Result<(), String> {
    let grad = if cfg.gradient_bytes == 4 {
        "fp32"
    } else {
        "bf16"
    };
    let (_, _, expert_rs, _) = optimizer_buckets(cfg)?;
    loop {
        match cursor.advance::<CAPTURE>(cfg, families, emitter)? {
            StepResult::Forked => {}
            StepResult::EarlyExpertReady => {
                // End of last contributing MoE backward visit across all microbatches:
                // fork expert-DP RS asynchronously onto Stream 2 so remaining dense and
                // embedding backward work runs concurrently on Stream 0.
                issue_update::<CAPTURE>(
                    cfg,
                    families,
                    emitter,
                    UpdateSpec {
                        label: "expert_grad_rs",
                        algorithm: Algorithm::ReduceScatter,
                        family: Family::ExpertDp,
                        bytes: expert_rs,
                        dtype: grad,
                        reduction: Some("sum"),
                        sizing: Sizing::Exact,
                    },
                    &mut cursor.waiting_on,
                    false,
                )?;
                *expert_rs_issued = true;
            }
            StepResult::Done => return Ok(()),
        }
    }
}

pub(super) fn lower<const CAPTURE: bool>(cfg: &Config) -> Result<Inspection, String> {
    let mut workload = Workload {
        transports: vec![cfg.transport.clone()],
        ..Workload::default()
    };
    let families = Families::new(cfg, &mut workload)?;
    let mut emitter = OverlapEmitter::new(cfg, workload, &families);
    let moe = cfg.moe_visits();
    let ga = cfg.header.ga as usize;
    let (_, _, expert_rs, _) = optimizer_buckets(cfg)?;
    let enable_early_rs =
        cfg.header.ep > 1 && is_family_active(cfg, Family::ExpertDp) && expert_rs > 0 && moe > 0;
    let mut expert_rs_issued = false;

    // 1. F(0) alone.
    let mut f0 = PassCursor::new(cfg, 0, true, moe, None, false)?;
    run_pass_alone::<CAPTURE>(cfg, &families, &mut emitter, &mut f0, &mut expert_rs_issued)?;
    let mut carried_waiting = f0.waiting_on.take();

    // 2. Paired windows (B(i), F(i+1)) for i in 0..ga-1, alternating starting with backward.
    for i in 0..ga.saturating_sub(1) {
        let mut b = PassCursor::new(cfg, i, false, moe, carried_waiting.take(), false)?;
        let mut f = PassCursor::new(cfg, i + 1, true, moe, None, false)?;
        let mut backward_turn = true;
        while !b.is_done() || !f.is_done() {
            let run_b = if backward_turn {
                !b.is_done()
            } else {
                f.is_done()
            };
            if run_b {
                match b.advance::<CAPTURE>(cfg, &families, &mut emitter)? {
                    StepResult::Forked => {}
                    StepResult::EarlyExpertReady => {
                        unreachable!("early expert RS is only armed on B(M-1)")
                    }
                    StepResult::Done => {
                        if !f.is_done() && (b.waiting_on.is_some() || f.waiting_on.is_some()) {
                            emitter.flush_compute(b.waiting_on.take(), &families)?;
                        } else if f.is_done() {
                            carried_waiting = b.waiting_on.take();
                        }
                    }
                }
            } else {
                match f.advance::<CAPTURE>(cfg, &families, &mut emitter)? {
                    StepResult::Forked => {}
                    StepResult::EarlyExpertReady => {
                        unreachable!("early expert RS is only armed on B(M-1)")
                    }
                    StepResult::Done => {
                        if !b.is_done() && (f.waiting_on.is_some() || b.waiting_on.is_some()) {
                            emitter.flush_compute(f.waiting_on.take(), &families)?;
                        } else if b.is_done() {
                            carried_waiting = f.waiting_on.take();
                        }
                    }
                }
            }
            backward_turn = !backward_turn;
        }
    }

    // 3. B(M-1) alone, with early expert-DP RS armed when active.
    let mut b_last = PassCursor::new(
        cfg,
        ga - 1,
        false,
        moe,
        carried_waiting.take(),
        enable_early_rs,
    )?;
    run_pass_alone::<CAPTURE>(
        cfg,
        &families,
        &mut emitter,
        &mut b_last,
        &mut expert_rs_issued,
    )?;

    // 4. Optimizer tail.
    match cfg.gradient_sync_profile {
        GradientSyncProfile::MegatronDistributedOptimizer => {
            emit_optimizer::<CAPTURE>(
                cfg,
                &families,
                &mut emitter,
                expert_rs_issued,
                b_last.waiting_on.take(),
            )?;
        }
    }

    Ok(emitter.result)
}
