//! One serial step in issue order. Model records use the same forward / reverse
//! IG+WG clock as the AICB body. The optimizer runs after the final backward pass.
use super::config::{Config, Durations, GradientSyncProfile, LayerKind};
use crate::scenario::workload::Algorithm;

#[derive(Clone, Copy)]
pub(super) enum Family {
    Tp,
    Ep,
    Dp,
    ExpertDp,
    Joint,
    World,
}

#[derive(Clone, Copy)]
pub(super) enum Sizing {
    Forward,
    Bulk,
    Exact,
    Control,
}

pub(super) struct Step {
    pub label: &'static str,
    pub phase: &'static str,
    pub microbatch: Option<usize>,
    pub layer_id: Option<usize>,
    pub dtype: &'static str,
    pub reduction: Option<&'static str>,
    pub algorithm: Algorithm,
    pub family: Family,
    pub bytes: u64,
    pub sizing: Sizing,
    pub compute_ns: u64,
    pub matrix: Option<(u64, bool)>,
}

pub(super) enum Event {
    Delay(u64),
    Collective(Step),
}

#[derive(Clone, Copy)]
pub(super) enum Role {
    Embedding,
    AttentionColumn,
    AttentionRow,
    MlpColumn,
    MlpRow,
    Count,
    Dispatch,
    RouterProbsEp,
    ExpertColumn,
    RouterProbsTp,
    ExpertRow,
    Combine,
    FinalColumn,
    EmbeddingNorm,
    CeMax,
    CePredicted,
    CeExp,
}

pub(super) const DENSE: &[Role] = &[
    Role::AttentionColumn,
    Role::AttentionRow,
    Role::MlpColumn,
    Role::MlpRow,
];
pub(super) const MOE: &[Role] = &[
    Role::AttentionColumn,
    Role::AttentionRow,
    Role::Count,
    Role::Dispatch,
    Role::RouterProbsEp,
    Role::ExpertColumn,
    Role::RouterProbsTp,
    Role::ExpertRow,
    Role::Combine,
];
pub(super) const LOSS: &[Role] = &[
    Role::FinalColumn,
    Role::EmbeddingNorm,
    Role::CeMax,
    Role::CePredicted,
    Role::CeExp,
];

impl Role {
    pub(super) fn is_ce(self) -> bool {
        matches!(self, Self::CeMax | Self::CePredicted | Self::CeExp)
    }

    pub(super) fn is_router_probability(self) -> bool {
        matches!(self, Self::RouterProbsEp | Self::RouterProbsTp)
    }

    fn collective(
        self,
        cfg: &Config,
        forward: bool,
    ) -> Option<(&'static str, Algorithm, Family, u64)> {
        use Algorithm::{AllGather as AG, AllReduce as AR, AllToAll, ReduceScatter as RS};
        use Family::{Ep, Joint, Tp};
        use Role::*;
        let s = &cfg.sizes;
        Some(match (self, forward) {
            (AttentionColumn, true) => ("attention_column", AG, Tp, s.activation),
            (AttentionRow, true) => ("attention_row", RS, Tp, s.activation),
            (MlpColumn, true) => ("mlp_column", AG, Tp, s.activation),
            (MlpRow, true) => ("mlp_row", RS, Tp, s.activation),
            (Count, true) => ("token_counts", AG, Joint, s.metadata),
            (Dispatch, _) => ("dispatch", AllToAll, Ep, s.dispatch),
            (RouterProbsEp, _) => ("router_probs_ep", AllToAll, Ep, s.router_probs_ep),
            (RouterProbsTp, _) => (
                "router_probs_tp",
                if forward { AG } else { RS },
                Tp,
                s.router_probs_tp,
            ),
            (Combine, _) => ("combine", AllToAll, Ep, s.dispatch),
            (ExpertColumn, _) => (
                "expert_column",
                if forward { AG } else { RS },
                Tp,
                s.expert_tp,
            ),
            (ExpertRow, _) => ("expert_row", if forward { RS } else { AG }, Tp, s.expert_tp),
            (FinalColumn, true) => ("final_column", AG, Tp, s.activation),
            (EmbeddingNorm, true) => ("embedding_norm", AR, Tp, s.embedding),
            (CeMax, true) => ("ce_max", AR, Tp, s.loss),
            (CePredicted, true) => ("ce_predicted_sum", AR, Tp, s.loss),
            (CeExp, true) => ("ce_exp_sum", AR, Tp, s.loss),
            _ => return None,
        })
    }
}

#[derive(Clone, Copy)]
pub(super) struct Visit {
    pub batch: usize,
    pub layer: Option<usize>,
    pub matrix: Option<u64>,
}

#[inline]
pub(super) fn is_family_active(cfg: &Config, family: Family) -> bool {
    let h = cfg.header;
    let dp = h.all_gpus / h.tp;
    match family {
        Family::Ep => h.ep > 1,
        Family::ExpertDp => dp > h.ep,
        Family::Dp => dp > 1,
        _ => true, // the supported tensor group has at least two ranks
    }
}

#[inline]
pub(super) fn role_step(
    cfg: &Config,
    role: Role,
    visit: Visit,
    forward: bool,
    compute: u64,
) -> Option<Step> {
    let (label, algorithm, family, bytes) = role
        .collective(cfg, forward)
        .filter(|(_, _, family, _)| is_family_active(cfg, *family))?;
    let (dtype, reduction) = match role {
        Role::Count => ("int64", None),
        Role::RouterProbsTp if !forward => ("bf16", Some("sum")),
        Role::RouterProbsEp | Role::RouterProbsTp => ("bf16", None),
        Role::CeMax => ("fp32", Some("max")),
        Role::CePredicted | Role::CeExp => ("fp32", Some("sum")),
        Role::EmbeddingNorm => ("bf16", Some("sum")),
        _ => (
            if cfg.activation_bytes == 1 {
                "fp8"
            } else {
                "bf16"
            },
            None,
        ),
    };
    let sizing = if role.is_ce() || role.is_router_probability() || matches!(role, Role::Count) {
        Sizing::Exact
    } else if forward {
        Sizing::Forward
    } else {
        Sizing::Bulk
    };
    let matrix = match role {
        Role::Dispatch | Role::RouterProbsEp => visit.matrix.map(|m| (m, !forward)),
        Role::Combine => visit.matrix.map(|m| (m, forward)),
        Role::ExpertColumn | Role::ExpertRow | Role::RouterProbsTp => {
            visit.matrix.map(|m| (m, false))
        }
        _ => None,
    };
    Some(Step {
        label,
        algorithm,
        family,
        bytes,
        dtype,
        reduction,
        sizing,
        matrix,
        phase: if forward { "fwd" } else { "ig" },
        microbatch: Some(visit.batch),
        layer_id: visit.layer,
        compute_ns: compute,
    })
}

pub(super) fn optimizer_buckets(cfg: &Config) -> Result<(u64, u64, u64, u64), String> {
    let s = &cfg.sizes;
    // At EP1 equal TP layouts give routed parameters the ordinary DDP tag.
    if cfg.header.ep == 1 {
        Ok((
            s.dense_rs
                .checked_add(s.expert_rs)
                .ok_or("ordinary gradient bytes overflow")?,
            s.dense_ag
                .checked_add(s.expert_ag)
                .ok_or("ordinary parameter bytes overflow")?,
            0,
            0,
        ))
    } else {
        Ok((s.dense_rs, s.dense_ag, s.expert_rs, s.expert_ag))
    }
}

struct Schedule<'a, F> {
    cfg: &'a Config,
    emit: &'a mut F,
}

impl<F: FnMut(Event) -> Result<(), String>> Schedule<'_, F> {
    fn active(&self, family: Family) -> bool {
        is_family_active(self.cfg, family)
    }

    fn record(
        &mut self,
        role: Role,
        visit: Visit,
        forward: bool,
        compute: u64,
        wg: u64,
    ) -> Result<(), String> {
        if matches!(role, Role::RouterProbsEp) && !self.active(Family::Ep) {
            return Ok(());
        }
        (self.emit)(Event::Delay(compute))?;
        if let Some(step) = role_step(self.cfg, role, visit, forward, compute) {
            (self.emit)(Event::Collective(step))?;
        }
        (self.emit)(Event::Delay(1))?;
        if !forward && !role.is_router_probability() {
            (self.emit)(Event::Delay(wg))?;
            (self.emit)(Event::Delay(1))?;
        }
        Ok(())
    }

    fn range(
        &mut self,
        roles: &[Role],
        visit: Visit,
        forward: bool,
        durations: Option<Durations>,
    ) -> Result<(), String> {
        for offset in 0..roles.len() {
            let role = roles[if forward {
                offset
            } else {
                roles.len() - 1 - offset
            }];
            let (compute, wg) = match &durations {
                Some(d) if offset == 0 => (if forward { d.fwd } else { d.ig }, d.wg),
                Some(_) => (0, 0),
                None if role.is_ce() || role.is_router_probability() => (0, 0),
                None => (self.cfg.compute.per_record(), self.cfg.compute.per_record()),
            };
            self.record(role, visit, forward, compute, wg)?;
        }
        Ok(())
    }

    fn pass(&mut self, batch: usize, forward: bool, moe_per_batch: u64) -> Result<(), String> {
        let boundary = Visit {
            batch,
            layer: None,
            matrix: None,
        };
        self.range(
            if forward { &[Role::Embedding] } else { LOSS },
            boundary,
            forward,
            None,
        )?;
        let offset = (batch as u64)
            .checked_mul(moe_per_batch)
            .ok_or("MoE visit count overflow")?;
        let mut moe_index = if forward { 0 } else { moe_per_batch };
        let mut layers = self.cfg.applications();
        while let Some((id, kind)) = if forward {
            layers.next()
        } else {
            layers.next_back()
        } {
            let (roles, matrix) = match kind {
                LayerKind::Dense => (DENSE, None),
                LayerKind::Moe => {
                    if !forward {
                        moe_index -= 1;
                    }
                    let id = offset
                        .checked_add(moe_index)
                        .ok_or("MoE visit count overflow")?;
                    if forward {
                        moe_index += 1;
                    }
                    (MOE, Some(id))
                }
            };
            self.range(
                roles,
                Visit {
                    batch,
                    layer: Some(id),
                    matrix,
                },
                forward,
                self.cfg.compute.application(kind),
            )?;
        }
        self.range(
            if forward { LOSS } else { &[Role::Embedding] },
            boundary,
            forward,
            None,
        )?;
        Ok(())
    }

    fn update_collective(
        &mut self,
        (label, algorithm, family, bytes): (&'static str, Algorithm, Family, u64),
        dtype: &'static str,
        reduction: Option<&'static str>,
        sizing: Sizing,
    ) -> Result<(), String> {
        if bytes == 0 || !self.active(family) {
            return Ok(());
        }
        (self.emit)(Event::Collective(Step {
            label,
            algorithm,
            family,
            bytes,
            dtype,
            reduction,
            sizing,
            matrix: None,
            phase: "update",
            microbatch: None,
            layer_id: None,
            compute_ns: 0,
        }))?;
        (self.emit)(Event::Delay(1))
    }

    fn megatron_distributed_optimizer(&mut self) -> Result<(), String> {
        use Algorithm::{AllGather as AG, AllReduce as AR, ReduceScatter as RS};
        use Family::{Dp, ExpertDp, Tp, World};
        use Sizing::{Control, Exact};
        let cfg = self.cfg;
        let s = &cfg.sizes;
        let grad = if cfg.gradient_bytes == 4 {
            "fp32"
        } else {
            "bf16"
        };

        let (dense_rs, dense_ag, expert_rs, expert_ag) = optimizer_buckets(cfg)?;
        for (op, reduction) in [
            (("dense_grad_rs", RS, Dp, dense_rs), "sum"),
            (("expert_grad_rs", RS, ExpertDp, expert_rs), "sum"),
            (("tp_grad_sum", AR, Tp, s.tp_sum), "sum"),
            (("tp_grad_avg", AR, Tp, s.tp_average), "avg"),
        ] {
            self.update_collective(op, grad, Some(reduction), Exact)?;
        }
        // The training driver votes once after finalizing gradients and before optimizer.step.
        self.update_collective(("rerun_vote", AR, World, 4), "int32", Some("sum"), Control)?;
        self.update_collective(
            ("grad_norm_sum", AR, World, 4),
            "fp32",
            Some("sum"),
            Control,
        )?;

        // Each optimizer child synchronously gathers every bucket on its shared
        // model chunk after updating its own weights (Megatron 4753ce86).
        let children = if expert_ag > 0 { 2 } else { 1 };
        for _ in 0..children {
            (self.emit)(Event::Delay(1))?;
            self.update_collective(("dense_param_ag", AG, Dp, dense_ag), "bf16", None, Exact)?;
            self.update_collective(
                ("expert_param_ag", AG, ExpertDp, expert_ag),
                "bf16",
                None,
                Exact,
            )?;
        }
        for (op, dtype, reduction) in [
            (("update_success", AR, Tp, 4), "int32", "min"),
            (("grad_norm_report", AR, Tp, 4), "fp32", "max"),
            (("loss_report", AR, Dp, 8), "fp32", "sum"),
        ] {
            self.update_collective(op, dtype, Some(reduction), Control)?;
        }
        Ok(())
    }
}

pub(super) fn schedule(
    cfg: &Config,
    emit: &mut impl FnMut(Event) -> Result<(), String>,
) -> Result<(), String> {
    let moe = cfg.moe_visits();
    let mut stream = Schedule { cfg, emit };
    for batch in 0..cfg.header.ga as usize {
        stream.pass(batch, true, moe)?;
        stream.pass(batch, false, moe)?;
    }
    match cfg.gradient_sync_profile {
        GradientSyncProfile::MegatronDistributedOptimizer => {
            stream.megatron_distributed_optimizer()
        }
    }
}
