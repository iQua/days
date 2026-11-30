//! One serial step in issue order. Model records use the same forward / reverse
//! IG+WG clock as the AICB body. Distinct parameters synchronize once after backward.
use super::config::{Config, Durations, LayerKind};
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
enum Role {
    Embedding,
    AttentionColumn,
    AttentionRow,
    MlpColumn,
    MlpRow,
    Count,
    Dispatch,
    ExpertColumn,
    ExpertRow,
    Combine,
    FinalColumn,
    EmbeddingNorm,
    CeMax,
    CePredicted,
    CeExp,
}

const DENSE: &[Role] = &[
    Role::AttentionColumn,
    Role::AttentionRow,
    Role::MlpColumn,
    Role::MlpRow,
];
const MOE: &[Role] = &[
    Role::AttentionColumn,
    Role::AttentionRow,
    Role::Count,
    Role::Dispatch,
    Role::ExpertColumn,
    Role::ExpertRow,
    Role::Combine,
];
const LOSS: &[Role] = &[
    Role::FinalColumn,
    Role::EmbeddingNorm,
    Role::CeMax,
    Role::CePredicted,
    Role::CeExp,
];

impl Role {
    fn is_ce(self) -> bool {
        matches!(self, Self::CeMax | Self::CePredicted | Self::CeExp)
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
struct Visit {
    batch: usize,
    layer: Option<usize>,
    matrix: Option<u64>,
}

struct Schedule<'a, F> {
    cfg: &'a Config,
    emit: &'a mut F,
}

impl<F: FnMut(Event) -> Result<(), String>> Schedule<'_, F> {
    fn active(&self, family: Family) -> bool {
        let h = self.cfg.header;
        let dp = h.all_gpus / h.tp;
        match family {
            Family::Ep => h.ep > 1,
            Family::ExpertDp => dp > h.ep,
            Family::Dp => dp > 1,
            _ => true, // the supported tensor group has at least two ranks
        }
    }

    fn record(
        &mut self,
        role: Role,
        visit: Visit,
        forward: bool,
        compute: u64,
        wg: u64,
    ) -> Result<(), String> {
        (self.emit)(Event::Delay(compute))?;
        if let Some((label, algorithm, family, bytes)) = role
            .collective(self.cfg, forward)
            .filter(|(_, _, family, _)| self.active(*family))
        {
            let (dtype, reduction) = match role {
                Role::Count => ("int64", None),
                Role::CeMax => ("fp32", Some("max")),
                Role::CePredicted | Role::CeExp => ("fp32", Some("sum")),
                Role::EmbeddingNorm => ("bf16", Some("sum")),
                _ => (
                    if self.cfg.activation_bytes == 1 {
                        "fp8"
                    } else {
                        "bf16"
                    },
                    None,
                ),
            };
            let sizing = if role.is_ce() || matches!(role, Role::Count) {
                Sizing::Exact
            } else if forward {
                Sizing::Forward
            } else {
                Sizing::Bulk
            };
            let matrix = match role {
                Role::Dispatch => visit.matrix.map(|m| (m, !forward)),
                Role::Combine => visit.matrix.map(|m| (m, forward)),
                _ => None,
            };
            (self.emit)(Event::Collective(Step {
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
            }))?;
        }
        (self.emit)(Event::Delay(1))?;
        if !forward {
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
                None if role.is_ce() => (0, 0),
                None => (self.cfg.compute.per_record(), self.cfg.compute.per_record()),
            };
            self.record(role, visit, forward, compute, wg)?;
        }
        Ok(())
    }

    fn pass(&mut self, forward: bool, moe_per_batch: u64) -> Result<(), String> {
        let total = self.cfg.header.ga as usize;
        let layers = &self.cfg.applications;
        for i in 0..total {
            let batch = if forward { i } else { total - 1 - i };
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
            for j in 0..layers.len() {
                let (id, kind) = layers[if forward { j } else { layers.len() - 1 - j }];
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
        }
        Ok(())
    }

    fn update(&mut self) -> Result<(), String> {
        use Algorithm::{AllGather as AG, AllReduce as AR, ReduceScatter as RS};
        use Family::{Dp, ExpertDp, Tp, World};
        let s = &self.cfg.sizes;
        let grad = if self.cfg.gradient_bytes == 4 {
            "fp32"
        } else {
            "bf16"
        };
        for (label, algorithm, family, bytes, dtype, reduction, sizing) in [
            (
                "dense_grad_rs",
                RS,
                Dp,
                s.dense_rs,
                grad,
                Some("sum"),
                Sizing::Exact,
            ),
            (
                "expert_grad_rs",
                RS,
                ExpertDp,
                s.expert_rs,
                grad,
                Some("sum"),
                Sizing::Exact,
            ),
            (
                "tp_grad_sum",
                AR,
                Tp,
                s.tp_sum,
                grad,
                Some("sum"),
                Sizing::Exact,
            ),
            (
                "tp_grad_avg",
                AR,
                Tp,
                s.tp_average,
                grad,
                Some("avg"),
                Sizing::Exact,
            ),
            (
                "grad_norm_sum",
                AR,
                World,
                4,
                "fp32",
                Some("sum"),
                Sizing::Control,
            ),
            (
                "dense_param_ag",
                AG,
                Dp,
                s.dense_ag,
                "bf16",
                None,
                Sizing::Exact,
            ),
            (
                "expert_param_ag",
                AG,
                ExpertDp,
                s.expert_ag,
                "bf16",
                None,
                Sizing::Exact,
            ),
            (
                "update_success",
                AR,
                Tp,
                4,
                "int32",
                Some("min"),
                Sizing::Control,
            ),
            (
                "grad_norm_report",
                AR,
                Tp,
                4,
                "fp32",
                Some("max"),
                Sizing::Control,
            ),
            (
                "loss_report",
                AR,
                Dp,
                8,
                "fp32",
                Some("sum"),
                Sizing::Control,
            ),
        ] {
            if bytes == 0 || !self.active(family) {
                continue;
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
            (self.emit)(Event::Delay(1))?;
            if label == "grad_norm_sum" {
                // One tick for the successful local optimizer update.
                (self.emit)(Event::Delay(1))?;
            }
        }
        Ok(())
    }
}

pub(super) fn schedule(
    cfg: &Config,
    emit: &mut impl FnMut(Event) -> Result<(), String>,
) -> Result<(), String> {
    let moe = cfg
        .applications
        .iter()
        .filter(|(_, kind)| matches!(kind, LayerKind::Moe))
        .count() as u64;
    let mut stream = Schedule { cfg, emit };
    stream.pass(true, moe)?;
    stream.pass(false, moe)?;
    stream.update()
}
