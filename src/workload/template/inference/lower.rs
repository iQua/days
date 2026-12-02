//! Lower a validated MoE inference template into the existing workload IR.
//!
//! Each MoE application emits `Compute -> EP dispatch -> Compute -> EP combine` on stream 0,
//! with consecutive local delays accumulated into the next compute and a final compute marker
//! at the end of every phase. Each decode step starts behind that rank's previous phase marker.

use crate::scenario::collective_shapes::CollectiveShape;
use crate::scenario::workload::{Algorithm, Operation, OperationKind, Workload};
use crate::workload::aicb::{self, ImbalanceParams, WireCollective};

use super::super::config::LayerKind;
use super::super::lower::{Inspection, Row};
use super::config::{Config, PhaseSpec, Routing};

fn activation_dtype(bytes: u64) -> &'static str {
    match bytes {
        1 => "fp8",
        2 => "bf16",
        4 => "fp32",
        _ => "bytes",
    }
}

struct Emitter<'a> {
    cfg: &'a Config,
    workload: Workload,
    rows: Vec<Row>,
    after: Vec<usize>,
    ordinal: u64,
    matrix_id: u64,
}

struct Exchange {
    label: &'static str,
    phase: &'static str,
    decode_step: Option<usize>,
    layer_id: usize,
    transpose: bool,
    preceding_compute_ns: u64,
}

impl<'a> Emitter<'a> {
    fn emit_compute(&mut self, duration_ns: u64) -> Result<(), String> {
        if duration_ns == 0 {
            return Err("compute duration_ns must be positive".into());
        }
        let id = self.workload.operations.len();
        self.workload.operations.push(Operation {
            group: 0,
            after: std::mem::take(&mut self.after),
            stream: 0,
            kind: OperationKind::Compute { duration_ns },
        });
        self.after.push(id);
        Ok(())
    }

    fn emit_exchange<const CAPTURE: bool>(
        &mut self,
        phase: PhaseSpec,
        exchange: Exchange,
    ) -> Result<(), String> {
        let seeded = match self.cfg.routing {
            Routing::Uniform => None,
            Routing::Imbalanced { seed, zipf } => Some(
                ImbalanceParams {
                    seed,
                    experts: self.cfg.experts,
                    topk: self.cfg.top_k,
                    tokens_per_rank: phase.tokens_per_rank,
                    zipf,
                }
                .matrix(self.matrix_id, 0, exchange.transpose, self.cfg.copy_width),
            ),
        };
        let kind = WireCollective {
            algorithm: Algorithm::AllToAll,
            bytes: phase.dispatch_bytes,
            single_ring: false,
            seeded,
        }
        .operation(
            &self.workload.groups[0],
            self.cfg.gpus_per_server,
            self.ordinal,
        )
        .ok_or_else(|| format!("{} group 0 is not SimAI-regular", exchange.label))?;

        if CAPTURE {
            let (_, _, message_bytes) = aicb::bulk_shape(
                CollectiveShape::AllToAll,
                phase.dispatch_bytes,
                self.cfg.ep,
                1,
            );
            self.rows.push(Row {
                label: exchange.label.to_owned(),
                phase: exchange.phase,
                microbatch: exchange.decode_step,
                layer_id: Some(exchange.layer_id),
                dtype: activation_dtype(self.cfg.activation_bytes),
                reduction: None,
                algorithm: Algorithm::AllToAll,
                group: (0..self.cfg.ep).collect(),
                raw_bytes: phase.dispatch_bytes,
                effective_bytes: phase.dispatch_bytes,
                message_bytes,
                channels: 1,
                stream: 0,
                compute_ns: exchange.preceding_compute_ns,
                process_time_ns: 0,
            });
        }

        let id = self.workload.operations.len();
        self.workload.operations.push(Operation {
            group: 0,
            after: std::mem::take(&mut self.after),
            stream: 0,
            kind,
        });
        self.after.push(id);
        self.ordinal = self
            .ordinal
            .checked_add(1)
            .ok_or("collective issue ordinal overflows u64")?;
        Ok(())
    }

    fn emit_phase<const CAPTURE: bool>(
        &mut self,
        phase_name: &'static str,
        decode_step: Option<usize>,
        phase: PhaseSpec,
    ) -> Result<(), String> {
        let mut pending_ns = 0_u64;
        for (layer_id, kind) in self.cfg.applications() {
            match kind {
                LayerKind::Dense => {
                    pending_ns = pending_ns
                        .checked_add(phase.compute.dense)
                        .ok_or("compute duration overflows u64")?;
                }
                LayerKind::Moe => {
                    let pre_dispatch_ns = pending_ns
                        .checked_add(phase.compute.attention_router)
                        .ok_or("compute duration overflows u64")?;
                    self.emit_compute(pre_dispatch_ns)?;
                    self.emit_exchange::<CAPTURE>(
                        phase,
                        Exchange {
                            label: "dispatch",
                            phase: phase_name,
                            decode_step,
                            layer_id,
                            transpose: false,
                            preceding_compute_ns: pre_dispatch_ns,
                        },
                    )?;
                    self.emit_compute(phase.compute.expert)?;
                    self.emit_exchange::<CAPTURE>(
                        phase,
                        Exchange {
                            label: "combine",
                            phase: phase_name,
                            decode_step,
                            layer_id,
                            transpose: true,
                            preceding_compute_ns: phase.compute.expert,
                        },
                    )?;
                    self.matrix_id = self
                        .matrix_id
                        .checked_add(1)
                        .ok_or("MoE matrix ordinal overflows u64")?;
                    pending_ns = phase.compute.combine;
                }
            }
        }
        let final_ns = pending_ns
            .checked_add(phase.compute.final_ns)
            .ok_or("compute duration overflows u64")?;
        self.emit_compute(final_ns)
    }
}

pub(in crate::workload::template) fn lower<const CAPTURE: bool>(
    cfg: &Config,
) -> Result<Inspection, String> {
    let ranks: Vec<u64> = (0..u64::from(cfg.ep)).collect();
    let mut operations = Vec::new();
    operations
        .try_reserve_exact(cfg.total_ops)
        .map_err(|err| format!("workload operation table exceeds capacity: {err}"))?;
    let workload = Workload {
        groups: vec![ranks],
        transports: vec![cfg.transport.clone()],
        operations,
    };
    let mut emitter = Emitter {
        cfg,
        workload,
        rows: Vec::new(),
        after: Vec::new(),
        ordinal: 0,
        matrix_id: 0,
    };
    emitter.emit_phase::<CAPTURE>("prefill", None, cfg.prefill)?;
    if let Some(decode) = cfg.decode {
        for step in 0..cfg.decode_steps {
            let step_idx = usize::try_from(step).map_err(|_| "decode_steps exceeds usize")?;
            emitter.emit_phase::<CAPTURE>("decode", Some(step_idx), decode)?;
        }
    }
    debug_assert_eq!(emitter.workload.operations.len(), cfg.total_ops);
    Ok(Inspection {
        workload: emitter.workload,
        rows: emitter.rows,
    })
}
