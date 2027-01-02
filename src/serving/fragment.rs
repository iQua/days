//! Emit the same typed workload for every fabric. Only KV streams and seeded
//! matrix IDs span fragments. The packet adapter offsets local issue ordinals.

use days_executor::SeededAllToAll;

use crate::scenario::workload::{Algorithm, Collective, Operation, OperationKind, Workload};

use super::{Config, Fragment, Moe, Work};

#[derive(Default)]
pub(super) struct Emitter {
    stream: u32,
    matrix: u64,
}

fn collective(
    algorithm: Algorithm,
    bytes: u64,
    ordinal: u64,
    seeded: Option<SeededAllToAll>,
) -> OperationKind {
    OperationKind::Collective(Collective {
        algorithm,
        bytes,
        transport: 0,
        channels: None,
        uniform_floor: false,
        seeded,
        issue_ordinal: Some(ordinal),
        rendezvous: None,
    })
}

impl Emitter {
    pub fn step(
        &mut self,
        cfg: &Config,
        id: usize,
        instance: usize,
        start_ns: u64,
        batch: Vec<Work>,
    ) -> Result<Fragment, String> {
        let (pool, ranks) = cfg.instance(instance);
        let tokens = batch.iter().map(|w| w.tokens).sum();
        let context = batch.iter().map(|w| w.context).max().unwrap();
        let ns = pool.times.lookup(tokens, context);
        let mut workload = Workload {
            groups: vec![ranks.to_vec()],
            ..Workload::default()
        };
        if let Some(m) = cfg
            .moe
            .as_ref()
            .filter(|_| instance >= cfg.prefill.ranks.len())
        {
            self.ep_step(&mut workload, instance, tokens, ns, m)?;
        } else {
            workload.operations.push(Operation {
                group: 0,
                after: vec![],
                stream: 0,
                kind: OperationKind::Compute { duration_ns: ns },
            });
        }
        Ok(Fragment {
            id,
            instance,
            start_ns,
            compute_ns: ns,
            batch,
            step_marker: workload.operations.len() - 1,
            workload,
            kv_markers: Vec::new(),
        })
    }

    fn ep_step(
        &mut self,
        w: &mut Workload,
        instance: usize,
        tokens: u64,
        ns: u64,
        m: &Moe,
    ) -> Result<(), String> {
        w.transports.push(m.transport.clone());
        let ranks = w.groups[0].len() as u64;
        // SeededAllToAll takes equal source counts. Pad only the final EP
        // stripe. The decision log and output accounting retain the live count.
        let per_rank = tokens.div_ceil(ranks);
        let slots = 2 * u64::from(m.layers) + 1;
        let mut push = |kind| {
            let after = w.operations.len().checked_sub(1).into_iter().collect();
            w.operations.push(Operation {
                group: 0,
                after,
                stream: 0,
                kind,
            });
        };
        // Split the profiled compute budget across attention, experts and
        // the terminal marker, distributing the remainder in execution order.
        for slot in 0..slots {
            push(OperationKind::Compute {
                duration_ns: ns / slots + u64::from(slot < ns % slots),
            });
            if slot == slots - 1 {
                break;
            }
            let seeded = SeededAllToAll {
                seed: m.seed,
                matrix: self.matrix,
                group: instance as u64,
                transpose: slot % 2 == 1,
                experts: m.experts,
                topk: m.top_k,
                tokens: per_rank,
                bytes_per_copy: m.bytes_per_copy,
                skew: m.skew,
            };
            let bytes = seeded
                .routed_bytes_per_source()
                .ok_or("EP byte count overflow")?;
            push(collective(Algorithm::AllToAll, bytes, slot, Some(seeded)));
            if seeded.transpose {
                self.matrix = self.matrix.checked_add(1).ok_or("matrix ID overflow")?;
            }
        }
        Ok(())
    }

    pub fn transfer(
        &mut self,
        cfg: &Config,
        f: &mut Fragment,
        request: u64,
        target: usize,
        bytes: u64,
    ) -> Result<(), String> {
        let w = &mut f.workload;
        if w.transports.is_empty() {
            w.transports.push(cfg.kv_transport.clone());
        }
        // EP assigns the whole request to one rank. The same split then
        // covers both EP and dense groups of unequal tensor widths.
        let mut decode = cfg.instance(target).1;
        if cfg.moe.is_some() {
            let rank = (request % decode.len() as u64) as usize;
            decode = &decode[rank..=rank];
        }
        let (p, d) = (w.groups[0].len(), decode.len());
        let n = p.max(d);
        let (base, extra) = (bytes / n as u64, (bytes % n as u64) as usize);
        let count = bytes.min(n as u64) as usize;
        let first = w.operations.len();
        let mut receivers = Vec::with_capacity(count.min(d));
        for i in 0..count {
            self.stream = self.stream.checked_add(1).ok_or("KV stream ID overflow")?;
            let sender = w.groups[0][i * p / n];
            let receiver = decode[i * d / n];
            let share = base + u64::from(i < extra);
            if receivers.last() != Some(&receiver) {
                receivers.push(receiver);
            }
            let group = w.groups.len();
            w.groups.push(vec![sender, receiver]);
            // Only the prefill step and one marker per earlier request are computes.
            let ordinal = w.operations.len() - 1 - f.kv_markers.len();
            w.operations.push(Operation {
                group,
                after: vec![f.step_marker],
                stream: self.stream,
                kind: collective(Algorithm::SendRecv, share, ordinal as u64, None),
            });
        }
        // Each receiver waits for its own sends. The fabric reports the
        // group's last completion, so the driver sees one marker per request.
        let marker = w.operations.len();
        f.kv_markers.push((request, marker));
        w.groups.push(receivers);
        w.operations.push(Operation {
            group: w.groups.len() - 1,
            after: (first..marker).collect(),
            stream: self.stream,
            kind: OperationKind::Compute { duration_ns: 1 },
        });
        Ok(())
    }
}
