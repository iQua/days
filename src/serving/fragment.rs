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
        self.stream = self.stream.checked_add(1).ok_or("KV stream ID overflow")?;
        let w = &mut f.workload;
        if w.transports.is_empty() {
            w.transports.push(cfg.kv_transport.clone());
        }
        let sender = w.groups[0][0];
        let receiver = cfg.instance(target).1[0];
        let group = w.groups.len();
        w.groups.push(vec![sender, receiver]);
        w.groups.push(vec![receiver]);
        let send = w.operations.len();
        w.operations.push(Operation {
            group,
            after: vec![f.step_marker],
            stream: self.stream,
            kind: collective(Algorithm::SendRecv, bytes, f.kv_markers.len() as u64, None),
        });
        f.kv_markers.push((request, send + 1));
        w.operations.push(Operation {
            group: group + 1,
            after: vec![send],
            stream: self.stream,
            kind: OperationKind::Compute { duration_ns: 1 },
        });
        Ok(())
    }
}
