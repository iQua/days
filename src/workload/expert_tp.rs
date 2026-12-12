//! Local expert-TP timing from the original EP dispatch, including self-routed copies.

use super::aicb::ImbalanceParams;
use crate::scenario::workload::{Operation, OperationKind, Workload};
use crate::topos::rail::ServerLocality;
use std::{
    collections::{BTreeMap, btree_map::Entry},
    ops::Range,
};

pub(super) const CROSS_SERVER: &str =
    "UnsupportedImbalancedCrossServerExpertTp: imbalanced expert TP must fit on one server";

#[derive(Default)]
pub(super) struct ExpertDelays {
    // Several forward and backward operations reuse the same per-visit dispatch.
    copies: BTreeMap<u64, Vec<u64>>,
    extra_ns: Vec<u64>,
    singleton_groups: Option<usize>,
}

impl ExpertDelays {
    pub fn charge<'a, T: Copy + Into<u64> + 'a>(
        &mut self,
        dispatch: (ImbalanceParams, u64),
        ep_groups: impl Iterator<Item = &'a [T]>,
        hosts: Range<usize>,
        shape: (u64, u32, u32),
        locality: &ServerLocality,
        mtu: u64,
    ) -> Result<&[u64], String> {
        let (params, matrix) = dispatch;
        let (width, steps, channels) = shape;
        let world = locality.profile().gpus as usize;
        let copies = match self.copies.entry(matrix) {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => {
                let local = params
                    .tokens_per_rank
                    .checked_mul(u64::from(params.topk))
                    .ok_or("routed copy count overflows")?;
                // With EP1 all copies stay at the sender and there is no EP group.
                let mut counts = vec![local; world];
                for (i, group) in ep_groups.enumerate() {
                    let received = params
                        .matrix(matrix, i, false, 1)
                        .received_copies(group.len() as u64)
                        .ok_or("invalid seeded dispatch copy counts")?;
                    for (&rank, n) in group.iter().zip(received) {
                        counts[rank.into() as usize] = n;
                    }
                }
                entry.insert(counts)
            }
        };
        self.extra_ns.resize(world, 0);
        for rank in hosts {
            let shard = copies[rank]
                .checked_mul(width)
                .ok_or("routed expert TP shard size overflows")?;
            let delay = locality
                .local_expert_tp_delay_ns(shard, u64::from(channels), u64::from(steps), mtu)
                .ok_or("local expert TP delay overflows")?;
            self.extra_ns[rank] = self.extra_ns[rank]
                .checked_add(delay)
                .ok_or("local expert TP segment overflows")?;
        }
        Ok(copies)
    }

    pub fn pending(&self) -> bool {
        !self.extra_ns.is_empty()
    }

    pub fn push_segment(
        &mut self,
        ir: &mut Workload,
        hosts: Range<usize>,
        previous: &[usize],
        common: u64,
    ) -> Result<Range<usize>, String> {
        self.push_segment_per_rank(
            ir,
            hosts,
            |ir, host| {
                previous
                    .iter()
                    .copied()
                    .filter(|&op| ir.groups[ir.operations[op].group].contains(&(host as u64)))
                    .collect()
            },
            common,
        )
    }

    pub fn push_segment_per_rank(
        &mut self,
        ir: &mut Workload,
        hosts: Range<usize>,
        mut after_for: impl FnMut(&Workload, usize) -> Vec<usize>,
        common: u64,
    ) -> Result<Range<usize>, String> {
        let groups = *self.singleton_groups.get_or_insert_with(|| {
            let first = ir.groups.len();
            ir.groups
                .extend((0..self.extra_ns.len()).map(|h| vec![h as u64]));
            first
        });
        let first = ir.operations.len();
        for host in hosts {
            let duration_ns = common
                .checked_add(self.extra_ns[host])
                .ok_or("fused compute duration overflows")?;
            let after = after_for(ir, host);
            ir.operations.push(Operation {
                group: groups + host,
                after,
                stream: 0,
                kind: OperationKind::Compute { duration_ns },
            });
        }
        self.extra_ns.clear();
        Ok(first..ir.operations.len())
    }
}

/// A root has no compute. A uniform segment produces one compute. A split segment produces
/// consecutive singletons from the stage's first host, so each consumer follows only its ranks.
pub(super) fn predecessors<T: Copy + Into<u64>>(
    computes: &Range<usize>,
    base: u64,
    ranks: &[T],
) -> Vec<usize> {
    if computes.len() <= 1 {
        return computes.clone().collect();
    }
    ranks
        .iter()
        .map(|&r| computes.start + (r.into() - base) as usize)
        .collect()
}
