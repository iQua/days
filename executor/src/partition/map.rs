//! The partition map: which partition owns each LP (P17 partition design §2.1, ruling R2).
//!
//! A map is a deterministic function of the image, the partition count, the policy and an
//! optional hint, decided once per run. It assigns whole LPs only, and every partition owns at
//! least one. Neither the policy nor the hint holds simulated state, so no map can change a result.

use crate::scalar::ExecutionError;
use crate::{NodeId, SimulationImage};

/// How a map assigns the LPs a hint does not name.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PartitionPolicy {
    /// Longest-processing-time assignment by image-only offered load along flow routes: the CPU
    /// backend's `RouteLoad` worker policy (ruling R2(b)) applied to partitions.
    Lpt,
    /// A seeded random map: the adversarial test cut of the stage-2 identity matrix. Not a
    /// production policy.
    #[doc(hidden)]
    SeededRandom(u64),
}

/// LPs pinned to one partition, for instance the deep-LP set a profile run names for a CPU
/// partition (ruling R2(a)). It holds only ids, never simulated state.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct PartitionHint {
    pub partition: usize,
    pub lps: Vec<NodeId>,
}

/// The owner partition of every LP slot.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PartitionMap {
    owners: Vec<u32>,
    partitions: usize,
}

impl PartitionMap {
    /// The map that gives `owners[slot]` to LP `slot`, after checking that every owner is below
    /// `partitions` and every partition owns an LP.
    pub fn from_owners(owners: Vec<usize>, partitions: usize) -> Result<Self, ExecutionError> {
        if partitions == 0 || u32::try_from(partitions).is_err() {
            return Err(ExecutionError::InvalidPartition(
                "a run has between one and u32::MAX partitions",
            ));
        }
        let mut owned = vec![false; partitions];
        for owner in owners.iter().copied() {
            *owned
                .get_mut(owner)
                .ok_or(ExecutionError::InvalidPartition(
                    "an LP's owner is not a partition",
                ))? = true;
        }
        if owned.contains(&false) {
            return Err(ExecutionError::InvalidPartition(
                "every partition owns at least one LP",
            ));
        }
        Ok(Self {
            owners: owners.into_iter().map(|owner| owner as u32).collect(),
            partitions,
        })
    }

    /// The map `policy` and `hint` give `image` over `partitions` partitions. The hint's LPs go to
    /// its partition, which then holds nothing else (when there is another partition); the policy
    /// places every other LP on the remaining partitions.
    pub fn compute(
        image: &SimulationImage,
        partitions: usize,
        policy: PartitionPolicy,
        hint: Option<&PartitionHint>,
    ) -> Result<Self, ExecutionError> {
        let lps = image.nodes.len();
        if partitions == 0 || partitions > lps {
            return Err(ExecutionError::InvalidPartition(
                "a run has between one partition and one per LP",
            ));
        }
        let mut owners = vec![usize::MAX; lps];
        if let Some(hint) = hint {
            if hint.partition >= partitions {
                return Err(ExecutionError::InvalidPartition(
                    "a hint names a partition beyond the count",
                ));
            }
            if hint.lps.is_empty() || (partitions > 1 && hint.lps.len() >= lps) {
                return Err(ExecutionError::InvalidPartition(
                    "a hint names some LPs, and leaves some for the other partitions",
                ));
            }
            for node in &hint.lps {
                let slot = usize::try_from(node.0)
                    .ok()
                    .filter(|slot| image.nodes.get(*slot).is_some_and(|lp| lp.id == *node))
                    .ok_or(ExecutionError::InvalidPartition(
                        "a hint names an unknown LP",
                    ))?;
                if owners[slot] != usize::MAX {
                    return Err(ExecutionError::InvalidPartition("a hint names an LP twice"));
                }
                owners[slot] = hint.partition;
            }
        }
        // The partitions the policy fills, and the LPs it places, both ascending.
        let targets = (0..partitions)
            .filter(|partition| {
                partitions == 1 || hint.is_none_or(|hint| hint.partition != *partition)
            })
            .collect::<Vec<_>>();
        let free = (0..lps)
            .filter(|slot| owners[*slot] == usize::MAX)
            .collect::<Vec<_>>();
        if free.len() < targets.len() {
            return Err(ExecutionError::InvalidPartition(
                "fewer unhinted LPs than partitions to fill",
            ));
        }
        match policy {
            PartitionPolicy::Lpt => {
                let load = crate::cpu::route_offered_load(image);
                let mut ranked = free;
                ranked.sort_by(|left, right| load[*right].cmp(&load[*left]).then(left.cmp(right)));
                let mut assigned = vec![(0_u128, 0_usize); targets.len()];
                for slot in ranked {
                    let target = (0..targets.len())
                        .min_by_key(|target| (assigned[*target], *target))
                        .expect("a run fills at least one partition");
                    assigned[target].0 = assigned[target].0.saturating_add(load[slot]);
                    assigned[target].1 += 1;
                    owners[slot] = targets[target];
                }
            }
            PartitionPolicy::SeededRandom(seed) => {
                // A seeded Fisher-Yates shuffle of the free LPs: the first ones fill each target
                // once, so none is empty; every later LP draws its target.
                let mut order = free;
                let mut state = seed;
                let mut draw = |bound: usize| {
                    state = crate::splitmix::mix(state);
                    (state % bound as u64) as usize
                };
                for index in (1..order.len()).rev() {
                    order.swap(index, draw(index + 1));
                }
                for (index, slot) in order.into_iter().enumerate() {
                    owners[slot] = if index < targets.len() {
                        targets[index]
                    } else {
                        targets[draw(targets.len())]
                    };
                }
            }
        }
        Self::from_owners(owners, partitions)
    }

    /// The map of a run with one partition, which owns all `lps` LPs.
    pub(crate) fn single(lps: usize) -> Self {
        Self {
            owners: vec![0; lps],
            partitions: 1,
        }
    }

    pub fn partitions(&self) -> usize {
        self.partitions
    }

    /// The LP slots in ascending order, with their owners.
    pub fn owners(&self) -> impl Iterator<Item = usize> + '_ {
        self.owners.iter().map(|owner| *owner as usize)
    }

    pub fn owner(&self, lp_slot: usize) -> usize {
        self.owners[lp_slot] as usize
    }

    pub fn lp_count(&self) -> usize {
        self.owners.len()
    }

    /// How many LPs `partition` owns.
    pub fn owned_count(&self, partition: usize) -> usize {
        self.owners().filter(|owner| *owner == partition).count()
    }
}
