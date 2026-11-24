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
        let _ = (owners, partitions);
        Err(ExecutionError::InvalidPartition("maps are not implemented"))
    }

    /// The map `policy` and `hint` give `image` over `partitions` partitions.
    pub fn compute(
        image: &SimulationImage,
        partitions: usize,
        policy: PartitionPolicy,
        hint: Option<&PartitionHint>,
    ) -> Result<Self, ExecutionError> {
        let _ = (image, partitions, policy, hint);
        Err(ExecutionError::InvalidPartition("maps are not implemented"))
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
