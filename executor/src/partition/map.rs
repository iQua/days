//! The partition map: which partition owns each LP (P17 partition design §2.1, ruling R2).
//!
//! A map is a deterministic function of the image, the partition count, the policy and an
//! optional hint, decided once per run. It assigns whole LPs only, and every partition owns at
//! least one. Neither the policy nor the hint holds simulated state, so no map can change a result.

use std::collections::BTreeMap;

use crate::scalar::ExecutionError;
use crate::{NodeId, NodeKind, SimulationImage};

/// How a map assigns the LPs a hint does not name.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PartitionPolicy {
    /// Whole leaf switches (ruling R2(a), decision 130): hosts are grouped by the switch their
    /// egress link feeds, and whole groups go to partitions in contiguous runs balanced by host
    /// count. A switch port goes with the switch it feeds when that switch is on a lower tier,
    /// otherwise with its own switch.
    RailAligned,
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
        if partitions == 1 {
            return Ok(Self::single(lps));
        }
        // The partitions the policy fills, and the LPs it places, both ascending.
        let targets = (0..partitions)
            .filter(|partition| hint.is_none_or(|hint| hint.partition != *partition))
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
            PartitionPolicy::RailAligned => {
                let rail = rail_aligned_owners(image, targets.len())?;
                for slot in free {
                    owners[slot] = targets[rail[slot]];
                }
            }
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

/// The partition of each leaf group, in group order, given the groups' host counts: contiguous
/// runs balanced by host count, every partition non-empty. `None` with fewer groups than
/// partitions.
///
/// Group `i` aims at `floor(hosts before it * k / hosts)`, clamped so the runs never skip a
/// partition (at most one past the previous group's) and never strand one (enough groups remain
/// for every later partition).
pub(crate) fn group_partitions(sizes: &[usize], partitions: usize) -> Option<Vec<usize>> {
    let groups = sizes.len();
    if partitions == 0 || groups < partitions {
        return None;
    }
    let hosts = sizes.iter().sum::<usize>().max(1);
    let mut before = 0_usize;
    let mut previous = 0_usize;
    let mut assigned = Vec::with_capacity(groups);
    for (index, size) in sizes.iter().enumerate() {
        let desired = before * partitions / hosts;
        let lowest = (partitions + index).saturating_sub(groups).max(previous);
        let highest = if index == 0 { 0 } else { previous + 1 };
        let partition = desired.clamp(lowest, highest.max(lowest));
        assigned.push(partition);
        previous = partition;
        before += size;
    }
    Some(assigned)
}

/// A physical node: a host LP is itself; a switch LP stands for its physical switch.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Physical {
    Host(usize),
    Switch(u64),
}

fn physical(image: &SimulationImage, slot: usize) -> Result<Physical, ExecutionError> {
    let node = image
        .nodes
        .get(slot)
        .ok_or(ExecutionError::InvalidPartition(
            "a link names an unknown LP",
        ))?;
    Ok(match node.kind {
        NodeKind::Host => Physical::Host(slot),
        NodeKind::Switch => Physical::Switch(
            image
                .switch_states
                .get(node.state_slot as usize)
                .ok_or(ExecutionError::InvalidPartition("a switch LP has no state"))?
                .physical_switch,
        ),
    })
}

/// The rail-aligned owner of every LP slot, over `partitions` partitions (decision 130).
///
/// - A host's leaf group is the physical switch its egress link feeds. Groups, ordered by their
///   least host slot, go to partitions by [`group_partitions`]; a host follows its group.
/// - Tiers are hop distances from the hosts over the links (a leaf switch is tier 1). A switch's
///   home is its group's partition for a leaf, and otherwise the partition most of its
///   lower-tier neighbours have (ties to the lowest partition; none gives partition 0).
/// - A switch LP owns one egress link. When the link feeds a host, the LP follows the host; when
///   it feeds a switch on a lower tier, it follows that switch's home; otherwise it follows its
///   own switch's home.
///
/// On a two-tier fabric every route then changes owner at most once. On SimAI's 128-GPU rail
/// fabric a leaf is one rail's ASW, so the map splits by rail, and the NVLink notifies between
/// GPUs of one server cross partitions.
fn rail_aligned_owners(
    image: &SimulationImage,
    partitions: usize,
) -> Result<Vec<usize>, ExecutionError> {
    let lps = image.nodes.len();
    // Each LP's egress link target (the lowest link id when an LP owns several).
    let mut feeds = vec![None; lps];
    for link in &image.links {
        let source = link.source.0 as usize;
        if let Some(slot) = feeds.get_mut(source) {
            if slot.is_none() {
                *slot = Some(link.target.0 as usize);
            }
        }
    }
    // Leaf groups: hosts by the physical switch their egress link feeds.
    let mut groups = BTreeMap::<u64, Vec<usize>>::new();
    for (slot, node) in image.nodes.iter().enumerate() {
        if node.kind != NodeKind::Host {
            continue;
        }
        let state = image
            .host_states
            .get(node.state_slot as usize)
            .ok_or(ExecutionError::InvalidPartition("a host LP has no state"))?;
        let link = image.links.get(state.egress_link.0 as usize).ok_or(
            ExecutionError::InvalidPartition("a host's egress link is unknown"),
        )?;
        match physical(image, link.target.0 as usize)? {
            Physical::Switch(leaf) => groups.entry(leaf).or_default().push(slot),
            Physical::Host(_) => {
                return Err(ExecutionError::InvalidPartition(
                    "the rail-aligned map needs every host's egress link to feed a switch",
                ));
            }
        }
    }
    let mut ordered = groups.into_iter().collect::<Vec<_>>();
    ordered.sort_by_key(|(_, hosts)| hosts[0]);
    let sizes = ordered
        .iter()
        .map(|(_, hosts)| hosts.len())
        .collect::<Vec<_>>();
    let group_partition = group_partitions(&sizes, partitions).ok_or(
        ExecutionError::InvalidPartition("the rail-aligned map needs a leaf group per partition"),
    )?;
    let mut owners = vec![usize::MAX; lps];
    let mut home = BTreeMap::<Physical, usize>::new();
    for ((leaf, hosts), partition) in ordered.iter().zip(group_partition) {
        home.insert(Physical::Switch(*leaf), partition);
        for host in hosts {
            owners[*host] = partition;
            home.insert(Physical::Host(*host), partition);
        }
    }

    // Tiers by breadth-first search from the hosts over the physical graph.
    let mut neighbours = BTreeMap::<Physical, std::collections::BTreeSet<Physical>>::new();
    for link in &image.links {
        let (left, right) = (
            physical(image, link.source.0 as usize)?,
            physical(image, link.target.0 as usize)?,
        );
        if left != right {
            neighbours.entry(left).or_default().insert(right);
            neighbours.entry(right).or_default().insert(left);
        }
    }
    let mut tier = BTreeMap::<Physical, usize>::new();
    let mut frontier = (0..lps)
        .filter(|slot| image.nodes[*slot].kind == NodeKind::Host)
        .map(Physical::Host)
        .collect::<Vec<_>>();
    for node in &frontier {
        tier.insert(*node, 0);
    }
    let mut depth = 0;
    while !frontier.is_empty() {
        depth += 1;
        let mut next = Vec::new();
        for node in &frontier {
            for neighbour in neighbours.get(node).into_iter().flatten() {
                if !tier.contains_key(neighbour) {
                    tier.insert(*neighbour, depth);
                    next.push(*neighbour);
                }
            }
        }
        next.sort_unstable();
        frontier = next;
    }
    // Homes of the non-leaf switches, tier by tier: the majority over lower-tier neighbours.
    let mut by_tier = tier
        .iter()
        .filter(|(node, _)| !home.contains_key(*node))
        .map(|(node, tier)| (*tier, *node))
        .collect::<Vec<_>>();
    by_tier.sort_unstable();
    for (level, node) in by_tier {
        let mut votes = vec![0_usize; partitions];
        for neighbour in neighbours.get(&node).into_iter().flatten() {
            if tier.get(neighbour).is_some_and(|other| *other < level) {
                if let Some(partition) = home.get(neighbour) {
                    votes[*partition] += 1;
                }
            }
        }
        let partition = (0..partitions)
            .max_by_key(|partition| (votes[*partition], std::cmp::Reverse(*partition)))
            .unwrap_or(0);
        home.insert(node, partition);
    }

    // Switch LPs: follow a fed host or lower-tier switch, else their own switch.
    for slot in 0..lps {
        if image.nodes[slot].kind == NodeKind::Host {
            continue;
        }
        let own = physical(image, slot)?;
        let own_home = home.get(&own).copied().unwrap_or(0);
        owners[slot] = match feeds[slot]
            .map(|target| physical(image, target))
            .transpose()?
        {
            Some(fed @ Physical::Host(_)) => home.get(&fed).copied().unwrap_or(own_home),
            Some(fed @ Physical::Switch(_))
                if tier
                    .get(&fed)
                    .zip(tier.get(&own))
                    .is_some_and(|(fed, own)| fed < own) =>
            {
                home.get(&fed).copied().unwrap_or(own_home)
            }
            _ => own_home,
        };
    }
    Ok(owners)
}

#[cfg(test)]
mod tests {
    use super::group_partitions;

    #[test]
    fn groups_fill_every_partition_in_contiguous_balanced_runs() {
        assert_eq!(
            group_partitions(&[16; 8], 2),
            Some(vec![0, 0, 0, 0, 1, 1, 1, 1])
        );
        assert_eq!(
            group_partitions(&[16; 8], 3),
            Some(vec![0, 0, 0, 1, 1, 1, 2, 2])
        );
        // Uneven groups: no partition may be skipped or left empty.
        assert_eq!(group_partitions(&[6, 1, 1], 3), Some(vec![0, 1, 2]));
        assert_eq!(group_partitions(&[1, 6, 1], 3), Some(vec![0, 1, 2]));
        assert_eq!(
            group_partitions(&[1, 1, 6, 1, 1], 3),
            Some(vec![0, 0, 0, 1, 2])
        );
        assert_eq!(group_partitions(&[5], 1), Some(vec![0]));
        assert_eq!(group_partitions(&[2, 2], 3), None);
    }

    #[test]
    fn singleton_hints_still_require_valid_distinct_lps() {
        use super::{PartitionHint, PartitionMap, PartitionPolicy};
        use crate::{ExecutionError, NodeId};

        let image = crate::stage_sizing::tests::local_request_reply_image();
        let compute = |partition, lps| {
            let hint = PartitionHint { partition, lps };
            PartitionMap::compute(&image, 1, PartitionPolicy::RailAligned, Some(&hint))
        };
        assert_eq!(compute(0, vec![NodeId(1)]), Ok(PartitionMap::single(2)));
        for invalid in [
            compute(1, vec![NodeId(0)]),
            compute(0, vec![]),
            compute(0, vec![NodeId(0), NodeId(0)]),
            compute(0, vec![NodeId(0), NodeId(2)]),
        ] {
            assert!(matches!(invalid, Err(ExecutionError::InvalidPartition(_))));
        }
    }

    #[test]
    fn p21_a4_part_one_partition_can_own_an_all_lp_hint() {
        use super::{PartitionHint, PartitionMap, PartitionPolicy};

        let image = crate::stage_sizing::tests::local_request_reply_image();
        let hint = PartitionHint {
            partition: 0,
            lps: image.nodes.iter().map(|node| node.id).collect(),
        };
        assert_eq!(
            PartitionMap::compute(&image, 1, PartitionPolicy::Lpt, Some(&hint)),
            Ok(PartitionMap::single(image.nodes.len())),
            "all LPs are already assigned to the only partition"
        );
    }
}
