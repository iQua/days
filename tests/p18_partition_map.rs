//! P18 stage 2a: partition maps (`days-gpu/evidence/P17/partition/design.md` §2.1, ruling R2).
//!
//! A map assigns every LP to exactly one partition, every partition owns an LP, and a map is a
//! pure function of (image, partition count, policy, hint). The LPT policy balances image-only
//! offered load; the seeded random map is the adversarial test cut; a hint pins its LPs to its
//! partition and holds no simulated state.

use std::path::Path;

use days::scenario::compile_config;
use days_executor::partition::{PartitionHint, PartitionMap, PartitionPolicy};
use days_executor::{NodeId, NodeKind, SimulationImage};

fn lower(relative: &str) -> SimulationImage {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(relative);
    compile_config(&path).unwrap_or_else(|error| panic!("{relative} must lower: {error}"))
}

fn k4() -> SimulationImage {
    lower("configs/benchmarks/baseline/fattree_k4_f8_st.toml")
}

fn owners(map: &PartitionMap) -> Vec<usize> {
    map.owners().collect()
}

#[test]
fn every_policy_assigns_every_lp_once_and_fills_every_partition() {
    let image = k4();
    for partitions in 1..=4 {
        for policy in [
            PartitionPolicy::Lpt,
            PartitionPolicy::SeededRandom(1),
            PartitionPolicy::SeededRandom(2),
        ] {
            let map = PartitionMap::compute(&image, partitions, policy, None)
                .unwrap_or_else(|error| panic!("{policy:?} at k = {partitions}: {error}"));
            assert_eq!(map.partitions(), partitions);
            assert_eq!(map.lp_count(), image.nodes.len());
            assert!(map.owners().all(|owner| owner < partitions));
            for partition in 0..partitions {
                assert!(
                    map.owned_count(partition) > 0,
                    "{policy:?}: {partition} is empty"
                );
            }
            let again = PartitionMap::compute(&image, partitions, policy, None).unwrap();
            assert_eq!(map, again, "{policy:?}: a map is deterministic");
        }
    }
}

#[test]
fn seeds_give_different_random_maps_and_lpt_is_not_random() {
    let image = k4();
    let lpt = PartitionMap::compute(&image, 3, PartitionPolicy::Lpt, None).unwrap();
    let one = PartitionMap::compute(&image, 3, PartitionPolicy::SeededRandom(1), None).unwrap();
    let two = PartitionMap::compute(&image, 3, PartitionPolicy::SeededRandom(2), None).unwrap();
    assert_ne!(owners(&one), owners(&two));
    assert_ne!(owners(&one), owners(&lpt));
}

/// LPT spreads the load-carrying LPs: on the k = 4 fat tree both partitions own sources.
#[test]
fn lpt_spreads_the_hosts_with_their_load() {
    let image = k4();
    let map = PartitionMap::compute(&image, 2, PartitionPolicy::Lpt, None).unwrap();
    let hosts = |partition| {
        image
            .nodes
            .iter()
            .enumerate()
            .filter(|(slot, node)| node.kind == NodeKind::Host && map.owner(*slot) == partition)
            .count()
    };
    let total = image.host_states.len();
    assert!(
        hosts(0) > 0 && hosts(1) > 0,
        "both partitions source traffic"
    );
    assert_eq!(hosts(0) + hosts(1), total);
}

#[test]
fn a_hint_pins_its_lps_and_the_policy_places_the_rest_elsewhere() {
    let image = k4();
    let hinted = image
        .nodes
        .iter()
        .filter(|node| node.kind == NodeKind::Switch)
        .take(3)
        .map(|node| node.id)
        .collect::<Vec<_>>();
    let hint = PartitionHint {
        partition: 1,
        lps: hinted.clone(),
    };
    for policy in [PartitionPolicy::Lpt, PartitionPolicy::SeededRandom(7)] {
        let map = PartitionMap::compute(&image, 3, policy, Some(&hint)).unwrap();
        for (slot, node) in image.nodes.iter().enumerate() {
            assert_eq!(
                map.owner(slot) == 1,
                hinted.contains(&node.id),
                "{policy:?}: partition 1 holds exactly the hint"
            );
        }
        assert!(map.owned_count(0) > 0 && map.owned_count(2) > 0);
    }
}

#[test]
fn invalid_maps_and_hints_are_refused() {
    let image = k4();
    let lps = image.nodes.len();
    assert!(
        PartitionMap::from_owners(vec![0; lps], 2).is_err(),
        "partition 1 is empty"
    );
    assert!(
        PartitionMap::from_owners(vec![2; lps], 2).is_err(),
        "owner beyond the count"
    );
    assert!(
        PartitionMap::from_owners(vec![0; lps], 0).is_err(),
        "no partition"
    );
    let mut alternating = (0..lps).map(|slot| slot % 2).collect::<Vec<_>>();
    assert!(PartitionMap::from_owners(alternating.clone(), 2).is_ok());
    alternating[0] = 1;
    assert!(PartitionMap::from_owners(alternating, 2).is_ok());
    assert!(PartitionMap::compute(&image, 0, PartitionPolicy::Lpt, None).is_err());
    assert!(PartitionMap::compute(&image, lps + 1, PartitionPolicy::Lpt, None).is_err());
    for hint in [
        PartitionHint {
            partition: 3,
            lps: vec![NodeId(0)],
        },
        PartitionHint {
            partition: 0,
            lps: vec![NodeId(lps as u64)],
        },
        PartitionHint {
            partition: 0,
            lps: vec![NodeId(1), NodeId(1)],
        },
        PartitionHint {
            partition: 0,
            lps: vec![],
        },
        PartitionHint {
            partition: 0,
            lps: image.nodes.iter().map(|node| node.id).collect(),
        },
    ] {
        assert!(
            PartitionMap::compute(&image, 2, PartitionPolicy::Lpt, Some(&hint)).is_err(),
            "{hint:?}"
        );
    }
}
