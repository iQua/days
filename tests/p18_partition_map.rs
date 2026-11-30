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
        // k = 4 on the k = 4 fat tree: eight one-host leaf groups.
        for policy in [
            PartitionPolicy::RailAligned,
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
    for policy in [
        PartitionPolicy::RailAligned,
        PartitionPolicy::Lpt,
        PartitionPolicy::SeededRandom(7),
    ] {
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

/// The physical node an LP belongs to: a host is itself, a switch LP is its physical switch.
fn physical(image: &SimulationImage, slot: usize) -> (bool, u64) {
    let node = image.nodes[slot];
    match node.kind {
        NodeKind::Host => (true, slot as u64),
        NodeKind::Switch => (
            false,
            image.switch_states[node.state_slot as usize].physical_switch,
        ),
    }
}

/// The most owner changes along any flow's route or reverse route: the LP sequence is each link's
/// source LP, then the route's endpoint.
fn max_route_crossings(image: &SimulationImage, map: &PartitionMap) -> usize {
    let mut worst = 0;
    for flow in &image.flows {
        for (route, end) in [
            (&flow.route, flow.target),
            (&flow.reverse_route, flow.source),
        ] {
            if route.is_empty() {
                continue;
            }
            let owners = route
                .iter()
                .map(|link| image.links[link.0 as usize].source.0 as usize)
                .chain([end.0 as usize])
                .map(|slot| map.owner(slot))
                .collect::<Vec<_>>();
            worst = worst.max(owners.windows(2).filter(|pair| pair[0] != pair[1]).count());
        }
    }
    worst
}

fn rail_fixtures() -> Vec<(&'static str, SimulationImage)> {
    vec![
        ("rail_mini_roce", lower("configs/p16/rail_mini_roce.toml")),
        (
            "rail_mini_tcp_allgather",
            lower("configs/p16/rail_mini_tcp_allgather.toml"),
        ),
        ("b4", lower("tests/fixtures/aicb/b4-simai.toml")),
    ]
}

/// Decision 130: whole leaf switches. Every LP of a leaf (host-facing) switch is in the partition
/// of the hosts it serves, and each partition holds whole leaf groups.
#[test]
fn rail_aligned_keeps_every_leaf_switch_whole() {
    let mut images = rail_fixtures();
    images.push(("fattree_k4", k4()));
    for (name, image) in &images {
        for partitions in 2..=3 {
            let map = PartitionMap::compute(image, partitions, PartitionPolicy::RailAligned, None)
                .unwrap_or_else(|error| panic!("{name} k = {partitions}: {error}"));
            let mut leaf_owner = std::collections::BTreeMap::new();
            for (slot, node) in image.nodes.iter().enumerate() {
                if node.kind != NodeKind::Host {
                    continue;
                }
                let link =
                    image.links[image.host_states[node.state_slot as usize].egress_link.0 as usize];
                let leaf = physical(image, link.target.0 as usize);
                let owner = *leaf_owner.entry(leaf).or_insert(map.owner(slot));
                assert_eq!(
                    owner,
                    map.owner(slot),
                    "{name} k = {partitions}: a leaf group is split"
                );
            }
            for (slot, node) in image.nodes.iter().enumerate() {
                if node.kind == NodeKind::Switch {
                    if let Some(owner) = leaf_owner.get(&physical(image, slot)) {
                        assert_eq!(
                            *owner,
                            map.owner(slot),
                            "{name} k = {partitions}: a leaf switch's port left its partition"
                        );
                    }
                }
            }
        }
    }
}

/// On a two-tier fabric the cut is crossed at most once along any route (design §3.1); the
/// k = 4 fat tree's three tiers are reported, not capped.
#[test]
fn rail_aligned_routes_cross_at_most_once_on_two_tier_fabrics() {
    for (name, image) in rail_fixtures() {
        for partitions in 2..=3 {
            let map = PartitionMap::compute(&image, partitions, PartitionPolicy::RailAligned, None)
                .unwrap();
            let crossings = max_route_crossings(&image, &map);
            println!(
                "record=p18_rail_crossings fixture={name} k={partitions} max_per_route={crossings}"
            );
            assert!(
                crossings <= 1,
                "{name} k = {partitions}: {crossings} crossings"
            );
        }
    }
    let image = k4();
    for partitions in 2..=3 {
        for (label, policy) in [
            ("rail", PartitionPolicy::RailAligned),
            ("lpt", PartitionPolicy::Lpt),
            ("random", PartitionPolicy::SeededRandom(0x5eed)),
        ] {
            let map = PartitionMap::compute(&image, partitions, policy, None).unwrap();
            println!(
                "record=p18_rail_crossings fixture=fattree_k4 k={partitions} map={label} max_per_route={}",
                max_route_crossings(&image, &map)
            );
        }
    }
}

#[test]
fn rail_aligned_refuses_fewer_leaf_groups_than_partitions() {
    let image = lower("configs/leanguard/tcp_reno.toml");
    assert!(image.nodes.len() > 6);
    assert!(matches!(
        PartitionMap::compute(&image, 6, PartitionPolicy::RailAligned, None),
        Err(days_executor::ExecutionError::InvalidPartition(_))
    ));
}
