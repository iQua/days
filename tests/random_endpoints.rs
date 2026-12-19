//! Check ordered endpoints and the generator state handed to the next flow set.

use days::topos::build::{HostAttachments, build_graph_with_profile_from_str};
use rand::SeedableRng;
use rand::prelude::{IndexedRandom, SliceRandom};
use rand::rngs::SmallRng;

fn odd_grid() -> HostAttachments {
    let (_, hosts, _) = build_graph_with_profile_from_str(
        r#"
[topology]
category = "Dragonfly"
[topology.dragonfly]
routers_per_group = 3
global_ports_per_router = 2
hosts_per_router = 3
"#,
    )
    .unwrap();
    assert_eq!(hosts.len(), 63); // Seven groups of three routers with three hosts each.
    hosts
}

#[test]
fn distinct_sources_shuffle_the_whole_grid_even_for_empty_prefixes() {
    let hosts = odd_grid();
    let mut rng = SmallRng::seed_from_u64(13_032);
    let mut reference = rng.clone();
    for count in [0, 1, 7, 62, 63] {
        let mut order = hosts.host_ids().to_vec();
        order.shuffle(&mut reference);
        let mut targets = order.clone();
        targets.rotate_left(31);
        let expected: Vec<_> = order.into_iter().zip(targets).take(count).collect();
        assert_eq!(hosts.sample_flow_pairs(&mut rng, count).unwrap(), expected);
        assert_eq!(rng, reference, "after {count} members");
    }
}

#[test]
fn refused_sets_leave_the_generator_untouched() {
    let mut rng = SmallRng::seed_from_u64(42);
    let initial = rng.clone();
    assert_eq!(
        odd_grid().sample_flow_pairs(&mut rng, 64).unwrap_err(),
        "flow count 64 exceeds the 63 distinct source hosts available"
    );
    assert_eq!(rng, initial);
    for ids in [vec![], vec![71]] {
        let hosts = HostAttachments::identity(ids).unwrap();
        for count in [0, 1] {
            assert_eq!(
                hosts.sample_flow_pairs(&mut rng, count).unwrap_err(),
                "flow sets require at least two configured host attachments"
            );
            assert_eq!(rng, initial);
        }
    }
}

#[test]
fn one_host_per_switch_samples_unsorted_ids_in_declaration_order() {
    let ids = [97, 4, 4096, 12, 23];
    let hosts = HostAttachments::identity(ids.to_vec()).unwrap();
    let mut rng = SmallRng::seed_from_u64(21);
    let mut reference = rng.clone();
    for count in [0, 1, 11] {
        let expected: Vec<_> = (0..count)
            .map(|_| {
                let pair: Vec<_> = ids.sample(&mut reference, 2).copied().collect();
                (pair[0], pair[1])
            })
            .collect();
        assert_eq!(hosts.sample_flow_pairs(&mut rng, count).unwrap(), expected);
        assert_eq!(rng, reference, "after {count} members");
    }
}
