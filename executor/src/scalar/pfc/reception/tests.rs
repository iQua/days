use super::*;

#[test]
fn mask_and_snapshot_use_the_addressed_set() {
    let mut sets: [BTreeSet<NodeId>; 8] = std::array::from_fn(|_| BTreeSet::new());
    for p in [7, 1, 5, 0] {
        sets[p].extend([NodeId(8), NodeId(2), NodeId(8)]);
    }
    assert_eq!(
        mask(&sets),
        [true, true, false, false, false, true, false, true]
    );
    assert_eq!(sets[7].members(), [NodeId(2), NodeId(8)]);
}
