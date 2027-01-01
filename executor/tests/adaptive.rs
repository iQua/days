//! The numbered cases in Proof/Adaptive/Examples.lean. The small FIFO below supplies
//! the loads that the switch will read before admission, including a busy packet.
use std::collections::VecDeque;
use std::mem::size_of;

use days_executor::LinkId;
use days_executor::adaptive::{
    AdaptiveState, NextHops, Route, TAG_FIRST, TAG_SECOND, choose, next_hops, refine, route,
    samples, uplink,
};
use days_executor::spray::{
    SprayFabric, SprayFabricKind, candidate_count, decode_path_links, hash2,
};
use days_executor::validate::adaptive::state_valid;

fn fabric(kind: SprayFabricKind, leaves: u32, width: u32) -> SprayFabric {
    // One host per leaf. Number each directed link independently for the path comparison.
    let mut ids = (0..).map(LinkId);
    let mut links = |n: u32| ids.by_ref().take(n as usize).collect();
    let stage = leaves * width;
    let upper = if kind == SprayFabricKind::FatTree {
        stage
    } else {
        0
    };
    SprayFabric {
        kind,
        param_a: leaves,
        param_b: width,
        host_switch: (0..leaves).collect(),
        host_uplink: links(leaves),
        host_downlink: links(leaves),
        link_a: links(stage),
        link_b: links(stage),
        link_c: links(upper),
        link_d: links(upper),
    }
}

fn rail() -> SprayFabric {
    fabric(SprayFabricKind::Rail, 2, 4)
}

fn tree() -> SprayFabric {
    fabric(SprayFabricKind::FatTree, 8, 2)
}

fn decision(bytes: [u64; 4], memory: Option<u32>) -> u32 {
    let state = AdaptiveState {
        memory,
        decisions: u64::from(memory.is_some()),
    };
    let remembered = memory.map_or(0, |p| bytes[p as usize - 2]);
    let (port, next) = choose(state, 2, 3, bytes[0], bytes[1], remembered).unwrap();
    assert_eq!(
        next,
        AdaptiveState {
            memory: Some(port),
            decisions: state.decisions + 1
        }
    );
    port
}

#[test]
fn case_1_first_sample() {
    assert_eq!(decision([100, 200, 300, 400], Some(4)), 2);
}

#[test]
fn case_2_second_sample() {
    assert_eq!(decision([200, 100, 300, 400], Some(4)), 3);
}

#[test]
fn case_3_remembered_port() {
    assert_eq!(decision([300, 200, 100, 0], Some(4)), 4);
}

#[test]
fn case_3b_current_length() {
    assert_eq!(decision([300, 200, 900, 0], Some(4)), 3);
}

#[test]
fn case_4_ties() {
    assert_eq!(decision([0; 4], Some(4)), 2);
    assert_eq!(decision([200, 100, 100, 0], Some(4)), 3);
    assert_eq!(decision([100, 200, 100, 0], Some(4)), 2);
}

#[test]
fn case_4b_one_byte() {
    assert_eq!(decision([100, 99, 98, 0], Some(4)), 4);
}

#[test]
fn case_5_no_memory() {
    assert_eq!(decision([200, 100, 0, 0], None), 3);
}

#[test]
fn case_6_samples() {
    assert_eq!(hash2(7, TAG_FIRST, 0, 0), 0x9a74_5e6f_6016_5e86);
    assert_eq!(hash2(7, TAG_SECOND, 0, 0), 0x25de_7732_6ad8_fc80);
    let table = |s, m, n| {
        (0..n)
            .map(|i| samples(7, s, i, m).unwrap())
            .collect::<Vec<_>>()
    };
    assert_eq!(
        table(0, 4, 10),
        [
            (2, 3),
            (0, 1),
            (0, 3),
            (3, 2),
            (3, 1),
            (0, 1),
            (0, 2),
            (1, 3),
            (3, 0),
            (0, 2)
        ]
    );
    assert_eq!(
        table(8, 4, 6),
        [(1, 0), (2, 3), (0, 3), (3, 0), (3, 0), (0, 3)]
    );
    assert_eq!(
        table(0, 2, 6),
        [(0, 1), (0, 1), (0, 1), (1, 0), (1, 0), (0, 1)]
    );
    assert_eq!(
        table(0, 3, 6),
        [(2, 0), (0, 2), (2, 0), (2, 0), (1, 0), (0, 2)]
    );
}

fn hops(f: &SprayFabric, s: u32, dst: u32) -> Vec<u32> {
    let NextHops { first, count } = next_hops(f, s, dst);
    (0..count).map(|i| first + i).collect()
}

#[test]
fn case_7_candidates() {
    assert_eq!(hops(&rail(), 0, 1), [2, 3, 4, 5]);
    assert_eq!(hops(&rail(), 3, 1), [1]);
    assert!(hops(&rail(), 1, 1).is_empty());
    assert_eq!(hops(&tree(), 0, 6), [8, 9]);
    assert_eq!(hops(&tree(), 8, 6), [16, 17]);
    assert_eq!(hops(&tree(), 9, 6), [18, 19]);
    assert_eq!(hops(&tree(), 17, 6), [14]);
    assert_eq!(hops(&tree(), 14, 6), [6]);
    assert_eq!(hops(&tree(), 8, 1), [1]);
}

// Turn each link of Spray's independent path decoder back into its target switch.
fn paths(f: &SprayFabric, src: u32, dst: u32) -> Vec<Vec<u32>> {
    let (a, b) = (f.param_a, f.param_b);
    let target = |id| {
        let index = |links: &[LinkId]| links.iter().position(|&x| x == id).map(|i| i as u32);
        if let Some(i) = index(&f.host_uplink) {
            f.host_switch[i as usize]
        } else if let Some(i) = index(&f.link_a) {
            if f.kind == SprayFabricKind::Rail {
                a + i % b
            } else {
                a + i / b / b * b + i % b
            }
        } else if let Some(i) = index(&f.link_b) {
            if f.kind == SprayFabricKind::Rail {
                i % a
            } else {
                i / b / b * b + i % b
            }
        } else if let Some(i) = index(&f.link_c) {
            2 * a + i % (b * b)
        } else {
            let i = index(&f.link_d).unwrap();
            a + i % (2 * b) * b + i / (2 * b) / b
        }
    };
    (0..candidate_count(f.kind, a, b, src, dst))
        .map(|rank| {
            let path = decode_path_links(f, src as usize, dst as usize, rank).unwrap();
            path.links[..path.len as usize - 1]
                .iter()
                .copied()
                .map(target)
                .collect()
        })
        .collect()
}

fn walks(f: &SprayFabric, fuel: usize, s: u32, dst: u32) -> Vec<Vec<u32>> {
    assert_ne!(fuel, 0);
    if s == dst {
        return vec![vec![s]];
    }
    let mut paths = Vec::new();
    for n in hops(f, s, dst) {
        for mut path in walks(f, fuel - 1, n, dst) {
            path.insert(0, s);
            paths.push(path);
        }
    }
    paths
}

#[test]
fn case_7_walks_are_all_switch_paths() {
    for f in [
        tree(),
        rail(),
        fabric(SprayFabricKind::FatTree, 2, 1),
        fabric(SprayFabricKind::FatTree, 18, 3),
        fabric(SprayFabricKind::Rail, 3, 1),
    ] {
        for s in 0..f.param_a {
            for d in 0..f.param_a {
                let fuel = if f.kind == SprayFabricKind::FatTree {
                    5
                } else {
                    3
                };
                assert_eq!(walks(&f, fuel, s, d), paths(&f, s, d), "{s} -> {d}");
            }
        }
    }
}

#[derive(Default)]
struct Port {
    waiting: VecDeque<(u64, u64)>,
    busy: Option<(u64, u64)>,
    ready: bool,
}

impl Port {
    fn load(&self) -> u64 {
        self.waiting
            .iter()
            .chain(&self.busy)
            .map(|&(_, bytes)| bytes)
            .sum()
    }

    fn arrive(&mut self, id: u64, bytes: u64, cap: usize) -> (bool, bool) {
        if cap != 0 && self.waiting.len() == cap {
            return (false, false);
        }
        let wake = !self.ready && self.busy.is_none();
        self.ready |= wake;
        self.waiting.push_back((id, bytes));
        (true, wake)
    }
}

#[derive(Default)]
struct Leaf {
    ports: [Port; 4],
    state: AdaptiveState,
}

impl Leaf {
    fn load(&self, port: u32) -> u64 {
        self.ports[port as usize - 2].load()
    }

    fn view(&self) -> ([u64; 4], Option<u32>, u64) {
        (
            [2, 3, 4, 5].map(|p| self.load(p)),
            self.state.memory,
            self.state.decisions,
        )
    }

    fn resolve(&mut self, switch: u32) -> Route {
        let probe = route(&rail(), 7, switch, self.state.decisions, 9, 1).unwrap();
        let Route::Compare(a, b) = probe else {
            return probe;
        };
        let (out, next) = choose(
            self.state,
            a,
            b,
            self.load(a),
            self.load(b),
            self.state.memory.map_or(0, |r| self.load(r)),
        )
        .unwrap();
        self.state = next;
        Route::Switch(out)
    }

    // Output is (port, enqueued, wake). The choice commits before TailDrop.
    fn arrive(&mut self, id: u64, bytes: u64, cap: usize) -> (u32, bool, bool) {
        let Route::Switch(out) = self.resolve(0) else {
            panic!("leaf should forward to a spine");
        };
        let (enqueue, wake) = self.ports[out as usize - 2].arrive(id, bytes, cap);
        (out, enqueue, wake)
    }

    fn start(&mut self, out: u32) -> (u64, u64) {
        let port = &mut self.ports[out as usize - 2];
        assert!(port.ready && port.busy.is_none());
        port.ready = false;
        port.busy = port.waiting.pop_front();
        port.busy.unwrap()
    }

    fn complete(&mut self, out: u32, id: u64) -> bool {
        let port = &mut self.ports[out as usize - 2];
        assert_eq!(port.busy.take().unwrap().0, id);
        port.ready = !port.waiting.is_empty();
        port.ready
    }

    fn six() -> Self {
        let mut leaf = Self::default();
        let events = [
            (1, 1000),
            (2, 1000),
            (3, 1000),
            (4, 500),
            (5, 1000),
            (6, 1000),
        ];
        assert_eq!(
            events.map(|(id, size)| leaf.arrive(id, size, 0)),
            [
                (4, true, true),
                (2, true, true),
                (5, true, true),
                (5, true, false),
                (3, true, true),
                (2, true, false)
            ]
        );
        leaf
    }

    fn served() -> Self {
        let mut leaf = Self::six();
        assert_eq!(
            [4, 2, 5, 3].map(|p| leaf.start(p)),
            [(1, 1000), (2, 1000), (3, 1000), (5, 1000)]
        );
        leaf
    }

    fn loaded() -> Self {
        let mut leaf = Self {
            state: AdaptiveState {
                memory: Some(4),
                decisions: 5,
            },
            ..Self::default()
        };
        for (i, size) in [300, 300, 100].into_iter().enumerate() {
            leaf.ports[i].waiting.push_back((i as u64 + 1, size));
        }
        leaf
    }
}

#[test]
fn case_8_six_arrivals() {
    assert_eq!(Leaf::six().view(), ([2000, 1000, 1000, 1500], Some(2), 6));
}

#[test]
fn case_9_served() {
    let mut leaf = Leaf::served();
    assert_eq!(leaf.view().0, [2000, 1000, 1000, 1500]);
    assert_eq!(leaf.arrive(7, 1000, 0), (4, true, false));
    assert_eq!(leaf.arrive(8, 200, 0), (3, true, false));
    assert_eq!(leaf.view(), ([2000, 1200, 2000, 1500], Some(3), 8));
}

#[test]
fn case_9b_complete_and_start_next() {
    let mut leaf = Leaf::served();
    assert!(leaf.complete(2, 2));
    assert_eq!(leaf.start(2), (6, 1000));
    assert_eq!(leaf.view(), ([1000, 1000, 1000, 1500], Some(2), 6));
}

#[test]
fn case_9c_busy_against_idle() {
    let mut leaf = Leaf::default();
    assert_eq!(leaf.arrive(1, 1000, 0), (4, true, true));
    assert_eq!(leaf.start(4), (1, 1000));
    assert_eq!(leaf.arrive(2, 1000, 0), (2, true, true));
    assert_eq!(leaf.start(2), (2, 1000));
    assert_eq!(leaf.arrive(3, 1000, 0), (5, true, true));
    assert_eq!(leaf.view(), ([1000, 0, 1000, 1000], Some(5), 3));
}

#[test]
fn case_10_event_key_order() {
    for (order, loads) in [
        ([(1, 1000), (2, 500)], [500, 0, 1000, 0]),
        ([(2, 500), (1, 1000)], [1000, 0, 500, 0]),
    ] {
        let mut leaf = Leaf::default();
        for (id, size) in order {
            leaf.arrive(id, size, 0);
        }
        assert_eq!(leaf.view().0, loads);
    }
}

#[test]
fn case_11_full_port_counts() {
    let mut leaf = Leaf::default();
    let arrivals = [(1, 1000), (2, 1000), (3, 1000), (4, 500)];
    assert_eq!(
        arrivals.map(|(id, size)| leaf.arrive(id, size, 1)),
        [
            (4, true, true),
            (2, true, true),
            (5, true, true),
            (5, false, false)
        ]
    );
    assert_eq!(leaf.view(), ([1000, 0, 1000, 1000], Some(5), 4));
}

#[test]
fn case_12_memory_wins() {
    let mut leaf = Leaf::loaded();
    assert_eq!(leaf.arrive(4, 1000, 0), (4, true, true));
    assert_eq!(leaf.view(), ([300, 300, 1100, 0], Some(4), 6));
}

#[test]
fn case_13_one_candidate_or_host() {
    for (switch, expected) in [(3, Route::Switch(1)), (1, Route::Host(9))] {
        let mut sw = Leaf::default();
        let mut direct = Port::default();
        assert_eq!(sw.resolve(switch), expected);
        assert_eq!(direct.arrive(1, 1000, 0), (true, true));
        assert_eq!(sw.view(), ([0; 4], None, 0));
        for n in [5, u64::MAX] {
            assert_eq!(route(&rail(), 7, switch, n, 9, 1), Some(expected));
        }
    }
}

#[test]
fn case_14_acknowledgement() {
    let mut leaf = Leaf::loaded();
    assert_eq!(leaf.arrive(9, 64, 0), (4, true, true));
    assert_eq!(leaf.view(), ([300, 300, 164, 0], Some(4), 6));
}

#[test]
fn case_14b_data_and_acks_share_draws() {
    let mut leaf = Leaf::default();
    let arrivals = [(1, 1000), (2, 64), (3, 1000), (4, 64), (5, 1000)];
    assert_eq!(
        arrivals.map(|(id, size)| leaf.arrive(id, size, 0)),
        [
            (4, true, true),
            (2, true, true),
            (5, true, true),
            (5, true, false),
            (3, true, true)
        ]
    );
    assert_eq!(leaf.view(), ([64, 1000, 1000, 1064], Some(3), 5));
}

#[test]
fn case_14c_two_fat_tree_acks() {
    let f = tree();
    let mut state = AdaptiveState::default();
    let mut ports: [Port; 20] = std::array::from_fn(|_| Port::default());
    for (id, expected) in [(1, 15), (2, 14)] {
        let Some(Route::Compare(a, b)) = route(&f, 7, 6, state.decisions, 0, 0) else {
            panic!()
        };
        let load = |p: u32| ports[p as usize].load();
        let (out, next) =
            choose(state, a, b, load(a), load(b), state.memory.map_or(0, load)).unwrap();
        assert_eq!(out, expected, "ACK {id}");
        state = next;
        assert_eq!(ports[out as usize].arrive(id, 64, 0), (true, true));
    }
    for path in [[15, 18, 9, 0], [14, 17, 8, 0]] {
        let ports = path.map(|s| match route(&f, 7, s, 0, 0, 0).unwrap() {
            Route::Compare(a, b) => {
                Route::Switch(choose(AdaptiveState::default(), a, b, 0, 0, 0).unwrap().0)
            }
            single => single,
        });
        assert_eq!(
            ports,
            [
                Route::Switch(path[1]),
                Route::Switch(path[2]),
                Route::Switch(0),
                Route::Host(0)
            ]
        );
    }
}

#[test]
fn invalid_hop_and_exhausted_counter() {
    assert_eq!(samples(0, 0, 0, 0), None);
    assert_eq!(samples(0, 0, 0, 1), None);
    for (f, end) in [(tree(), 20), (rail(), 6)] {
        assert_eq!(route(&f, 7, end, 0, 0, 0), None);
        assert_eq!(route(&f, 7, 0, 0, 0, f.param_a), None);
        assert_eq!(route(&f, 7, 0, u64::MAX, 0, 1), None);
        let state = AdaptiveState {
            memory: Some(f.param_a),
            decisions: u64::MAX - 1,
        };
        let (port, last) = choose(
            state,
            f.param_a,
            f.param_a + 1,
            u64::MAX,
            u64::MAX - 1,
            u64::MAX,
        )
        .unwrap();
        assert_eq!((port, last.decisions), (f.param_a + 1, u64::MAX));
        assert!(state_valid(&f, 0, u64::MAX, last));
        assert_eq!(choose(last, f.param_a, f.param_a + 1, 0, 1, 1), None);
    }
}

#[test]
fn cuts_require_exactly_one_remembered_uplink_after_a_decision() {
    assert!(size_of::<AdaptiveState>() <= 16);
    assert!(size_of::<NextHops>() <= 8);
    let zero = AdaptiveState::default();
    for (f, nodes) in [
        (tree(), 20),
        (rail(), 6),
        (fabric(SprayFabricKind::Rail, 1, 3), 4),
        (fabric(SprayFabricKind::FatTree, 2, 1), 5),
    ] {
        for s in 0..=nodes {
            assert_eq!(state_valid(&f, s, 0, zero), s < nodes);
            assert!(!state_valid(
                &f,
                s,
                1,
                AdaptiveState {
                    memory: None,
                    decisions: 1
                }
            ));
            for r in 0..=nodes {
                let valid = (0..f.param_a).any(|dst| {
                    let choices = hops(&f, s, dst);
                    choices.len() > 1 && choices.contains(&r)
                });
                let cut = AdaptiveState {
                    memory: Some(r),
                    decisions: 1,
                };
                assert_eq!(state_valid(&f, s, 1, cut), valid, "switch {s}, memory {r}");
                assert!(!state_valid(
                    &f,
                    s,
                    1,
                    AdaptiveState {
                        decisions: 0,
                        ..cut
                    }
                ));
            }
        }
    }
}

struct Draws(u64);

impl Draws {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0
    }
}

// A direct transcription of SpraySpec.hashWords, separate from spray::hash2.
fn reference_hash(seed: u64, tag: [u8; 8], s: u32, n: u64) -> u64 {
    let mut x = seed;
    for word in [u64::from_be_bytes(tag), u64::from(s), n] {
        x = (x ^ word).wrapping_add(0x9e3779b97f4a7c15);
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
        x ^= x >> 31;
    }
    x
}

#[test]
fn random_decisions_match_removal_and_stable_minimum() {
    let mut rng = Draws(27);
    for (f, switch, dst, candidates) in [
        (rail(), 0, 1, vec![2, 3, 4, 5]),
        (tree(), 3, 6, vec![10, 11]),
        (
            fabric(SprayFabricKind::FatTree, 32, 4),
            33,
            9,
            vec![68, 69, 70, 71],
        ),
        (fabric(SprayFabricKind::Rail, 5, 3), 2, 1, vec![5, 6, 7]),
        (
            fabric(SprayFabricKind::Rail, 4, 16),
            3,
            0,
            (4..20).collect(),
        ),
    ] {
        let mut state = AdaptiveState::default();
        let mut expected_memory = None;
        let mut loads = vec![0; 72];
        let seed = rng.next();
        for n in 0..20_000 {
            let mut rest = candidates.clone();
            let mut draw = |tag| {
                rest.remove((reference_hash(seed, tag, switch, n) % rest.len() as u64) as usize)
            };
            let first = draw(*b"DRILL_S1");
            let second = draw(*b"DRILL_S2");
            assert_eq!(
                route(&f, seed, switch, state.decisions, 0, dst),
                Some(Route::Compare(first, second))
            );
            let bytes = |p: u32| loads[p as usize];
            let expected = [first, second]
                .into_iter()
                .chain(expected_memory)
                .min_by_key(|&p| bytes(p))
                .unwrap();
            let (chosen, next) = choose(
                state,
                first,
                second,
                bytes(first),
                bytes(second),
                state.memory.map_or(0, bytes),
            )
            .unwrap();
            expected_memory = Some(expected);
            assert_eq!(
                (chosen, next.memory, next.decisions),
                (expected, expected_memory, n + 1)
            );
            assert!(state_valid(&f, switch, n + 1, next));
            state = next;
            // An admission, a drop, or a transmission completion between decisions.
            if rng.next() >> 61 != 0 {
                loads[chosen as usize] += if rng.next() >> 63 == 0 { 64 } else { 1000 };
            }
            let completed = candidates[(rng.next() >> 32) as usize % candidates.len()];
            loads[completed as usize] = 0;
        }
    }
}

#[test]
fn malformed_dimensions_cannot_wrap_a_port_number() {
    for mut f in [tree(), rail()] {
        f.param_a = u32::MAX;
        f.param_b = u32::MAX;
        assert_eq!(route(&f, 7, 1, 0, 9, 0), None);
        assert!(!state_valid(&f, 0, 0, AdaptiveState::default()));
        f.param_b = 0;
        assert_eq!(route(&f, 7, 0, 0, 9, 1), None);
        assert!(!state_valid(&f, 0, 0, AdaptiveState::default()));
    }
}

#[test]
fn a_cut_cannot_have_more_draws_than_arrivals() {
    let cut = AdaptiveState {
        memory: Some(4),
        decisions: 5,
    };
    assert!(!state_valid(&rail(), 0, 4, cut));
    assert!(state_valid(&rail(), 0, 5, cut));
    assert!(state_valid(&rail(), 0, 6, cut));
}

#[test]
fn destination_leaf_keeps_the_whole_host_id() {
    assert_eq!(
        route(&tree(), 7, 1, 4, u64::MAX, 1),
        Some(Route::Host(u64::MAX))
    );
}

#[path = "adaptive/kernel.rs"]
mod kernel;

/// Whatever the switches choose, the rank gives the links that the packet takes, and it never falls.
#[test]
fn the_rank_follows_the_choices() {
    for f in [tree(), rail(), fabric(SprayFabricKind::Rail, 3, 2)] {
        for src in 0..f.param_a {
            for dst in (0..f.param_a).filter(|&dst| dst != src) {
                let first = next_hops(&f, src, dst);
                for a in first.first..first.first + first.count {
                    let rank = refine(&f, src, dst, 0, a);
                    let second = next_hops(&f, a, dst);
                    let mut ranks = Vec::new();
                    if second.count > 1 {
                        for b in second.first..second.first + second.count {
                            let last = refine(&f, a, dst, rank, b);
                            assert!(last >= rank);
                            ranks.push((last, Some((b, uplink(&f, a, b).unwrap()))));
                        }
                    } else {
                        ranks.push((rank, None));
                    }
                    for (rank, core) in ranks {
                        let path = decode_path_links(&f, src as usize, dst as usize, rank).unwrap();
                        assert_eq!(path.links[1], uplink(&f, src, a).unwrap());
                        if let Some((_, link)) = core {
                            assert_eq!(path.links[2], link);
                        }
                    }
                }
            }
        }
    }
}
