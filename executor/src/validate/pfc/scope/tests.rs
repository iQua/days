use super::*;
use crate::{FlowId, NodeId, PacketKind};

fn path(route: &[u64], reverse: &[u64]) -> FlowDescriptor {
    FlowDescriptor {
        id: FlowId(1),
        source: NodeId(0),
        target: NodeId(1),
        route: route.iter().copied().map(LinkId).collect(),
        reverse_route: reverse.iter().copied().map(LinkId).collect(),
        priority: 3,
        feedback_priority: 6,
        dctcp: false,
    }
}

fn vertex(link: u64) -> Vertex {
    (LinkId(link), 3)
}

fn graph(vertices: impl Iterator<Item = Vertex>) -> (Edges, Degrees) {
    let mut edges = Edges::new();
    let mut degrees = Degrees::new();
    for v in vertices {
        edges.insert(v, BTreeSet::new());
        degrees.insert(v, 0);
    }
    (edges, degrees)
}

#[test]
fn all_three_vertex_relations_match_the_free_vertex_rule() {
    for bits in 0_u16..512 {
        let (mut edges, mut degrees) = graph((0..3).map(vertex));
        let edge = |a: u64, b: u64| bits & (1 << (3 * a + b)) != 0;
        for from in 0..3 {
            for to in 0..3 {
                if edge(from, to) {
                    let flow = path(&[from, to], &[]);
                    // A shared hop must not count twice.
                    for _ in 0..2 {
                        declare(&mut edges, &mut degrees, &flow, || usize::MAX);
                    }
                }
            }
        }
        let expected = (1_u8..8).all(|mask| {
            let member = |v: u64| mask & (1 << v) != 0;
            (0..3).any(|b| member(b) && (0..3).all(|a| !member(a) || !edge(a, b)))
        });
        assert_eq!(solve(&edges, &mut degrees), expected, "graph {bits}");
    }
}

#[test]
fn controlled_suffix_starts_at_the_first_remaining_service() {
    let flow = path(&[4, 5, 6], &[0, 1, 2]);
    let (mut edges, mut degrees) = graph(
        (0..5)
            .chain([6])
            .map(vertex)
            .chain((0..3).map(|n| (LinkId(n), 6))),
    );
    declare(&mut edges, &mut degrees, &flow, || 2);
    assert!(edges[&vertex(0)].is_empty());
    assert_eq!(edges[&vertex(1)], BTreeSet::from([vertex(2)]));
    assert!(edges[&vertex(4)].is_empty());
    assert_eq!(edges[&(LinkId(0), 6)], BTreeSet::from([(LinkId(1), 6)]));
    assert!(solve(&edges, &mut degrees));
}

#[test]
fn generic_minimum_ignores_non_feedback_packets() {
    let packet = |id, kind| PacketDescriptor {
        id: PayloadId(id),
        flow: FlowId(1),
        size_bytes: 64,
        ecn_marked: false,
        kind,
    };
    let waiting = [
        packet(0, PacketKind::Data),
        packet(1, PacketKind::Feedback),
        packet(2, PacketKind::Feedback),
    ];
    let mut pending = waiting.iter();
    assert_eq!(first(|| pending.next(), |id| [0, 3, 2][id.0 as usize]), 2);
    assert_eq!(first(|| pending.next(), |_| 0), usize::MAX);
}
