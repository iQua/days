//! Compare one-off and table routing against all-pairs distances on small graphs.

use days::topos::route::{
    RouteTableError, RouteWorkers, ShortestPath, compute_shortest_path_route_table_with,
};
use petgraph::graph::{NodeIndex, UnGraph};

#[test]
fn all_four_switch_graphs_include_disconnected_pairs_loops_and_parallel_links() {
    let links = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
    for mask in 0..(1 << links.len()) {
        let mut net = UnGraph::default();
        let nodes = [0, 1, 2, 3].map(|i| net.add_node(i));
        let mut d = [[4; 4]; 4];
        for (i, v) in nodes.iter().enumerate() {
            d[i][i] = 0;
            net.add_edge(*v, *v, ());
        }
        for (bit, (a, b)) in links.iter().copied().enumerate() {
            if mask & (1 << bit) != 0 {
                net.add_edge(nodes[a], nodes[b], ());
                net.add_edge(nodes[b], nodes[a], ());
                d[a][b] = 1;
                d[b][a] = 1;
            }
        }
        for k in 0..4 {
            for i in 0..4 {
                for j in 0..4 {
                    d[i][j] = d[i][j].min(d[i][k] + d[k][j]);
                }
            }
        }
        let mut flows = Vec::new();
        for (i, &a) in nodes.iter().enumerate() {
            for (j, &b) in nodes.iter().enumerate() {
                let route = ShortestPath::try_compute_route_in(&net, a, b);
                if d[i][j] == 4 {
                    assert_eq!(route, None);
                    assert_eq!(
                        compute_shortest_path_route_table_with(
                            &net,
                            [(5, a, a), (2, a, b), (5, b, b)],
                            RouteWorkers::serial(),
                        ),
                        Err(RouteTableError::Unreachable(2))
                    );
                } else {
                    let path = route.unwrap();
                    assert_eq!(path.len(), d[i][j] + 1);
                    assert_eq!(path.first(), Some(&a));
                    assert_eq!(path.last(), Some(&b));
                    assert!(path.windows(2).all(|p| net.contains_edge(p[0], p[1])));
                    flows.push(((i, j), a, b));
                }
            }
        }
        let table =
            compute_shortest_path_route_table_with(&net, flows.clone(), RouteWorkers::new(3))
                .unwrap();
        assert_eq!(table.len(), flows.len());
        for ((i, j), a, b) in flows {
            assert_eq!(table[&(i, j)], ShortestPath::compute_route_in(&net, a, b));
        }
    }
}

#[test]
fn a_long_chain_keeps_both_directions_and_repeated_requests_across_budgets() {
    let net = UnGraph::<usize, ()>::from_edges((0u32..12).map(|a| (a + 1, a)));
    let requests = (0..48).map(|i| {
        let (a, b) = if i % 3 == 0 { (12, 0) } else { (0, 12) };
        (i, NodeIndex::new(a), NodeIndex::new(b))
    });
    for budget in [1, 4, 16] {
        let table = compute_shortest_path_route_table_with(
            &net,
            requests.clone(),
            RouteWorkers::new(budget),
        )
        .unwrap();
        for (i, source, target) in requests.clone() {
            let path = &table[&i];
            assert_eq!(path.len(), 13);
            assert_eq!(path.first(), Some(&source));
            assert_eq!(path.last(), Some(&target));
        }
    }
}
