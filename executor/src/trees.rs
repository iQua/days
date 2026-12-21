//! NCCL's complementary binary trees. The compiler builds both once and the
//! image validator reconstructs them from the declared rank order and local hops.
//! Execution uses only ordinary stage joins.

// Keep primitive comparisons and remainders on the extracted path. The pinned
// Aeneas models these operations, but not the corresponding library methods.
#![allow(clippy::manual_is_multiple_of, clippy::manual_range_contains)]

/// The neighbours of one rank. A root is its own parent. A node head can have
/// two remote children and one local child. Unused slots hold `u32::MAX`.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Branch {
    pub parent: u32,
    pub children: [u32; 3],
}

/// Two directed messages per non-root per stripe. Bound the whole operation
/// before reserving any tables, including the two trees of rank neighbours.
pub fn fits(ranks: u64, channels: u32, total: u64) -> bool {
    ranks >= 2
        && channels >= 2
        && channels % 2 == 0
        && channels as u64 <= total
        && ranks - 1 <= (u32::MAX / 2 / channels) as u64
}

/// First tree in node space. Isolate the lowest set bit as the distance to
/// the adjacent even position, preferring the one with odd half-quotient.
fn binary_parent(nodes: u32, index: u32) -> u32 {
    if index == 0 {
        return 0;
    }
    let mut odd = index;
    let mut distance = 1;
    while odd % 2 == 0 {
        odd /= 2;
        distance *= 2;
    }
    if odd % 4 == 1 && distance < nodes - index {
        index + distance
    } else {
        index - distance
    }
}

fn node_parent(nodes: u32, index: u32, second: bool) -> u32 {
    if !second {
        return binary_parent(nodes, index);
    }
    if nodes % 2 == 0 {
        let last = nodes - 1;
        last - binary_parent(nodes, last - index)
    } else {
        let original = if index == 0 { nodes - 1 } else { index - 1 };
        (binary_parent(nodes, original) + 1) % nodes
    }
}

/// `heads` lists the first rank of every node in rank order. The other
/// ranks of a node form a chain. The two consecutive tables are reused by
/// every channel pair. Only the compiler and validator need this storage.
pub fn pair(ranks: u32, heads: &[u32]) -> Option<Vec<Branch>> {
    if ranks < 2
        || ranks > u32::MAX / 2
        || heads.is_empty()
        || heads[0] != 0
        || heads.len() > ranks as usize
    {
        return None;
    }
    let branches = Vec::with_capacity(2 * ranks as usize);
    match append(branches, ranks, heads, 0) {
        Some(first) => append(first, ranks, heads, ranks),
        None => None,
    }
}

fn append(mut branches: Vec<Branch>, ranks: u32, heads: &[u32], base: u32) -> Option<Vec<Branch>> {
    let mut node = 0;
    let mut rank = 0;
    while rank < ranks {
        let parent = if node < heads.len() && heads[node] == rank {
            let up = node_parent(heads.len() as u32, node as u32, base != 0);
            node += 1;
            heads[up as usize]
        } else {
            rank - 1
        };
        branches.push(Branch {
            parent,
            children: [u32::MAX; 3],
        });
        rank += 1;
    }
    if node != heads.len() {
        return None;
    }
    let mut child = 0;
    while child < ranks {
        let parent = branches[(base + child) as usize].parent;
        if child != parent {
            let children = &mut branches[(base + parent) as usize].children;
            if !attach(children, child) {
                return None;
            }
        }
        child += 1;
    }
    Some(branches)
}

/// Children arrive in rank order. The first empty slot is the next one.
fn attach(children: &mut [u32; 3], child: u32) -> bool {
    if children[0] == u32::MAX {
        children[0] = child;
    } else if children[1] == u32::MAX {
        children[1] = child;
    } else if children[2] == u32::MAX {
        children[2] = child;
    } else {
        return false;
    }
    true
}

/// Check the exact interval, including the final stripe's remainder.
pub(crate) fn stripe(total: u64, channels: u32, index: u32, offset: u64, bytes: u64) -> bool {
    let width = total / channels as u64;
    let start = width * index as u64;
    let size = if index + 1 == channels {
        total - start
    } else {
        width
    };
    offset == start && bytes == size
}

/// Placement supplied by the compiler after it checks the host list.
pub trait Nodes {
    fn server(&self, host: u64) -> Option<u64>;
    /// Records a server and reports whether this is its first run.
    fn first(&mut self, server: u64) -> bool;
}

/// Find the first rank of each server. A second run of the same server
/// would give it two different positions in the inter-server tree.
#[allow(clippy::question_mark)] // Aeneas does not model Option::from_residual.
pub fn heads(hosts: &[u64], nodes: &mut impl Nodes) -> Option<Vec<u32>> {
    if hosts.len() > u32::MAX as usize {
        return None;
    }
    let mut starts = Vec::with_capacity(hosts.len());
    let mut previous = None;
    let mut rank = 0;
    while rank < hosts.len() {
        let Some(server) = nodes.server(hosts[rank]) else {
            return None;
        };
        let new_node = match previous {
            Some(prev) => prev != server,
            None => true,
        };
        if new_node {
            if !nodes.first(server) {
                return None;
            }
            starts.push(rank as u32);
            previous = Some(server);
        }
        rank += 1;
    }
    Some(starts)
}
