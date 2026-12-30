//! The rules a stage group's `after` list must meet, and the cycle check over all groups.
//!
//! A group (a collective or a compute group) lists the groups it follows by name. Each listed
//! name is known and listed once; a listed collective has stages; each listed group runs on at
//! least one host where the dependent starts, and each host where the dependent starts runs at
//! least one listed group; a collective with dependencies follows at least one compute group.
//! The `after` edges form no cycle.

use days_executor::CollectiveAlgorithm;

/// A listed group as the rules read it: a compute group's hosts, or a collective's sources and
/// rank count.
pub(super) enum Found<'a> {
    Compute(&'a [u64]),
    Collective(&'a [u64], u64),
}

/// The stage groups by name, and the host-set operations the rules use. Names are `&String`
/// because the extraction models `String`, not `str`.
#[allow(clippy::ptr_arg)]
pub(super) trait Lookup {
    /// The group named `name`, if any.
    fn find(&self, name: &String) -> Option<Found<'_>>;
    /// Whether two names are equal.
    fn same(&self, a: &String, b: &String) -> bool;
    /// `hosts`, sorted ascending.
    fn sorted(&self, hosts: &[u64]) -> Vec<u64>;
    /// Whether the ascending `sorted` contains `host`.
    fn contains(&self, sorted: &[u64], host: u64) -> bool;
}

/// Why a dependent's `after` list is refused.
#[derive(Clone, Copy)]
pub(super) enum Unmet {
    /// The listed name at this index is listed earlier too.
    Repeated(usize),
    /// The listed name at this index names no group.
    Unknown(usize),
    /// The listed collective at this index has no stages.
    Stageless(usize),
    /// The listed group at this index runs on no host where the dependent starts.
    Disjoint(usize),
    /// The dependent's start at this index runs none of the listed groups.
    Uncovered(usize),
    /// A collective that follows only collectives.
    Collective,
}

/// Whether two host lists are equal.
pub(super) fn same_hosts(a: &[u64], b: &[u64]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut index = 0;
    while index < a.len() {
        if a[index] != b[index] {
            return false;
        }
        index += 1;
    }
    true
}

/// Whether `names[index]` is listed before `index`.
fn repeated(lookup: &impl Lookup, names: &[String], index: usize) -> bool {
    let mut earlier = 0;
    while earlier < index {
        if lookup.same(&names[earlier], &names[index]) {
            return true;
        }
        earlier += 1;
    }
    false
}

/// Whether the ascending `sorted` contains any of `starts`.
fn meets(lookup: &impl Lookup, sorted: &[u64], starts: &[u64]) -> bool {
    let mut index = 0;
    while index < starts.len() {
        if lookup.contains(sorted, starts[index]) {
            return true;
        }
        index += 1;
    }
    false
}

/// Whether some list of `others` contains `host`.
fn covered(lookup: &impl Lookup, others: &[Vec<u64>], host: u64) -> bool {
    let mut index = 0;
    while index < others.len() {
        if lookup.contains(&others[index], host) {
            return true;
        }
        index += 1;
    }
    false
}

/// The first of `starts` that no list of `others` contains.
fn uncovered(lookup: &impl Lookup, others: &[Vec<u64>], starts: &[u64]) -> Option<usize> {
    let mut index = 0;
    while index < starts.len() {
        if !covered(lookup, others, starts[index]) {
            return Some(index);
        }
        index += 1;
    }
    None
}

/// Checks the `after` list `names` of a dependent that runs on `hosts`: a collective of
/// `algorithm`, or a compute group (`None`). A send/recv starts at its sender alone, every other
/// group at all supplied hosts (only the root is supplied for a broadcast).
pub(super) fn check(
    lookup: &impl Lookup,
    hosts: &[u64],
    algorithm: Option<CollectiveAlgorithm>,
    names: &[String],
    rendezvous: bool,
) -> Result<(), Unmet> {
    let (count, collective) = match algorithm {
        Some(CollectiveAlgorithm::SendRecv) if !rendezvous => (1, true),
        Some(_) => (hosts.len(), true),
        None => (hosts.len(), false),
    };
    dependent(
        lookup,
        (hosts, &hosts[..count]),
        names,
        collective,
        rendezvous,
    )
}

/// Checks one dependent's `after` list `names`. The dependent runs on `hosts` and starts at
/// `starts`.
fn dependent(
    lookup: &impl Lookup,
    (hosts, starts): (&[u64], &[u64]),
    names: &[String],
    collective: bool,
    rendezvous: bool,
) -> Result<(), Unmet> {
    let mut follows_compute = false;
    // The sorted hosts of each listed group that does not run on exactly the dependent's hosts
    // in order (none for equal lists, so they allocate nothing).
    let mut others = Vec::<Vec<u64>>::new();
    let mut index = 0;
    while index < names.len() {
        if repeated(lookup, names, index) {
            return Err(Unmet::Repeated(index));
        }
        let theirs = match lookup.find(&names[index]) {
            None => return Err(Unmet::Unknown(index)),
            Some(Found::Compute(theirs)) => {
                follows_compute = true;
                theirs
            }
            Some(Found::Collective(theirs, flow_count)) => {
                if flow_count <= 1 {
                    return Err(Unmet::Stageless(index));
                }
                theirs
            }
        };
        if !same_hosts(theirs, hosts) {
            let sorted = lookup.sorted(theirs);
            if !meets(lookup, &sorted, starts) {
                return Err(Unmet::Disjoint(index));
            }
            others.push(sorted);
        }
        index += 1;
    }
    // Every host where the dependent starts runs a listed group (an equal list covers all).
    if !rendezvous && !others.is_empty() && others.len() == names.len() {
        if let Some(start) = uncovered(lookup, &others, starts) {
            return Err(Unmet::Uncovered(start));
        }
    }
    if collective && !names.is_empty() && !follows_compute {
        return Err(Unmet::Collective);
    }
    Ok(())
}

/// The `after` edges of the stage groups, by their positions in name order.
pub(super) trait Graph {
    /// The number of groups.
    fn count(&self) -> usize;
    /// The number of groups `node` lists.
    fn degree(&self, node: usize) -> usize;
    /// The position of the `index`-th group `node` lists.
    fn edge(&self, node: usize, index: usize) -> usize;
}

/// Writes `frame` at `depth` of the walk's stack.
fn set(stack: &mut Vec<(usize, usize)>, depth: usize, frame: (usize, usize)) {
    if depth < stack.len() {
        stack[depth] = frame;
    } else {
        stack.push(frame);
    }
}

/// The depth-first walk from `start` over unvisited groups. `state` is 0 for an unvisited
/// group, 1 for one on the walk's path and 2 for a finished one; `stack` holds the path with
/// each group's next edge. Returns the group at which the walk closes a cycle.
fn walk(
    graph: &impl Graph,
    state: &mut [u8],
    stack: &mut Vec<(usize, usize)>,
    start: usize,
) -> Result<(), usize> {
    state[start] = 1;
    set(stack, 0, (start, 0));
    let mut depth = 1;
    while depth > 0 {
        let (current, cursor) = stack[depth - 1];
        if cursor < graph.degree(current) {
            stack[depth - 1] = (current, cursor + 1);
            let next = graph.edge(current, cursor);
            if state[next] == 1 {
                return Err(next);
            }
            if state[next] == 0 {
                state[next] = 1;
                set(stack, depth, (next, 0));
                depth += 1;
            }
        } else {
            state[current] = 2;
            depth -= 1;
        }
    }
    Ok(())
}

/// Checks that the `after` edges form no cycle: a depth-first walk over the groups in name
/// order, each group's edges in `after` order, finds any cycle in O(groups + edges). Returns
/// the group at which it closes one.
pub(super) fn acyclic(graph: &impl Graph) -> Result<(), usize> {
    let count = graph.count();
    let mut state = vec![0_u8; count];
    let mut stack = Vec::new();
    let mut start = 0;
    while start < count {
        if state[start] == 0 {
            walk(graph, &mut state, &mut stack, start)?;
        }
        start += 1;
    }
    Ok(())
}
