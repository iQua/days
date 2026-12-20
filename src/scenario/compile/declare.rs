//! The declarations a typed workload and a collective set stand for. Operation `i` of a typed
//! workload is the stage group `@i` on its rank group's hosts, following the groups its `after`
//! indices name; member `i` of a `[[collective_set]]` is its common declaration with row `i` of
//! each endpoint list. Each declaration is then validated as its TOML rendering would be.

use super::super::workload::{Algorithm, Collective, OperationKind, Workload};
use super::{AfterGroups, CollectiveKey, ComputeKey};

/// The validation of a typed workload's declarations, and its name and stream tables.
pub(super) trait Declare<E> {
    /// The name of operation `index` (`@index`).
    fn name(&self, index: usize) -> String;
    /// `names` as a boxed slice (`Vec::into_boxed_slice`).
    fn boxed(&self, names: Vec<String>) -> Box<[String]>;
    /// Records that the stage group `name` runs on issue stream `stream` (not 0).
    fn stream(&mut self, name: String, stream: u32);
    /// The compute group `name` on `hosts` (`validate_compute`).
    fn compute(
        &mut self,
        name: String,
        hosts: Vec<u64>,
        duration_ns: u64,
        after: Option<AfterGroups>,
    ) -> Result<ComputeKey, E>;
    /// The collective `name` with `hosts` as its sources, `sinks` and its chunk choice
    /// (`Some(true)` for `UniformFloor`, `Some(false)` for `EqualRemainderLast`, `None` for the
    /// algorithm's own), validated as a `[[collective]]` table (`collective_key`,
    /// `shape_collective`).
    fn collective(
        &mut self,
        endpoints: (String, Vec<u64>, Option<Vec<u64>>),
        after: Option<AfterGroups>,
        chunk: Option<bool>,
        collective: &Collective,
    ) -> Result<CollectiveKey, E>;
}

/// Why a typed workload's operation is refused.
pub(super) enum Undeclared<E> {
    /// The operation at this index names an unknown rank group.
    Group(usize),
    /// The operation at this index follows the unknown operation `.1`.
    After(usize, usize),
    /// The operation's declaration is refused.
    Declaration(E),
}

/// The first of `after` that is not below `count`.
fn unknown(after: &[usize], count: usize) -> Option<usize> {
    let mut index = 0;
    while index < after.len() {
        if after[index] >= count {
            return Some(after[index]);
        }
        index += 1;
    }
    None
}

/// The names of the operations `after` lists: none, one, or several.
fn after_names<E>(declare: &impl Declare<E>, after: &[usize]) -> Option<AfterGroups> {
    if after.is_empty() {
        return None;
    }
    if after.len() == 1 {
        return Some(AfterGroups::One(declare.name(after[0])));
    }
    let mut names = Vec::with_capacity(after.len());
    let mut index = 0;
    while index < after.len() {
        names.push(declare.name(after[index]));
        index += 1;
    }
    Some(AfterGroups::Many(declare.boxed(names)))
}

/// Each rank's successor on a ring in rank order: the next rank's host, the first after the
/// last.
fn ring_next(hosts: &[u64]) -> Vec<u64> {
    let mut sinks = Vec::with_capacity(hosts.len());
    let mut index = 1;
    while index < hosts.len() {
        sinks.push(hosts[index]);
        index += 1;
    }
    if !hosts.is_empty() {
        sinks.push(hosts[0]);
    }
    sinks
}

/// A typed workload's stage group: a compute group or a collective.
pub(super) enum Declared {
    Compute(ComputeKey),
    Collective(CollectiveKey),
}

/// Records the issue stream of operation `index` when it is not 0.
fn record_stream<E>(declare: &mut impl Declare<E>, index: usize, stream: u32) {
    if stream != 0 {
        let name = declare.name(index);
        declare.stream(name, stream);
    }
}

/// The collective declaration of a collective operation over `hosts`: ring-next sinks for a ring
/// without channels, and the declared chunk policy except for a send/recv or a seeded all-to-all.
fn collective<E>(
    declare: &mut impl Declare<E>,
    (index, hosts): (usize, &[u64]),
    after: Option<AfterGroups>,
    collective: &Collective,
) -> Result<CollectiveKey, E> {
    let ring = match collective.algorithm {
        Algorithm::AllToAll | Algorithm::SendRecv => false,
        _ => collective.channels.is_none(),
    };
    let sinks = if ring { Some(ring_next(hosts)) } else { None };
    let chunk = match (collective.algorithm, &collective.seeded) {
        (Algorithm::SendRecv, _) | (_, Some(_)) => None,
        _ => Some(collective.uniform_floor),
    };
    let name = declare.name(index);
    declare.collective((name, hosts.to_vec(), sinks), after, chunk, collective)
}

/// Operation `index` of `workload`: the stage group `@index` on its rank group's hosts, after the
/// names of the operations it lists, with its issue stream recorded.
pub(super) fn operation<E>(
    workload: &Workload,
    index: usize,
    declare: &mut impl Declare<E>,
) -> Result<Declared, Undeclared<E>> {
    let operation = &workload.operations[index];
    if operation.group >= workload.groups.len() {
        return Err(Undeclared::Group(index));
    }
    let hosts = &workload.groups[operation.group];
    if let Some(after) = unknown(&operation.after, workload.operations.len()) {
        return Err(Undeclared::After(index, after));
    }
    record_stream(declare, index, operation.stream);
    let after = after_names(declare, &operation.after);
    match &operation.kind {
        OperationKind::Compute { duration_ns } => {
            let name = declare.name(index);
            match declare.compute(name, hosts.to_vec(), *duration_ns, after) {
                Ok(compute) => Ok(Declared::Compute(compute)),
                Err(error) => Err(Undeclared::Declaration(error)),
            }
        }
        OperationKind::Collective(operation) => {
            match collective(declare, (index, hosts), after, operation) {
                Ok(key) => Ok(Declared::Collective(key)),
                Err(error) => Err(Undeclared::Declaration(error)),
            }
        }
    }
}

/// The collectives and compute groups of a typed workload, in operation order ([`operation`]).
pub(super) fn workload<E>(
    workload: &Workload,
    declare: &mut impl Declare<E>,
) -> Result<(Vec<CollectiveKey>, Vec<ComputeKey>), Undeclared<E>> {
    let mut collectives = Vec::new();
    let mut computes = Vec::new();
    let mut index = 0;
    while index < workload.operations.len() {
        match operation(workload, index, declare)? {
            Declared::Compute(compute) => computes.push(compute),
            Declared::Collective(key) => collectives.push(key),
        }
        index += 1;
    }
    Ok((collectives, computes))
}

/// A set's endpoint rows, one per member, in order.
pub(super) trait Rows {
    /// The next member's row; `None` when the set declares no list.
    fn next(&mut self) -> Option<Vec<u64>>;
}

/// The validation of one set member, the set's common declaration with these endpoints
/// (`collective_key`, `shape_collective`).
pub(super) trait Members<E> {
    fn member(
        &mut self,
        sources: Option<Vec<u64>>,
        sinks: Option<Vec<u64>>,
    ) -> Result<CollectiveKey, E>;
}

/// Whether each declared endpoint list has one row per member.
pub(super) fn rows_fit(
    count: usize,
    sources: &Option<Vec<Vec<u64>>>,
    sinks: &Option<Vec<Vec<u64>>>,
) -> bool {
    if let Some(rows) = sources {
        if rows.len() != count {
            return false;
        }
    }
    if let Some(rows) = sinks {
        if rows.len() != count {
            return false;
        }
    }
    true
}

/// Appends a set's `count` members to `collectives`, in order: member `i` takes row `i` of each
/// declared endpoint list.
pub(super) fn members<E>(
    count: usize,
    (sources, sinks): (&mut impl Rows, &mut impl Rows),
    members: &mut impl Members<E>,
    collectives: &mut Vec<CollectiveKey>,
) -> Result<(), E> {
    let mut index = 0;
    while index < count {
        let source = sources.next();
        let sink = sinks.next();
        collectives.push(members.member(source, sink)?);
        index += 1;
    }
    Ok(())
}
