//! Boundary between scheduling and execution. All times are absolute nanoseconds.

use std::collections::BTreeMap;

use crate::scenario::workload::{Algorithm, OperationKind, Workload};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WorkKind {
    Prefill,
    Decode,
    /// Rebuild evicted KV on the decode instance. Produces no output tokens.
    Recompute,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Work {
    pub request_id: u64,
    pub kind: WorkKind,
    /// Cached tokens at step entry.
    pub context: u64,
    pub tokens: u64,
}

/// A step and any transfers it releases. Operation indices are local to this
/// workload. The fabric places the roots at `start_ns` and watches the markers.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Fragment {
    pub id: usize,
    pub instance: usize,
    pub start_ns: u64,
    /// Total profiled compute time, excluding collectives and KV markers.
    pub compute_ns: u64,
    pub batch: Vec<Work>,
    pub workload: Workload,
    /// Report one Step observation at the last rank's completion.
    pub step_marker: usize,
    /// (request ID, operation index) for each one-ns receiver group.
    /// Report one KV observation at the last receiver's completion.
    pub kv_markers: Vec<(u64, usize)>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Marker {
    /// Fragment ID.
    Step(usize),
    /// Request ID.
    Kv(u64),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Observation {
    pub time_ns: u64,
    pub marker: Marker,
}

/// A fresh fabric owns all state across stops. Implementations report each
/// watched completion exactly once, in any order, with its exact timestamp.
pub trait Fabric {
    /// Advance to an exclusive stop, returning markers in [previous, stop_ns).
    fn advance(&mut self, stop_ns: u64) -> Result<Vec<Observation>, String>;

    /// Install a fragment after a stop. Even roots beyond the window are logged.
    fn graft(&mut self, fragment: &Fragment) -> Result<(), String>;
}

/// Test double. Each collective takes a fixed delay independent of traffic.
/// Compute stages, including the one-ns KV markers, retain their exact durations.
#[derive(Default)]
pub struct StubFabric {
    kv_ns: u64,
    ep_ns: u64,
    now: u64,
    pending: BTreeMap<u64, Vec<Marker>>,
}

impl StubFabric {
    pub fn new(kv_ns: u64, ep_ns: u64) -> Self {
        Self {
            kv_ns,
            ep_ns,
            ..Self::default()
        }
    }
}

impl Fabric for StubFabric {
    fn advance(&mut self, stop_ns: u64) -> Result<Vec<Observation>, String> {
        if stop_ns <= self.now {
            return Err("fabric stops must increase".into());
        }
        self.now = stop_ns;
        let mut observations = Vec::new();
        while self
            .pending
            .first_key_value()
            .is_some_and(|(&t, _)| t < stop_ns)
        {
            let (time_ns, markers) = self.pending.pop_first().unwrap();
            observations.extend(
                markers
                    .into_iter()
                    .map(|marker| Observation { time_ns, marker }),
            );
        }
        Ok(observations)
    }

    fn graft(&mut self, f: &Fragment) -> Result<(), String> {
        if f.start_ns < self.now {
            return Err("cannot graft before the current stop".into());
        }
        let mut ends = Vec::with_capacity(f.workload.operations.len());
        for op in &f.workload.operations {
            let mut start = f.start_ns;
            for &after in &op.after {
                start = start.max(*ends.get(after).ok_or("invalid stub dependency")?);
            }
            let ns = match &op.kind {
                OperationKind::Compute { duration_ns } => *duration_ns,
                OperationKind::Collective(c) => match c.algorithm {
                    Algorithm::SendRecv => self.kv_ns,
                    Algorithm::AllToAll => self.ep_ns,
                    _ => return Err("unsupported stub collective".into()),
                },
            };
            ends.push(
                start
                    .checked_add(ns)
                    .ok_or("stub completion time overflow")?,
            );
        }
        let mut watch = |op, marker| -> Result<(), String> {
            let end = *ends.get(op).ok_or("invalid stub marker")?;
            self.pending.entry(end).or_default().push(marker);
            Ok(())
        };
        watch(f.step_marker, Marker::Step(f.id))?;
        for &(request, op) in &f.kv_markers {
            watch(op, Marker::Kv(request))?;
        }
        Ok(())
    }
}
