//! Sliced results (ruling R5(a)): one partition's share of a run's complete state, the canonical
//! concatenation that equals the whole run's `RunResult`, and the streamed fingerprint.
//!
//! A slice keeps what the global assembly still needs after each LP's state is gathered: the
//! state slots it filled, the event keys of its departures and arrivals (the assembly orders them
//! by key and then drops the keys), and its resident packets apart from its TCP segment-ledger
//! seeds (the assembly inserts a ledger seed only where no resident packet of that id exists
//! anywhere). Observed packets are merged by id with their ECN bits OR-ed, as across LPs.
//!
//! The streamed fingerprint renders the pretty `Debug` text of the concatenated `RunResult` from
//! the slices in canonical order (state slots, payload ids, event keys) into FNV-1a-64, without
//! assembling it: the text is byte-equal to `format!("{:#?}", result)` of the concatenation.

use std::collections::BTreeMap;
use std::fmt;

use crate::scalar::{
    DiagnosticPlanes, ExecutionError, PacketArrivalObservation, PacketDeparture, RunResult,
    RunSummary,
};
use crate::{
    AqmTransitionRecord, Event, EventKey, HostState, MechanismTransitionRecord, NodeId,
    PacketDescriptor, PayloadId, SwitchState, TcpTransitionRecord,
};

/// One partition's share of a run's complete state, in canonical order within the partition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RunResultSlice {
    pub(crate) partition: usize,
    /// `(state slot, state)`, ascending by slot.
    pub(crate) host_states: Vec<(usize, HostState)>,
    pub(crate) switch_states: Vec<(usize, SwitchState)>,
    pub(crate) summary: RunSummary,
    /// Ascending by id, unique.
    pub(crate) resident_packets: Vec<PacketDescriptor>,
    /// TCP segment-ledger seeds, ascending by id, unique.
    pub(crate) tcp_segment_ledger: Vec<PacketDescriptor>,
    /// Ascending by id, unique (ECN already OR-ed within the partition).
    pub(crate) observed_packets: Vec<PacketDescriptor>,
    /// Ascending by key.
    pub(crate) departures: Vec<(EventKey, PacketDeparture)>,
    pub(crate) arrivals: Vec<(EventKey, PacketArrivalObservation)>,
    /// Each plane in canonical order; `None` outside full observation.
    pub(crate) diagnostics: Option<DiagnosticPlanes>,
    /// Ascending by key.
    pub(crate) pending_events: Vec<Event>,
}

impl RunResultSlice {
    pub fn partition(&self) -> usize {
        self.partition
    }

    pub fn host_state_slots(&self) -> impl Iterator<Item = usize> + '_ {
        self.host_states.iter().map(|(slot, _)| *slot)
    }

    pub fn pending_events(&self) -> &[Event] {
        &self.pending_events
    }
}

/// The canonical concatenation of `slices` (one per partition): the `RunResult` of the whole run.
pub fn concatenate(
    host_state_count: usize,
    switch_state_count: usize,
    slices: Vec<RunResultSlice>,
) -> Result<RunResult, ExecutionError> {
    let _ = (host_state_count, switch_state_count, slices);
    Err(ExecutionError::InvalidPartition(
        "slice concatenation is not implemented",
    ))
}

/// FNV-1a-64 and byte count of the pretty `Debug` text of the concatenation of `slices`, streamed
/// in canonical order without assembling it.
pub fn fingerprint_slices(
    host_state_count: usize,
    switch_state_count: usize,
    slices: &[RunResultSlice],
) -> Result<(u64, u64), ExecutionError> {
    let _ = (host_state_count, switch_state_count, slices);
    Err(ExecutionError::InvalidPartition(
        "slice fingerprints are not implemented",
    ))
}

/// Writes the pretty `Debug` text of the concatenation of `slices`.
pub fn write_slices_debug(
    host_state_count: usize,
    switch_state_count: usize,
    slices: &[RunResultSlice],
    out: &mut impl fmt::Write,
) -> Result<(), ExecutionError> {
    let _ = (host_state_count, switch_state_count, slices, out);
    Err(ExecutionError::InvalidPartition(
        "slice rendering is not implemented",
    ))
}

#[allow(dead_code)]
fn unused(
    _: BTreeMap<PayloadId, NodeId>,
    _: &TcpTransitionRecord,
    _: &AqmTransitionRecord,
    _: &MechanismTransitionRecord,
) {
}
