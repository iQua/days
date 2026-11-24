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
///
/// Every state slot is filled exactly once; residents are unioned (equal duplicates allowed, as
/// across LPs) and a ledger seed is added only where no resident of its id exists; observed
/// packets OR their ECN bits; every keyed plane is in key order.
pub fn concatenate(
    host_state_count: usize,
    switch_state_count: usize,
    slices: Vec<RunResultSlice>,
) -> Result<RunResult, ExecutionError> {
    let summary = check(host_state_count, switch_state_count, &slices)?;
    let mut host_states = (0..host_state_count).map(|_| None).collect::<Vec<_>>();
    let mut switch_states = (0..switch_state_count).map(|_| None).collect::<Vec<_>>();
    let mut resident_packets = BTreeMap::new();
    let mut ledger = BTreeMap::new();
    let mut observed_packets = BTreeMap::<PayloadId, PacketDescriptor>::new();
    let (mut departures, mut arrivals, mut pending_events) = (Vec::new(), Vec::new(), Vec::new());
    let mut diagnostics = slices
        .first()
        .and_then(|slice| slice.diagnostics.as_ref())
        .map(|_| DiagnosticPlanes::default());
    for slice in slices {
        for (slot, state) in slice.host_states {
            host_states[slot] = Some(state);
        }
        for (slot, state) in slice.switch_states {
            switch_states[slot] = Some(state);
        }
        for packet in slice.resident_packets {
            resident_packets.insert(packet.id, packet);
        }
        for packet in slice.tcp_segment_ledger {
            ledger.insert(packet.id, packet);
        }
        for packet in slice.observed_packets {
            observed_packets
                .entry(packet.id)
                .and_modify(|existing| existing.ecn_marked |= packet.ecn_marked)
                .or_insert(packet);
        }
        departures.extend(slice.departures);
        arrivals.extend(slice.arrivals);
        pending_events.extend(slice.pending_events);
        if let (Some(total), Some(planes)) = (diagnostics.as_mut(), slice.diagnostics) {
            total.tcp_transitions.extend(planes.tcp_transitions);
            total.aqm_transitions.extend(planes.aqm_transitions);
            total
                .mechanism_transitions
                .extend(planes.mechanism_transitions);
        }
    }
    for (id, packet) in ledger {
        resident_packets.entry(id).or_insert(packet);
    }
    pending_events.sort_unstable_by_key(|event| event.key);
    departures.sort_unstable_by_key(|(key, _)| *key);
    arrivals.sort_unstable_by_key(|(key, _)| *key);
    if let Some(planes) = diagnostics.as_mut() {
        planes
            .tcp_transitions
            .sort_unstable_by_key(|record| record.key);
        planes
            .aqm_transitions
            .sort_unstable_by_key(|record| record.key);
        planes
            .mechanism_transitions
            .sort_unstable_by_key(MechanismTransitionRecord::canonical_order_key);
    }
    Ok(RunResult {
        host_states: host_states.into_iter().flatten().collect(),
        switch_states: switch_states.into_iter().flatten().collect(),
        summary,
        resident_packets: resident_packets.into_values().collect(),
        observed_packets: observed_packets.into_values().collect(),
        departures: departures
            .into_iter()
            .map(|(_, departure)| departure)
            .collect(),
        arrivals: arrivals.into_iter().map(|(_, arrival)| arrival).collect(),
        diagnostics,
        pending_events,
    })
}

/// Checks that `slices` concatenate: ascending partitions, every state slot filled exactly once,
/// duplicate residents and observations equal (observations up to ECN), and the observation mode
/// the same everywhere. Returns the summed summary.
fn check(
    host_state_count: usize,
    switch_state_count: usize,
    slices: &[RunResultSlice],
) -> Result<RunSummary, ExecutionError> {
    let bad = ExecutionError::InvalidPartition;
    if slices
        .windows(2)
        .any(|pair| pair[0].partition >= pair[1].partition)
    {
        return Err(bad("slices ascend by partition"));
    }
    let mut hosts = vec![false; host_state_count];
    let mut switches = vec![false; switch_state_count];
    for slice in slices {
        for (slot, _) in &slice.host_states {
            if std::mem::replace(hosts.get_mut(*slot).ok_or(bad("unknown host slot"))?, true) {
                return Err(bad("a host state slot is filled twice"));
            }
        }
        for (slot, _) in &slice.switch_states {
            if std::mem::replace(
                switches.get_mut(*slot).ok_or(bad("unknown switch slot"))?,
                true,
            ) {
                return Err(bad("a switch state slot is filled twice"));
            }
        }
    }
    if hosts.contains(&false) || switches.contains(&false) {
        return Err(bad("a state slot has no owner"));
    }
    let full = slices
        .first()
        .is_some_and(|slice| slice.diagnostics.is_some());
    if slices
        .iter()
        .any(|slice| slice.diagnostics.is_some() != full)
    {
        return Err(bad("slices disagree on the observation mode"));
    }
    let mut residents = BTreeMap::new();
    let mut ledger = BTreeMap::new();
    let mut observed = BTreeMap::new();
    let mut summary = RunSummary::default();
    for slice in slices {
        for packet in &slice.resident_packets {
            if residents
                .insert(packet.id, *packet)
                .is_some_and(|existing| existing != *packet)
            {
                return Err(ExecutionError::DuplicatePayload(packet.id));
            }
        }
        for packet in &slice.tcp_segment_ledger {
            if ledger
                .insert(packet.id, *packet)
                .is_some_and(|existing| existing != *packet)
            {
                return Err(ExecutionError::DuplicatePayload(packet.id));
            }
        }
        for packet in &slice.observed_packets {
            let unmarked = PacketDescriptor {
                ecn_marked: false,
                ..*packet
            };
            if observed
                .insert(packet.id, unmarked)
                .is_some_and(|existing| existing != unmarked)
            {
                return Err(ExecutionError::DuplicatePayload(packet.id));
            }
        }
        add_summary(&mut summary, slice.summary)?;
    }
    Ok(summary)
}

fn add_summary(total: &mut RunSummary, part: RunSummary) -> Result<(), ExecutionError> {
    let overflow = ExecutionError::CounterOverflow(NodeId(0));
    for (total, part) in [
        (&mut total.sourced_packets, part.sourced_packets),
        (&mut total.sourced_bytes, part.sourced_bytes),
        (&mut total.departed_packets, part.departed_packets),
        (&mut total.departed_bytes, part.departed_bytes),
        (&mut total.admitted_packets, part.admitted_packets),
        (&mut total.admitted_bytes, part.admitted_bytes),
        (&mut total.received_packets, part.received_packets),
        (&mut total.received_bytes, part.received_bytes),
        (&mut total.dropped_packets, part.dropped_packets),
        (&mut total.dropped_bytes, part.dropped_bytes),
        (&mut total.feedback_packets, part.feedback_packets),
        (&mut total.feedback_bytes, part.feedback_bytes),
    ] {
        *total = total.checked_add(part).ok_or(overflow)?;
    }
    Ok(())
}

/// FNV-1a-64 and byte count of the pretty `Debug` text of the concatenation of `slices`, streamed
/// in canonical order without assembling it.
pub fn fingerprint_slices(
    host_state_count: usize,
    switch_state_count: usize,
    slices: &[RunResultSlice],
) -> Result<(u64, u64), ExecutionError> {
    let mut writer = FnvWriter::new();
    write_slices_debug(host_state_count, switch_state_count, slices, &mut writer)?;
    Ok(writer.finish())
}

/// Writes the pretty `Debug` text of the concatenation of `slices`.
pub fn write_slices_debug(
    host_state_count: usize,
    switch_state_count: usize,
    slices: &[RunResultSlice],
    out: &mut impl fmt::Write,
) -> Result<(), ExecutionError> {
    let summary = check(host_state_count, switch_state_count, slices)?;
    write!(out, "{:#?}", Sliced { slices, summary })
        .map_err(|_| ExecutionError::InvalidPartition("rendering a slice failed"))
}

/// FNV-1a-64 and the byte count of the text written to it: the CLI's complete-state fingerprint.
pub(crate) struct FnvWriter {
    hash: u64,
    bytes: u64,
}

impl FnvWriter {
    pub(crate) fn new() -> Self {
        Self {
            hash: 0xcbf2_9ce4_8422_2325,
            bytes: 0,
        }
    }

    pub(crate) fn finish(self) -> (u64, u64) {
        (self.hash, self.bytes)
    }
}

impl fmt::Write for FnvWriter {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.bytes += text.len() as u64;
        self.hash = text.bytes().fold(self.hash, |hash, byte| {
            (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3)
        });
        Ok(())
    }
}

/// The k-way merge of sorted lists by `key`: equal keys come out in list order.
fn merged<T, K: Ord + Copy>(lists: Vec<&[T]>, key: impl Fn(&T) -> K) -> impl Iterator<Item = &T> {
    let mut cursors = vec![0_usize; lists.len()];
    std::iter::from_fn(move || {
        let (list, _) = lists
            .iter()
            .enumerate()
            .filter_map(|(list, items)| items.get(cursors[list]).map(|item| (list, key(item))))
            .min_by_key(|(list, key)| (*key, *list))?;
        let item = &lists[list][cursors[list]];
        cursors[list] += 1;
        Some(item)
    })
}

/// A list rendered from an iterator, as `Vec`'s `Debug` renders its elements.
struct DebugList<F>(F);

impl<I: Iterator, F: Fn() -> I> fmt::Debug for DebugList<F>
where
    I::Item: fmt::Debug,
{
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_list().entries((self.0)()).finish()
    }
}

/// The concatenation of `slices`, rendered field by field as `RunResult`'s derived `Debug`.
struct Sliced<'a> {
    slices: &'a [RunResultSlice],
    summary: RunSummary,
}

impl Sliced<'_> {
    fn lists<T>(&self, list: impl Fn(&RunResultSlice) -> &[T]) -> Vec<&[T]> {
        self.slices.iter().map(list).collect()
    }

    /// The resident packets of the concatenation: the union of the residents, then each ledger
    /// seed whose id no resident holds, ascending by id.
    fn residents(&self) -> impl Iterator<Item = &PacketDescriptor> {
        // The residents' lists come before the ledgers', so of equal ids the merge yields a
        // resident first: the packet the assembly keeps.
        let mut lists = self.lists(|slice| &slice.resident_packets);
        lists.extend(self.lists(|slice| &slice.tcp_segment_ledger));
        let mut last = None;
        merged(lists, |packet: &PacketDescriptor| packet.id).filter(move |packet| {
            let fresh = last != Some(packet.id);
            last = Some(packet.id);
            fresh
        })
    }

    fn observed(&self) -> impl Iterator<Item = PacketDescriptor> + '_ {
        let mut items = merged(self.lists(|slice| &slice.observed_packets), |packet| {
            packet.id
        })
        .copied()
        .peekable();
        std::iter::from_fn(move || {
            let mut packet = items.next()?;
            while let Some(next) = items.next_if(|next| next.id == packet.id) {
                packet.ecn_marked |= next.ecn_marked;
            }
            Some(packet)
        })
    }
}

impl fmt::Debug for Sliced<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let full = self
            .slices
            .first()
            .is_some_and(|slice| slice.diagnostics.is_some());
        formatter
            .debug_struct("RunResult")
            .field(
                "host_states",
                &DebugList(|| {
                    merged(self.lists(|slice| &slice.host_states), |entry| entry.0)
                        .map(|entry| &entry.1)
                }),
            )
            .field(
                "switch_states",
                &DebugList(|| {
                    merged(self.lists(|slice| &slice.switch_states), |entry| entry.0)
                        .map(|entry| &entry.1)
                }),
            )
            .field("summary", &self.summary)
            .field("resident_packets", &DebugList(|| self.residents()))
            .field("observed_packets", &DebugList(|| self.observed()))
            .field(
                "departures",
                &DebugList(|| {
                    merged(self.lists(|slice| &slice.departures), |entry| entry.0)
                        .map(|entry| &entry.1)
                }),
            )
            .field(
                "arrivals",
                &DebugList(|| {
                    merged(self.lists(|slice| &slice.arrivals), |entry| entry.0)
                        .map(|entry| &entry.1)
                }),
            )
            .field("diagnostics", &SlicedDiagnostics { sliced: self, full })
            .field(
                "pending_events",
                &DebugList(|| merged(self.lists(|slice| &slice.pending_events), |event| event.key)),
            )
            .finish()
    }
}

/// `Option<DiagnosticPlanes>` of the concatenation, rendered as its derived `Debug`.
struct SlicedDiagnostics<'a, 'b> {
    sliced: &'b Sliced<'a>,
    full: bool,
}

impl fmt::Debug for SlicedDiagnostics<'_, '_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        if !self.full {
            return formatter.write_str("None");
        }
        formatter
            .debug_tuple("Some")
            .field(&SlicedPlanes(self.sliced))
            .finish()
    }
}

struct SlicedPlanes<'a, 'b>(&'b Sliced<'a>);

fn planes(slice: &RunResultSlice) -> &DiagnosticPlanes {
    slice
        .diagnostics
        .as_ref()
        .expect("full observation has planes")
}

impl fmt::Debug for SlicedPlanes<'_, '_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let slices = self.0.slices;
        let tcp = || {
            merged(
                slices
                    .iter()
                    .map(|slice| &planes(slice).tcp_transitions[..])
                    .collect(),
                |record: &TcpTransitionRecord| record.key,
            )
        };
        let aqm = || {
            merged(
                slices
                    .iter()
                    .map(|slice| &planes(slice).aqm_transitions[..])
                    .collect(),
                |record: &AqmTransitionRecord| record.key,
            )
        };
        let mechanism = || {
            merged(
                slices
                    .iter()
                    .map(|slice| &planes(slice).mechanism_transitions[..])
                    .collect(),
                MechanismTransitionRecord::canonical_order_key,
            )
        };
        formatter
            .debug_struct("DiagnosticPlanes")
            .field("tcp_transitions", &DebugList(tcp))
            .field("aqm_transitions", &DebugList(aqm))
            .field("mechanism_transitions", &DebugList(mechanism))
            .finish()
    }
}
