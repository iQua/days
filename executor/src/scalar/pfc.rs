//! Control reception at a host or switch egress.

use super::*;
use crate::{PfcControlAction, PfcControlTransitionRecord, PfcHeader};

pub(super) mod park;
pub(super) mod resume;
pub(super) mod threshold;

#[cfg(test)]
mod tests;

/// The addressed class, the other classes' service gates, and the local service state.
/// The ordered controller snapshot is also the input half of the control record.
pub(super) struct Port {
    pub queue_id: u64,
    pub controllers: Vec<NodeId>,
    pub paused: [bool; 8],
    pub in_service: Option<PayloadId>,
    pub ready: bool,
    pub cursor: u64,
}

/// The record names the exact set edit to commit. An emission error does not
/// undo that edit, the pending flag or consumption of the control descriptor.
pub(super) struct Step {
    pub record: PfcControlTransitionRecord,
    pub terminal: PayloadId,
    pub ready: bool,
    pub cursor: u64,
    pub reads: usize,
    pub emission: Result<(), ExecutionError>,
}

impl Port {
    pub(super) fn receive(
        self,
        parent: Event,
        header: PfcHeader,
        waiting: Waiting<'_>,
        class: impl Fn(PayloadId) -> Result<usize, ExecutionError>,
        children: &mut Vec<Event>,
    ) -> Result<Step, ExecutionError> {
        let change = apply(self.controllers, self.paused, self.queue_id, parent, header);
        let (first, reads) = if change.released && self.in_service.is_none() && !self.ready {
            waiting.first(parent.target, &change.paused, class)?
        } else {
            (None, 0)
        };
        let mut cursor = self.cursor;
        let (ready, emission) = match first {
            Some((_, payload)) => (
                true,
                ChildEmission {
                    target: parent.target,
                    kind: EventKind::TxReady,
                    payload,
                    time_ns: parent.key.time_ns,
                }
                .emit(parent.target, &mut cursor, parent, children),
            ),
            None => (self.ready, Ok(())),
        };
        Ok(Step {
            record: change.record,
            terminal: parent.payload,
            ready,
            cursor,
            reads,
            emission,
        })
    }
}

struct Change {
    record: PfcControlTransitionRecord,
    paused: [bool; 8],
    released: bool,
}

/// Assign one controller bit. Only a nonempty-to-empty transition can wake an egress.
fn apply(
    controllers: Vec<NodeId>,
    mut paused: [bool; 8],
    queue_id: u64,
    parent: Event,
    header: PfcHeader,
) -> Change {
    let controller = parent.key.origin_node;
    let after = assign(&controllers, controller, header.pause);
    let released = !controllers.is_empty() && after.is_empty();
    paused[usize::from(header.priority)] = !after.is_empty();
    let record = PfcControlTransitionRecord {
        key: parent.key,
        node: parent.target,
        queue_id,
        controlled_link: header.controlled_link,
        controller,
        priority: header.priority,
        action: if header.pause {
            PfcControlAction::Pause
        } else {
            PfcControlAction::Resume
        },
        before_controllers: controllers,
        after_controllers: after,
    };
    Change {
        record,
        paused,
        released,
    }
}

/// Apply the record's one edit to persistent storage. A switch builds
/// its FIFO index on a PAUSE, including a duplicate PAUSE.
pub(super) fn commit(
    controllers: &mut BTreeSet<NodeId>,
    record: &PfcControlTransitionRecord,
) -> bool {
    let pause = match record.action {
        PfcControlAction::Pause => {
            controllers.insert(record.controller);
            true
        }
        PfcControlAction::Resume => {
            controllers.remove(&record.controller);
            false
        }
    };
    debug_assert!(controllers.iter().eq(&record.after_controllers));
    pause
}

/// Copy the sorted prefix and suffix once, replacing the controller's slot.
/// Reserve exactly the length of the new row, including empty RESUMEs.
fn assign(before: &[NodeId], controller: NodeId, pause: bool) -> Vec<NodeId> {
    let mut split = 0;
    while split < before.len() && before[split].0 < controller.0 {
        split += 1;
    }
    let present = split < before.len() && before[split].0 == controller.0;
    let mut after = Vec::with_capacity(before.len() - usize::from(present) + usize::from(pause));
    let mut i = 0;
    while i < split {
        after.push(before[i]);
        i += 1;
    }
    if pause {
        after.push(controller);
    }
    i += usize::from(present);
    while i < before.len() {
        after.push(before[i]);
        i += 1;
    }
    after
}

/// Borrow both pieces of a ring without making its storage contiguous.
#[derive(Clone, Copy)]
struct Keys<'a>(&'a [u64], &'a [u64]);

/// The queue stays in physical order for every discipline. Only an indexed
/// FIFO can answer from its per-class enqueue keys without reading packets.
pub(super) struct Waiting<'a> {
    payloads: (&'a [PayloadId], &'a [PayloadId]),
    order: Option<[Keys<'a>; 8]>,
}

impl<'a> Waiting<'a> {
    #[inline]
    pub(super) fn new(
        queue: &'a crate::SwitchQueueState,
        order: Option<&'a PfcClassOrder>,
    ) -> Self {
        Self {
            payloads: queue.queue.as_slices(),
            order: order.map(|index| {
                std::array::from_fn(|p| {
                    let (left, right) = index.classes[p].as_slices();
                    Keys(left, right)
                })
            }),
        }
    }

    pub(super) fn first(
        self,
        node: NodeId,
        paused: &[bool; 8],
        class: impl Fn(PayloadId) -> Result<usize, ExecutionError>,
    ) -> Result<(Option<(usize, PayloadId)>, usize), ExecutionError> {
        let (left, right) = self.payloads;
        let len = left.len() + right.len();
        if len == 0 {
            return Ok((None, 0));
        }
        let mut p = 0;
        while p < 8 && !paused[p] {
            p += 1;
        }
        if p == 8 {
            return Ok((Some((0, at(left, right, 0))), 0));
        }
        if let Some(lanes) = self.order {
            return match first_position(lanes, paused) {
                None => Ok((None, 0)),
                Some(i) if i < len => Ok((Some((i, at(left, right, i))), 0)),
                Some(_) => Err(ExecutionError::InvalidSchedulerState(node)),
            };
        }
        scan(left, right, paused, class)
    }
}

/// Static priority and WFQ insert by rank. DRR and WRR defer the actual
/// choice to TxReady. The ready token always names the first physical waiter.
#[inline(always)]
pub(super) fn scan(
    left: &[PayloadId],
    right: &[PayloadId],
    paused: &[bool; 8],
    class: impl Fn(PayloadId) -> Result<usize, ExecutionError>,
) -> Result<(Option<(usize, PayloadId)>, usize), ExecutionError> {
    let first = scan_slice(left, 0, paused, &class)?;
    if first.0.is_some() {
        return Ok(first);
    }
    scan_slice(right, left.len(), paused, &class)
}

// Resolve the ring split once per slice. The position and read count are
// relative to the whole queue, including any skipped prefix.
fn scan_slice(
    part: &[PayloadId],
    base: usize,
    paused: &[bool; 8],
    class: &impl Fn(PayloadId) -> Result<usize, ExecutionError>,
) -> Result<(Option<(usize, PayloadId)>, usize), ExecutionError> {
    let mut i = 0;
    while i < part.len() {
        let payload = part[i];
        if !paused[class(payload)?] {
            let pos = base + i;
            return Ok((Some((pos, payload)), pos + 1));
        }
        i += 1;
    }
    Ok((None, base + part.len()))
}

fn at<T: Copy>(left: &[T], right: &[T], i: usize) -> T {
    if i < left.len() {
        left[i]
    } else {
        right[i - left.len()]
    }
}

impl Keys<'_> {
    fn minimum(self, best: Option<u64>) -> Option<u64> {
        if self.0.is_empty() && self.1.is_empty() {
            return best;
        }
        let front = at(self.0, self.1, 0);
        match best {
            Some(key) if key < front => Some(key),
            _ => Some(front),
        }
    }

    /// Lower bound in a strictly increasing class, including a wrapped deque.
    fn rank(self, key: u64) -> usize {
        let mut lo = 0;
        let mut hi = self.0.len() + self.1.len();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if at(self.0, self.1, mid) < key {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        lo
    }
}

fn lane(lanes: [Keys<'_>; 8], p: usize) -> Keys<'_> {
    lanes[p]
}

/// Count every key preceding the minimum unpaused front, including keys of paused classes.
fn first_position(lanes: [Keys<'_>; 8], paused: &[bool; 8]) -> Option<usize> {
    let mut best = None;
    let mut p = 0;
    while p < 8 {
        if !paused[p] {
            best = lane(lanes, p).minimum(best);
        }
        p += 1;
    }
    if let Some(key) = best {
        let mut position = 0;
        let mut i = 0;
        while i < 8 {
            position += lane(lanes, i).rank(key);
            i += 1;
        }
        Some(position)
    } else {
        None
    }
}

/// A sender can restart or complete before its class receives a RESUME.
pub(super) enum Response {
    Ack(crate::RoceAckHeader),
    Nack(crate::RoceAckHeader),
    Timeout,
}

impl Response {
    /// Install the settled sender, release its parked slot if necessary and
    /// report the same post-state. Only hosts with link flow control track
    /// positions. A stale reply can leave a pair parked.
    #[inline(always)]
    pub(super) fn finish(
        self,
        event: Event,
        data_class: u8,
        tracked: Option<usize>,
        generator: &mut crate::FlowGeneratorState,
        sender: &crate::RoceGenerator,
        before: Option<crate::RoceSenderView>,
    ) -> (Option<usize>, Option<crate::MechanismTransitionRecord>) {
        settle_roce_sender(generator, sender, generator.next_emission.status);
        generator.kind = FlowGeneratorKind::Roce(*sender);
        let remove = if !sender.pacer_armed
            && !matches!(generator.next_emission.status, GeneratorStatus::Stopped)
            && sender.next_psn < sender.pacer.total_bytes
            && sender.snd_una < sender.pacer.total_bytes
        {
            None
        } else {
            tracked
        };
        let record = before.map(|before| {
            let (kind, input) = match self {
                Self::Ack(header) => (crate::RoceSenderKind::Ack, Some(header)),
                Self::Nack(header) => (crate::RoceSenderKind::Nack, Some(header)),
                Self::Timeout => (crate::RoceSenderKind::Timeout, None),
            };
            roce_sender_record(
                event.key,
                event.target,
                generator.flow,
                kind,
                None,
                data_class,
                sender,
                None,
                input,
                None,
                before,
                crate::roce::RoceSenderView::of(generator, sender),
            )
        });
        (remove, record)
    }
}
