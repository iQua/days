//! Keep a new PFC assignment behind the imported assignments on its lane.

use std::collections::{BTreeMap, HashMap};

use super::{
    ControlWork, FutureWork, PendingControls, PfcActions, PfcIngresses, ValidationError, packet,
    routed_arrival_link,
};
use crate::{
    Event, EventKind, FlowDescriptor, LinkDescriptor, LinkId, NodeId, PacketDescriptor, PacketKind,
    PfcHeader, PfcIngressState, RemoteChannel, SimulationImage, SwitchQueueState,
};

/// A new edge strictly before this deadline could overtake the last
/// imported command. A tie is safe because new origin sequences are larger.
struct Window {
    before_ns: u64,
    /// None while asserted (waiting for a drain). Otherwise the bytes
    /// still needed to reach XOFF after crediting in-flight arrivals.
    missing: Option<u64>,
}

impl Window {
    fn new(
        first_ns: u64,
        last_ns: u64,
        delay_ns: u64,
        asserted: bool,
        xoff: u64,
        occupancy: u64,
    ) -> Option<Self> {
        let before_ns = last_ns.saturating_sub(delay_ns);
        if before_ns <= first_ns {
            return None;
        }
        let missing = if asserted {
            None
        } else {
            Some(xoff.saturating_sub(occupancy))
        };
        Some(Self { before_ns, missing })
    }

    fn arrival(&mut self, time_ns: u64, bytes: u64) {
        let Some(missing) = self.missing else {
            return;
        };
        if time_ns < self.before_ns {
            self.missing = Some(missing.saturating_sub(bytes));
        }
    }

    fn ordered(
        self,
        controlled: &LinkDescriptor,
        controller_free: u64,
        upstream_free: u64,
    ) -> bool {
        let Some(bytes) = self.missing else {
            // Only a service start at the controller can cross XON.
            return self.before_ns <= controller_free;
        };
        if bytes == 0 {
            return false;
        }
        // Allow every bit sent by the upstream port to belong to this
        // priority. Sending the missing bytes as one frame rounds only
        // once. On a validated positive-rate link, an overflow is later
        // than any representable deadline.
        match controlled.arrival_time_ns(upstream_free, bytes) {
            Ok(time_ns) => self.before_ns <= time_ns,
            Err(_) => true,
        }
    }
}

type Key = (NodeId, LinkId, u8);

/// Sparse scratch space for a checkpoint. Only the exceptional case of
/// externally scheduled controls requires the pass over imported events.
trait Timeline {
    fn insert(&mut self, key: Key, window: Window);
    fn empty(&self) -> bool;
    fn get(&mut self, key: Key) -> Option<&mut Window>;
    fn pop(&mut self) -> Option<(Key, Window)>;
    fn complete(&mut self, owner: NodeId, time: u64);
    fn completion(&self, owner: NodeId) -> Option<u64>;
}

#[derive(Default)]
struct Schedule {
    windows: BTreeMap<Key, Window>,
    busy: HashMap<NodeId, u64>,
}

impl Timeline for Schedule {
    fn insert(&mut self, key: Key, window: Window) {
        self.windows.insert(key, window);
    }
    fn empty(&self) -> bool {
        self.windows.is_empty()
    }
    fn get(&mut self, key: Key) -> Option<&mut Window> {
        self.windows.get_mut(&key)
    }
    fn pop(&mut self) -> Option<(Key, Window)> {
        self.windows.pop_first()
    }
    fn complete(&mut self, owner: NodeId, time: u64) {
        self.busy.insert(owner, time);
    }
    fn completion(&self, owner: NodeId) -> Option<u64> {
        self.busy.get(&owner).copied()
    }
}

fn register(
    first: u64,
    controller: NodeId,
    ingress: &PfcIngressState,
    channels: &[RemoteChannel],
    work: &[ControlWork],
    last: &impl Fn(u32, u8) -> Option<u64>,
    schedule: &mut impl Timeline,
) {
    let lane = ingress.control_channel_index;
    let delay = channels[lane as usize].min_delay_ns;
    let mut p = 0;
    while p < 8 {
        if work[lane as usize].active[p] {
            if let Some(time) = last(lane, p as u8) {
                if let Some(window) = Window::new(
                    first,
                    time,
                    delay,
                    ingress.pause_asserted[p],
                    ingress.xoff_threshold_bytes[p],
                    ingress.occupancy_bytes[p],
                ) {
                    schedule.insert((controller, ingress.controlled_link, p as u8), window);
                }
            }
        }
        p += 1;
    }
}

fn observe<'a>(
    item: Event,
    arrival: &impl Fn(Event) -> (&'a FlowDescriptor, &'a PacketDescriptor, Option<LinkId>),
    schedule: &mut impl Timeline,
) {
    if item.kind == EventKind::TxComplete {
        // One transmitter per LP, with exactly one completion if busy.
        schedule.complete(item.target, item.key.time_ns);
    } else if item.kind == EventKind::RemoteArrival {
        let (flow, packet, incoming) = arrival(item);
        if !packet.kind.is_control_frame() {
            if let Some(link) = incoming {
                let priority = flow.packet_priority(packet.kind);
                if let Some(window) = schedule.get((item.target, link, priority)) {
                    window.arrival(item.key.time_ns, packet.size_bytes);
                }
            }
        }
    }
}

fn check<'a>(
    events: &[Event],
    (channels, work): (&[RemoteChannel], &[ControlWork]),
    links: &[LinkDescriptor],
    mut monitors: impl FnMut() -> Option<(NodeId, &'a PfcIngressState)>,
    last: impl Fn(u32, u8) -> Option<u64>,
    arrival: impl Fn(Event) -> (&'a FlowDescriptor, &'a PacketDescriptor, Option<LinkId>),
    schedule: &mut impl Timeline,
) -> Option<Key> {
    let first = events[0].key.time_ns;
    while let Some((controller, ingress)) = monitors() {
        register(first, controller, ingress, channels, work, &last, schedule);
    }
    if schedule.empty() {
        return None;
    }
    let mut i = 0;
    while i < events.len() {
        observe(events[i], &arrival, schedule);
        i += 1;
    }
    while let Some((key, window)) = schedule.pop() {
        let controlled = &links[key.1.0 as usize];
        let down = schedule.completion(key.0).unwrap_or(first);
        let up = schedule.completion(controlled.source).unwrap_or(first);
        if !window.ordered(controlled, down, up) {
            return Some(key);
        }
    }
    None
}

pub(super) fn validate_order(
    image: &SimulationImage,
    ingresses: &PfcIngresses<'_>,
    actions: &PfcActions,
    work: &FutureWork,
) -> Result<(), ValidationError> {
    if actions.is_empty() {
        return Ok(());
    }
    // A switch with several transmitters cannot use one completion time as
    // the bound for every port. At a real cut every frame was sent before
    // the first pending event, so the short case of check_order suffices.
    if image.has_adaptive() {
        let first = image.initial_events[0].key.time_ns;
        if actions.iter().any(|(&(lane, _), action)| {
            let delay = image.channels[lane as usize].min_delay_ns;
            action.last_ns.saturating_sub(delay) > first
        }) {
            return Err(ValidationError::new(
                "an imported adaptive PFC control can be overtaken",
            ));
        }
    }
    let mut monitors = ingresses.iter();
    let failure = check(
        &image.initial_events,
        (&image.channels, &work.pfc_by_channel),
        &image.links,
        || {
            monitors
                .next()
                .map(|(&(controller, _, _), &ingress)| (controller, ingress))
        },
        |lane, p| actions.get(&(lane, p)).map(|a| a.last_ns),
        |item| {
            let packet = packet(image, item.payload).expect("validated arrival");
            let flow = &image.flows[packet.flow.0 as usize];
            (flow, packet, routed_arrival_link(image, item, packet))
        },
        &mut Schedule::default(),
    );
    if let Some((controller, link, priority)) = failure {
        return Err(ValidationError::new(format!(
            "PFC control can be overtaken on link {link:?} priority {priority} from controller {controller:?}"
        )));
    }
    Ok(())
}

/// One slot in the arrival index. A duplicate remains a duplicate even
/// if all the arrivals have the same origin.
#[derive(Clone, Copy, Default)]
pub(super) enum Origin {
    #[default]
    Absent,
    Single(NodeId),
    Repeated,
}

impl Origin {
    pub(super) fn note(&mut self, node: NodeId) {
        *self = match self {
            Self::Absent => Self::Single(node),
            Self::Single(_) | Self::Repeated => Self::Repeated,
        };
    }

    pub(super) fn unique(self) -> Option<NodeId> {
        match self {
            Self::Single(node) => Some(node),
            Self::Absent | Self::Repeated => None,
        }
    }
}

pub(super) enum FrameError {
    Size,
    Priority(u8),
}

pub(super) fn frame(packet: &PacketDescriptor) -> Result<bool, FrameError> {
    let PacketKind::Pfc(header) = packet.kind else {
        return Ok(false);
    };
    if packet.size_bytes != 64 {
        return Err(FrameError::Size);
    }
    if header.priority > 7 {
        return Err(FrameError::Priority(header.priority));
    }
    Ok(true)
}

pub(super) fn history(actions: &PfcActions, lane: u32, priority: u8) -> &[bool] {
    actions
        .get(&(lane, priority))
        .map_or(&[], |p| p.assignments.as_slice())
}

pub(super) enum ImportError {
    Undeclared,
    Disabled(u32),
}

pub(super) trait Actions {
    fn entry(&mut self, lane: u32, priority: u8) -> &mut PendingControls;
}

impl Actions for PfcActions {
    fn entry(&mut self, lane: u32, priority: u8) -> &mut PendingControls {
        self.entry((lane, priority)).or_default()
    }
}

/// RemoteArrival events reach this point in strict key order.
pub(super) fn record<'a>(
    item: Event,
    header: PfcHeader,
    monitor: impl Fn(NodeId, NodeId, LinkId) -> Option<&'a PfcIngressState>,
    actions: &mut impl Actions,
) -> Result<(), ImportError> {
    let Some(ingress) = monitor(item.key.origin_node, item.target, header.controlled_link) else {
        return Err(ImportError::Undeclared);
    };
    let lane = ingress.control_channel_index;
    if ingress.xoff_threshold_bytes[usize::from(header.priority)] == 0 {
        return Err(ImportError::Disabled(lane));
    }
    let pending = actions.entry(lane, header.priority);
    pending.assignments.push(header.pause);
    pending.last_ns = item.key.time_ns;
    Ok(())
}

pub(super) fn mismatch<'a>(
    controller: NodeId,
    queues: &[SwitchQueueState],
    ingress: &PfcIngressState,
    held: impl Fn(usize, NodeId) -> bool,
    history: impl Fn(u32, u8) -> &'a [bool],
) -> Option<usize> {
    let mut priority = 0;
    while priority < 8 {
        if ingress.xoff_threshold_bytes[priority] != 0 {
            let pending = history(ingress.control_channel_index, priority as u8);
            let paused = if pending.is_empty() {
                held(priority, controller)
            } else {
                pending[pending.len() - 1]
            };
            if paused != ingress.pause_asserted[priority]
                && (!paused
                    || queues.len() == 1
                    || crate::adaptive::pause_requests(queues, ingress.controlled_link, priority)
                        == 0)
            {
                return Some(priority);
            }
        }
        priority += 1;
    }
    None
}
