//! Admission of a directed credit pool. The caller enumerates the image's
//! physical tables. A pool spans every downstream queue fed by its link.

use super::{CountError, PacketPosition, PhysicalLocation, ValidationError, add_packet_count, pfc};
use crate::{
    CREDIT_RETURN_FRAME_BYTES, CreditEgressState, CreditIngressState, CreditReturnHeader,
    DropMarkPolicy, EventKind, FlowDescriptor, LinkDescriptor, LinkId, NodeId, PacketDescriptor,
    RemoteChannel, SwitchQueueState, TimeError,
};

/// The first queue of a switch with PFC, which an image with credits cannot have.
pub(super) fn pausing(queues: &[SwitchQueueState]) -> Option<usize> {
    let mut queue = 0;
    while queue < queues.len() {
        if queues[queue].pfc_state().is_some() {
            return Some(queue);
        }
        queue += 1;
    }
    None
}

/// The host control slot is shared by both protocols, but a credited
/// image cannot carry an outstanding pause assignment in any class.
pub(super) fn exclusive<T>(
    credit: Option<CreditEgressState>,
    controllers: &[T; 8],
    empty: impl Fn(&T) -> bool,
) -> bool {
    if credit.is_none() {
        return false;
    }
    let mut class = 0;
    while class < 8 {
        if !empty(&controllers[class]) {
            return false;
        }
        class += 1;
    }
    true
}

/// Called before link validation. A missing descriptor or a zero
/// quantum cannot justify parking an otherwise idle host.
pub(super) fn ready(
    credit: CreditEgressState,
    head: Option<crate::PayloadId>,
    size: impl FnOnce(crate::PayloadId) -> Option<u64>,
) -> bool {
    let Some(id) = head else {
        return false;
    };
    let Some(bytes) = size(id) else {
        return true;
    };
    credit.unit_bytes == 0 || credit.available_credits >= credit.packet_units(bytes)
}

pub(super) fn blocked(credit: CreditEgressState, sender: &crate::RoceGenerator) -> bool {
    credit.available_credits
        < credit.packet_units(crate::roce::packet_size(sender, sender.next_psn))
}

pub(super) fn valid(egress: CreditEgressState) -> bool {
    egress.initial_credits > 0
        && egress.unit_bytes > 0
        && egress.available_credits <= egress.initial_credits
}

pub(super) enum LaneError {
    Unknown,
    Own,
    Target,
    Duplicate,
    Zero,
    Missing(NodeId),
    Inconsistent(CreditEgressState),
    Threshold(u64),
    Channel,
    Shared,
    Reverse(LinkId),
    Endpoints(NodeId),
    Physical(LinkId),
    Delay(TimeError),
    Minimum(u64, u64),
}

/// Claim exactly one return lane for the monitor. A lane's delay is
/// determined by its physical reverse link and the return frame size.
pub(super) fn lane<'a>(
    (owner, ingress): (NodeId, &CreditIngressState),
    channels: &[RemoteChannel],
    link: impl Fn(LinkId) -> Option<&'a LinkDescriptor>,
    site: impl Fn(NodeId) -> PhysicalLocation,
    upstream: impl Fn(NodeId, LinkId) -> Option<CreditEgressState>,
    remember: &mut impl FnMut(LinkId, NodeId) -> bool,
    claim: &mut impl FnMut(usize) -> bool,
) -> Result<(&'a LinkDescriptor, CreditEgressState), LaneError> {
    let Some(controlled) = link(ingress.controlled_link) else {
        return Err(LaneError::Unknown);
    };
    if controlled.source == owner {
        return Err(LaneError::Own);
    }
    if site(controlled.target) != site(owner) {
        return Err(LaneError::Target);
    }
    if !remember(controlled.id, owner) {
        return Err(LaneError::Duplicate);
    }
    if ingress.unit_bytes == 0 || ingress.coalesce_units == 0 {
        return Err(LaneError::Zero);
    }
    let source = controlled.source;
    let Some(egress) = upstream(source, controlled.id) else {
        return Err(LaneError::Missing(source));
    };
    if !valid(egress) || egress.unit_bytes != ingress.unit_bytes {
        return Err(LaneError::Inconsistent(egress));
    }
    if ingress.coalesce_units > egress.initial_credits {
        return Err(LaneError::Threshold(egress.initial_credits));
    }
    let i = ingress.control_channel_index as usize;
    if i >= channels.len() {
        return Err(LaneError::Channel);
    }
    if !claim(i) {
        return Err(LaneError::Shared);
    }
    let channel = &channels[i];
    let Some(reverse) = link(channel.link) else {
        return Err(LaneError::Reverse(channel.link));
    };
    if channel.event_kind != EventKind::RemoteArrival
        || channel.source != owner
        || channel.target != source
    {
        return Err(LaneError::Endpoints(source));
    }
    if site(reverse.source) != site(owner) || site(reverse.target) != site(source) {
        return Err(LaneError::Physical(reverse.id));
    }
    let delay = match reverse.delay_ns(CREDIT_RETURN_FRAME_BYTES) {
        Ok(delay) => delay,
        Err(error) => return Err(LaneError::Delay(error)),
    };
    if channel.min_delay_ns != delay {
        return Err(LaneError::Minimum(channel.min_delay_ns, delay));
    }
    Ok((controlled, egress))
}

pub(super) enum OccupancyError {
    Overflow,
    Mismatch(u64),
    Pending,
    Empty,
}

/// Waiters are in physical queue order, excluding the in-service slot.
/// Each packet is rounded independently, even on a partial final unit.
pub(super) fn occupancy(
    ingress: &CreditIngressState,
    mut next: impl FnMut() -> Option<(Option<LinkId>, u64)>,
) -> Result<(), OccupancyError> {
    let mut units = 0_u64;
    while let Some((incoming, size)) = next() {
        if let Some(link) = incoming {
            if link == ingress.controlled_link {
                units = units
                    .checked_add(ingress.packet_units(size))
                    .ok_or(OccupancyError::Overflow)?;
            }
        }
    }
    if ingress.occupancy_units != units {
        return Err(OccupancyError::Mismatch(units));
    }
    if ingress.pending_return_units >= ingress.coalesce_units {
        return Err(OccupancyError::Pending);
    }
    if units == 0 && ingress.pending_return_units != 0 {
        return Err(OccupancyError::Empty);
    }
    Ok(())
}

pub(super) struct Reservation {
    pub packets: u128,
    pub bytes: u128,
}

impl Reservation {
    pub(super) fn include(&mut self, egress: CreditEgressState) {
        let grant = u128::from(egress.initial_credits);
        self.packets = self.packets.saturating_add(grant);
        self.bytes = self
            .bytes
            .saturating_add(grant * u128::from(egress.unit_bytes));
    }

    pub(super) fn fits(&self, policy: &DropMarkPolicy, capacity: u64) -> bool {
        match policy {
            DropMarkPolicy::TailDrop => {
                // The queue always tracks its byte depth, even with no packet limit.
                (capacity == 0 || self.packets <= u128::from(capacity))
                    && self.bytes <= u128::from(u64::MAX)
            }
            DropMarkPolicy::EcnRamp(ramp) => self.bytes <= u128::from(ramp.capacity_bytes),
        }
    }

    /// The queue does not fit the reservation.
    pub(super) fn report(
        &self,
        owner: NodeId,
        index: usize,
        queue: &SwitchQueueState,
    ) -> ValidationError {
        ValidationError::new(match queue.drop_mark {
            DropMarkPolicy::TailDrop if self.bytes > u128::from(u64::MAX) => format!(
                "switch node {owner:?} queue {index} credited TailDrop byte reservation exceeds u64::MAX ({} bytes)",
                self.bytes
            ),
            DropMarkPolicy::TailDrop => format!(
                "switch node {owner:?} queue {index} capacity {} packets is below sum of credited input pools ({} units); credited switch queues must be lossless",
                queue.queue_capacity_packets, self.packets
            ),
            DropMarkPolicy::EcnRamp(policy) => format!(
                "switch node {owner:?} queue {index} ECN byte capacity {} is below sum of credited input pools ({} bytes); credited switch queues must be lossless",
                policy.capacity_bytes, self.bytes
            ),
        })
    }
}

pub(super) fn uncovered(
    route: &[LinkId],
    source: impl Fn(LinkId) -> NodeId,
    credited: impl Fn(LinkId) -> bool,
    monitored: impl Fn(NodeId) -> bool,
    declared: impl Fn(LinkId, NodeId) -> bool,
) -> Option<(LinkId, NodeId)> {
    let mut i = 1;
    while i < route.len() {
        let link = route[i - 1];
        let queue = source(route[i]);
        if (credited(link) || monitored(queue)) && !declared(link, queue) {
            return Some((link, queue));
        }
        i += 1;
    }
    None
}

pub(super) fn shortfall(egress: CreditEgressState, max_bytes: u64) -> Option<u64> {
    let units = egress.packet_units(max_bytes);
    if egress.initial_credits < units {
        Some(units)
    } else {
        None
    }
}

pub(super) enum FrameError {
    Size,
    Empty,
}

pub(super) fn frame(size: u64, header: CreditReturnHeader) -> Result<(), FrameError> {
    if size != CREDIT_RETURN_FRAME_BYTES {
        return Err(FrameError::Size);
    }
    if header.credits == 0 {
        return Err(FrameError::Empty);
    }
    Ok(())
}

/// Each imported control message contributes to the grant *and* to
/// the budget for wakeups on its particular lane.
pub(super) fn returned(
    origin: NodeId,
    target: NodeId,
    header: CreditReturnHeader,
    lane: impl Fn(NodeId, NodeId, LinkId) -> Option<u32>,
    units: &mut u128,
    count: &mut impl FnMut(u32),
) -> bool {
    let Some(index) = lane(origin, target, header.controlled_link) else {
        return false;
    };
    *units += u128::from(header.credits);
    count(index);
    true
}

pub(super) fn sent(egress: CreditEgressState, size: u64, units: &mut u128) {
    *units += u128::from(egress.packet_units(size));
}

/// All trackers for the same input link contribute to a single balance.
pub(super) fn downstream(ingress: &CreditIngressState, total: &mut u128) -> Result<(), ()> {
    let held = total
        .checked_add(u128::from(ingress.occupancy_units))
        .ok_or(())?;
    *total = held
        .checked_add(u128::from(ingress.pending_return_units))
        .ok_or(())?;
    Ok(())
}

pub(super) enum BalanceError {
    Overflow,
    Mismatch(u128),
}

pub(super) fn conservation(
    egress: CreditEgressState,
    forward: u128,
    occupied_and_pending: u128,
    returning: u128,
) -> Result<(), BalanceError> {
    let total = u128::from(egress.available_credits)
        .checked_add(forward)
        .ok_or(BalanceError::Overflow)?
        .checked_add(occupied_and_pending)
        .ok_or(BalanceError::Overflow)?
        .checked_add(returning)
        .ok_or(BalanceError::Overflow)?;
    if total != u128::from(egress.initial_credits) {
        return Err(BalanceError::Mismatch(total));
    }
    Ok(())
}

/// One return per packet that can still cross this hop, and at most
/// one extra for a batch imported in a checkpoint.
pub(super) fn work<'a, R: FnMut() -> Option<&'a PacketDescriptor>>(
    ingress: &CreditIngressState,
    selected: (&[usize], &[usize]),
    flow: impl Fn(usize) -> (&'a FlowDescriptor, u64, u64),
    group: impl Fn(crate::FlowId) -> R,
    position: impl Fn(crate::PayloadId) -> PacketPosition,
) -> Result<u64, CountError> {
    let mut frames = 0;
    direction(
        ingress.controlled_link,
        selected.0,
        true,
        &flow,
        &group,
        &position,
        &mut frames,
    )?;
    direction(
        ingress.controlled_link,
        selected.1,
        false,
        &flow,
        &group,
        &position,
        &mut frames,
    )?;
    if ingress.pending_return_units != 0 {
        add_packet_count(&mut frames, 1)?;
    }
    Ok(frames)
}

fn direction<'a, R: FnMut() -> Option<&'a PacketDescriptor>>(
    link: LinkId,
    selected: &[usize],
    data: bool,
    flow: &impl Fn(usize) -> (&'a FlowDescriptor, u64, u64),
    group: &impl Fn(crate::FlowId) -> R,
    position: &impl Fn(crate::PayloadId) -> PacketPosition,
    frames: &mut u64,
) -> Result<(), CountError> {
    let mut i = 0;
    while i < selected.len() {
        let (entry, packets, replies) = flow(selected[i]);
        let (route, mut remaining) = if data {
            (&entry.route, packets)
        } else {
            (&entry.reverse_route, replies)
        };
        let hop = pfc::forecast::crossing(route, link);
        let mut resident = group(entry.id);
        while let Some(packet) = resident() {
            if packet.kind.is_data() == data && !position(packet.id).can_cross(hop) {
                remaining -= 1;
            }
        }
        add_packet_count(frames, remaining)?;
        i += 1;
    }
    Ok(())
}

pub(super) fn host_events(
    owner: NodeId,
    channels: &[RemoteChannel],
    transmissions: u128,
    imported: impl Fn(u32) -> u64,
) -> u128 {
    let mut count = transmissions;
    let mut i = 0;
    while i < channels.len() {
        if channels[i].target.0 == owner.0 {
            count += u128::from(imported(i as u32));
        }
        i += 1;
    }
    count
}

impl LaneError {
    pub(super) fn report(
        self,
        owner: NodeId,
        queue: usize,
        ingress: &CreditIngressState,
    ) -> super::ValidationError {
        let link = ingress.controlled_link;
        let channel = ingress.control_channel_index;
        super::ValidationError::new(match self {
            Self::Unknown => format!(
                "switch node {owner:?} queue {queue} credit ingress references unknown controlled link {link:?}"
            ),
            Self::Own => format!(
                "switch node {owner:?} queue {queue} credit ingress controls its own link {link:?}"
            ),
            Self::Target => format!(
                "switch node {owner:?} queue {queue} credit ingress controls link {link:?}, which terminates at a different physical switch"
            ),
            Self::Duplicate => format!(
                "duplicate credit ingress tracker at {owner:?} for controlled link {link:?}"
            ),
            Self::Zero => format!(
                "switch node {owner:?} queue {queue} credit ingress for link {link:?} requires positive unit_bytes and coalesce_units"
            ),
            Self::Missing(source) => format!(
                "credited link {link:?} upstream LP {source:?} must own egress credit state for that link"
            ),
            Self::Inconsistent(state) => format!(
                "credited link {link:?} upstream credit state {state:?} is inconsistent with downstream ingress unit_bytes {}",
                ingress.unit_bytes
            ),
            Self::Threshold(grant) => format!(
                "switch node {owner:?} queue {queue} credit coalesce_units {} exceeds initial_credits {grant} for link {link:?}",
                ingress.coalesce_units
            ),
            Self::Channel => format!(
                "switch node {owner:?} queue {queue} credit ingress references unknown control channel {channel}"
            ),
            Self::Shared => format!(
                "credit control channel {channel} is referenced by more than one ingress tracker"
            ),
            Self::Reverse(id) => {
                format!("credit control channel {channel} references unknown reverse link {id:?}")
            }
            Self::Endpoints(source) => format!(
                "credit control channel {channel} must be RemoteArrival from downstream LP {owner:?} to controlled-link owner {source:?}"
            ),
            Self::Physical(id) => format!(
                "credit control channel {channel} reverse link {id:?} does not connect downstream and upstream physical endpoints"
            ),
            Self::Delay(error) => format!(
                "credit control channel {channel} {CREDIT_RETURN_FRAME_BYTES}-byte delay overflows: {error}"
            ),
            Self::Minimum(minimum, delay) => format!(
                "credit control channel {channel} min_delay_ns {minimum} must equal exact {CREDIT_RETURN_FRAME_BYTES}-byte reverse-link delay {delay}"
            ),
        })
    }
}

impl OccupancyError {
    pub(super) fn report(
        self,
        owner: NodeId,
        queue: usize,
        ingress: &CreditIngressState,
    ) -> super::ValidationError {
        let link = ingress.controlled_link;
        let owed = ingress.pending_return_units;
        super::ValidationError::new(match self {
            Self::Overflow => {
                format!("switch node {owner:?} queue {queue} credit occupancy overflows")
            }
            Self::Mismatch(derived) => format!(
                "switch node {owner:?} queue {queue} credit occupancy {} does not equal derived waiting units {derived} for link {link:?}",
                ingress.occupancy_units
            ),
            Self::Pending => format!(
                "switch node {owner:?} queue {queue} credit pending_return_units {owed} must be below coalesce_units {} for link {link:?}",
                ingress.coalesce_units
            ),
            Self::Empty => format!(
                "switch node {owner:?} queue {queue} holds {owed} unreturned credit units for empty link {link:?}"
            ),
        })
    }
}
