//! PFC and credit share the same bound on frames that can still enter
//! a controlled link. Both directions of every flow contribute.

use std::collections::BTreeMap;

use super::super::{
    ControlWork, CountError, PacketPosition, add_packet_count, packet_route,
    roce_future_data_max_bytes,
};
use crate::{
    FlowDescriptor, FlowGeneratorKind, FlowGeneratorState, FlowId, LinkId, PacketDescriptor,
    PayloadId, PfcIngressState, TcpGenerator,
};

/// Reads from the ordinary transport inventory. A late data packet can
/// still trigger a reply even when the sender has no more fresh work.
pub(in crate::validate) trait Transport {
    fn tcp_limit(&self, generator: &FlowGeneratorState, tcp: TcpGenerator) -> u64;
    fn live_tcp(&self, id: FlowId) -> bool;
    fn can_mark(&self, id: FlowId) -> bool;
    fn resident_roce(&self, id: FlowId) -> bool;
    fn reply_size(&self, flow: &FlowDescriptor) -> u64;
}

pub(in crate::validate) trait Limits {
    fn maximum(&mut self, link: LinkId) -> Option<&mut [u64; 8]>;
}

impl Limits for BTreeMap<LinkId, [u64; 8]> {
    fn maximum(&mut self, link: LinkId) -> Option<&mut [u64; 8]> {
        self.get_mut(&link)
    }
}

fn include(
    limits: &mut impl Limits,
    route: &[LinkId],
    position: PacketPosition,
    priority: u8,
    bytes: u64,
) {
    let class = usize::from(priority);
    // validate_route has already excluded revisiting a physical node.
    let mut hop = 0;
    while hop < route.len() {
        if position.can_cross(hop) {
            if let Some(maximum) = limits.maximum(route[hop]) {
                maximum[class] = maximum[class].max(bytes);
            }
        }
        hop += 1;
    }
}

fn sizes(
    transport: &impl Transport,
    flow: &FlowDescriptor,
    generator: &FlowGeneratorState,
    attempts: u64,
) -> (u64, u64) {
    let executable = attempts != 0;
    let data = match generator.kind {
        FlowGeneratorKind::Tcp(tcp) => {
            // Keep the full MSS for fresh sends, and count outstanding
            // suffixes even after the last fresh byte.
            let fresh = if executable { tcp.mss_bytes } else { 0 };
            if tcp.bytes_in_flight == 0 {
                fresh
            } else {
                fresh.max(transport.tcp_limit(generator, tcp))
            }
        }
        _ if !executable => 0,
        FlowGeneratorKind::Constant(constant) => constant.packet_size_bytes,
        FlowGeneratorKind::Rate(rate) => rate
            .packet_size_bytes
            .min(rate.total_bytes - generator.bytes_emitted),
        FlowGeneratorKind::Dcqcn(dcqcn) => dcqcn
            .rate
            .packet_size_bytes
            .min(dcqcn.rate.total_bytes - generator.bytes_emitted),
        FlowGeneratorKind::Roce(roce) => roce_future_data_max_bytes(roce),
        FlowGeneratorKind::Swift(swift) => swift
            .mtu_bytes
            .min(swift.total_bytes.saturating_sub(swift.snd_una)),
        FlowGeneratorKind::Hpcc(hpcc) => super::super::hpcc_future_data_max_bytes(hpcc),
    };
    let reply = match generator.kind {
        FlowGeneratorKind::Tcp(tcp)
            if executable || tcp.bytes_in_flight != 0 || transport.live_tcp(flow.id) =>
        {
            tcp.ack_size_bytes
        }
        FlowGeneratorKind::Dcqcn(dcqcn) if executable || transport.can_mark(flow.id) => {
            dcqcn.cnp_size_bytes
        }
        FlowGeneratorKind::Roce(roce)
            if executable
                || roce.snd_una < generator.bytes_emitted
                || transport.resident_roce(flow.id) =>
        {
            transport.reply_size(flow)
        }
        FlowGeneratorKind::Swift(swift)
            if executable
                || swift.snd_una < generator.bytes_emitted
                || transport.resident_roce(flow.id) =>
        {
            transport.reply_size(flow)
        }
        FlowGeneratorKind::Hpcc(hpcc)
            if executable
                || hpcc.snd_una < generator.bytes_emitted
                || transport.resident_roce(flow.id) =>
        {
            transport.reply_size(flow)
        }
        _ => 0,
    };
    (data, reply)
}

/// The two iterators cover executable residents and all staged generators.
/// A generator count error propagates in the original table order.
pub(in crate::validate) fn frames<'a, E>(
    limits: &mut impl Limits,
    transport: &impl Transport,
    mut residents: impl FnMut() -> Option<(&'a FlowDescriptor, &'a PacketDescriptor, PacketPosition)>,
    mut sources: impl FnMut() -> Option<Result<(&'a FlowDescriptor, &'a FlowGeneratorState, u64), E>>,
) -> Result<(), E> {
    while let Some((flow, packet, position)) = residents() {
        include(
            limits,
            packet_route(flow, packet.kind),
            position,
            flow.packet_priority(packet.kind),
            packet.size_bytes,
        );
    }
    while let Some(source) = sources() {
        match source {
            Err(error) => return Err(error),
            Ok((flow, generator, attempts)) => {
                let (data, reply) = sizes(transport, flow, generator, attempts);
                if data != 0 {
                    include(
                        limits,
                        &flow.route,
                        PacketPosition::default(),
                        flow.priority,
                        data,
                    );
                }
                if reply != 0 {
                    include(
                        limits,
                        &flow.reverse_route,
                        PacketPosition::default(),
                        flow.feedback_priority,
                        reply,
                    );
                }
            }
        }
    }
    Ok(())
}

/// The ordinary route index provides the two lists in dense flow order.
/// Consume the same flow together in both directions for checked addition.
fn entering(data: &[usize], feedback: &[usize], i: usize, j: usize) -> Option<(usize, bool, bool)> {
    if i == data.len() {
        if j == feedback.len() {
            return None;
        }
        return Some((feedback[j], false, true));
    }
    if j == feedback.len() {
        return Some((data[i], true, false));
    }
    let a = data[i];
    let b = feedback[j];
    Some((a.min(b), a <= b, b <= a))
}

/// A resident contributes only before the controlled hop. The route
/// inventory has already established membership in this direction.
pub(in crate::validate) fn crossing(route: &[LinkId], controlled: LinkId) -> usize {
    let mut hop = 0;
    while route[hop] != controlled {
        hop += 1;
    }
    hop
}

/// Generic feedback can still be relevant when typed replies are disabled.
fn relevant(ingress: &PfcIngressState, priority: u8, data_priority: u8) -> bool {
    ingress.xoff_threshold_bytes[usize::from(priority)] != 0
        || ingress.xoff_threshold_bytes[usize::from(data_priority)] != 0
}

fn reachable<'a>(
    ingress: &PfcIngressState,
    active: &mut [bool; 8],
    flow: &FlowDescriptor,
    data: bool,
    total: u64,
    mut group: impl FnMut() -> Option<&'a PacketDescriptor>,
    position: &impl Fn(PayloadId) -> PacketPosition,
) -> u64 {
    let (route, priority) = if data {
        (&flow.route, flow.priority)
    } else {
        (&flow.reverse_route, flow.feedback_priority)
    };
    if !relevant(ingress, priority, flow.priority) {
        return 0;
    }
    let hop = crossing(route, ingress.controlled_link);
    let mut generated = total;
    let mut count = 0;
    while let Some(packet) = group() {
        if packet.kind.is_data() != data {
            continue;
        }
        // Per-direction totals include every resident, even past this hop.
        generated -= 1;
        let class = usize::from(flow.packet_priority(packet.kind));
        if ingress.xoff_threshold_bytes[class] != 0 && position(packet.id).can_cross(hop) {
            active[class] = true;
            count += 1;
        }
    }
    if ingress.xoff_threshold_bytes[usize::from(priority)] != 0 && generated != 0 {
        active[usize::from(priority)] = true;
        count + generated
    } else {
        count
    }
}

fn contribution<'a, R: FnMut() -> Option<&'a PacketDescriptor>>(
    ingress: &PfcIngressState,
    active: &mut [bool; 8],
    entry: (&FlowDescriptor, u64, u64),
    directions: (bool, bool),
    group: &impl Fn(FlowId) -> R,
    position: &impl Fn(PayloadId) -> PacketPosition,
) -> Result<u64, CountError> {
    let (flow, data, feedback) = entry;
    let mut monitored = 0;
    if directions.0 {
        monitored = reachable(ingress, active, flow, true, data, group(flow.id), position);
    }
    if directions.1 {
        let replies = reachable(
            ingress,
            active,
            flow,
            false,
            feedback,
            group(flow.id),
            position,
        );
        add_packet_count(&mut monitored, replies)?;
    }
    monitored.checked_mul(2).ok_or(CountError::Frames)
}

/// Count each resident in its actual class, including generic feedback
/// on the reverse route in the data class. New replies use the configured
/// feedback class. A carried assertion can release without a new arrival.
pub(in crate::validate) fn work<'a, R: FnMut() -> Option<&'a PacketDescriptor>>(
    ingress: &PfcIngressState,
    owner: &mut u64,
    lane: &mut ControlWork,
    selected: (&[usize], &[usize]),
    flow: impl Fn(usize) -> (&'a FlowDescriptor, u64, u64),
    group: impl Fn(FlowId) -> R,
    position: impl Fn(PayloadId) -> PacketPosition,
) -> Result<(), CountError> {
    let (data, feedback) = selected;
    let mut frames = 0;
    let mut i = 0;
    let mut j = 0;
    while let Some((index, forward, reverse)) = entering(data, feedback, i, j) {
        let extra = contribution(
            ingress,
            &mut lane.active,
            flow(index),
            (forward, reverse),
            &group,
            &position,
        )?;
        add_packet_count(&mut frames, extra)?;
        if forward {
            i += 1;
        }
        if reverse {
            j += 1;
        }
    }
    assertions(ingress, &mut lane.active, &mut frames)?;
    add_packet_count(owner, frames)?;
    add_packet_count(&mut lane.frames, frames)
}

fn assertions(
    ingress: &PfcIngressState,
    active: &mut [bool; 8],
    frames: &mut u64,
) -> Result<(), CountError> {
    let mut priority = 0;
    while priority < 8 {
        if ingress.xoff_threshold_bytes[priority] != 0 && ingress.pause_asserted[priority] {
            active[priority] = true;
            add_packet_count(frames, 1)?;
        }
        priority += 1;
    }
    Ok(())
}
