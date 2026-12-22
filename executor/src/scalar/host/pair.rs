//! The pacing tick of a queue pair, for every transport that has one.
//!
//! `tick` is the transport's own step on its sender. The host's part is the same for all of them:
//! it lends the sender, sends its timers, queues the packet that it sends, and stores it.

use super::*;

/// The transports, as the constant `PAIR` of the functions below.
pub(super) const GO_BACK_N: u8 = 0;
pub(super) const SELECTIVE: u8 = 1;
pub(super) const HPCC: u8 = 2;
pub(super) const SWIFT: u8 = 3;

/// What a tick asks of its host.
struct Tick {
    tick_ns: Option<u64>,
    timer_ns: Option<u64>,
    data: Option<PacketDescriptor>,
}

const PARKED: Tick = Tick {
    tick_ns: None,
    timer_ns: None,
    data: None,
};

/// What a tick reads of the run.
#[derive(Clone, Copy)]
struct Context<'a> {
    network: &'a crate::SimulationImage,
    /// Whether the run keeps trace rows.
    full: bool,
    node: NodeId,
    node_count: u64,
    parent: Event,
    flow: FlowId,
    /// The sender's place among the host's generators.
    position: usize,
}

impl Context<'_> {
    fn unexpected(self) -> ExecutionError {
        ExecutionError::UnexpectedGeneratorEmission {
            node: self.node,
            flow: self.flow,
            payload: self.parent.payload,
        }
    }
}

impl TransitionState<'_> {
    /// A queue pair's pacing tick: one tick of credit at the controller's current rate. The packet
    /// at the send cursor, a first transmission or a retransmission, is sent when the credit
    /// covers it. The pacer is armed again one interval later while packets remain, or parks.
    #[inline(always)]
    pub(super) fn host_pair_timer<const PAIR: u8, const HPCC: bool, const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: PacketDescriptor,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let mut rows = RoceRows {
            controller: None,
            sender: None,
        };
        let data = self.pair_tick::<PAIR, HPCC>(node, parent, packet, &mut rows, children)?;
        if self.observation_mode == ObservationMode::Full {
            let transitions = &mut self.mechanism_transitions;
            pfc::host::publish(true, rows.controller, rows.sender, transitions);
        }
        let Some(data) = data else {
            return Ok(());
        };
        let now = parent.key.time_ns;
        self.insert_packet(data, Some(now))?;
        if SPRAY {
            self.spray_commit_injection(data.flow, data.id, now)?;
        }
        record::sourced(self, node.id, data)
    }

    /// The part of the tick in the sender's host. Returns the packet it sends.
    #[inline(always)]
    fn pair_tick<const PAIR: u8, const HPCC: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: PacketDescriptor,
        rows: &mut RoceRows,
        children: &mut Vec<Event>,
    ) -> Result<Option<PacketDescriptor>, ExecutionError> {
        let network = self.image;
        // Records are kept only under full observation, so only then are they built: a summary
        // run of a queue pair pays for neither the views nor the data-class lookup.
        let full = self.observation_mode == ObservationMode::Full;
        let (position, state) = match self.flow_source_mut(node, packet.flow) {
            Ok(Some(source)) => source,
            Ok(None) => {
                return Err(ExecutionError::UnexpectedGeneratorEmission {
                    node: node.id,
                    flow: packet.flow,
                    payload: parent.payload,
                });
            }
            Err(error) => return Err(error),
        };
        let context = Context {
            network,
            full,
            node: node.id,
            node_count: u64::try_from(network.nodes.len()).unwrap_or(u64::MAX),
            parent,
            flow: packet.flow,
            position,
        };
        let step = tick::<PAIR, HPCC>(
            context,
            state.generator,
            state.next_payload_seq,
            state.sourced_packets,
            state.pfc,
            state.selective,
            rows,
        )?;
        let port = state.port;
        qp::timers(
            node.id,
            parent,
            parent.payload,
            step.tick_ns,
            step.timer_ns,
            port.next_origin_seq,
            children,
        )?;
        if let Some(data) = &step.data {
            depart(port, node.id, parent, data, true, None, children)?;
        }
        Ok(step.data)
    }
}

/// The transport's own step.
#[inline(always)]
fn tick<const PAIR: u8, const HPCC: bool>(
    context: Context<'_>,
    generator: &mut crate::FlowGeneratorState,
    next: &mut u64,
    sourced: &mut u64,
    link: &mut Option<Box<crate::HostPfcState>>,
    selective: &mut Option<Box<crate::HostSelectiveRoceState>>,
    rows: &mut RoceRows,
) -> Result<Tick, ExecutionError> {
    if PAIR == GO_BACK_N {
        go_back_n::<HPCC>(context, generator, next, sourced, link, rows)
    } else if PAIR == SELECTIVE {
        selective_repeat(context, generator, next, sourced, link, selective, rows)
    } else if PAIR == SWIFT {
        swift(context, generator, next, sourced, link, rows)
    } else {
        hpcc(context, generator, next, sourced, link)
    }
}

#[inline(always)]
fn go_back_n<const HPCC: bool>(
    context: Context<'_>,
    generator: &mut crate::FlowGeneratorState,
    next: &mut u64,
    sourced: &mut u64,
    link: &mut Option<Box<crate::HostPfcState>>,
    rows: &mut RoceRows,
) -> Result<Tick, ExecutionError> {
    let Context {
        network,
        full,
        node,
        node_count,
        parent,
        flow,
        position,
    } = context;
    pfc::host::armed(parent, flow, generator)?;
    let FlowGeneratorKind::Roce(mut roce) = generator.kind else {
        return Err(context.unexpected());
    };
    let before = pfc::host::snapshot(full, generator, &roce);
    let controller = pfc::host::activate(parent, flow, full, &mut roce);
    let class = || image_flow_priority(network, flow);
    let blocked = link_gate::<HPCC>(link, position, generator, &roce, class)?;
    if let Some(step) = blocked {
        if full {
            rows.controller = controller;
            rows.sender = step.record(parent, generator, &roce, before);
        }
        return Ok(PARKED);
    }
    let step = qp::pace(
        generator,
        &mut roce,
        next,
        sourced,
        node,
        node_count,
        parent,
        flow,
        network.stop_time_ns,
        || image_flow_priority(network, flow),
    )?;
    if let Some(before) = before {
        rows.controller = controller;
        rows.sender = Some(
            step.record(parent, node, flow, generator, &roce, before, || {
                image_flow_priority(network, flow)
            })?,
        );
    }
    let now = parent.key.time_ns;
    Ok(Tick {
        tick_ns: step.tick_ns,
        timer_ns: step.timer_ns,
        data: step.emission.map(|emission| qp::data(flow, now, emission)),
    })
}

#[inline(always)]
fn selective_repeat(
    context: Context<'_>,
    generator: &mut crate::FlowGeneratorState,
    next: &mut u64,
    sourced: &mut u64,
    link: &mut Option<Box<crate::HostPfcState>>,
    selective: &mut Option<Box<crate::HostSelectiveRoceState>>,
    rows: &mut RoceRows,
) -> Result<Tick, ExecutionError> {
    let Context {
        network,
        full,
        node,
        node_count,
        parent,
        flow,
        position,
    } = context;
    pfc::host::armed(parent, flow, generator)?;
    let FlowGeneratorKind::Roce(mut roce) = generator.kind else {
        return Err(context.unexpected());
    };
    let Some(sel) = selective::find_sender_mut(selective, flow) else {
        return Err(context.unexpected());
    };
    let before = selective::snapshot(full, generator, &roce, sel);
    roce.pacer_armed = false;
    let frozen = crate::roce_selective::is_complete(&roce, sel) || sel.exhausted;
    let controller = pfc::host::phase_one(parent, flow, full, frozen, &mut roce.controller);
    let step = selective::tick(
        generator, &mut roce, sel, next, sourced, link, network, node, node_count, parent, flow,
        position, before,
    )?;
    keep(&mut rows.controller, controller);
    keep(&mut rows.sender, step.record);
    let now = parent.key.time_ns;
    Ok(Tick {
        tick_ns: step.tick_ns,
        timer_ns: step.timer_ns,
        data: step.emission.map(|emission| qp::data(flow, now, emission)),
    })
}

#[inline(always)]
fn hpcc(
    context: Context<'_>,
    generator: &mut crate::FlowGeneratorState,
    next: &mut u64,
    sourced: &mut u64,
    link: &mut Option<Box<crate::HostPfcState>>,
) -> Result<Tick, ExecutionError> {
    let Context {
        network,
        node,
        node_count,
        parent,
        flow,
        position,
        ..
    } = context;
    let now = parent.key.time_ns;
    let FlowGeneratorKind::Hpcc(mut sender) = generator.kind else {
        return Err(context.unexpected());
    };
    if !sender.pacer_armed
        || sender.pacing_timer_payload != parent.payload
        || generator.next_emission.departure_time_ns != now
    {
        return Err(context.unexpected());
    }
    sender.pacer_armed = false;
    if super::hpcc::gate_tick(position, network, flow, generator, &sender, link)? {
        return Ok(PARKED);
    }
    let step = super::hpcc::pace(
        generator,
        &mut sender,
        next,
        sourced,
        node,
        node_count,
        parent,
        flow,
        network.stop_time_ns,
    )?;
    let data = match step.emission {
        Some((emission, wire_bytes)) => {
            Some(super::hpcc::data_packet(flow, now, emission, wire_bytes)?)
        }
        None => None,
    };
    Ok(Tick {
        tick_ns: step.tick_ns,
        timer_ns: step.timer_ns,
        data,
    })
}

#[inline(always)]
fn swift(
    context: Context<'_>,
    generator: &mut crate::FlowGeneratorState,
    next: &mut u64,
    sourced: &mut u64,
    link: &mut Option<Box<crate::HostPfcState>>,
    rows: &mut RoceRows,
) -> Result<Tick, ExecutionError> {
    let Context {
        network,
        full,
        node,
        node_count,
        parent,
        flow,
        ..
    } = context;
    let FlowGeneratorKind::Swift(mut sender) = generator.kind else {
        return Err(context.unexpected());
    };
    if !sender.pacer_armed
        || sender.pacing_timer_payload != parent.payload
        || generator.next_emission.departure_time_ns != parent.key.time_ns
    {
        return Err(context.unexpected());
    }
    let link_blocked = super::swift::link_blocked(network, flow, &sender, link)?;
    let step = super::swift::pace(
        node,
        node_count,
        parent,
        flow,
        network.stop_time_ns,
        full,
        link_blocked,
        generator,
        &mut sender,
        next,
        sourced,
    )?;
    keep(&mut rows.sender, step.record);
    Ok(Tick {
        tick_ns: step.pace_timer_ns,
        timer_ns: step.rto_timer_ns,
        data: step.data,
    })
}
