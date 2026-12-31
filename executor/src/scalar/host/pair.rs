//! The tick and the frame of a RoCE sender, for every transport.
//!
//! At a tick the turn of a sender has come, and it waits at the card of its host, see [`card`]. When
//! the card chooses it, it builds one frame and decides when its next turn is. The transports differ
//! only in their own steps: `qp` for Go-back-N, `selective`, `hpcc` and `swift`.

use super::*;

/// What a step reads of the run.
#[derive(Clone, Copy)]
struct Context {
    /// Whether the run keeps trace rows.
    full: bool,
    node: NodeId,
    node_count: u64,
    stop_time_ns: u64,
    parent: Event,
    flow: FlowId,
    /// The class of the flow, read only for trace rows.
    class: u8,
}

impl Context {
    fn unexpected(self) -> ExecutionError {
        ExecutionError::UnexpectedGeneratorEmission {
            node: self.node,
            flow: self.flow,
            payload: self.parent.payload,
        }
    }
}

/// A frame, and the timers that its sender sets.
struct Frame {
    data: PacketDescriptor,
    /// When the sender's timeout ends, if the frame starts it.
    timer_ns: Option<u64>,
    /// The pending timeout that `timer_ns` replaces.
    superseded_ns: Option<u64>,
    /// The sender's next tick, if it leaves the card with its turn still to come.
    tick_ns: Option<u64>,
}

impl TransitionState<'_> {
    /// A sender's tick: its turn has come and it waits at the card, or it gets another tick because
    /// its rate has changed, or it rests because it has nothing to send.
    // Out of line: it must not grow the shared `dispatch` that every event of every image runs
    // through.
    #[inline(never)]
    pub(in crate::scalar) fn host_pair_tick(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        flow: FlowId,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let mut rows = RoceRows {
            controller: None,
            sender: None,
        };
        let context = self.pair_context(node, parent, flow)?;
        let (position, state) = match self.flow_source_mut(node, flow) {
            Ok(Some(source)) => source,
            Ok(None) => return Err(context.unexpected()),
            Err(error) => return Err(error),
        };
        let ends = (state.selective, state.swift_receivers);
        let timers = tick(context, state.generator, ends, &mut rows)?;
        if card::waits(state.generator) {
            card::seat(node.id, state.pfc, context.class, position, true)?;
        }
        let cursor = state.port.next_origin_seq;
        qp::timers(
            node.id,
            parent,
            parent.payload,
            timers.tick_ns,
            timers.timer_ns,
            cursor,
            children,
        )?;
        self.supersede(node.id, parent.payload, timers.superseded_ns);
        self.publish_rows(rows);
        self.ask_card(node, parent, children)
    }

    /// The card has chosen the sender at `place`. It builds its next frame, with the rate as it is
    /// stored. Then its controller is brought up to the present, and it stays at the card if its next
    /// turn comes before this transmission ends. The frame becomes the head of the host's queue.
    // Out of line: hosts without RoCE senders pay one branch for it.
    #[inline(never)]
    pub(super) fn host_frame<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        place: usize,
        class: usize,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let mut rows = RoceRows {
            controller: None,
            sender: None,
        };
        let data = self.build_frame(node, parent, place, class, &mut rows, children)?;
        self.publish_rows(rows);
        let now = parent.key.time_ns;
        self.insert_packet(data, Some(now))?;
        if SPRAY {
            self.spray_commit_injection(data.flow, data.id, now)?;
        }
        record::sourced(self, node.id, data)
    }

    /// The frame in its host's own state.
    #[inline(always)]
    fn build_frame(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        place: usize,
        class: usize,
        rows: &mut RoceRows,
        children: &mut Vec<Event>,
    ) -> Result<PacketDescriptor, ExecutionError> {
        let network = self.image;
        let full = self.observation_mode == ObservationMode::Full;
        let slot = self.local_state_slot(node)?;
        let Some((state, _)) = self.hosts.entry_mut(slot) else {
            return Err(invalid_slot(node));
        };
        let link = image_link(network, state.egress_link)?;
        let generator = &mut state.generators[place];
        let class = class as u8;
        let context = Context {
            full,
            node: node.id,
            node_count: u64::try_from(network.nodes.len()).unwrap_or(u64::MAX),
            stop_time_ns: network.stop_time_ns,
            parent,
            flow: generator.flow,
            class,
        };
        let token = card::token(generator);
        let frame = frame(
            context,
            generator,
            (&mut state.roce_selective, &mut state.swift_receivers),
            &mut state.next_payload_seq,
            &mut state.sourced_packets,
            link,
            rows,
        )?;
        if !card::waits(generator) {
            card::seat(node.id, &mut state.pfc, class, place, false)?;
        }
        card::served(&mut state.pfc, place);
        state.queue.push_front(frame.data.id);
        if let Some(token) = token {
            let cursor = &mut state.next_origin_seq;
            qp::timers(
                node.id,
                parent,
                token,
                frame.tick_ns,
                frame.timer_ns,
                cursor,
                children,
            )?;
            self.supersede(node.id, token, frame.superseded_ns);
        }
        Ok(frame.data)
    }

    #[inline(always)]
    fn pair_context(
        &self,
        node: NodeDescriptor,
        parent: Event,
        flow: FlowId,
    ) -> Result<Context, ExecutionError> {
        let network = self.image;
        Ok(Context {
            full: self.observation_mode == ObservationMode::Full,
            node: node.id,
            node_count: u64::try_from(network.nodes.len()).unwrap_or(u64::MAX),
            stop_time_ns: network.stop_time_ns,
            parent,
            flow,
            class: image_flow_priority(network, flow)?,
        })
    }

    #[inline(always)]
    pub(super) fn publish_rows(&mut self, rows: RoceRows) {
        pfc::host::publish(
            self.observation_mode == ObservationMode::Full,
            rows.controller,
            rows.sender,
            &mut self.mechanism_transitions,
        );
    }
}

/// When a frame of `bytes` that starts now has left the card.
#[inline(always)]
pub(super) fn end_ns(
    link: &crate::LinkDescriptor,
    now: u64,
    bytes: u64,
) -> Result<u64, ExecutionError> {
    link.arrival_time_ns(now, bytes)?
        .checked_sub(link.propagation_ns)
        .ok_or(ExecutionError::Time(TimeError::ArrivalOverflow))
}

/// Whether the event is the tick that the sender has set.
#[inline(always)]
fn expected(
    context: Context,
    generator: &crate::FlowGeneratorState,
    armed: bool,
    token: PayloadId,
) -> Result<(), ExecutionError> {
    if armed
        && token == context.parent.payload
        && generator.next_emission.departure_time_ns == context.parent.key.time_ns
    {
        Ok(())
    } else {
        Err(context.unexpected())
    }
}

/// The state of the transports that a host keeps beside its generators.
type Ends<'a> = (
    &'a mut Option<Box<crate::HostSelectiveRoceState>>,
    &'a mut Option<Box<crate::SwiftHostReceivers>>,
);

/// The transport's own step at a tick. Returns the next tick, if the turn has not come yet, and the
/// timeout of a Falcon sender.
#[inline(always)]
fn tick(
    context: Context,
    generator: &mut crate::FlowGeneratorState,
    (selective, swift_receivers): Ends<'_>,
    rows: &mut RoceRows,
) -> Result<qp::Timers, ExecutionError> {
    let now = context.parent.key.time_ns;
    let stop = context.stop_time_ns;
    let tick_ns = match generator.kind {
        FlowGeneratorKind::Roce(mut sender) => {
            expected(
                context,
                generator,
                sender.pacer_armed,
                sender.pacing_timer_payload,
            )?;
            match selective::find_sender_mut(selective, context.flow) {
                Some((pair, control)) => {
                    selective_tick(context, generator, &mut sender, pair, control, rows)
                }
                None => go_back_n_tick(context, generator, &mut sender, rows),
            }?
        }
        FlowGeneratorKind::Hpcc(mut sender) => {
            expected(
                context,
                generator,
                sender.pacer_armed,
                sender.pacing_timer_payload,
            )?;
            card::release(&mut generator.next_emission, &mut sender.pacer_armed);
            hpcc::settle(generator, &mut sender, now, now, stop)?
        }
        FlowGeneratorKind::Swift(mut sender) => {
            expected(
                context,
                generator,
                sender.pacer_armed,
                sender.pacing_timer_payload,
            )?;
            let before = sender;
            card::release(&mut generator.next_emission, &mut sender.pacer_armed);
            let tick = swift::settle(generator, &mut sender, now, stop)?;
            if context.full {
                rows.sender = Some(swift::sender_row(
                    context.parent.key,
                    context.node,
                    context.flow,
                    crate::SwiftTransitionKind::Tick,
                    &before,
                    &sender,
                    None,
                ));
            }
            tick
        }
        FlowGeneratorKind::Falcon(sender) => {
            expected(
                context,
                generator,
                sender.pacer_armed,
                sender.pacing_timer_payload,
            )?;
            return match falcon::tick(generator, sender, swift_receivers, now, stop) {
                Some(timers) => timers,
                None => Err(context.unexpected()),
            };
        }
        _ => return Err(context.unexpected()),
    };
    Ok(qp::Timers {
        superseded_ns: None,
        timer_ns: None,
        tick_ns,
    })
}

#[inline(always)]
fn go_back_n_tick(
    context: Context,
    generator: &mut crate::FlowGeneratorState,
    sender: &mut crate::RoceGenerator,
    rows: &mut RoceRows,
) -> Result<Option<u64>, ExecutionError> {
    let Context {
        full, parent, flow, ..
    } = context;
    let before = pfc::host::snapshot(full, generator, sender);
    card::release(&mut generator.next_emission, &mut sender.pacer_armed);
    let complete = sender.snd_una >= sender.pacer.total_bytes;
    let controller = &mut sender.controller;
    rows.controller = pfc::host::phase_one(parent, flow, full, complete, controller);
    let tick = qp::settle(generator, sender, parent.key.time_ns, context.stop_time_ns)?;
    rows.sender = roce_sender_record(
        parent.key,
        context.node,
        flow,
        crate::RoceSenderKind::Tick,
        context.class,
        sender,
        None,
        None,
        None,
        before,
        generator,
    );
    Ok(tick)
}

#[inline(always)]
fn selective_tick(
    context: Context,
    generator: &mut crate::FlowGeneratorState,
    sender: &mut crate::RoceGenerator,
    pair: &crate::RoceSelectiveSenderState,
    control: Option<&mut crate::nscc::NsccSender>,
    rows: &mut RoceRows,
) -> Result<Option<u64>, ExecutionError> {
    let Context {
        full, parent, flow, ..
    } = context;
    let before = selective::snapshot(full, generator, sender, pair);
    card::release(&mut generator.next_emission, &mut sender.pacer_armed);
    let frozen = crate::roce_selective::is_complete(sender, pair) || pair.exhausted;
    let controller = &mut sender.controller;
    rows.controller = pfc::host::phase_one(parent, flow, full, frozen, controller);
    let tick = selective::settle(
        generator,
        sender,
        pair,
        control,
        parent.key.time_ns,
        context.stop_time_ns,
    )?;
    if let Some(before) = before {
        rows.sender = Some(selective::sender_record(
            parent.key,
            context.node,
            flow,
            crate::roce_selective::RoceSelectiveSenderKind::Tick,
            context.class,
            sender,
            pair,
            None,
            None,
            None,
            None,
            None,
            before,
            crate::roce_selective::RoceSelectiveSenderView::of(generator, sender, pair),
        ));
    }
    Ok(tick)
}

/// The transport's own step when the card has chosen the sender: build the frame, then bring the
/// controller up to the present, then decide what comes next.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn frame(
    context: Context,
    generator: &mut crate::FlowGeneratorState,
    (selective, swift_receivers): Ends<'_>,
    next: &mut u64,
    sourced: &mut u64,
    link: &crate::LinkDescriptor,
    rows: &mut RoceRows,
) -> Result<Frame, ExecutionError> {
    let Context {
        full,
        node,
        node_count: count,
        stop_time_ns: stop,
        parent,
        flow,
        ..
    } = context;
    let now = parent.key.time_ns;
    match generator.kind {
        FlowGeneratorKind::Roce(mut sender) => match selective::find_sender_mut(selective, flow) {
            Some((pair, control)) => selective_frame(
                context,
                generator,
                &mut sender,
                pair,
                control,
                next,
                sourced,
                link,
                rows,
            ),
            None => go_back_n_frame(context, generator, &mut sender, next, sourced, link, rows),
        },
        FlowGeneratorKind::Hpcc(mut sender) => {
            let ((emission, wire_bytes), timer_ns) = hpcc::emit(
                generator,
                &mut sender,
                next,
                sourced,
                node,
                count,
                now,
                flow,
            )?;
            let data = hpcc::data_packet(flow, now, emission, wire_bytes)?;
            card::release(&mut generator.next_emission, &mut sender.pacer_armed);
            let end = end_ns(link, now, data.size_bytes)?;
            let tick_ns = hpcc::settle(generator, &mut sender, now, end, stop)?;
            Ok(Frame {
                data,
                timer_ns,
                superseded_ns: None,
                tick_ns,
            })
        }
        FlowGeneratorKind::Swift(mut sender) => {
            let before = sender;
            let (data, timer_ns) = swift::frame(
                generator,
                &mut sender,
                next,
                sourced,
                node,
                count,
                parent,
                flow,
            )?;
            card::release(&mut generator.next_emission, &mut sender.pacer_armed);
            let end = end_ns(link, now, data.size_bytes)?;
            let tick_ns = swift::settle(generator, &mut sender, end, stop)?;
            if full {
                rows.sender = Some(swift::sender_row(
                    parent.key,
                    node,
                    flow,
                    crate::SwiftTransitionKind::Frame,
                    &before,
                    &sender,
                    Some(data.id),
                ));
            }
            Ok(Frame {
                data,
                timer_ns,
                superseded_ns: None,
                tick_ns,
            })
        }
        FlowGeneratorKind::Falcon(sender) => {
            let source = (node, count, parent);
            let (data, timers) = falcon::frame(
                generator,
                sender,
                swift_receivers,
                next,
                sourced,
                source,
                link,
                stop,
            )?;
            Ok(Frame {
                data,
                timer_ns: timers.timer_ns,
                superseded_ns: timers.superseded_ns,
                tick_ns: timers.tick_ns,
            })
        }
        _ => Err(context.unexpected()),
    }
}

#[inline(always)]
fn go_back_n_frame(
    context: Context,
    generator: &mut crate::FlowGeneratorState,
    sender: &mut crate::RoceGenerator,
    next: &mut u64,
    sourced: &mut u64,
    link: &crate::LinkDescriptor,
    rows: &mut RoceRows,
) -> Result<Frame, ExecutionError> {
    let Context {
        full,
        node,
        node_count,
        parent,
        flow,
        ..
    } = context;
    let now = parent.key.time_ns;
    let before = pfc::host::snapshot(full, generator, sender);
    let (emission, timer_ns) = qp::emit(
        generator, sender, next, sourced, node, node_count, now, flow,
    )?;
    card::release(&mut generator.next_emission, &mut sender.pacer_armed);
    let controller = &mut sender.controller;
    rows.controller = pfc::host::phase_one(parent, flow, full, false, controller);
    let end = end_ns(link, now, emission.bytes)?;
    let tick_ns = qp::settle(generator, sender, end, context.stop_time_ns)?;
    rows.sender = roce_sender_record(
        parent.key,
        node,
        flow,
        crate::RoceSenderKind::Frame,
        context.class,
        sender,
        Some(end),
        None,
        Some(emission),
        before,
        generator,
    );
    Ok(Frame {
        data: qp::data(flow, now, emission),
        timer_ns,
        superseded_ns: None,
        tick_ns,
    })
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn selective_frame(
    context: Context,
    generator: &mut crate::FlowGeneratorState,
    sender: &mut crate::RoceGenerator,
    pair: &mut crate::RoceSelectiveSenderState,
    control: Option<&mut crate::nscc::NsccSender>,
    next: &mut u64,
    sourced: &mut u64,
    link: &crate::LinkDescriptor,
    rows: &mut RoceRows,
) -> Result<Frame, ExecutionError> {
    let Context {
        full,
        node,
        node_count,
        parent,
        flow,
        ..
    } = context;
    let now = parent.key.time_ns;
    let before = selective::snapshot(full, generator, sender, pair);
    let (emission, timer_ns) = selective::emit(
        generator, sender, pair, next, sourced, node, node_count, now, flow,
    )?;
    card::release(&mut generator.next_emission, &mut sender.pacer_armed);
    let controller = &mut sender.controller;
    rows.controller = pfc::host::phase_one(parent, flow, full, false, controller);
    let end = end_ns(link, now, emission.bytes)?;
    let control = selective::framed(control, sender.pacer.mtu_bytes, &emission);
    let tick_ns = selective::settle(generator, sender, pair, control, end, context.stop_time_ns)?;
    if let Some(before) = before {
        rows.sender = Some(selective::sender_record(
            parent.key,
            node,
            flow,
            crate::roce_selective::RoceSelectiveSenderKind::Frame,
            context.class,
            sender,
            pair,
            Some(end),
            None,
            None,
            None,
            Some(emission),
            before,
            crate::roce_selective::RoceSelectiveSenderView::of(generator, sender, pair),
        ));
    }
    Ok(Frame {
        data: qp::data(flow, now, emission),
        timer_ns,
        superseded_ns: None,
        tick_ns,
    })
}
