//! Host event handlers shared by Scalar and CPU.

// The library model of `?` drops the borrow that a function returns, so calls such as
// `host_parts_mut` are taken apart with `match`.
// It has `mem::replace` but not `mem::take`.
#![allow(clippy::question_mark, clippy::mem_replace_with_default)]

use super::*;

mod timeout;

impl stage::Batch for TransitionState<'_> {
    fn ready(
        &mut self,
        work: &mut stage::Work,
    ) -> Result<Option<PendingCollectiveProgress>, ExecutionError> {
        let flow = match self.host_parts_mut(work.node) {
            Ok((mut state, index)) => {
                let Some(position) = index.first_ready(&state.generators, &state.stages) else {
                    return Ok(None);
                };
                let stage = state
                    .stages
                    .activate(position)
                    .expect("a ready stage carries its record");
                index.refresh_releasable(position, Some(stage));
                state.generators[position].flow
            }
            Err(error) => return Err(error),
        };
        match work.causes.take(flow, &mut self.stage_probe) {
            Some(cause) => Ok(Some(cause)),
            None => Err(ExecutionError::UnexpectedGeneratorEmission {
                node: work.node.id,
                flow,
                payload: work.parent.payload,
            }),
        }
    }

    fn prepare(
        &mut self,
        work: &mut stage::Work,
        flow: FlowId,
    ) -> Result<stage::Publication, ExecutionError> {
        self.activate_wrapped_stage(work.node, work.parent, flow)
    }

    fn record(
        &mut self,
        work: &mut stage::Work,
        cause: PendingCollectiveProgress,
        ordinal: u64,
        activated: bool,
    ) -> Result<(), ExecutionError> {
        self.push_stage_progress(work.node, work.parent, cause, ordinal, activated)
    }

    fn publish<const SPRAY: bool>(
        &mut self,
        work: &mut stage::Work,
        plan: stage::Publication,
    ) -> Result<(), ExecutionError> {
        match plan {
            stage::Publication::Tcp(plan) => {
                self.install_tcp_attempts::<SPRAY>(work.node, work.parent, plan, &mut work.children)
            }
            stage::Publication::Timer(None) => Ok(()),
            stage::Publication::Timer(Some((packet, child))) => {
                self.insert_packet(packet, Some(work.parent.key.time_ns))?;
                self.emit_from_host(work.node, work.parent, child, &mut work.children)
            }
            stage::Publication::Pace(child) => {
                self.emit_from_host(work.node, work.parent, child, &mut work.children)
            }
        }
    }
}

/// A full trace's rows of one Go-back-N tick. The caller owns them, so the tick returns only the
/// packet it sends.
struct RoceRows {
    controller: Option<crate::DcqcnTransitionRecord>,
    sender: Option<crate::MechanismTransitionRecord>,
}

/// Stores a trace row if there is one. A summary run has none, and does not move an empty row.
#[inline(always)]
fn keep<T>(slot: &mut Option<T>, row: Option<T>) {
    if row.is_some() {
        *slot = row;
    }
}

/// Checks that a packet of `flow` arrived at the end of its flow.
#[inline(always)]
fn endpoint(node: NodeId, expected: NodeId, flow: FlowId) -> Result<(), ExecutionError> {
    if node == expected {
        Ok(())
    } else {
        Err(ExecutionError::FlowRouteMiss { flow, node })
    }
}

/// A queue pair that need not wait for its paused link leaves the class's parked set.
#[inline(always)]
fn unpark(link: &mut Option<Box<crate::HostPfcState>>, leaves: bool, class: u8, position: usize) {
    if leaves {
        if let Some(link) = link {
            link.pause_parked[usize::from(class)].remove(&position);
        }
    }
}

/// Adds returned credits to a host's link and reads its new balance.
fn refund(
    link: &mut crate::HostPfcState,
    node: NodeId,
    egress: LinkId,
    header: crate::CreditReturnHeader,
) -> Result<crate::CreditEgressState, ExecutionError> {
    match link.credit_state_mut() {
        Some(credit) => {
            credit::refund(node, egress, credit, header)?;
            Ok(*credit)
        }
        None => Err(ExecutionError::InvalidSchedulerState(node)),
    }
}

/// Takes the INT that a packet brought to this host.
fn take_int(
    link: &mut Option<Box<crate::HostPfcState>>,
    payload: PayloadId,
) -> Option<crate::HpccPacketInt> {
    let Some(link) = link else {
        return None;
    };
    match link.hpcc_state_mut() {
        Some(state) => crate::hpcc::live_int_remove(&mut state.live_int, payload),
        None => None,
    }
}

/// Gives the INT of a data packet to the ACK or NACK that echoes it.
fn put_int(
    link: &mut Option<Box<crate::HostPfcState>>,
    flow: FlowId,
    record: crate::HpccPacketInt,
) -> Result<(), ExecutionError> {
    let payload = record.payload;
    let missing = ExecutionError::InconsistentRocePacket { flow, payload };
    let Some(link) = link else {
        return Err(missing);
    };
    match link.hpcc_state_mut() {
        Some(state) => {
            if crate::hpcc::live_int_insert(&mut state.live_int, record) {
                Ok(())
            } else {
                Err(ExecutionError::DuplicatePayload(payload))
            }
        }
        None => Err(missing),
    }
}

/// The INT history of an HPCC sender.
fn hpcc_history(
    link: &mut Option<Box<crate::HostPfcState>>,
    flow: FlowId,
) -> Option<&mut Vec<crate::hpcc::HpccHistoryEntry>> {
    let Some(link) = link else {
        return None;
    };
    match link.hpcc_state_mut() {
        Some(state) => match crate::hpcc::history_index(&state.histories, flow) {
            Some(position) => Some(&mut state.histories[position].entries),
            None => None,
        },
        None => None,
    }
}

/// The links after a flow's first hop, whose switches add INT, with their rates.
fn switch_links(
    image: &SimulationImage,
    route: &[LinkId],
) -> Result<Vec<(LinkId, u64)>, ExecutionError> {
    let mut links = Vec::with_capacity(route.len().saturating_sub(1));
    let mut hop = 1;
    while hop < route.len() {
        let id = route[hop];
        let Some(link) = indexed_lookup(&image.links, id.0, |link| link.id == id) else {
            return Err(ExecutionError::UnknownLink(id));
        };
        links.push((link.id, link.rate_bps));
        hop += 1;
    }
    Ok(links)
}

/// What an ACK or NACK leaves for the caller to do outside the sender's host state.
struct Settled {
    token: PayloadId,
    /// The deadline of a retransmission timer that the acknowledgment replaced.
    superseded_ns: Option<u64>,
    /// The acknowledgment covers the pair's last byte for the first time.
    completed: bool,
}

/// Parks a queue pair whose host link is paused for its class or out of credit.
#[inline(always)]
fn link_gate<const HPCC: bool>(
    link: &mut Option<Box<crate::HostPfcState>>,
    position: usize,
    generator: &mut crate::FlowGeneratorState,
    sender: &crate::RoceGenerator,
    class: impl FnOnce() -> Result<u8, ExecutionError>,
) -> Result<Option<pfc::park::Blocked>, ExecutionError> {
    let Some(link) = link else {
        return Ok(None);
    };
    let Some((controllers, parked, credit)) = link.link_tick_parts_mut::<HPCC>() else {
        return Ok(None);
    };
    let link = pfc::host::Link {
        controllers,
        parked,
        credit,
    };
    pfc::host::tick(position, generator, sender, Some(link), class)
}

fn response(nack: bool, header: crate::RoceAckHeader) -> pfc::Response {
    if nack {
        pfc::Response::Nack(header)
    } else {
        pfc::Response::Ack(header)
    }
}

/// Installs a queue pair's sender after an ACK or NACK and leaves any pause park it no longer needs.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn link_respond(
    link: &mut Option<Box<crate::HostPfcState>>,
    parent: Event,
    class: u8,
    action: pfc::Response,
    position: usize,
    generator: &mut crate::FlowGeneratorState,
    sender: &crate::RoceGenerator,
    before: Option<crate::RoceSenderView>,
) -> Option<crate::MechanismTransitionRecord> {
    match link {
        Some(link) => {
            let parked = Some(&mut link.pause_parked);
            pfc::host::respond(
                parent, class, action, position, generator, parked, sender, before,
            )
        }
        None => {
            let parked = None::<&mut [std::collections::BTreeSet<usize>; 8]>;
            pfc::host::respond(
                parent, class, action, position, generator, parked, sender, before,
            )
        }
    }
}

/// Puts a packet sourced at `time_ns` in its place in a host's queue.
#[inline(always)]
fn enqueue(
    queue: &mut std::collections::VecDeque<PayloadId>,
    packets: &PacketStore<ResidentPacket>,
    packet: &PacketDescriptor,
    time_ns: u64,
) {
    let position = source::position(queue.as_slices(), packets, packet, time_ns);
    if position < queue.len() {
        queue.insert(position, packet.id);
    } else {
        queue.push_back(packet.id);
    }
}

/// The host's own part of a source's tick: the next tick is sent, the packet, when it leaves
/// (`sent`), joins the queue, and an idle transmitter gets a `TxReady` for it at this instant. None of it
/// reads the packet's own store entry, which the caller writes afterwards.
#[inline(always)]
fn depart(
    port: HostPort<'_>,
    node: NodeId,
    parent: Event,
    packet: &PacketDescriptor,
    sent: bool,
    next: Option<ChildEmission>,
    children: &mut Vec<Event>,
) -> Result<(), ExecutionError> {
    let now = parent.key.time_ns;
    if let Some(next) = next {
        next.emit(node, port.next_origin_seq, parent, children)?;
    }
    if sent {
        enqueue(port.queue, port.packets, packet, now);
        if source::claim(port.in_service, port.tx_ready_pending) {
            let ready = ChildEmission {
                target: node,
                kind: EventKind::TxReady,
                payload: packet.id,
                time_ns: now,
            };
            ready.emit(node, port.next_origin_seq, parent, children)?;
        }
    }
    Ok(())
}

/// The next pacing tick of a source's token.
#[inline(always)]
fn pacing_tick(node: NodeId, next: Option<(PayloadId, u64)>) -> Option<ChildEmission> {
    next.map(|(payload, time_ns)| ChildEmission {
        target: node,
        kind: EventKind::PacingTimer,
        payload,
        time_ns,
    })
}

impl tcp::SegmentSink for TransitionState<'_> {
    /// The segment enters the store and the host's queue, and is recorded.
    #[inline(always)]
    fn send<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        now_ns: u64,
        packet: PacketDescriptor,
    ) -> Result<(), ExecutionError> {
        self.insert_packet(packet, Some(now_ns))?;
        if SPRAY {
            self.spray_commit_injection(packet.flow, packet.id, now_ns)?;
        }
        self.enqueue_source_packet(node, &packet, now_ns)?;
        record::sourced(self, node.id, packet)
    }
}

impl TransitionState<'_> {
    pub(super) fn host_packet_arrival<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let packet = self.source_packet(parent.payload, parent.key.time_ns)?;
        let Some(position) = self.source_position(node, packet.flow)? else {
            return self.host_preloaded_packet_arrival::<SPRAY>(node, parent, packet, children);
        };
        if let PacketKind::TcpData(header) = packet.kind {
            return self
                .host_tcp_initial_send::<SPRAY>(node, parent, packet, header, position, children);
        }
        self.host_constant_arrival::<SPRAY>(node, parent, packet, position, children)
    }

    /// A constant-rate source's packet leaves, and its next packet enters the store.
    // Its own function, so that the extracted dispatch on the packet's kind holds one call per kind.
    #[inline(always)]
    fn host_constant_arrival<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: PacketDescriptor,
        position: usize,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let next = self.constant_departure(node, parent, packet, position, children)?;
        if SPRAY {
            self.spray_commit_injection(packet.flow, packet.id, parent.key.time_ns)?;
        }
        record::sourced(self, node.id, packet)?;
        match next {
            Some((next, departure_ns)) => self.insert_packet(next, Some(departure_ns)),
            None => Ok(()),
        }
    }

    /// A constant-rate source's departure in its host's own state. Returns its next packet and
    /// when that leaves.
    // The library model of `?` drops the borrow that the view holds.
    #[allow(clippy::question_mark)]
    #[inline(always)]
    fn constant_departure(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: PacketDescriptor,
        position: usize,
        children: &mut Vec<Event>,
    ) -> Result<Option<(PacketDescriptor, u64)>, ExecutionError> {
        let stop_time_ns = self.image.stop_time_ns;
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let state = match self.source_mut(node, position) {
            Ok(state) => state,
            Err(error) => return Err(error),
        };
        let next = source::constant(
            node.id,
            node_count,
            stop_time_ns,
            parent,
            packet,
            state.generator,
            state.next_payload_seq,
        )?;
        *state.sourced_packets = state
            .sourced_packets
            .checked_add(1)
            .ok_or(ExecutionError::CounterOverflow(node.id))?;
        let arrival = next.map(|(next, time_ns)| ChildEmission {
            target: node.id,
            kind: EventKind::PacketArrival,
            payload: next.id,
            time_ns,
        });
        depart(
            state.port, node.id, parent, &packet, true, arrival, children,
        )?;
        Ok(next)
    }

    fn activate_ready_collectives<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        causes: PendingCauses,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let mut work = stage::Work {
            node,
            parent,
            causes,
            children: std::mem::replace(children, Vec::new()),
        };
        let done = self.publish_progress::<SPRAY>(&mut work);
        *children = work.children;
        done
    }

    fn publish_progress<const SPRAY: bool>(
        &mut self,
        work: &mut stage::Work,
    ) -> Result<(), ExecutionError> {
        let ordinal = stage::activate::<_, SPRAY>(self, work)?;
        // Unused causes follow every release of this event in push order.
        let mut remaining = std::mem::replace(&mut work.causes, PendingCauses::default());
        self.stage_probe.note(remaining.causes.len());
        let mut cursor = 0;
        stage::finish_progress(self, work, ordinal, move || {
            remaining.next_remaining(&mut cursor)
        })
    }

    /// Releases a dependency-gated stage carried by an ordinary transport generator.
    ///
    /// A TCP stage starts exactly as a TCP flow whose first window opens at the release time: the
    /// sender fills its initial congestion window from sequence zero and arms its timer. A RoCE
    /// stage starts exactly as a queue pair whose initial delay is the release time
    /// (`start_roce_stage`).
    fn activate_wrapped_stage(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        flow: FlowId,
    ) -> Result<stage::Publication, ExecutionError> {
        let opening = match self.host_parts_mut(node) {
            Ok((state, index)) => match index.first_generator(flow) {
                Some(position) => stage::opening(
                    &state.generators[position].kind,
                    state.stages.stage(position),
                ),
                None => {
                    return Err(ExecutionError::UnknownGenerator {
                        node: node.id,
                        flow,
                    });
                }
            },
            Err(error) => return Err(error),
        };
        match opening {
            Some(stage::Opening::Timer(timer)) => {
                self.start_compute_stage(node, parent, flow, timer)
            }
            Some(stage::Opening::Roce) => self.start_roce_stage(node, parent, flow),
            Some(stage::Opening::Tcp) => {
                let now = parent.key.time_ns;
                match self.prepare_tcp_attempts(node, flow, now, tcp::Request::START) {
                    Ok(plan) => Ok(stage::Publication::Tcp(plan)),
                    Err(error) => Err(error),
                }
            }
            None => Err(ExecutionError::UnexpectedGeneratorEmission {
                node: node.id,
                flow,
                payload: parent.payload,
            }),
        }
    }

    /// Release a RoCE collective stage at the parent event's time `t`. Until release the pacing
    /// grid is anchored at zero. The first tick at `t` starts a new grid, just as for a standalone
    /// pair with initial delay `t`. The first send arms any configured retransmission timeout.
    /// On a DCQCN pair the first ECN echo before completion starts the controller timers.
    // Out of line: it runs once per stage, and must not grow `activate_wrapped_stage`'s TCP path.
    #[inline(never)]
    fn start_roce_stage(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        flow: FlowId,
    ) -> Result<stage::Publication, ExecutionError> {
        let source = match self.flow_source_mut(node, flow) {
            Ok(Some((_, source))) => source,
            Ok(None) => {
                return Err(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow,
                });
            }
            Err(error) => return Err(error),
        };
        let Some(child) = stage::start_roce(source.generator, node.id, parent.key.time_ns) else {
            return Err(ExecutionError::UnexpectedGeneratorEmission {
                node: node.id,
                flow,
                payload: parent.payload,
            });
        };
        if let (Some(selective), FlowGeneratorKind::Roce(roce)) = (
            selective::find_sender(source.selective, flow),
            source.generator.kind,
        ) {
            source.generator.next_emission.status =
                crate::roce_selective::selective_armed_status(&roce, selective);
        }
        Ok(stage::Publication::Pace(child))
    }

    /// Starts a released compute interval, or a stage notify's lead: a source-local timer fires
    /// `duration_ns` later.
    fn start_compute_stage(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        flow: FlowId,
        timer: stage::Timer,
    ) -> Result<stage::Publication, ExecutionError> {
        let stop_time_ns = self.image.stop_time_ns;
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let source = match self.flow_source_mut(node, flow) {
            Ok(Some((_, source))) => source,
            Ok(None) => {
                return Err(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow,
                });
            }
            Err(error) => return Err(error),
        };
        let start = timer.start(
            node.id,
            flow,
            parent.key.time_ns,
            stop_time_ns,
            node_count,
            source.next_payload_seq,
        )?;
        source.generator.next_emission = start.next;
        Ok(stage::Publication::Timer(start.request))
    }

    fn host_compute_timer<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        flow: FlowId,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let mut causes = PendingCauses::default();
        {
            let (mut state, index) = self.host_parts_mut(node)?;
            let position = index
                .first_generator(flow)
                .ok_or(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow,
                })?;
            let completion = stage::compute(
                node.id,
                flow,
                parent,
                state.stages.stage(position),
                &mut state.generators[position].next_emission,
            )?;
            complete_local_successors(
                state.generators,
                state.stages,
                index,
                flow,
                completion,
                &mut causes,
            );
        }
        self.mark_terminal(parent.payload)?;
        if !causes.is_empty() {
            self.activate_ready_collectives::<SPRAY>(node, parent, causes, children)?;
        }
        Ok(())
    }

    /// A stage notify's lead ends: the sender's stage finishes, with its one message
    /// emitted, and its notify leaves on the lane to the target host, arriving `lane` later (the
    /// generator's `first_departure_ns`). Then the stage's local successors are released, after
    /// the transition's own emission, as every stage pass runs.
    #[inline(never)]
    fn host_notify_timer<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        flow: FlowId,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let mut causes = PendingCauses::default();
        let lane_ns = {
            let (mut state, index) = self.host_parts_mut(node)?;
            let position = index
                .first_generator(flow)
                .ok_or(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow,
                })?;
            let (completion, lane_ns) =
                stage::notify(node.id, flow, parent, &mut state.generators[position])?;
            complete_local_successors(
                state.generators,
                state.stages,
                index,
                flow,
                completion,
                &mut causes,
            );
            lane_ns
        };
        let child = stage::delivery(parent, self.flow(flow)?.target, lane_ns)?;
        self.emit_from_host(node, parent, child, children)?;
        if !causes.is_empty() {
            self.activate_ready_collectives::<SPRAY>(node, parent, causes, children)?;
        }
        Ok(())
    }

    /// A stage notify arrives at its target: the whole chunk is delivered at once, so
    /// the stages waiting on it as their inbound predecessor advance by it, and are released.
    #[inline(never)]
    fn host_notify_arrival<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: &PacketDescriptor,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let mut causes = PendingCauses::default();
        {
            let (state, index) = match self.host_parts_mut(node) {
                Ok(parts) => parts,
                Err(error) => return Err(error),
            };
            record_inbound_progress(
                state.generators,
                state.stages,
                index,
                packet.flow,
                stage::arrival(packet.size_bytes),
                node.id,
                &mut causes,
            )?;
        }
        self.mark_terminal(parent.payload)?;
        self.activate_causes::<SPRAY>(node, parent, causes, children)
    }

    /// Records one prerequisite transition of a wrapped stage under full observation.
    fn push_stage_progress(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        cause: PendingCollectiveProgress,
        ordinal: u64,
        activated: bool,
    ) -> Result<(), ExecutionError> {
        if self.observation_mode != ObservationMode::Full {
            return Ok(());
        }
        let stop_time_ns = self.image.stop_time_ns;
        let flow = cause.flow;
        let invalid = ExecutionError::UnexpectedGeneratorEmission {
            node: node.id,
            flow,
            payload: parent.payload,
        };
        let context = CollectiveProgressContext {
            key: parent.key,
            ordinal,
            node: node.id,
            stop_time_ns,
            activated,
        };
        let record = match self.host_parts_mut(node) {
            Ok((state, index)) => {
                let Some(position) = index.first_generator(flow) else {
                    return Err(ExecutionError::UnknownGenerator {
                        node: node.id,
                        flow,
                    });
                };
                let Some(stage) = state.stages.stage(position) else {
                    return Err(invalid);
                };
                collective_progress_record(context, cause, &state.generators[position], stage)
            }
            Err(error) => return Err(error),
        };
        match stage::append_progress(&mut self.mechanism_transitions, record) {
            Some(()) => Ok(()),
            None => Err(invalid),
        }
    }

    fn host_tcp_initial_send<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: PacketDescriptor,
        header: TcpDataHeader,
        generator_index: usize,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        self.tcp_initial(node, parent.key.time_ns, packet, header, generator_index)?;
        if let Err(conflict) = crate::tcp_ledger::seed_segment(&mut self.tcp_sent_segments, packet)
        {
            return Err(tcp_segment_conflict_error(conflict));
        }
        if SPRAY {
            self.spray_commit_injection(packet.flow, packet.id, parent.key.time_ns)?;
        }
        self.enqueue_source_packet(node, &packet, parent.key.time_ns)?;
        record::sourced(self, node.id, packet)?;
        let plan =
            self.prepare_tcp_attempts(node, packet.flow, parent.key.time_ns, tcp::Request::START)?;
        self.install_tcp_attempts::<SPRAY>(node, parent, plan, children)
    }

    /// The host's own part of a TCP sender's first segment.
    // The library model of `?` drops the borrow that the view holds.
    #[allow(clippy::question_mark)]
    fn tcp_initial(
        &mut self,
        node: NodeDescriptor,
        now_ns: u64,
        packet: PacketDescriptor,
        header: TcpDataHeader,
        position: usize,
    ) -> Result<(), ExecutionError> {
        let state = match self.source_mut(node, position) {
            Ok(state) => state,
            Err(error) => return Err(error),
        };
        tcp::initial(
            node.id,
            now_ns,
            packet,
            header,
            state.generator,
            state.sourced_packets,
        )
    }

    /// The departure of a packet that no source at this host generates.
    fn host_preloaded_packet_arrival<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: PacketDescriptor,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        self.preloaded_departure(node, parent, &packet, children)?;
        if SPRAY && packet.kind.is_data() {
            self.spray_commit_injection(packet.flow, packet.id, parent.key.time_ns)?;
        }
        record::sourced(self, node.id, packet)
    }

    /// The host's own part of a preloaded packet's departure.
    // The library model of `?` drops the borrow that the port holds.
    #[allow(clippy::question_mark)]
    #[inline(always)]
    fn preloaded_departure(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: &PacketDescriptor,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let (port, sourced) = match self.port_mut(node) {
            Ok(port) => port,
            Err(error) => return Err(error),
        };
        *sourced = sourced
            .checked_add(1)
            .ok_or(ExecutionError::CounterOverflow(node.id))?;
        depart(port, node.id, parent, packet, true, None, children)
    }

    pub(super) fn host_tx_ready<const HPCC: bool, const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        children: &mut Vec<Event>,
        hpcc_outbound: Option<&mut Vec<hpcc::OutboundHpccInt>>,
    ) -> Result<(), ExecutionError> {
        let slot = self.local_state_slot(node)?;
        let Some((egress_link, payload)) = self.host_service::<HPCC>(node, slot)? else {
            return Ok(());
        };

        let link = self.link(egress_link)?;
        if link.source != node.id {
            return Err(ExecutionError::LinkSourceMismatch {
                link: link.id,
                expected_source: node.id,
                actual_source: link.source,
            });
        }

        let packet = self.start_transmission(node.id, payload)?;
        let arrival_time_ns = link.arrival_time_ns(parent.key.time_ns, packet.size_bytes)?;
        let departure_time_ns = arrival_time_ns
            .checked_sub(link.propagation_ns)
            .ok_or(ExecutionError::Time(TimeError::ArrivalOverflow))?;

        // Service has the same completion-before-delivery order at both roles.
        let target = self.packet_remote_target_for_mode::<SPRAY>(packet, link.id);
        self.send_host_int::<HPCC>(node, &target, packet, hpcc_outbound)?;
        let Some((state, _)) = self.hosts.entry_mut(slot) else {
            return Err(invalid_slot(node));
        };
        pfc::egress::Suffix::Service {
            payload,
            departure: departure_time_ns,
            delivery: arrival_time_ns,
            target,
        }
        .emit(parent, &mut state.next_origin_seq, children)
    }

    /// Sends the INT prefix of a departing HPCC ACK or NACK ahead of the packet.
    #[inline(always)]
    fn send_host_int<const HPCC: bool>(
        &mut self,
        node: NodeDescriptor,
        target: &Result<NodeId, ExecutionError>,
        packet: PacketDescriptor,
        hpcc_outbound: Option<&mut Vec<hpcc::OutboundHpccInt>>,
    ) -> Result<(), ExecutionError> {
        if !HPCC {
            return Ok(());
        }
        match (packet.kind, target) {
            (PacketKind::HpccAck(_) | PacketKind::HpccNack(_), Ok(target)) => {
                self.transfer_host_hpcc_int(node, *target, packet, hpcc_outbound)
            }
            _ => Ok(()),
        }
    }

    /// Spends the host's ready token and puts the packet it selects in service.
    #[inline(always)]
    fn host_service<const HPCC: bool>(
        &mut self,
        node: NodeDescriptor,
        slot: usize,
    ) -> Result<Option<(LinkId, PayloadId)>, ExecutionError> {
        let image = self.image;
        let packets = &self.packets;
        let Some((state, _)) = self.hosts.entry_mut(slot) else {
            return Err(invalid_slot(node));
        };
        match &mut state.pfc {
            None => pfc::host::ready(
                node.id,
                state.egress_link,
                &mut state.queue,
                &mut state.in_service,
                &mut state.tx_ready_pending,
                None::<&[BTreeSet<NodeId>; 8]>,
                None,
                move |id| resident_packet(packets, id),
                move |flow, kind| flow_class(image, flow, kind),
            ),
            Some(link) => pfc::host::ready(
                node.id,
                state.egress_link,
                &mut state.queue,
                &mut state.in_service,
                &mut state.tx_ready_pending,
                crate::HostPfcState::paused_in::<HPCC>(&link.paused_by_controller, &link.extra),
                crate::HostPfcState::credit_in_mut::<HPCC>(&mut link.extra),
                move |id| resident_packet(packets, id),
                move |flow, kind| flow_class(image, flow, kind),
            ),
        }
    }

    pub(super) fn host_tx_complete<const HPCC: bool, const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let slot = self.local_state_slot(node)?;
        let completion = self.host_completion::<HPCC>(node, slot, parent)?;
        let departure = self.host_departure::<SPRAY>(node.id, parent);
        let Some((state, _)) = self.hosts.entry_mut(slot) else {
            return Err(invalid_slot(node));
        };
        completion.issue(parent, departure, &mut state.next_origin_seq, children)
    }

    /// Takes the completed packet off the wire and reserves a ready token if a packet may follow.
    #[inline(always)]
    fn host_completion<const HPCC: bool>(
        &mut self,
        node: NodeDescriptor,
        slot: usize,
        parent: Event,
    ) -> Result<pfc::host::Completion, ExecutionError> {
        let image = self.image;
        let packets = &self.packets;
        let Some((state, _)) = self.hosts.entry_mut(slot) else {
            return Err(invalid_slot(node));
        };
        pfc::host::complete(
            parent,
            &state.queue,
            &mut state.in_service,
            &mut state.tx_ready_pending,
            &mut state.departed_packets,
            crate::HostPfcState::link_control_parts::<HPCC>(&state.pfc),
            move |id| resident_packet(packets, id),
            move |flow, kind| flow_class(image, flow, kind),
        )
    }

    #[inline(always)]
    fn host_departure<const SPRAY: bool>(
        &mut self,
        node: NodeId,
        parent: Event,
    ) -> Result<(), ExecutionError> {
        let packet = self.finish_transmission_mode::<SPRAY>(node, parent.payload)?;
        record::departure(self, node, packet, parent.key)
    }

    /// A PFC PAUSE or RESUME at a host's egress (host-link PFC, `hostpfc-design.md` §3.2).
    ///
    /// The controller set changes as at a switch queue, and the transition is recorded with the
    /// host as the node and queue 0. When the last controller of a class resumes, an idle host
    /// with an eligible packet schedules `TxReady` at this instant, and every queue pair the pause
    /// parked restarts on its next grid point strictly after it, each with one
    /// `resume` sender row, in generator (`FlowId`) order.
    // Out of line: only host-link PFC images reach it.
    #[inline(never)]
    fn host_pfc_remote_arrival(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        header: crate::PfcHeader,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        self.receive_pause(node, parent, header, children)?
            .finish(self)
    }

    /// The PAUSE or RESUME in its host's own state.
    fn receive_pause(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        header: crate::PfcHeader,
        children: &mut Vec<Event>,
    ) -> Result<pfc::reception::Receipt, ExecutionError> {
        let network = self.image;
        let (state, _) = match self.host_parts_mut(node) {
            Ok(parts) => parts,
            Err(error) => return Err(error),
        };
        let Some(link) = state.pfc else {
            return Err(ExecutionError::InvalidSchedulerState(node.id));
        };
        if !link.is_pfc() {
            return Err(ExecutionError::InvalidSchedulerState(node.id));
        }
        let packets = state.packets;
        let positions = pfc::resume::members(&link.pause_parked[usize::from(header.priority)]);
        let mut at = 0;
        let step = pfc::reception::host(
            parent,
            header,
            network.stop_time_ns,
            &link.paused_by_controller,
            *state.in_service,
            *state.tx_ready_pending,
            *state.next_origin_seq,
            state.queue.as_slices(),
            move |id| resident_class(network, packets, id),
            state.generators,
            state.roce_selective,
            move || pfc::resume::next(&positions, &mut at),
            move |flow| image_flow_priority(network, flow),
            children,
        );
        Ok(step.store(
            &mut link.paused_by_controller,
            &mut link.pause_parked,
            state.tx_ready_pending,
            state.next_origin_seq,
        ))
    }

    /// Hop-by-hop credit return arriving at a host's egress. Reuses the host-link PFC
    /// park/unpark path: adds returned credits, schedules `TxReady` when the head packet is now
    /// eligible, and restarts credit-parked RoCE queue pairs in canonical `FlowId` order.
    #[cold]
    #[inline(never)]
    fn host_credit_return_arrival(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        header: crate::CreditReturnHeader,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        self.mark_terminal(parent.payload)?;
        let mut records = Vec::new();
        let (ready, positions) = self.receive_credit(node, header)?;
        self.restart_parked(node, parent, ready, positions, &mut records, children)?;
        if self.observation_mode == ObservationMode::Full {
            self.mechanism_transitions.append(&mut records);
        }
        Ok(())
    }

    /// Adds the returned credits to the host's link. Claims a ready token if the head packet may
    /// leave now, and takes the queue pairs that may restart out of the parked sets.
    fn receive_credit(
        &mut self,
        node: NodeDescriptor,
        header: crate::CreditReturnHeader,
    ) -> Result<(Option<PayloadId>, Vec<usize>), ExecutionError> {
        let (state, _) = match self.host_parts_mut(node) {
            Ok(parts) => parts,
            Err(error) => return Err(error),
        };
        let Some(link) = state.pfc else {
            return Err(ExecutionError::InvalidSchedulerState(node.id));
        };
        let credit = refund(link, node.id, state.egress_link, header)?;
        let packets = state.packets;
        let head =
            pfc::host::credit_head(state.queue, credit, move |id| resident_packet(packets, id))?;
        let ready = credit::claim(
            head.map(|(id, _)| id),
            *state.in_service,
            state.tx_ready_pending,
        );
        // Select against the same balance across all classes. Only the selected
        // positions are unparked, in canonical generator order.
        let parked = credit::parked(&link.pause_parked);
        let mut eligible = credit::wakeups(
            node.id,
            credit,
            &parked,
            state.generators,
            state.roce_selective,
        )?;
        eligible.sort_unstable();
        Ok((ready, credit::take_all(&eligible, &mut link.pause_parked)))
    }

    /// Restarts queue pairs that returned credits released, after the ready token.
    #[allow(clippy::too_many_arguments)]
    fn restart_parked(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        ready: Option<PayloadId>,
        positions: Vec<usize>,
        records: &mut Vec<crate::MechanismTransitionRecord>,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let network = self.image;
        let (state, _) = match self.host_parts_mut(node) {
            Ok(parts) => parts,
            Err(error) => return Err(error),
        };
        let mut at = 0;
        let mut restarts = Vec::new();
        pfc::resume::restart_all(
            parent,
            network.stop_time_ns,
            state.generators,
            state.roce_selective,
            move || pfc::resume::next(&positions, &mut at),
            move |flow| image_flow_priority(network, flow),
            records,
            &mut restarts,
        )?;
        pfc::resume::issue(parent, state.next_origin_seq, ready, &restarts, children)
    }

    pub(super) fn host_remote_arrival<const HPCC: bool, const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        children: &mut Vec<Event>,
        #[cfg(feature = "viz")] tap: &mut impl crate::viz::Drain,
    ) -> Result<(), ExecutionError> {
        let packet = self.packet(parent.payload)?;
        #[cfg(feature = "viz")]
        if matches!(packet.kind, PacketKind::Pfc(_)) {
            tap.pfc_received();
        }
        if self.has_selective_roce
            && self
                .host_remote_arrival_maybe_selective::<SPRAY>(node, &parent, &packet, children)?
        {
            return Ok(());
        }
        let flow = self.flow(packet.flow)?;
        // Select the TCP handler as part of the existing endpoint check.
        // Both directions reuse this flow lookup, including on mixed hosts.
        match packet.kind {
            PacketKind::TcpData(header) => {
                return if tcp::arrival_profile(node.id, flow.target, flow.id, flow.dctcp)? {
                    self.host_tcp_data_arrival::<SPRAY, true>(
                        node, parent, &packet, header, children,
                    )
                } else {
                    self.host_tcp_data_arrival::<SPRAY, false>(
                        node, parent, &packet, header, children,
                    )
                };
            }
            PacketKind::TcpAck(header) => {
                return if tcp::arrival_profile(node.id, flow.source, flow.id, flow.dctcp)? {
                    self.host_tcp_ack_arrival::<SPRAY, true>(
                        node, parent, &packet, header, children,
                    )
                } else {
                    self.host_tcp_ack_arrival::<SPRAY, false>(
                        node, parent, &packet, header, children,
                    )
                };
            }
            PacketKind::DcqcnCnp(_) => {
                endpoint(node.id, flow.source, flow.id)?;
                return self.host_dcqcn_cnp_arrival::<SPRAY>(node, parent, &packet);
            }
            PacketKind::RoceData(header) => {
                endpoint(node.id, flow.target, flow.id)?;
                return self.host_roce_data_arrival(node, parent, &packet, header, children);
            }
            PacketKind::RoceAck(header) => {
                return self
                    .host_roce_feedback_arrival(node, parent, &packet, header, false, children);
            }
            PacketKind::RoceNack(header) => {
                return self
                    .host_roce_feedback_arrival(node, parent, &packet, header, true, children);
            }
            PacketKind::HpccData(header) if HPCC => {
                endpoint(node.id, flow.target, flow.id)?;
                return self.host_hpcc_data_arrival(node, parent, &packet, header, children);
            }
            PacketKind::HpccAck(header) if HPCC => {
                endpoint(node.id, flow.source, flow.id)?;
                return self
                    .host_hpcc_feedback_arrival(node, parent, &packet, header, false, children);
            }
            PacketKind::HpccNack(header) if HPCC => {
                endpoint(node.id, flow.source, flow.id)?;
                return self
                    .host_hpcc_feedback_arrival(node, parent, &packet, header, true, children);
            }
            // Keep PFC after the triggering flow lookup to preserve TCP/CNP inlining
            // in `dispatch` (see `hostpfc-impl/tooling/inline-probe/`).
            PacketKind::Pfc(header) => {
                return self.host_pfc_remote_arrival(node, parent, header, children);
            }
            PacketKind::CreditReturn(header) => {
                return self.host_credit_return_arrival(node, parent, header, children);
            }
            PacketKind::StageNotify => {
                return self.host_notify_arrival::<SPRAY>(node, parent, &packet, children);
            }
            PacketKind::Data => {
                if let Some(position) = self.dcqcn_receiver(node, packet.flow)? {
                    endpoint(node.id, flow.target, flow.id)?;
                    return self.host_dcqcn_data_arrival::<SPRAY>(
                        node, parent, &packet, position, children,
                    );
                }
            }
            _ => {}
        }
        let disposition = self.note_plain_packet(node, flow, &packet)?;
        if packet.kind == PacketKind::Feedback && packet.ecn_marked {
            self.note_marked_choice::<SPRAY>(&packet, parent)?;
        }
        self.deliver::<SPRAY>(node.id, parent, &packet, disposition)
    }

    /// Counts a packet without a transport: at its source if it is feedback for a source of this
    /// host, and else at the end of its way.
    #[inline(always)]
    fn note_plain_packet(
        &mut self,
        node: NodeDescriptor,
        flow: &crate::FlowDescriptor,
        packet: &PacketDescriptor,
    ) -> Result<ArrivalDisposition, ExecutionError> {
        if packet.kind.is_feedback() && self.note_source_feedback(node, packet)? {
            return Ok(ArrivalDisposition::Feedback);
        }
        let expected = if packet.kind.is_data() {
            flow.target
        } else {
            flow.source
        };
        endpoint(node.id, expected, flow.id)?;
        let state = match self.host_state_mut(node) {
            Ok(state) => state,
            Err(error) => return Err(error),
        };
        state.received_packets = state
            .received_packets
            .checked_add(1)
            .ok_or(ExecutionError::CounterOverflow(node.id))?;
        Ok(ArrivalDisposition::Delivered)
    }

    /// Counts plain feedback at the source of its flow. `false` if the host has no such source.
    #[inline(always)]
    fn note_source_feedback(
        &mut self,
        node: NodeDescriptor,
        packet: &PacketDescriptor,
    ) -> Result<bool, ExecutionError> {
        match self.flow_source_mut(node, packet.flow) {
            Ok(Some((_, state))) => {
                apply_generator_feedback(state.generator, node.id)?;
                Ok(true)
            }
            Ok(None) => Ok(false),
            Err(error) => Err(error),
        }
    }

    /// The position of the flow's DCQCN receiver at this host, or `None` for a plain flow.
    #[inline(always)]
    fn dcqcn_receiver(
        &self,
        node: NodeDescriptor,
        flow: FlowId,
    ) -> Result<Option<usize>, ExecutionError> {
        match &self.host_state(node)?.dcqcn_receivers {
            Some(receivers) => Ok(flow_position(receivers, flow)),
            None => Ok(None),
        }
    }

    fn host_dcqcn_data_arrival<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: &PacketDescriptor,
        position: usize,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let echoed = self.echoed_choice::<SPRAY>(packet.id);
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let cnp = {
            let state = match self.host_state_mut(node) {
                Ok(state) => state,
                Err(error) => return Err(error),
            };
            let Some(receivers) = &mut state.dcqcn_receivers else {
                return Err(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow: packet.flow,
                });
            };
            dcqcn::notify(
                node.id,
                node_count,
                parent,
                *packet,
                &mut receivers[position],
                &mut state.received_packets,
                &mut state.next_payload_seq,
                &mut state.sourced_packets,
                state.in_service,
                &mut state.tx_ready_pending,
            )?
        };
        self.deliver::<SPRAY>(node.id, parent, packet, ArrivalDisposition::Delivered)?;
        match cnp {
            Some((cnp, ready)) => {
                self.send_reply::<SPRAY>(node, parent, &cnp, echoed, ready, children)
            }
            None => Ok(()),
        }
    }

    fn host_dcqcn_cnp_arrival<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: &PacketDescriptor,
    ) -> Result<(), ExecutionError> {
        self.note_marked_choice::<SPRAY>(packet, parent)?;
        let unknown = ExecutionError::UnknownGenerator {
            node: node.id,
            flow: packet.flow,
        };
        let generator = match self.flow_source_mut(node, packet.flow) {
            Ok(Some((_, state))) => state.generator,
            Ok(None) => return Err(unknown),
            Err(error) => return Err(error),
        };
        let transition = dcqcn::feedback(parent, node.id, packet.flow, generator)?;
        if self.observation_mode == ObservationMode::Full {
            if let Some(row) = transition {
                self.mechanism_transitions
                    .push(crate::MechanismTransitionRecord::Dcqcn(row));
            }
        }
        self.deliver::<SPRAY>(node.id, parent, packet, ArrivalDisposition::Feedback)
    }

    fn host_tcp_data_arrival<const SPRAY: bool, const DCTCP: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: &PacketDescriptor,
        header: TcpDataHeader,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let echoed = self.echoed_choice::<SPRAY>(packet.id);
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let mut stage_causes = PendingCauses::default();
        let (ack, ready) = {
            let (state, index) = match self.host_parts_mut(node) {
                Ok(parts) => parts,
                Err(error) => return Err(error),
            };
            let Some(position) = index.first_receiver(packet.flow) else {
                return Err(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow: packet.flow,
                });
            };
            let receiver = state.tcp_receivers.into_item(position);
            let advanced = tcp::receive(node.id, receiver, header.sequence, packet.size_bytes)?;
            // Every segment of a pending inbound predecessor is certified, including duplicate and
            // out-of-order ones that do not advance the frontier, so the certificate can replay
            // the receiver exactly.
            record_inbound_progress(
                state.generators,
                state.stages,
                index,
                packet.flow,
                InboundProgress::Segment {
                    sequence: header.sequence,
                    bytes: packet.size_bytes,
                    advance: advanced,
                },
                node.id,
                &mut stage_causes,
            )?;
            let ack = tcp::reply(
                node.id,
                node_count,
                *packet,
                header.sent_time_ns,
                DCTCP,
                receiver,
                state.next_payload_seq,
                state.received_packets,
                state.sourced_packets,
            )?;
            (
                ack,
                source::claim(*state.in_service, state.tx_ready_pending),
            )
        };
        self.deliver::<SPRAY>(node.id, parent, packet, ArrivalDisposition::Delivered)?;
        self.send_reply::<SPRAY>(node, parent, &ack, echoed, ready, children)?;
        self.activate_causes::<SPRAY>(node, parent, stage_causes, children)
    }

    fn host_tcp_ack_arrival<const SPRAY: bool, const DCTCP: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: &PacketDescriptor,
        header: TcpAckHeader,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        if DCTCP && packet.ecn_marked {
            self.note_marked_choice::<SPRAY>(packet, parent)?;
        }
        self.deliver::<SPRAY>(node.id, parent, packet, ArrivalDisposition::Feedback)?;
        let unknown = ExecutionError::UnknownGenerator {
            node: node.id,
            flow: packet.flow,
        };
        let generator = match self.flow_source_mut(node, packet.flow) {
            Ok(Some((_, state))) => state.generator,
            Ok(None) => return Err(unknown),
            Err(error) => return Err(error),
        };
        // `complete_pair` finds out whether the flow is a stage, once per completed flow.
        let feedback = tcp::feedback::<DCTCP>(
            node.id,
            parent.key,
            packet.flow,
            tcp::Ack {
                acknowledgment: header.acknowledgment,
                echoed_sent_time_ns: header.echoed_sent_time_ns,
                ece: DCTCP & packet.ecn_marked,
            },
            true,
            generator,
        )?;
        let mut stage_causes = PendingCauses::default();
        if let (true, Some(acknowledgment)) = (feedback.stage_completed, feedback.through) {
            self.complete_pair(
                node,
                packet,
                acknowledgment,
                header.echoed_sent_time_ns,
                header.acknowledged_bytes,
                &mut stage_causes,
            )?;
        }
        match tcp::commit(
            &mut self.tcp_sent_segments,
            &mut self.superseded_timers,
            &mut self.tcp_transitions,
            node.id,
            packet.flow,
            self.observation_mode == ObservationMode::Full,
            &feedback,
        ) {
            Ok(()) => {}
            Err(conflict) => return Err(tcp_segment_conflict_error(conflict)),
        }
        if let Some(request) = feedback.request {
            let plan = self.prepare_tcp_attempts(node, packet.flow, parent.key.time_ns, request)?;
            self.install_tcp_attempts::<SPRAY>(node, parent, plan, children)?;
        }
        self.activate_causes::<SPRAY>(node, parent, stage_causes, children)
    }

    #[inline(always)]
    pub(super) fn dispatch_host_pacing_timer<const HPCC: bool, const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        if self.has_selective_roce {
            return self.host_pacing_timer_selective::<SPRAY>(node, parent, children);
        }
        self.host_pacing_timer::<HPCC, SPRAY, false>(node, parent, children)
    }

    #[cold]
    #[inline(never)]
    fn host_pacing_timer_selective<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        self.host_pacing_timer::<false, SPRAY, true>(node, parent, children)
    }

    #[inline(always)]
    fn host_pacing_timer<const HPCC: bool, const SPRAY: bool, const SELECTIVE: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let packet = self.packet(parent.payload)?;
        // A queue pair's pacing token names its own transition: no generator scan is needed.
        if matches!(packet.kind, PacketKind::RocePacingTimer) {
            return if SELECTIVE {
                self.host_roce_pacing_timer_dispatch_selective::<SPRAY>(
                    node, parent, packet, children,
                )
            } else {
                self.host_roce_pacing_timer::<HPCC>(node, parent, packet, children)
            };
        }
        if HPCC && matches!(packet.kind, PacketKind::HpccPacingTimer) {
            return self.host_hpcc_pacing_timer(node, parent, packet, children);
        }
        // A stage notify's token names its sender's timer.
        if matches!(packet.kind, PacketKind::StageNotify) {
            return self.host_notify_timer::<SPRAY>(node, parent, packet.flow, children);
        }
        match self.tick_owner(node, packet.flow)? {
            None => Ok(()),
            Some((TickSource::Compute, _)) => {
                self.host_compute_timer::<SPRAY>(node, parent, packet.flow, children)
            }
            Some((TickSource::Dcqcn, position)) => {
                self.host_dcqcn_pacing_timer::<SPRAY>(node, parent, packet, position, children)
            }
            Some((TickSource::Rate, position)) => {
                self.host_rate_pacing_timer::<SPRAY>(node, parent, packet, position, children)
            }
        }
    }

    fn host_rate_pacing_timer<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: PacketDescriptor,
        position: usize,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let Some(tick) = self.rate_tick(node, parent, packet, position, children)? else {
            return Ok(());
        };
        if self.observation_mode == ObservationMode::Full {
            self.mechanism_transitions
                .push(crate::MechanismTransitionRecord::Rate(tick.record));
        }
        self.store_tick::<SPRAY>(
            node.id,
            parent,
            packet,
            tick.emitted,
            tick.terminal,
            tick.fresh,
        )
    }

    /// A rate source's tick in its host's own state.
    #[inline(always)]
    fn rate_tick(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: PacketDescriptor,
        position: usize,
        children: &mut Vec<Event>,
    ) -> Result<Option<source::Tick>, ExecutionError> {
        let stop_time_ns = self.image.stop_time_ns;
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let state = match self.source_mut(node, position) {
            Ok(state) => state,
            Err(error) => return Err(error),
        };
        let Some(tick) = source::rate(
            node.id,
            node_count,
            stop_time_ns,
            parent,
            packet,
            state.generator,
            state.next_payload_seq,
            state.sourced_packets,
        )?
        else {
            return Ok(None);
        };
        let next = pacing_tick(node.id, tick.next);
        depart(
            state.port,
            node.id,
            parent,
            &packet,
            tick.emitted,
            next,
            children,
        )?;
        Ok(Some(tick))
    }

    fn host_dcqcn_pacing_timer<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: PacketDescriptor,
        position: usize,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let mut record = None;
        let tick = self.dcqcn_tick(node, parent, packet, position, &mut record, children)?;
        let Some(tick) = tick else {
            return Ok(());
        };
        if let Some(record) = record {
            self.mechanism_transitions
                .push(crate::MechanismTransitionRecord::Dcqcn(record));
        }
        self.store_tick::<SPRAY>(
            node.id,
            parent,
            packet,
            tick.emitted,
            tick.terminal,
            tick.fresh,
        )
    }

    /// A DCQCN source's tick in its host's own state.
    #[inline(always)]
    fn dcqcn_tick(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: PacketDescriptor,
        position: usize,
        record: &mut Option<crate::DcqcnTransitionRecord>,
        children: &mut Vec<Event>,
    ) -> Result<Option<dcqcn::Tick>, ExecutionError> {
        let stop_time_ns = self.image.stop_time_ns;
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let full = self.observation_mode == ObservationMode::Full;
        let state = match self.source_mut(node, position) {
            Ok(state) => state,
            Err(error) => return Err(error),
        };
        let Some(tick) = dcqcn::tick(
            node.id,
            node_count,
            stop_time_ns,
            full,
            parent,
            packet,
            state.generator,
            state.next_payload_seq,
            state.sourced_packets,
            record,
        )?
        else {
            return Ok(None);
        };
        let next = pacing_tick(node.id, tick.next);
        depart(
            state.port,
            node.id,
            parent,
            &packet,
            tick.emitted,
            next,
            children,
        )?;
        Ok(Some(tick))
    }

    /// What a rate or DCQCN source's tick writes outside its host: the token packet's source time
    /// and records when it left, its release when no tick follows, and the next tick's fresh token.
    #[inline(always)]
    fn store_tick<const SPRAY: bool>(
        &mut self,
        node: NodeId,
        parent: Event,
        packet: PacketDescriptor,
        emitted: bool,
        terminal: bool,
        fresh: Option<PacketDescriptor>,
    ) -> Result<(), ExecutionError> {
        if emitted {
            self.set_source_time(packet.id, parent.key.time_ns)?;
            if SPRAY {
                self.spray_commit_injection(packet.flow, packet.id, parent.key.time_ns)?;
            }
            record::sourced(self, node, packet)?;
        } else if terminal {
            self.mark_terminal_mode::<SPRAY>(packet.id)?;
        }
        match fresh {
            Some(fresh) => self.insert_packet(fresh, None),
            None => Ok(()),
        }
    }

    /// A RoCE queue pair's pacing tick: one tick of credit at the
    /// controller's current rate; the packet at `next_psn`, a first transmission or a Go-back-N
    /// retransmission, is sent when the credit covers it. The pacer re-arms one interval later
    /// while packets remain, or parks.
    // Out of line: queue-pair transitions must not grow the shared `dispatch` that every
    // event of every image runs through.
    #[inline(never)]
    fn host_roce_pacing_timer<const HPCC: bool>(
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
        let data = self.roce_tick::<HPCC>(node, parent, packet, &mut rows, children)?;
        if self.observation_mode == ObservationMode::Full {
            let transitions = &mut self.mechanism_transitions;
            pfc::host::publish(true, rows.controller, rows.sender, transitions);
        }
        if let Some(data) = data {
            self.insert_packet(data, Some(parent.key.time_ns))?;
            record::sourced(self, node.id, data)?;
        }
        Ok(())
    }

    /// A Go-back-N sender's tick in its host's own state. Returns the packet it sends.
    #[inline(always)]
    fn roce_tick<const HPCC: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: PacketDescriptor,
        rows: &mut RoceRows,
        children: &mut Vec<Event>,
    ) -> Result<Option<PacketDescriptor>, ExecutionError> {
        let now = parent.key.time_ns;
        let stop_time_ns = self.image.stop_time_ns;
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let network = self.image;
        // Records are kept only under full observation, so only then are they built: a summary
        // run of a queue pair pays for neither the views nor the data-class lookup.
        let full = self.observation_mode == ObservationMode::Full;
        let unexpected = ExecutionError::UnexpectedGeneratorEmission {
            node: node.id,
            flow: packet.flow,
            payload: parent.payload,
        };
        let (position, state) = match self.flow_source_mut(node, packet.flow) {
            Ok(Some(source)) => source,
            Ok(None) => return Err(unexpected),
            Err(error) => return Err(error),
        };
        let generator = state.generator;
        pfc::host::armed(parent, packet.flow, generator)?;
        let FlowGeneratorKind::Roce(mut roce) = generator.kind else {
            return Err(unexpected);
        };
        let before = pfc::host::snapshot(full, generator, &roce);
        let controller = pfc::host::activate(parent, packet.flow, full, &mut roce);
        let class = || image_flow_priority(network, packet.flow);
        let blocked = link_gate::<HPCC>(state.pfc, position, generator, &roce, class)?;
        if let Some(step) = blocked {
            if full {
                rows.controller = controller;
                rows.sender = step.record(parent, generator, &roce, before);
            }
            return Ok(None);
        }
        let step = qp::pace(
            generator,
            &mut roce,
            state.next_payload_seq,
            state.sourced_packets,
            node.id,
            node_count,
            parent,
            packet.flow,
            stop_time_ns,
            || image_flow_priority(network, packet.flow),
        )?;
        if let Some(before) = before {
            rows.controller = controller;
            rows.sender = Some(step.record(
                parent,
                node.id,
                packet.flow,
                generator,
                &roce,
                before,
                || image_flow_priority(network, packet.flow),
            )?);
        }
        qp::timers(
            node.id,
            parent,
            parent.payload,
            step.tick_ns,
            step.timer_ns,
            state.port.next_origin_seq,
            children,
        )?;
        let Some(emission) = step.emission else {
            return Ok(None);
        };
        let data = qp::data(packet.flow, now, emission);
        depart(state.port, node.id, parent, &data, true, None, children)?;
        Ok(Some(data))
    }

    /// A RoCE ACK or NACK at its queue pair's sender.
    ///
    /// An ACK above `snd_una` advances the cumulative acknowledgment. A NACK at or above
    /// `snd_una` sets it to the reported value and rewinds `next_psn` there (Go-back-N).
    /// Either transition removes the superseded timeout from the pending set and arms a new
    /// one if enabled and data remains outstanding. For a parked pacer with data left,
    /// `restart_roce_pacer` determines whether and when to schedule a tick.
    #[allow(clippy::too_many_arguments)]
    // Out of line: queue-pair transitions must not grow the shared `dispatch` that every
    // event of every image runs through.
    #[inline(never)]
    fn host_roce_feedback_arrival(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: &PacketDescriptor,
        header: crate::RoceAckHeader,
        nack: bool,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        self.deliver::<false>(node.id, parent, packet, ArrivalDisposition::Feedback)?;
        let mut rows = RoceRows {
            controller: None,
            sender: None,
        };
        let settled =
            self.roce_feedback(node, parent, packet, header, nack, &mut rows, children)?;
        self.supersede(node.id, settled.token, settled.superseded_ns);
        pfc::host::publish(
            self.observation_mode == ObservationMode::Full,
            rows.controller,
            rows.sender,
            &mut self.mechanism_transitions,
        );
        if !settled.completed {
            return Ok(());
        }
        let mut causes = PendingCauses::default();
        self.complete_pair(
            node,
            packet,
            header.acknowledgment,
            header.echoed_sent_time_ns,
            u64::from(header.acknowledged_bytes),
            &mut causes,
        )?;
        self.activate_causes::<false>(node, parent, causes, children)
    }

    /// The ACK or NACK in its host's own state.
    #[inline(always)]
    #[allow(clippy::too_many_arguments)]
    fn roce_feedback(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: &PacketDescriptor,
        header: crate::RoceAckHeader,
        nack: bool,
        rows: &mut RoceRows,
        children: &mut Vec<Event>,
    ) -> Result<Settled, ExecutionError> {
        let flow = self.flow(packet.flow)?;
        if flow.source != node.id {
            return Err(ExecutionError::FlowRouteMiss {
                flow: flow.id,
                node: node.id,
            });
        }
        let stop_time_ns = self.image.stop_time_ns;
        let full = self.observation_mode == ObservationMode::Full;
        let unknown = ExecutionError::UnknownGenerator {
            node: node.id,
            flow: packet.flow,
        };
        let (position, state) = match self.flow_source_mut(node, packet.flow) {
            Ok(Some(source)) => source,
            Ok(None) => return Err(unknown),
            Err(error) => return Err(error),
        };
        let generator = state.generator;
        let FlowGeneratorKind::Roce(mut sender) = generator.kind else {
            return Err(unknown);
        };
        qp::note_feedback(generator, node.id)?;
        let before = pfc::host::snapshot(full, generator, &sender);
        let (timers, controller, snd_una_before) = qp::feedback(
            generator,
            &mut sender,
            node.id,
            parent,
            *packet,
            header,
            nack,
            stop_time_ns,
            full,
        )?;
        keep(&mut rows.controller, controller);
        let class = flow.priority;
        let row = link_respond(
            state.pfc,
            parent,
            class,
            response(nack, header),
            position,
            generator,
            &sender,
            before,
        );
        keep(&mut rows.sender, row);
        let token = sender.pacing_timer_payload;
        qp::timers(
            node.id,
            parent,
            token,
            timers.tick_ns,
            timers.timer_ns,
            state.port.next_origin_seq,
            children,
        )?;
        let total = sender.pacer.total_bytes;
        Ok(Settled {
            token,
            superseded_ns: timers.superseded_ns,
            completed: snd_una_before < total && sender.snd_una >= total,
        })
    }

    /// The stages that waited for the flow of an ACK that covers its last byte, or none if the
    /// flow is not a stage. A NACK carries the receiver's frontier, which stays below the total,
    /// and later ACKs at the total are stale, so exactly one ACK completes a flow.
    #[cold]
    #[inline(never)]
    fn complete_pair(
        &mut self,
        node: NodeDescriptor,
        ack: &PacketDescriptor,
        ack_number: u64,
        origin_ns: u64,
        data_bytes: u64,
        causes: &mut PendingCauses,
    ) -> Result<(), ExecutionError> {
        let network = self.image;
        let (state, index) = match self.host_parts_mut(node) {
            Ok(parts) => parts,
            Err(error) => return Err(error),
        };
        let Some(position) = index.first_generator(ack.flow) else {
            return Ok(());
        };
        if state.stages.stage(position).is_none() {
            return Ok(());
        }
        // The ACK echoes when the data packet it answers was sent and how large it was, so the
        // sender can certify the unloaded round trip that packet and this ACK needed: every link
        // of both routes serializes and propagates them at least once.
        let completion = CompletionSignal {
            ack_number,
            origin_ns,
            delay_ns: unloaded_round_trip_ns(network, ack.flow, data_bytes, ack.size_bytes)?,
        };
        complete_local_successors(
            state.generators,
            state.stages,
            index,
            ack.flow,
            completion,
            causes,
        );
        Ok(())
    }

    /// Releases the stages that this event's progress may have made ready.
    #[inline(always)]
    fn activate_causes<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        causes: PendingCauses,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        if causes.is_empty() {
            return Ok(());
        }
        self.activate_ready_collectives::<SPRAY>(node, parent, causes, children)
    }

    /// Withdraws a retransmission timer that an acknowledgment replaced.
    #[inline(always)]
    fn supersede(&mut self, node: NodeId, token: PayloadId, deadline_ns: Option<u64>) {
        if let Some(deadline_ns) = deadline_ns {
            self.superseded_timers.push(SupersededTimer {
                target: node,
                payload: token,
                deadline_ns,
            });
        }
    }

    /// Records a packet that ends its way at this host and consumes its descriptor.
    #[inline(always)]
    fn deliver<const SPRAY: bool>(
        &mut self,
        node: NodeId,
        parent: Event,
        packet: &PacketDescriptor,
        disposition: ArrivalDisposition,
    ) -> Result<(), ExecutionError> {
        record::arrival(self, node, *packet, parent.key, disposition)?;
        self.mark_terminal_mode::<SPRAY>(packet.id)
    }

    /// The path choice that a sprayed packet carries, for the reply that echoes it.
    #[inline(always)]
    fn echoed_choice<const SPRAY: bool>(&self, payload: PayloadId) -> Option<u32> {
        if SPRAY {
            self.spray_packet_choice(payload)
        } else {
            None
        }
    }

    /// Feedback for a marked packet tells the sender's sprayer which path was congested.
    #[inline(always)]
    fn note_marked_choice<const SPRAY: bool>(
        &mut self,
        packet: &PacketDescriptor,
        parent: Event,
    ) -> Result<(), ExecutionError> {
        if SPRAY {
            if let Some(choice) = self.spray_packet_choice(packet.id) {
                return self.spray_record_marked_feedback(packet.flow, parent.key.time_ns, choice);
            }
        }
        Ok(())
    }

    /// Sends the packet that answers an arrival: it joins the host's queue now, and the
    /// transmitter starts if `ready`.
    #[inline(always)]
    fn send_reply<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        reply: &PacketDescriptor,
        echoed: Option<u32>,
        ready: bool,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let now = parent.key.time_ns;
        self.insert_packet(*reply, Some(now))?;
        if SPRAY {
            if let Some(choice) = echoed {
                self.install_spray_choice(reply.id, choice);
            }
        }
        record::sourced(self, node.id, *reply)?;
        let port = match self.port_mut(node) {
            Ok((port, _)) => port,
            Err(error) => return Err(error),
        };
        enqueue(port.queue, port.packets, reply, now);
        if !ready {
            return Ok(());
        }
        ChildEmission {
            target: node.id,
            kind: EventKind::TxReady,
            payload: reply.id,
            time_ns: now,
        }
        .emit(node.id, port.next_origin_seq, parent, children)
    }

    /// Emits a queue pair's restarted pacing tick, then its re-armed timeout.
    #[inline(always)]
    fn emit_roce_timers(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        token: PayloadId,
        tick_ns: Option<u64>,
        timer_ns: Option<u64>,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let cursor = &mut self.host_state_mut(node)?.next_origin_seq;
        qp::timers(node.id, parent, token, tick_ns, timer_ns, cursor, children)
    }

    /// Transfer a departing HPCC ACK/NACK's INT prefix out of the receiver host to the next LP.
    #[cold]
    #[inline(never)]
    fn transfer_host_hpcc_int(
        &mut self,
        node: NodeDescriptor,
        target: NodeId,
        packet: PacketDescriptor,
        hpcc_outbound: Option<&mut Vec<hpcc::OutboundHpccInt>>,
    ) -> Result<(), ExecutionError> {
        let Some(record) = self.take_host_int(node, packet.id)? else {
            return Err(ExecutionError::InconsistentRocePacket {
                flow: packet.flow,
                payload: packet.id,
            });
        };
        self.deliver_hpcc_int(target, packet, record, hpcc_outbound)
    }

    fn take_host_int(
        &mut self,
        node: NodeDescriptor,
        payload: PayloadId,
    ) -> Result<Option<crate::HpccPacketInt>, ExecutionError> {
        let slot = self.local_state_slot(node)?;
        let Some((host, _)) = self.hosts.entry_mut(slot) else {
            return Err(invalid_slot(node));
        };
        match host.hpcc_state_mut() {
            Some(state) => Ok(crate::hpcc::live_int_remove(&mut state.live_int, payload)),
            None => Ok(None),
        }
    }

    /// An HPCC queue pair's pacing tick. Kept cold and out of line so non-HPCC dispatch paths
    /// pay zero branch or code-layout cost.
    #[cold]
    #[inline(never)]
    fn host_hpcc_pacing_timer(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        packet: PacketDescriptor,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let now = event.key.time_ns;
        let stop_time_ns = self.image.stop_time_ns;
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let class = image_flow_priority(self.image, packet.flow)?;
        let unexpected = ExecutionError::UnexpectedGeneratorEmission {
            node: node.id,
            flow: packet.flow,
            payload: event.payload,
        };
        let outcome = {
            let (mut state, index) = self.host_parts_mut(node)?;
            let position = index.first_generator(packet.flow).ok_or(unexpected)?;
            let generator = &mut state.generators[position];
            let FlowGeneratorKind::Hpcc(mut sender) = generator.kind else {
                return Err(unexpected);
            };
            if !sender.pacer_armed
                || sender.pacing_timer_payload != event.payload
                || generator.next_emission.departure_time_ns != now
            {
                return Err(unexpected);
            }
            sender.pacer_armed = false;
            if hpcc::park_on_link_gate(
                position,
                class,
                generator,
                &sender,
                state.pfc.as_deref_mut(),
            ) {
                return Ok(());
            }
            hpcc::pace(
                generator,
                &mut sender,
                state.next_payload_seq,
                state.sourced_packets,
                node.id,
                node_count,
                event,
                packet.flow,
                stop_time_ns,
            )?
        };
        self.emit_roce_timers(
            node,
            event,
            event.payload,
            outcome.tick_ns,
            outcome.timer_ns,
            children,
        )?;
        if let Some((emission, wire_bytes)) = outcome.emission {
            let data = hpcc::data_packet(packet.flow, now, emission, wire_bytes)?;
            self.insert_packet(data, Some(now))?;
            self.enqueue_source_packet(node, &data, now)?;
            record::sourced(self, node.id, data)?;
            self.schedule_host_ready(node, event, data.id, children)?;
        }
        Ok(())
    }

    /// An HPCC data packet arriving at its receiver host: consumes its INT prefix and, when
    /// sending an ACK or NACK, transfers ownership of the prefix to the feedback packet.
    #[cold]
    #[inline(never)]
    fn host_hpcc_data_arrival(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: &PacketDescriptor,
        header: crate::HpccDataHeader,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let now = parent.key.time_ns;
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let missing = ExecutionError::InconsistentRocePacket {
            flow: packet.flow,
            payload: packet.id,
        };
        let mut stage_causes = PendingCauses::default();
        let step = {
            let (state, index) = match self.host_parts_mut(node) {
                Ok(parts) => parts,
                Err(error) => return Err(error),
            };
            let Some(mut int_record) = take_int(state.pfc, packet.id) else {
                return Err(missing);
            };
            let receiver = match qp::receiver_mut(state.roce_receivers, packet.flow) {
                Some(receiver) => receiver,
                None => {
                    return Err(ExecutionError::UnknownGenerator {
                        node: node.id,
                        flow: packet.flow,
                    });
                }
            };
            let step = hpcc::receive_data(
                node.id,
                node_count,
                receiver,
                *packet,
                header,
                now,
                state.received_packets,
                state.next_payload_seq,
                state.sourced_packets,
                state.in_service.is_none(),
                state.tx_ready_pending,
            )?;
            record_inbound_progress(
                state.generators,
                state.stages,
                index,
                packet.flow,
                InboundProgress::Segment {
                    sequence: header.psn,
                    bytes: u64::from(header.payload_bytes),
                    advance: step.advance,
                },
                node.id,
                &mut stage_causes,
            )?;
            if let Some(reply) = step.feedback {
                int_record.payload = reply.id;
                put_int(state.pfc, reply.flow, int_record)?;
            }
            step
        };
        self.deliver::<false>(node.id, parent, packet, ArrivalDisposition::Delivered)?;
        if let Some(reply) = step.feedback {
            self.send_reply::<false>(node, parent, &reply, None, step.ready, children)?;
        }
        self.activate_causes::<false>(node, parent, stage_causes, children)
    }

    /// An HPCC ACK or NACK arriving at its sender host: consumes the echoed INT vector,
    /// advances Go-Back-N state, updates HPCC window/rate, and restarts timers as needed.
    #[cold]
    #[inline(never)]
    fn host_hpcc_feedback_arrival(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: &PacketDescriptor,
        header: crate::RoceAckHeader,
        nack: bool,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        self.deliver::<false>(node.id, parent, packet, ArrivalDisposition::Feedback)?;
        let (settled, int_wire_bytes) =
            self.hpcc_feedback(node, parent, packet, header, nack, children)?;
        self.supersede(node.id, settled.token, settled.superseded_ns);
        if !settled.completed {
            return Ok(());
        }
        let Some(data_bytes) = u64::from(header.acknowledged_bytes).checked_add(int_wire_bytes)
        else {
            return Err(ExecutionError::CounterOverflow(node.id));
        };
        let mut causes = PendingCauses::default();
        self.complete_pair(
            node,
            packet,
            header.acknowledgment,
            header.echoed_sent_time_ns,
            data_bytes,
            &mut causes,
        )?;
        self.activate_causes::<false>(node, parent, causes, children)
    }

    /// The HPCC ACK or NACK in its host's own state, and the wire bytes of a packet's INT.
    fn hpcc_feedback(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: &PacketDescriptor,
        header: crate::RoceAckHeader,
        nack: bool,
        children: &mut Vec<Event>,
    ) -> Result<(Settled, u64), ExecutionError> {
        let network = self.image;
        let flow = image_flow(network, packet.flow)?;
        let switch_links = switch_links(network, &flow.route)?;
        let unknown = ExecutionError::UnknownGenerator {
            node: node.id,
            flow: packet.flow,
        };
        let missing = ExecutionError::InconsistentRocePacket {
            flow: packet.flow,
            payload: packet.id,
        };
        let (position, state) = match self.flow_source_mut(node, packet.flow) {
            Ok(Some(source)) => source,
            Ok(None) => return Err(unknown),
            Err(error) => return Err(error),
        };
        let generator = state.generator;
        let FlowGeneratorKind::Hpcc(mut sender) = generator.kind else {
            return Err(unknown);
        };
        qp::note_feedback(generator, node.id)?;
        let Some(int_record) = take_int(state.pfc, packet.id) else {
            return Err(missing);
        };
        let history = match hpcc_history(state.pfc, packet.flow) {
            Some(history) => history,
            None => return Err(unknown),
        };
        let timers = hpcc::feedback(
            generator,
            &mut sender,
            history,
            &switch_links,
            &int_record.hops,
            *packet,
            header,
            nack,
            parent.key.time_ns,
            network.stop_time_ns,
        )?;
        let total = sender.pacer.total_bytes;
        // The pair stays parked only while it waits for the link with bytes left to send.
        let keep_parked = !sender.pacer_armed
            && generator.next_emission.status != GeneratorStatus::Stopped
            && sender.next_psn < total
            && sender.snd_una < total;
        unpark(state.pfc, !keep_parked, flow.priority, position);
        let token = sender.pacing_timer_payload;
        qp::timers(
            node.id,
            parent,
            token,
            timers.tick_ns,
            timers.timer_ns,
            state.port.next_origin_seq,
            children,
        )?;
        let settled = Settled {
            token,
            superseded_ns: timers.superseded_ns,
            completed: timers.snd_una_before < total && sender.snd_una >= total,
        };
        Ok((settled, sender.int_wire_bytes))
    }

    /// A RoCE data packet at its queue pair's receiver.
    ///
    /// The Go-back-N receiver accepts the in-order packet, or drops the packet and answers it. An
    /// ACK or NACK echoes the packet's CE mark; the receiver sends no CNP.
    // Out of line: queue-pair transitions must not grow the shared `dispatch` that every
    // event of every image runs through.
    #[inline(never)]
    fn host_roce_data_arrival(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: &PacketDescriptor,
        header: crate::RoceDataHeader,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let now = parent.key.time_ns;
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let mut stage_causes = PendingCauses::default();
        let (feedback, ready, record) = {
            let (state, index) = match self.host_parts_mut(node) {
                Ok(parts) => parts,
                Err(error) => return Err(error),
            };
            let receiver = match qp::receiver_mut(state.roce_receivers, packet.flow) {
                Some(receiver) => receiver,
                None => {
                    return Err(ExecutionError::UnknownGenerator {
                        node: node.id,
                        flow: packet.flow,
                    });
                }
            };
            let arrival = qp::arrive(receiver, *packet, header, now)?;
            // A collective stage waiting on this queue pair counts the receiver's Go-back-N
            // frontier: the packet size for the PSN at the frontier, else 0.
            // Every packet of a pending inbound predecessor is certified. A host without stages
            // returns at the index's one `None` test.
            record_inbound_progress(
                state.generators,
                state.stages,
                index,
                packet.flow,
                InboundProgress::Segment {
                    sequence: header.psn,
                    bytes: packet.size_bytes,
                    advance: arrival.advance,
                },
                node.id,
                &mut stage_causes,
            )?;
            qp::answer(
                node.id,
                node_count,
                parent.key,
                *packet,
                header,
                receiver,
                arrival,
                state.received_packets,
                state.next_payload_seq,
                state.sourced_packets,
                state.in_service.is_none(),
                state.tx_ready_pending,
            )?
        };
        self.deliver::<false>(node.id, parent, packet, ArrivalDisposition::Delivered)?;
        if self.observation_mode == ObservationMode::Full {
            self.mechanism_transitions.push(record);
        }
        if let Some(feedback) = feedback {
            let reply = qp::reply(*packet, header, feedback)?;
            self.send_reply::<false>(node, parent, &reply, None, ready, children)?;
        }
        self.activate_causes::<false>(node, parent, stage_causes, children)
    }

    #[cold]
    #[inline(never)]
    fn host_remote_arrival_maybe_selective<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: &Event,
        packet: &PacketDescriptor,
        children: &mut Vec<Event>,
    ) -> Result<bool, ExecutionError> {
        match packet.kind {
            PacketKind::RoceSelectiveAck(header) => {
                self.host_roce_selective_feedback_arrival::<SPRAY>(
                    node,
                    *parent,
                    packet,
                    header.ce_echo,
                    children,
                )?;
                Ok(true)
            }
            PacketKind::RoceSelectiveNack(header) => {
                self.host_roce_selective_feedback_arrival::<SPRAY>(
                    node,
                    *parent,
                    packet,
                    header.ce_echo,
                    children,
                )?;
                Ok(true)
            }
            PacketKind::RoceData(header) => {
                let flow = self.flow(packet.flow)?;
                if flow.target != node.id {
                    return Err(ExecutionError::FlowRouteMiss {
                        flow: flow.id,
                        node: node.id,
                    });
                }
                if self.has_selective_receiver(node, packet.flow)? {
                    self.host_roce_selective_data_arrival::<SPRAY>(
                        node, *parent, packet, header, children,
                    )?;
                    return Ok(true);
                }
                Ok(false)
            }
            _ => Ok(false),
        }
    }

    fn has_selective_receiver(
        &self,
        node: NodeDescriptor,
        flow: FlowId,
    ) -> Result<bool, ExecutionError> {
        match &self.host_state(node)?.roce_selective {
            Some(selective) => Ok(flow_position(&selective.receivers, flow).is_some()),
            None => Ok(false),
        }
    }

    #[cold]
    #[inline(never)]
    fn host_roce_pacing_timer_dispatch_selective<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: PacketDescriptor,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        if self
            .host_state(node)?
            .selective_sender(packet.flow)
            .is_some()
        {
            return self.host_roce_selective_pacing_timer::<SPRAY>(node, parent, packet, children);
        }
        self.host_roce_pacing_timer::<false>(node, parent, packet, children)
    }

    #[cold]
    #[inline(never)]
    fn host_roce_selective_pacing_timer<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: PacketDescriptor,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let now = parent.key.time_ns;
        let stop_time_ns = self.image.stop_time_ns;
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let network = self.image;
        let full = self.observation_mode == ObservationMode::Full;
        let unexpected = ExecutionError::UnexpectedGeneratorEmission {
            node: node.id,
            flow: packet.flow,
            payload: parent.payload,
        };
        let (emission, next_tick_ns, timer_ns, dcqcn_transition, record) = 'tick: {
            let (mut state, index) = self.host_parts_mut(node)?;
            let position = index.first_generator(packet.flow).ok_or(unexpected)?;
            let generator = &mut state.generators[position];
            pfc::host::armed(parent, packet.flow, generator)?;
            let FlowGeneratorKind::Roce(mut roce) = generator.kind else {
                return Err(unexpected);
            };
            let sel =
                selective::find_sender_mut(state.roce_selective, packet.flow).ok_or(unexpected)?;
            let before = selective::snapshot(full, generator, &roce, sel);
            roce.pacer_armed = false;
            let frozen = crate::roce_selective::is_complete(&roce, sel) || sel.exhausted;
            let dcqcn_transition =
                pfc::host::phase_one(parent, packet.flow, full, frozen, &mut roce.controller);
            let parts = match state.pfc.as_deref_mut() {
                Some(link) => link.link_tick_parts_mut::<false>(),
                None => None,
            };
            let link = parts.map(|(controllers, parked, credit)| pfc::host::Link {
                controllers,
                parked,
                credit,
            });
            if let Some(record) = selective::gate_tick(
                parent,
                packet.flow,
                position,
                generator,
                &roce,
                sel,
                link,
                |id| image_flow(network, id),
                before,
            )? {
                break 'tick (None, None, None, dcqcn_transition, record);
            }
            let step = selective::pace(
                generator,
                &mut roce,
                sel,
                state.next_payload_seq,
                state.sourced_packets,
                node.id,
                node_count,
                parent,
                packet.flow,
                stop_time_ns,
                before,
                || image_flow_priority(network, packet.flow),
            )?;
            (
                step.emission,
                step.tick_ns,
                step.timer_ns,
                dcqcn_transition,
                step.record,
            )
        };
        pfc::host::publish(
            full,
            dcqcn_transition,
            record,
            &mut self.mechanism_transitions,
        );
        self.emit_roce_timers(
            node,
            parent,
            parent.payload,
            next_tick_ns,
            timer_ns,
            children,
        )?;
        if let Some(emission) = emission {
            let data = qp::data(packet.flow, now, emission);
            self.insert_packet(data, Some(now))?;
            if SPRAY {
                self.spray_commit_injection(data.flow, data.id, now)?;
            }
            self.enqueue_source_packet(node, &data, now)?;
            record::sourced(self, node.id, data)?;
            self.schedule_host_ready(node, parent, data.id, children)?;
        }
        Ok(())
    }

    /// An ACK or NACK of a queue pair with selective recovery (R25).
    #[cold]
    #[inline(never)]
    fn host_roce_selective_feedback_arrival<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: &PacketDescriptor,
        ce_echo: bool,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        if ce_echo {
            self.note_marked_choice::<SPRAY>(packet, parent)?;
        }
        self.deliver::<SPRAY>(node.id, parent, packet, ArrivalDisposition::Feedback)?;
        let (outcome, token) = self.selective_feedback(node, parent, packet, children)?;
        self.supersede(node.id, token, outcome.timers.superseded_ns);
        pfc::host::publish(
            self.observation_mode == ObservationMode::Full,
            outcome.dcqcn,
            outcome.record,
            &mut self.mechanism_transitions,
        );
        let Some((acknowledgment, origin_ns, data_bytes)) = outcome.completed_stage else {
            return Ok(());
        };
        let mut causes = PendingCauses::default();
        self.complete_pair(
            node,
            packet,
            acknowledgment,
            origin_ns,
            data_bytes,
            &mut causes,
        )?;
        self.activate_causes::<SPRAY>(node, parent, causes, children)
    }

    /// The selective ACK or NACK in its host's own state, and the pair's pacing token.
    fn selective_feedback(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: &PacketDescriptor,
        children: &mut Vec<Event>,
    ) -> Result<(selective::SelectiveFeedbackResult, PayloadId), ExecutionError> {
        let flow = self.flow(packet.flow)?;
        if flow.source != node.id {
            return Err(ExecutionError::FlowRouteMiss {
                flow: flow.id,
                node: node.id,
            });
        }
        let full = self.observation_mode == ObservationMode::Full;
        let stop_time_ns = self.image.stop_time_ns;
        let unknown = ExecutionError::UnknownGenerator {
            node: node.id,
            flow: packet.flow,
        };
        let (position, state) = match self.flow_source_mut(node, packet.flow) {
            Ok(Some(source)) => source,
            Ok(None) => return Err(unknown),
            Err(error) => return Err(error),
        };
        let generator = state.generator;
        let FlowGeneratorKind::Roce(mut roce) = generator.kind else {
            return Err(unknown);
        };
        let sender = match selective::find_sender_mut(state.selective, packet.flow) {
            Some(sender) => sender,
            None => return Err(unknown),
        };
        // `complete_pair` finds out whether the flow is a stage.
        let outcome = match packet.kind {
            PacketKind::RoceSelectiveAck(header) => selective::feedback_ack(
                generator,
                &mut roce,
                sender,
                node.id,
                parent,
                *packet,
                header,
                flow.priority,
                stop_time_ns,
                true,
                full,
            )?,
            PacketKind::RoceSelectiveNack(header) => selective::feedback_nack(
                generator,
                &mut roce,
                sender,
                node.id,
                parent,
                *packet,
                header,
                flow.priority,
                stop_time_ns,
                full,
            )?,
            _ => return Err(unknown),
        };
        unpark(
            state.pfc,
            outcome.remove_pause_park,
            flow.priority,
            position,
        );
        let token = roce.pacing_timer_payload;
        qp::timers(
            node.id,
            parent,
            token,
            outcome.timers.tick_ns,
            outcome.timers.timer_ns,
            state.port.next_origin_seq,
            children,
        )?;
        Ok((outcome, token))
    }

    #[cold]
    #[inline(never)]
    fn host_roce_selective_data_arrival<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: &PacketDescriptor,
        header: crate::RoceDataHeader,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let echoed = self.echoed_choice::<SPRAY>(packet.id);
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let full = self.observation_mode == ObservationMode::Full;
        let mut stage_causes = PendingCauses::default();
        let (feedback, ready, record) = {
            let (state, index) = match self.host_parts_mut(node) {
                Ok(parts) => parts,
                Err(error) => return Err(error),
            };
            let receiver = match selective::find_receiver_mut(state.roce_selective, packet.flow) {
                Some(receiver) => receiver,
                None => {
                    return Err(ExecutionError::UnknownGenerator {
                        node: node.id,
                        flow: packet.flow,
                    });
                }
            };
            let arrival = selective::arrive(receiver, *packet, header)?;
            record_inbound_progress(
                state.generators,
                state.stages,
                index,
                packet.flow,
                InboundProgress::Segment {
                    sequence: header.psn,
                    bytes: packet.size_bytes,
                    advance: arrival.outcome.frontier_advance,
                },
                node.id,
                &mut stage_causes,
            )?;
            selective::answer(
                node.id,
                node_count,
                parent.key,
                *packet,
                header,
                receiver,
                arrival,
                state.received_packets,
                state.next_payload_seq,
                state.sourced_packets,
                state.in_service.is_none(),
                state.tx_ready_pending,
                full,
            )?
        };
        self.deliver::<SPRAY>(node.id, parent, packet, ArrivalDisposition::Delivered)?;
        if let Some(record) = record {
            self.mechanism_transitions.push(record);
        }
        if let Some(feedback) = feedback {
            let reply = selective::reply(*packet, feedback);
            self.send_reply::<SPRAY>(node, parent, &reply, echoed, ready, children)?;
        }
        self.activate_causes::<SPRAY>(node, parent, stage_causes, children)
    }

    /// Owns a same-instant `TxReady` for `payload` when the host's egress is idle.
    fn schedule_host_ready(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        payload: PayloadId,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let ready = {
            let state = self.host_state_mut(node)?;
            let ready = state.in_service.is_none() && !state.tx_ready_pending;
            if ready {
                state.tx_ready_pending = true;
            }
            ready
        };
        if ready {
            self.emit_from_host(
                node,
                parent,
                ChildEmission {
                    target: node.id,
                    kind: EventKind::TxReady,
                    payload,
                    time_ns: parent.key.time_ns,
                },
                children,
            )?;
        }
        Ok(())
    }

    /// Enqueue the packet just inserted or timestamped at this source.
    fn enqueue_source_packet(
        &mut self,
        node: NodeDescriptor,
        packet: &PacketDescriptor,
        source_time_ns: u64,
    ) -> Result<(), ExecutionError> {
        let port = match self.port_mut(node) {
            Ok((port, _)) => port,
            Err(error) => return Err(error),
        };
        enqueue(port.queue, port.packets, packet, source_time_ns);
        Ok(())
    }

    fn prepare_tcp_attempts(
        &mut self,
        node: NodeDescriptor,
        flow: FlowId,
        now_ns: u64,
        request: tcp::Request,
    ) -> Result<TcpSendPlan, ExecutionError> {
        let retry = tcp::select(&self.tcp_sent_segments, flow, request.retry)?;
        let plan = self.plan_tcp_attempts(node, flow, now_ns, request, retry)?;
        match tcp::record_attempts(&mut self.tcp_sent_segments, &plan.packets) {
            Ok(()) => Ok(plan),
            Err(conflict) => Err(tcp_segment_conflict_error(conflict)),
        }
    }

    /// The sender's own part of `prepare_tcp_attempts`.
    #[inline(always)]
    fn plan_tcp_attempts(
        &mut self,
        node: NodeDescriptor,
        flow: FlowId,
        now_ns: u64,
        request: tcp::Request,
        retry: Option<(u64, u64)>,
    ) -> Result<TcpSendPlan, ExecutionError> {
        let source = tcp::Source {
            node: node.id,
            nodes: u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX),
            flow,
            now: now_ns,
        };
        let state = match self.flow_source_mut(node, flow) {
            Ok(Some((_, state))) => state,
            Ok(None) => {
                return Err(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow,
                });
            }
            Err(error) => return Err(error),
        };
        tcp::prepare(
            source,
            state.generator,
            state.next_payload_seq,
            state.sourced_packets,
            retry,
            request.fill,
            request.reserved,
        )
    }

    fn install_tcp_attempts<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        plan: TcpSendPlan,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        tcp::publish::<_, SPRAY>(self, node, parent.key.time_ns, &plan.packets)?;
        self.issue_tcp(node, parent, plan.timer, children)
    }

    /// Arms the planned timer and wakes an idle transmitter for the head of the queue.
    #[inline(always)]
    fn issue_tcp(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        timer: Option<TcpTimerState>,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let port = match self.port_mut(node) {
            Ok((port, _)) => port,
            Err(error) => return Err(error),
        };
        let ready = tcp::wake(port.queue, port.in_service, port.tx_ready_pending);
        tcp::issue(
            node.id,
            parent,
            timer,
            ready,
            port.next_origin_seq,
            children,
        )
    }

    fn emit_from_host(
        &mut self,
        origin: NodeDescriptor,
        parent: Event,
        emission: ChildEmission,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let state = match self.host_state_mut(origin) {
            Ok(state) => state,
            Err(error) => return Err(error),
        };
        emission.emit(origin.id, &mut state.next_origin_seq, parent, children)
    }

    /// Stamps `T1` (data) or `T3` (feedback) on a Swift packet at host `TxReady` and mirrors
    /// the stamped descriptor into `observed_packets` in Full mode so Scalar and CPU match.
    #[inline(never)]
    pub(super) fn stamp_swift_tx_ready(
        &mut self,
        node: NodeId,
        payload: PayloadId,
        now_ns: u64,
    ) -> Result<(), ExecutionError> {
        let resident = self
            .packets
            .get_mut(&payload)
            .ok_or(ExecutionError::UnknownPacket(payload))?;
        if !matches!(
            resident.descriptor.kind,
            PacketKind::SwiftData(_)
                | PacketKind::SwiftAck(_)
                | PacketKind::SwiftNack(_)
                | PacketKind::SwiftResourceNack(_)
        ) {
            return Ok(());
        }
        swift::stamp_tx_ready(&mut resident.descriptor, node, now_ns)?;
        let stamped = resident.descriptor;
        if self.observation_mode == ObservationMode::Full {
            if let Some(observed) = self.observed_packets.get_mut(&payload) {
                let ecn = observed.ecn_marked;
                *observed = stamped;
                observed.ecn_marked |= ecn;
            }
        }
        Ok(())
    }

    #[inline(never)]
    pub(super) fn host_pfc_class_paused(
        &self,
        node: NodeDescriptor,
        priority: u8,
    ) -> Result<bool, ExecutionError> {
        let Some(pfc) = self.host_state(node)?.pfc.as_deref() else {
            return Ok(false);
        };
        Ok(pfc
            .paused_by_controller
            .get(usize::from(priority))
            .is_some_and(|controllers| !controllers.is_empty()))
    }

    #[inline(never)]
    pub(super) fn host_swift_pacing_timer(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        packet: PacketDescriptor,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let now = event.key.time_ns;
        let stop_time_ns = self.image.stop_time_ns;
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let image = self.image;
        let full = self.observation_mode == ObservationMode::Full;
        let unexpected = ExecutionError::UnexpectedGeneratorEmission {
            node: node.id,
            flow: packet.flow,
            payload: event.payload,
        };
        let out = {
            let (mut state, index) = self.host_parts_mut(node)?;
            let position = index.first_generator(packet.flow).ok_or(unexpected)?;
            let generator = &mut state.generators[position];
            let FlowGeneratorKind::Swift(mut sender) = generator.kind else {
                return Err(unexpected);
            };
            if !sender.pacer_armed
                || sender.pacing_timer_payload != event.payload
                || generator.next_emission.departure_time_ns != now
            {
                return Err(unexpected);
            }
            let link_blocked = match state.pfc.as_deref() {
                None => false,
                Some(pfc) => match pfc.credit_state() {
                    Some(credit) => {
                        let needed = if sender.next_psn < sender.total_bytes {
                            credit.packet_units(crate::swift::packet_size(
                                sender.mtu_bytes,
                                sender.total_bytes,
                                sender.next_psn,
                            ))
                        } else {
                            0
                        };
                        credit.available_credits < needed
                    }
                    None => {
                        let class = image_flow_priority(image, packet.flow)?;
                        !pfc.paused_by_controller[usize::from(class)].is_empty()
                    }
                },
            };
            swift::pace(
                node.id,
                node_count,
                event,
                packet.flow,
                stop_time_ns,
                full,
                link_blocked,
                generator,
                &mut sender,
                state.next_payload_seq,
                state.sourced_packets,
            )?
        };
        if full {
            if let Some(record) = out.record {
                self.mechanism_transitions.push(record);
            }
        }
        self.emit_roce_timers(
            node,
            event,
            event.payload,
            out.pace_timer_ns,
            out.rto_timer_ns,
            children,
        )?;
        if let Some(data) = out.data {
            self.insert_packet(data, Some(now))?;
            self.enqueue_source_packet(node, &data, now)?;
            record::sourced(self, node.id, data)?;
            self.schedule_host_ready(node, event, data.id, children)?;
        }
        Ok(())
    }

    #[inline(never)]
    pub(super) fn host_swift_feedback_arrival(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        packet: PacketDescriptor,
        kind: crate::SwiftFeedbackKind,
        header: crate::SwiftAckHeader,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let flow = self.flow(packet.flow)?;
        if flow.source != node.id {
            return Err(ExecutionError::FlowRouteMiss {
                flow: flow.id,
                node: node.id,
            });
        }
        let full = self.observation_mode == ObservationMode::Full;
        record::arrival(
            self,
            node.id,
            packet,
            event.key,
            ArrivalDisposition::Feedback,
        )?;
        self.mark_terminal(packet.id)?;
        let stop_time_ns = self.image.stop_time_ns;
        let (position, sender) = {
            let (state, index) = self.host_parts_mut(node)?;
            let position =
                index
                    .first_generator(packet.flow)
                    .ok_or(ExecutionError::UnknownGenerator {
                        node: node.id,
                        flow: packet.flow,
                    })?;
            let FlowGeneratorKind::Swift(sender) = state.generators[position].kind else {
                return Err(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow: packet.flow,
                });
            };
            (position, sender)
        };
        let table = match self.swift_scale_table(node, position)? {
            Some(table) => table,
            None => crate::swift::build_scale_table(
                sender.min_cwnd_q16,
                sender.max_cwnd_packets * crate::swift::SWIFT_Q16,
                sender.flow_scale_ns,
            ),
        };
        let (out, token) = {
            let (mut state, _) = self.host_parts_mut(node)?;
            let generator = &mut state.generators[position];
            let FlowGeneratorKind::Swift(mut sender) = generator.kind else {
                unreachable!("verified Swift generator above")
            };
            let token = sender.pacing_timer_payload;
            let out = swift::feedback(
                node.id,
                event,
                packet,
                kind,
                header,
                stop_time_ns,
                full,
                &table,
                generator,
                &mut sender,
            )?;
            (out, token)
        };
        if let Some(deadline_ns) = out.superseded_rto_ns {
            self.superseded_timers.push(SupersededTimer {
                target: node.id,
                payload: token,
                deadline_ns,
            });
        }
        if full {
            if let Some(record) = out.record {
                self.mechanism_transitions.push(record);
            }
        }
        self.emit_roce_timers(
            node,
            event,
            token,
            out.pace_timer_ns,
            out.new_rto_ns,
            children,
        )
    }

    #[inline(never)]
    pub(super) fn host_swift_data_arrival(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        packet: PacketDescriptor,
        header: crate::SwiftDataHeader,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let flow = self.flow(packet.flow)?;
        if flow.target != node.id {
            return Err(ExecutionError::FlowRouteMiss {
                flow: flow.id,
                node: node.id,
            });
        }
        let now = event.key.time_ns;
        let stop_time_ns = self.image.stop_time_ns;
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let full = self.observation_mode == ObservationMode::Full;
        let out = {
            let (state, _) = self.host_parts_mut(node)?;
            let unknown = ExecutionError::UnknownGenerator {
                node: node.id,
                flow: packet.flow,
            };
            let swift = state.swift_receivers.as_deref_mut().ok_or(unknown)?;
            let position = swift
                .receivers
                .binary_search_by_key(&packet.flow, |receiver| receiver.flow)
                .map_err(|_| unknown)?;
            let receiver = &mut swift.receivers[position];
            swift::receive_data(
                node.id,
                node_count,
                event,
                packet,
                header,
                stop_time_ns,
                full,
                receiver,
                state.received_packets,
                state.next_payload_seq,
                state.sourced_packets,
                state.in_service.is_none(),
                state.tx_ready_pending,
            )?
        };
        record::arrival(
            self,
            node.id,
            packet,
            event.key,
            ArrivalDisposition::Delivered,
        )?;
        self.mark_terminal(packet.id)?;
        if full {
            if let Some(record) = out.record {
                self.mechanism_transitions.push(record);
            }
        }
        if let Some(reply) = out.reply {
            self.insert_packet(reply, Some(now))?;
            self.enqueue_source_packet(node, &reply, now)?;
            record::sourced(self, node.id, reply)?;
            if out.schedule_ready {
                self.emit_from_host(
                    node,
                    event,
                    ChildEmission {
                        target: node.id,
                        kind: EventKind::TxReady,
                        payload: reply.id,
                        time_ns: now,
                    },
                    children,
                )?;
            }
        }
        if let Some(drain_ns) = out.drain_timer_ns {
            self.emit_from_host(
                node,
                event,
                ChildEmission {
                    target: node.id,
                    kind: EventKind::PacingTimer,
                    payload: out.drain_token,
                    time_ns: drain_ns,
                },
                children,
            )?;
        }
        Ok(())
    }

    #[inline(never)]
    pub(super) fn host_swift_drain_timer(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        packet: PacketDescriptor,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let stop_time_ns = self.image.stop_time_ns;
        let full = self.observation_mode == ObservationMode::Full;
        let (next_drain, record) = {
            let (state, _) = self.host_parts_mut(node)?;
            let unknown = ExecutionError::UnknownGenerator {
                node: node.id,
                flow: packet.flow,
            };
            let swift = state.swift_receivers.as_deref_mut().ok_or(unknown)?;
            let position = swift
                .receivers
                .binary_search_by_key(&packet.flow, |receiver| receiver.flow)
                .map_err(|_| unknown)?;
            let receiver = &mut swift.receivers[position];
            if receiver.drain_timer_payload != event.payload {
                return Err(ExecutionError::UnexpectedGeneratorEmission {
                    node: node.id,
                    flow: packet.flow,
                    payload: event.payload,
                });
            }
            swift::drain(node.id, event, packet.flow, stop_time_ns, full, receiver)?
        };
        if full {
            if let Some(record) = record {
                self.mechanism_transitions.push(record);
            }
        }
        if let Some(next_ns) = next_drain {
            self.emit_from_host(
                node,
                event,
                ChildEmission {
                    target: node.id,
                    kind: EventKind::PacingTimer,
                    payload: event.payload,
                    time_ns: next_ns,
                },
                children,
            )?;
        }
        Ok(())
    }

    #[inline(never)]
    pub(super) fn host_swift_resume_pfc(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        priority: u8,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let image = self.image;
        let stop_time_ns = image.stop_time_ns;
        let now_ns = event.key.time_ns;
        let full = self.observation_mode == ObservationMode::Full;
        let mut timers = Vec::new();
        let mut records = Vec::new();
        let positions = self.swift_generator_positions(node)?;
        if positions.is_empty() {
            return Ok(());
        }
        {
            let (mut state, _) = self.host_parts_mut(node)?;
            for position in positions {
                let generator = &mut state.generators[position];
                let FlowGeneratorKind::Swift(mut sender) = generator.kind else {
                    continue;
                };
                if !sender.pause_parked || image_flow_priority(image, generator.flow)? != priority {
                    continue;
                }
                let fcwnd_before = sender.fcwnd_q16;
                let ncwnd_before = sender.ncwnd_q16;
                let mut next_tick = generator.next_emission.departure_time_ns;
                let mut status = generator.next_emission.status;
                let tick = crate::swift::on_resume(
                    &mut sender,
                    &mut next_tick,
                    &mut status,
                    stop_time_ns,
                    now_ns,
                )
                .map_err(|r| swift::refusal_error(r, node.id, generator.flow, event.payload))?;
                generator.next_emission.departure_time_ns = next_tick;
                generator.next_emission.status = status;
                generator.kind = FlowGeneratorKind::Swift(sender);
                if let Some(time_ns) = tick {
                    timers.push((sender.pacing_timer_payload, time_ns));
                }
                if full {
                    records.push(crate::MechanismTransitionRecord::Swift(Box::new(
                        crate::SwiftTransitionRecord {
                            key: event.key,
                            node: node.id,
                            flow: generator.flow,
                            kind: crate::SwiftTransitionKind::Resume,
                            fcwnd_before_q16: fcwnd_before,
                            fcwnd_after_q16: sender.fcwnd_q16,
                            ncwnd_before_q16: ncwnd_before,
                            ncwnd_after_q16: sender.ncwnd_q16,
                            rtt_ns: None,
                            fabric_delay_ns: None,
                            smoothed_rtt_ns: sender.smoothed_rtt_ns,
                            smoothed_delay_ns: sender.smoothed_delay_ns,
                            inter_packet_gap_ns: sender.inter_packet_gap_ns,
                            rx_buffer_level: 0,
                            used_packets: 0,
                            used_bytes: 0,
                            payload: Some(sender.pacing_timer_payload),
                        },
                    )));
                }
            }
        }
        if full {
            self.mechanism_transitions.extend(records);
        }
        for (payload, time_ns) in timers {
            self.emit_from_host(
                node,
                event,
                ChildEmission {
                    target: node.id,
                    kind: EventKind::PacingTimer,
                    payload,
                    time_ns,
                },
                children,
            )?;
        }
        Ok(())
    }

    #[inline(never)]
    pub(super) fn host_swift_resume_credit(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let stop_time_ns = self.image.stop_time_ns;
        let now_ns = event.key.time_ns;
        let full = self.observation_mode == ObservationMode::Full;
        let mut timers = Vec::new();
        let mut records = Vec::new();
        let positions = self.swift_generator_positions(node)?;
        if positions.is_empty() {
            return Ok(());
        }
        {
            let (mut state, _) = self.host_parts_mut(node)?;
            let Some(credit) = state
                .pfc
                .as_deref()
                .and_then(|pfc| pfc.credit_state())
                .copied()
            else {
                return Ok(());
            };
            for position in positions {
                let generator = &mut state.generators[position];
                let FlowGeneratorKind::Swift(mut sender) = generator.kind else {
                    continue;
                };
                if !sender.pause_parked {
                    continue;
                }
                let needed = if sender.next_psn < sender.total_bytes {
                    credit.packet_units(crate::swift::packet_size(
                        sender.mtu_bytes,
                        sender.total_bytes,
                        sender.next_psn,
                    ))
                } else {
                    0
                };
                if credit.available_credits < needed {
                    continue;
                }
                let fcwnd_before = sender.fcwnd_q16;
                let ncwnd_before = sender.ncwnd_q16;
                let mut next_tick = generator.next_emission.departure_time_ns;
                let mut status = generator.next_emission.status;
                let tick = crate::swift::on_resume(
                    &mut sender,
                    &mut next_tick,
                    &mut status,
                    stop_time_ns,
                    now_ns,
                )
                .map_err(|r| swift::refusal_error(r, node.id, generator.flow, event.payload))?;
                generator.next_emission.departure_time_ns = next_tick;
                generator.next_emission.status = status;
                generator.kind = FlowGeneratorKind::Swift(sender);
                if let Some(time_ns) = tick {
                    timers.push((sender.pacing_timer_payload, time_ns));
                }
                if full {
                    records.push(crate::MechanismTransitionRecord::Swift(Box::new(
                        crate::SwiftTransitionRecord {
                            key: event.key,
                            node: node.id,
                            flow: generator.flow,
                            kind: crate::SwiftTransitionKind::Resume,
                            fcwnd_before_q16: fcwnd_before,
                            fcwnd_after_q16: sender.fcwnd_q16,
                            ncwnd_before_q16: ncwnd_before,
                            ncwnd_after_q16: sender.ncwnd_q16,
                            rtt_ns: None,
                            fabric_delay_ns: None,
                            smoothed_rtt_ns: sender.smoothed_rtt_ns,
                            smoothed_delay_ns: sender.smoothed_delay_ns,
                            inter_packet_gap_ns: sender.inter_packet_gap_ns,
                            rx_buffer_level: 0,
                            used_packets: 0,
                            used_bytes: 0,
                            payload: Some(sender.pacing_timer_payload),
                        },
                    )));
                }
            }
        }
        if full {
            self.mechanism_transitions.extend(records);
        }
        for (payload, time_ns) in timers {
            self.emit_from_host(
                node,
                event,
                ChildEmission {
                    target: node.id,
                    kind: EventKind::PacingTimer,
                    payload,
                    time_ns,
                },
                children,
            )?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
