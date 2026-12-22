//! Host event handlers shared by Scalar and CPU.

use super::*;

struct Activation<'a, 'image, const SPRAY: bool> {
    host: &'a mut TransitionState<'image>,
    node: NodeDescriptor,
    parent: Event,
    causes: PendingCauses,
    children: &'a mut Vec<Event>,
}

impl<const SPRAY: bool> stage::Batch for Activation<'_, '_, SPRAY> {
    fn ready(&mut self) -> Result<Option<PendingCollectiveProgress>, ExecutionError> {
        let (mut state, index) = self.host.host_parts_mut(self.node)?;
        let Some(position) = index.first_ready(&state.generators, &state.stages) else {
            return Ok(None);
        };
        let stage = state
            .stages
            .activate(position)
            .expect("a ready stage carries its record");
        index.refresh_releasable(position, Some(stage));
        let flow = state.generators[position].flow;
        let cause = self.causes.take(flow, &mut self.host.stage_probe).ok_or(
            ExecutionError::UnexpectedGeneratorEmission {
                node: self.node.id,
                flow,
                payload: self.parent.payload,
            },
        )?;
        Ok(Some(cause))
    }

    fn prepare(&mut self, flow: FlowId) -> Result<stage::Publication, ExecutionError> {
        self.host
            .activate_wrapped_stage(self.node, self.parent, flow)
    }

    fn record(
        &mut self,
        cause: PendingCollectiveProgress,
        ordinal: u64,
        activated: bool,
    ) -> Result<(), ExecutionError> {
        self.host
            .push_stage_progress(self.node, self.parent, cause, ordinal, activated)
    }

    fn publish(&mut self, plan: stage::Publication) -> Result<(), ExecutionError> {
        match plan {
            stage::Publication::Tcp(plan) => {
                self.host
                    .install_tcp_attempts::<SPRAY>(self.node, self.parent, plan, self.children)
            }
            stage::Publication::Timer(None) => Ok(()),
            stage::Publication::Timer(Some((packet, child))) => {
                self.host
                    .insert_packet(packet, Some(self.parent.key.time_ns))?;
                self.host
                    .emit_from_host(self.node, self.parent, child, self.children)
            }
            stage::Publication::Pace(child) => {
                self.host
                    .emit_from_host(self.node, self.parent, child, self.children)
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
        let mut batch = Activation::<SPRAY> {
            host: self,
            node,
            parent,
            causes,
            children,
        };
        let ordinal = stage::activate(node.id, &mut batch)?;
        // Unused causes follow every release of this event in push order.
        let mut remaining =
            std::mem::take(&mut batch.causes).into_remaining(&mut batch.host.stage_probe);
        stage::finish_progress(node.id, &mut batch, ordinal, || remaining.next())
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
        let opening = {
            let (state, index) = self.host_parts_mut(node)?;
            let position = index
                .first_generator(flow)
                .ok_or(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow,
                })?;
            stage::opening(
                &state.generators[position].kind,
                state.stages.stage(position),
            )
        };
        match opening {
            Some(stage::Opening::Timer(timer)) => {
                self.start_compute_stage(node, parent, flow, timer)
            }
            Some(stage::Opening::Roce) => self.start_roce_stage(node, parent, flow),
            Some(stage::Opening::Tcp) => self
                .prepare_tcp_attempts(node, flow, parent.key.time_ns, tcp::Request::START)
                .map(stage::Publication::Tcp),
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
        let (mut state, index) = self.host_parts_mut(node)?;
        let position = index
            .first_generator(flow)
            .ok_or(ExecutionError::UnknownGenerator {
                node: node.id,
                flow,
            })?;
        let child = stage::start_roce(&mut state.generators[position], node.id, parent.key.time_ns)
            .ok_or(ExecutionError::UnexpectedGeneratorEmission {
                node: node.id,
                flow,
                payload: parent.payload,
            })?;
        if self.has_selective_roce {
            self.arm_selective_roce_stage(node, flow, position)?;
        }
        Ok(stage::Publication::Pace(child))
    }

    #[cold]
    #[inline(never)]
    fn arm_selective_roce_stage(
        &mut self,
        node: NodeDescriptor,
        flow: FlowId,
        position: usize,
    ) -> Result<(), ExecutionError> {
        let (mut state, _) = self.host_parts_mut(node)?;
        if let (Some(sel), FlowGeneratorKind::Roce(roce)) = (
            selective::find_sender(state.roce_selective, flow),
            state.generators[position].kind,
        ) {
            state.generators[position].next_emission.status =
                crate::roce_selective::selective_armed_status(&roce, sel);
        }
        Ok(())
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
        let request = {
            let (mut state, index) = self.host_parts_mut(node)?;
            let start = timer.start(
                node.id,
                flow,
                parent.key.time_ns,
                stop_time_ns,
                node_count,
                state.next_payload_seq,
            )?;
            let position = index
                .first_generator(flow)
                .ok_or(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow,
                })?;
            state.generators[position].next_emission = start.next;
            start.request
        };
        Ok(stage::Publication::Timer(request))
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
                &state.generators,
                &mut state.stages,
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
                &state.generators,
                &mut state.stages,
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
        event: Event,
        packet: PacketDescriptor,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let mut causes = PendingCauses::default();
        {
            let (mut state, index) = self.host_parts_mut(node)?;
            record_inbound_progress(
                &state.generators,
                &mut state.stages,
                index,
                packet.flow,
                stage::arrival(packet.size_bytes),
                node.id,
                &mut causes,
            )?;
        }
        self.mark_terminal(event.payload)?;
        if !causes.is_empty() {
            self.activate_ready_collectives::<SPRAY>(node, event, causes, children)?;
        }
        Ok(())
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
        let (state, index) = self.host_parts_mut(node)?;
        let position = index
            .first_generator(flow)
            .ok_or(ExecutionError::UnknownGenerator {
                node: node.id,
                flow,
            })?;
        let invalid = ExecutionError::UnexpectedGeneratorEmission {
            node: node.id,
            flow,
            payload: parent.payload,
        };
        let stage = state.stages.stage(position).ok_or(invalid)?;
        let record = collective_progress_record(
            CollectiveProgressContext {
                key: parent.key,
                ordinal,
                node: node.id,
                stop_time_ns,
                activated,
            },
            cause,
            &state.generators[position],
            stage,
        );
        stage::append_progress(&mut self.mechanism_transitions, record).ok_or(invalid)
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
        event: Event,
        header: crate::PfcHeader,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let image = self.image;
        let (state, _) = self.host_parts_mut(node)?;
        let pause = pfc::reception::controlled(
            node.id,
            match state.pfc.as_deref_mut() {
                Some(port) if port.is_pfc() => Some(port),
                _ => None,
            },
        )?;
        let step = pfc::reception::host(
            event,
            header,
            image.stop_time_ns,
            &pause.paused_by_controller,
            &pause.pause_parked,
            |set| {
                let mut positions = set.iter().copied();
                move || positions.next()
            },
            *state.in_service,
            *state.tx_ready_pending,
            *state.next_origin_seq,
            state.queue.as_slices(),
            state.generators,
            |id| resident_packet(state.packets, id),
            |id| image_flow(image, id),
            children,
        );
        step.store(
            &mut pause.paused_by_controller,
            &mut pause.pause_parked,
            state.tx_ready_pending,
            state.next_origin_seq,
        )
        .finish(self)
    }

    #[cold]
    #[inline(never)]
    fn host_pfc_remote_arrival_selective(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        header: crate::PfcHeader,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let image = self.image;
        let (mut state, _) = self.host_parts_mut(node)?;
        let pause = pfc::reception::controlled(node.id, state.pfc.as_deref_mut())?;
        let p = usize::from(header.priority);
        let before_controllers: Vec<NodeId> =
            pause.paused_by_controller[p].iter().copied().collect();
        let mut paused_mask = pfc::reception::mask(&pause.paused_by_controller);
        let controller = event.key.origin_node;
        let action = if header.pause {
            pause.paused_by_controller[p].insert(controller);
            crate::PfcControlAction::Pause
        } else {
            pause.paused_by_controller[p].remove(&controller);
            crate::PfcControlAction::Resume
        };
        let after_controllers: Vec<NodeId> =
            pause.paused_by_controller[p].iter().copied().collect();
        let released = !before_controllers.is_empty() && after_controllers.is_empty();
        paused_mask[p] = !after_controllers.is_empty();
        let control_record = crate::PfcControlTransitionRecord {
            key: event.key,
            node: event.target,
            queue_id: 0,
            controlled_link: header.controlled_link,
            controller,
            priority: header.priority,
            action,
            before_controllers,
            after_controllers,
        };
        let mut records = Vec::new();
        let mut timers = Vec::new();
        let mut ready = None;
        let mut result = Ok(());
        if released {
            let (left, right) = state.queue.as_slices();
            let mut first = None;
            let mut scan_err = None;
            for &payload in left.iter().chain(right.iter()) {
                match pfc::reception::class(
                    payload,
                    &|pid| resident_packet(state.packets, pid),
                    &|fid| image_flow(image, fid),
                ) {
                    Ok(class) => {
                        if !paused_mask[class] {
                            first = Some(payload);
                            break;
                        }
                    }
                    Err(err) => {
                        scan_err = Some(err);
                        break;
                    }
                }
            }
            if let Some(err) = scan_err {
                result = Err(err);
            } else {
                if state.in_service.is_none() && !*state.tx_ready_pending {
                    if let Some(payload) = first {
                        *state.tx_ready_pending = true;
                        ready = Some(payload);
                    }
                }
                let positions: Vec<usize> = pause.pause_parked[p].iter().copied().collect();
                pause.pause_parked[p].clear();
                for position in positions {
                    let mut generator = state.generators[position];
                    let r = match selective::find_sender(state.roce_selective, generator.flow) {
                        Some(sel) => selective::resume_one(
                            event,
                            image.stop_time_ns,
                            &mut generator,
                            sel,
                            &|fid| image_flow_priority(image, fid),
                            &mut records,
                        ),
                        None => pfc::resume::restart_one(
                            event,
                            image.stop_time_ns,
                            &mut generator,
                            &|fid| image_flow_priority(image, fid),
                            &mut records,
                        ),
                    };
                    state.generators.set(position, generator);
                    match r {
                        Ok(Some(timer)) => timers.push(timer),
                        Ok(None) => {}
                        Err(err) => {
                            result = Err(err);
                            break;
                        }
                    }
                }
                if result.is_ok() {
                    result =
                        pfc::resume::issue(event, state.next_origin_seq, ready, &timers, children);
                }
            }
        }
        if self.observation_mode == ObservationMode::Full {
            self.mechanism_transitions
                .push(crate::MechanismTransitionRecord::PfcControl(control_record));
            self.mechanism_transitions.extend(records);
        }
        self.mark_terminal(event.payload)?;
        result
    }

    /// Hop-by-hop credit return arriving at a host's egress. Reuses the host-link PFC
    /// park/unpark path: adds returned credits, schedules `TxReady` when the head packet is now
    /// eligible, and restarts credit-parked RoCE queue pairs in canonical `FlowId` order.
    #[cold]
    #[inline(never)]
    fn host_credit_return_arrival(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        header: crate::CreditReturnHeader,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let image = self.image;
        let credit = {
            let (state, _) = self.host_parts_mut(node)?;
            let credit = match state.pfc.as_deref_mut() {
                Some(link) => link.credit_state_mut(),
                None => None,
            }
            .ok_or(ExecutionError::InvalidSchedulerState(node.id))?;
            credit::refund(node.id, state.egress_link, credit, header)?;
            *credit
        };
        self.mark_terminal(event.payload)?;
        let (state, _) = self.host_parts_mut(node)?;
        let head =
            pfc::host::credit_head(state.queue, credit, |id| resident_packet(state.packets, id))?;
        let ready_payload = credit::claim(
            head.map(|(id, _)| id),
            *state.in_service,
            state.tx_ready_pending,
        );

        // Select against the same balance across all classes. Only the selected
        // positions are unparked, in canonical generator order.
        let sets = &mut state
            .pfc
            .as_deref_mut()
            .ok_or(ExecutionError::InvalidSchedulerState(node.id))?
            .pause_parked;
        let mut parked = sets
            .iter()
            .enumerate()
            .flat_map(|(class, set)| set.iter().map(move |&position| (position, class)));
        let mut eligible =
            credit::wakeups(node.id, credit, || parked.next(), |i| &state.generators[i])?;
        eligible.sort_unstable_by_key(|&(position, _)| position);
        let mut selected = eligible.into_iter();
        let mut restarts = Vec::new();
        let mut records = Vec::new();
        pfc::resume::restart_all(
            event,
            image.stop_time_ns,
            state.generators,
            || selected.next().map(|entry| credit::take(entry, sets)),
            |flow| image_flow_priority(image, flow),
            &mut records,
            &mut restarts,
        )?;
        if self.observation_mode == ObservationMode::Full {
            self.mechanism_transitions.extend(records);
        }
        let (state, _) = self.host_parts_mut(node)?;
        pfc::resume::issue(
            event,
            state.next_origin_seq,
            ready_payload,
            &restarts,
            children,
        )
    }

    #[cold]
    #[inline(never)]
    fn host_credit_return_arrival_dispatch_selective(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        header: crate::CreditReturnHeader,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        if self.host_state(node)?.roce_selective.is_none() {
            return self.host_credit_return_arrival(node, event, header, children);
        }
        let credit = {
            let (state, _) = self.host_parts_mut(node)?;
            let credit = match state.pfc.as_deref_mut() {
                Some(link) => link.credit_state_mut(),
                None => None,
            }
            .ok_or(ExecutionError::InvalidSchedulerState(node.id))?;
            credit::refund(node.id, state.egress_link, credit, header)?;
            *credit
        };
        self.mark_terminal(event.payload)?;
        self.host_credit_return_arrival_selective(node, event, credit, children)
    }

    #[cold]
    #[inline(never)]
    fn host_credit_return_arrival_selective(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        credit: crate::CreditEgressState,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let image = self.image;
        let (mut state, _) = self.host_parts_mut(node)?;
        let head =
            pfc::host::credit_head(state.queue, credit, |id| resident_packet(state.packets, id))?;
        let ready_payload = credit::claim(
            head.map(|(id, _)| id),
            *state.in_service,
            state.tx_ready_pending,
        );
        let sets = &mut state
            .pfc
            .as_deref_mut()
            .ok_or(ExecutionError::InvalidSchedulerState(node.id))?
            .pause_parked;
        let mut eligible = Vec::new();
        for (class, set) in sets.iter().enumerate() {
            for &position in set {
                let generator = &state.generators[position];
                let FlowGeneratorKind::Roce(sender) = generator.kind else {
                    return Err(ExecutionError::InvalidSchedulerState(node.id));
                };
                let needed = match selective::find_sender(state.roce_selective, generator.flow) {
                    Some(sel) => {
                        crate::roce_selective::next_ordinal(&sender, sel).map_or(0, |ord| {
                            credit.packet_units(crate::roce_selective::size_of_ord(
                                sender.pacer.mtu_bytes,
                                sender.pacer.total_bytes,
                                ord,
                            ))
                        })
                    }
                    None => {
                        if sender.next_psn < sender.pacer.total_bytes {
                            credit.packet_units(crate::roce::packet_size(&sender, sender.next_psn))
                        } else {
                            0
                        }
                    }
                };
                if credit.available_credits >= needed {
                    eligible.push((position, class));
                }
            }
        }
        eligible.sort_unstable_by_key(|&(position, _)| position);
        let mut restarts = Vec::new();
        let mut records = Vec::new();
        for (position, class) in eligible {
            sets[class].remove(&position);
            let mut generator = state.generators[position];
            let timer = match selective::find_sender(state.roce_selective, generator.flow) {
                Some(sel) => selective::resume_one(
                    event,
                    image.stop_time_ns,
                    &mut generator,
                    sel,
                    &|flow| image_flow_priority(image, flow),
                    &mut records,
                )?,
                None => pfc::resume::restart_one(
                    event,
                    image.stop_time_ns,
                    &mut generator,
                    &|flow| image_flow_priority(image, flow),
                    &mut records,
                )?,
            };
            state.generators.set(position, generator);
            if let Some(timer) = timer {
                restarts.push(timer);
            }
        }
        if self.observation_mode == ObservationMode::Full {
            self.mechanism_transitions.extend(records);
        }
        let (state, _) = self.host_parts_mut(node)?;
        pfc::resume::issue(
            event,
            state.next_origin_seq,
            ready_payload,
            &restarts,
            children,
        )
    }

    pub(super) fn host_remote_arrival<const HPCC: bool, const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
        #[cfg(feature = "viz")] tap: &mut impl crate::viz::Drain,
    ) -> Result<(), ExecutionError> {
        let packet = self.packet(event.payload)?;
        #[cfg(feature = "viz")]
        if matches!(packet.kind, PacketKind::Pfc(_)) {
            tap.pfc_received();
        }
        if self.has_selective_roce
            && self.host_remote_arrival_maybe_selective::<SPRAY>(node, &event, &packet, children)?
        {
            return Ok(());
        }
        let flow = self.flow(packet.flow)?;
        let (flow_id, flow_source, flow_target) = (flow.id, flow.source, flow.target);
        // Select the TCP handler as part of the existing endpoint check.
        // Both directions reuse this flow lookup, including on mixed hosts.
        match packet.kind {
            PacketKind::TcpData(header) => {
                return if tcp::arrival_profile(node.id, flow_target, flow_id, flow.dctcp)? {
                    self.host_tcp_data_arrival::<SPRAY, true>(node, event, packet, header, children)
                } else {
                    self.host_tcp_data_arrival::<SPRAY, false>(
                        node, event, packet, header, children,
                    )
                };
            }
            PacketKind::TcpAck(header) => {
                return if tcp::arrival_profile(node.id, flow_source, flow_id, flow.dctcp)? {
                    self.host_tcp_ack_arrival::<SPRAY, true>(node, event, packet, header, children)
                } else {
                    self.host_tcp_ack_arrival::<SPRAY, false>(node, event, packet, header, children)
                };
            }
            PacketKind::DcqcnCnp(header) => {
                return self.host_dcqcn_cnp_arrival::<SPRAY>(node, event, packet, header);
            }
            PacketKind::RoceData(header) => {
                return self.host_roce_data_arrival(node, event, packet, header, children);
            }
            PacketKind::RoceAck(header) => {
                return self
                    .host_roce_feedback_arrival(node, event, packet, header, false, children);
            }
            PacketKind::RoceNack(header) => {
                return self
                    .host_roce_feedback_arrival(node, event, packet, header, true, children);
            }
            PacketKind::HpccData(header) if HPCC => {
                return self.host_hpcc_data_arrival(node, event, packet, header, children);
            }
            PacketKind::HpccAck(header) if HPCC => {
                return self
                    .host_hpcc_feedback_arrival(node, event, packet, header, false, children);
            }
            PacketKind::HpccNack(header) if HPCC => {
                return self
                    .host_hpcc_feedback_arrival(node, event, packet, header, true, children);
            }
            // Keep PFC after the triggering flow lookup to preserve TCP/CNP inlining
            // in `dispatch` (see `hostpfc-impl/tooling/inline-probe/`).
            PacketKind::Pfc(header) => {
                return self.host_pfc_remote_arrival(node, event, header, children);
            }
            PacketKind::CreditReturn(header) => {
                return self.host_credit_return_arrival(node, event, header, children);
            }
            PacketKind::StageNotify => {
                return self.host_notify_arrival::<SPRAY>(node, event, packet, children);
            }
            _ => {}
        }
        if matches!(packet.kind, PacketKind::Data)
            && self
                .host_state(node)?
                .dcqcn_receivers_slice()
                .iter()
                .any(|receiver| receiver.flow == packet.flow)
        {
            return self.host_dcqcn_data_arrival::<SPRAY>(node, event, packet, children);
        }
        let expected_target = if packet.kind.is_data() {
            flow_target
        } else {
            flow_source
        };
        let (disposition, feedback_action) = {
            let state = self.host_state_mut(node)?;
            let feedback_generator = packet
                .kind
                .is_feedback()
                .then(|| {
                    state
                        .generators
                        .iter_mut()
                        .find(|generator| generator.flow == packet.flow)
                })
                .flatten();
            if let Some(generator) = feedback_generator {
                (
                    ArrivalDisposition::Feedback,
                    apply_generator_feedback(generator, node.id)?,
                )
            } else {
                if expected_target != node.id {
                    return Err(ExecutionError::FlowRouteMiss {
                        flow: flow_id,
                        node: node.id,
                    });
                }
                state.received_packets = state
                    .received_packets
                    .checked_add(1)
                    .ok_or(ExecutionError::CounterOverflow(node.id))?;
                (ArrivalDisposition::Delivered, GeneratorFeedbackAction::None)
            }
        };
        if SPRAY && packet.kind == PacketKind::Feedback && packet.ecn_marked {
            if let Some(ev) = self.spray_packet_choice(packet.id) {
                self.spray_record_marked_feedback(packet.flow, event.key.time_ns, ev)?;
            }
        }
        record::arrival(self, node.id, packet, event.key, disposition)?;
        self.mark_terminal_mode::<SPRAY>(event.payload)?;
        if let GeneratorFeedbackAction::Emit { flow, size_bytes } = feedback_action {
            self.emit_feedback_driven_packet::<SPRAY>(node, event, flow, size_bytes, children)?;
        }
        Ok(())
    }

    fn host_dcqcn_data_arrival<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        packet: PacketDescriptor,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let flow = self.flow(packet.flow)?;
        if flow.target != node.id {
            return Err(ExecutionError::FlowRouteMiss {
                flow: flow.id,
                node: node.id,
            });
        }
        let echoed = if SPRAY {
            self.spray_packet_choice(packet.id)
        } else {
            None
        };
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let cnp = {
            let state = self.host_state_mut(node)?;
            let receiver = state
                .dcqcn_receivers
                .as_deref_mut()
                .unwrap_or(&mut [])
                .iter_mut()
                .find(|receiver| receiver.flow == packet.flow)
                .ok_or(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow: packet.flow,
                })?;
            dcqcn::notify(
                node.id,
                node_count,
                event,
                packet,
                receiver,
                &mut state.received_packets,
                &mut state.next_payload_seq,
                &mut state.sourced_packets,
                state.in_service,
                &mut state.tx_ready_pending,
            )?
        };
        record::arrival(
            self,
            node.id,
            packet,
            event.key,
            ArrivalDisposition::Delivered,
        )?;
        self.mark_terminal_mode::<SPRAY>(packet.id)?;
        if let Some((cnp, schedule_ready)) = cnp {
            self.insert_packet(cnp, Some(event.key.time_ns))?;
            if SPRAY {
                if let Some(val) = echoed {
                    self.install_spray_choice(cnp.id, val);
                }
            }
            self.enqueue_source_packet(node, &cnp, event.key.time_ns)?;
            record::sourced(self, node.id, cnp)?;
            if schedule_ready {
                self.emit_from_host(
                    node,
                    event,
                    ChildEmission {
                        target: node.id,
                        kind: EventKind::TxReady,
                        payload: cnp.id,
                        time_ns: event.key.time_ns,
                    },
                    children,
                )?;
            }
        }
        Ok(())
    }

    fn host_dcqcn_cnp_arrival<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        packet: PacketDescriptor,
        _header: crate::DcqcnCnpHeader,
    ) -> Result<(), ExecutionError> {
        let flow = self.flow(packet.flow)?;
        if flow.source != node.id {
            return Err(ExecutionError::FlowRouteMiss {
                flow: flow.id,
                node: node.id,
            });
        }
        if SPRAY {
            if let Some(ev) = self.spray_packet_choice(packet.id) {
                self.spray_record_marked_feedback(packet.flow, event.key.time_ns, ev)?;
            }
        }
        let transition = {
            // Keyed: a host can hold many queue pairs (the first generator of the flow is the
            // one the retired linear find returned).
            let (mut state, index) = self.host_parts_mut(node)?;
            let position =
                index
                    .first_generator(packet.flow)
                    .ok_or(ExecutionError::UnknownGenerator {
                        node: node.id,
                        flow: packet.flow,
                    })?;
            dcqcn::feedback(event, node.id, packet.flow, &mut state.generators[position])?
        };
        if self.observation_mode == ObservationMode::Full {
            self.mechanism_transitions
                .extend(transition.map(crate::MechanismTransitionRecord::Dcqcn));
        }
        record::arrival(
            self,
            node.id,
            packet,
            event.key,
            ArrivalDisposition::Feedback,
        )?;
        self.mark_terminal_mode::<SPRAY>(packet.id)
    }

    fn host_tcp_data_arrival<const SPRAY: bool, const DCTCP: bool>(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        packet: PacketDescriptor,
        header: TcpDataHeader,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let echoed = if SPRAY {
            self.spray_packet_choice(packet.id)
        } else {
            None
        };
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let (ack, stage_causes) = {
            let (mut state, index) = self.host_parts_mut(node)?;
            let receiver = &mut state.tcp_receivers[index.first_receiver(packet.flow).ok_or(
                ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow: packet.flow,
                },
            )?];
            let advanced = tcp::receive(node.id, receiver, header.sequence, packet.size_bytes)?;
            // Every segment of a pending inbound predecessor is certified, including duplicate and
            // out-of-order ones that do not advance the frontier, so the certificate can replay
            // the receiver exactly.
            let mut stage_causes = PendingCauses::default();
            record_inbound_progress(
                &state.generators,
                &mut state.stages,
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
                packet,
                header.sent_time_ns,
                DCTCP,
                receiver,
                state.next_payload_seq,
                state.received_packets,
                state.sourced_packets,
            )?;
            (ack, stage_causes)
        };
        record::arrival(
            self,
            node.id,
            packet,
            event.key,
            ArrivalDisposition::Delivered,
        )?;
        self.mark_terminal_mode::<SPRAY>(packet.id)?;
        self.insert_packet(ack, Some(event.key.time_ns))?;
        if SPRAY {
            if let Some(val) = echoed {
                self.install_spray_choice(ack.id, val);
            }
        }
        self.enqueue_source_packet(node, &ack, event.key.time_ns)?;
        record::sourced(self, node.id, ack)?;
        let (state, _) = self.host_parts_mut(node)?;
        let ready = source::claim(*state.in_service, state.tx_ready_pending).then_some(ack.id);
        tcp::issue(node.id, event, None, ready, state.next_origin_seq, children)?;
        if !stage_causes.is_empty() {
            self.activate_ready_collectives::<SPRAY>(node, event, stage_causes, children)?;
        }
        Ok(())
    }

    fn host_tcp_ack_arrival<const SPRAY: bool, const DCTCP: bool>(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        packet: PacketDescriptor,
        header: TcpAckHeader,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        if SPRAY && DCTCP && packet.ecn_marked {
            if let Some(ev) = self.spray_packet_choice(packet.id) {
                self.spray_record_marked_feedback(packet.flow, event.key.time_ns, ev)?;
            }
        }
        record::arrival(
            self,
            node.id,
            packet,
            event.key,
            ArrivalDisposition::Feedback,
        )?;
        self.mark_terminal_mode::<SPRAY>(packet.id)?;

        let feedback = {
            let (mut state, index) = self.host_parts_mut(node)?;
            let position =
                index
                    .first_generator(packet.flow)
                    .ok_or(ExecutionError::UnknownGenerator {
                        node: node.id,
                        flow: packet.flow,
                    })?;
            let is_stage = state.stages.stage(position).is_some();
            tcp::feedback::<DCTCP>(
                node.id,
                event.key,
                packet.flow,
                tcp::Ack {
                    acknowledgment: header.acknowledgment,
                    echoed_sent_time_ns: header.echoed_sent_time_ns,
                    ece: DCTCP & packet.ecn_marked,
                },
                is_stage,
                &mut state.generators[position],
            )?
        };
        let mut stage_causes = PendingCauses::default();
        if feedback.stage_completed {
            // The ACK echoes when its triggering segment was sent and how large it was, so the
            // sender can certify the unloaded round trip that segment and this ACK needed: every
            // link of both routes serializes and propagates them at least once.
            let (route, reverse_route) = {
                let descriptor = self.flow(packet.flow)?;
                (descriptor.route.clone(), descriptor.reverse_route.clone())
            };
            let mut unloaded_round_trip_ns = 0_u64;
            for (links, bytes) in [
                (&route, header.acknowledged_bytes),
                (&reverse_route, packet.size_bytes),
            ] {
                for link in links {
                    let delay = self
                        .link(*link)?
                        .delay_ns(bytes)
                        .map_err(|_| ExecutionError::GeneratorTimeOverflow(packet.flow))?;
                    unloaded_round_trip_ns = unloaded_round_trip_ns
                        .checked_add(delay)
                        .ok_or(ExecutionError::GeneratorTimeOverflow(packet.flow))?;
                }
            }
            let completion = CompletionSignal {
                ack_number: feedback
                    .through
                    .expect("a completing ACK advances the sender"),
                origin_ns: header.echoed_sent_time_ns,
                delay_ns: unloaded_round_trip_ns,
            };
            let (mut state, index) = self.host_parts_mut(node)?;
            complete_local_successors(
                &state.generators,
                &mut state.stages,
                index,
                packet.flow,
                completion,
                &mut stage_causes,
            );
        }
        tcp::commit(
            &mut self.tcp_sent_segments,
            &mut self.superseded_timers,
            &mut self.tcp_transitions,
            node.id,
            packet.flow,
            self.observation_mode == ObservationMode::Full,
            &feedback,
        )
        .map_err(tcp_segment_conflict_error)?;
        if let Some(request) = feedback.request {
            let plan = self.prepare_tcp_attempts(node, packet.flow, event.key.time_ns, request)?;
            self.install_tcp_attempts::<SPRAY>(node, event, plan, children)?;
        }
        if !stage_causes.is_empty() {
            self.activate_ready_collectives::<SPRAY>(node, event, stage_causes, children)?;
        }
        Ok(())
    }

    #[inline(always)]
    pub(super) fn dispatch_host_retransmission_timeout<const HPCC: bool, const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        if self.has_selective_roce {
            return self.host_retransmission_timeout_selective::<SPRAY>(node, event, children);
        }
        self.host_retransmission_timeout::<HPCC, SPRAY, false>(node, event, children)
    }

    #[cold]
    #[inline(never)]
    fn host_retransmission_timeout_selective<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        self.host_retransmission_timeout::<false, SPRAY, true>(node, event, children)
    }

    #[inline(always)]
    fn host_retransmission_timeout<const HPCC: bool, const SPRAY: bool, const SELECTIVE: bool>(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let timed_out = tcp::expire(&mut self.host_state_mut(node)?.generators, node.id, event);
        if timed_out.is_none()
            && self.packets.get(&event.payload).is_some_and(|resident| {
                matches!(resident.descriptor.kind, PacketKind::RocePacingTimer)
            })
        {
            return if SELECTIVE {
                self.host_roce_timeout_dispatch_selective(node, event, children)
            } else {
                self.host_roce_timeout(node, event, children)
            };
        }
        if HPCC
            && timed_out.is_none()
            && self.packets.get(&event.payload).is_some_and(|resident| {
                matches!(resident.descriptor.kind, PacketKind::HpccPacingTimer)
            })
        {
            return self.host_hpcc_timeout(node, event, children);
        }
        let Some((flow, sequence, transition)) = timed_out else {
            // Eager removal leaves only imported timer identities eligible for lazy retirement.
            #[cfg(debug_assertions)]
            debug_assert!(
                self.imported_timeout(event),
                "superseded retransmission timeout {:?} survived its disarm transition",
                event.key
            );
            return Ok(());
        };
        if self.observation_mode == ObservationMode::Full {
            self.tcp_transitions.push(transition);
        }
        let plan = self.prepare_tcp_attempts(
            node,
            flow,
            event.key.time_ns,
            tcp::Request {
                retry: Some(sequence),
                fill: false,
                reserved: false,
            },
        )?;
        self.install_tcp_attempts::<SPRAY>(node, event, plan, children)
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
    // The library model of `?` drops the borrow that the view holds.
    #[allow(clippy::question_mark)]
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
    // The library model of `?` drops the borrow that the view holds.
    #[allow(clippy::question_mark)]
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
        event: Event,
        packet: PacketDescriptor,
        header: crate::RoceAckHeader,
        nack: bool,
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
        let (mut state, index) = self.host_parts_mut(node)?;
        let position =
            index
                .first_generator(packet.flow)
                .ok_or(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow: packet.flow,
                })?;
        let generator = &mut state.generators[position];
        let FlowGeneratorKind::Roce(mut roce) = generator.kind else {
            return Err(ExecutionError::UnknownGenerator {
                node: node.id,
                flow: packet.flow,
            });
        };
        qp::note_feedback(generator, node.id)?;
        let before = pfc::host::snapshot(full, generator, &roce);
        let update = qp::feedback(
            generator,
            &mut roce,
            node.id,
            event,
            packet,
            header,
            nack,
            stop_time_ns,
            full,
        );
        let ((timers, dcqcn_transition, snd_una_before), record) = pfc::host::respond(
            event,
            flow,
            Some((nack, header)),
            position,
            &mut state.generators,
            state.pfc.as_deref_mut().map(|port| &mut port.pause_parked),
            &roce,
            before,
            update,
        )?;
        // A collective stage completes on the ACK that brings the cumulative acknowledgment
        // to its total; a NACK carries the receiver's frontier, which stays
        // below the total, and later ACKs at the total are stale, so exactly one ACK does.
        // The stage record is read only then, once per pair.
        let total = roce.pacer.total_bytes;
        let completed_stage = (snd_una_before < total
            && roce.snd_una >= total
            && state.stages.stage(position).is_some())
        .then_some(header.acknowledgment);
        let token = roce.pacing_timer_payload;
        if let Some(deadline_ns) = timers.superseded_ns {
            self.superseded_timers.push(SupersededTimer {
                target: node.id,
                payload: token,
                deadline_ns,
            });
        }
        pfc::host::publish(
            full,
            dcqcn_transition,
            record,
            &mut self.mechanism_transitions,
        );
        self.emit_roce_timers(
            node,
            event,
            token,
            timers.tick_ns,
            timers.timer_ns,
            children,
        )?;
        if let Some(acknowledgment) = completed_stage {
            // The ACK echoes the send time and size of the data packet it answers, so the stage
            // certifies the unloaded round trip they needed, as a TCP stage does.
            let completion = CompletionSignal {
                ack_number: acknowledgment,
                origin_ns: header.echoed_sent_time_ns,
                delay_ns: unloaded_round_trip_ns(
                    self.image,
                    packet.flow,
                    u64::from(header.acknowledged_bytes),
                    packet.size_bytes,
                )?,
            };
            let mut stage_causes = PendingCauses::default();
            {
                let (mut state, index) = self.host_parts_mut(node)?;
                complete_local_successors(
                    &state.generators,
                    &mut state.stages,
                    index,
                    packet.flow,
                    completion,
                    &mut stage_causes,
                );
            }
            if !stage_causes.is_empty() {
                self.activate_ready_collectives::<false>(node, event, stage_causes, children)?;
            }
        }
        Ok(())
    }

    /// A RoCE queue pair's retransmission timeout: Go-back-N rewinds to
    /// the cumulative acknowledgment, the fixed timeout re-arms, and a parked pacer restarts.
    // Out of line: queue-pair transitions must not grow the shared `dispatch` that every
    // event of every image runs through.
    #[inline(never)]
    fn host_roce_timeout(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let flow = self.packet(event.payload)?.flow;
        let now = event.key.time_ns;
        let stop_time_ns = self.image.stop_time_ns;
        let full = self.observation_mode == ObservationMode::Full;
        let descriptor = image_flow(self.image, flow)?;
        let (timer_ns, tick_ns, record, dcqcn_transition) = {
            let (mut state, index) = self.host_parts_mut(node)?;
            let position = index
                .first_generator(flow)
                .ok_or(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow,
                })?;
            let generator = &mut state.generators[position];
            let FlowGeneratorKind::Roce(mut roce) = generator.kind else {
                return Err(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow,
                });
            };
            if !qp::live_timeout(generator, &roce, event) {
                // Only an imported timeout can arrive unarmed. Disarming a live timer removes its
                // event in the same transition.
                #[cfg(debug_assertions)]
                debug_assert!(
                    self.imported_timeout(event),
                    "superseded RoCE retransmission timeout {:?} survived its disarm transition",
                    event.key
                );
                return Ok(());
            }
            let before = pfc::host::snapshot(full, generator, &roce);
            // A phase-1 transition: the controller instants at or before `now` apply before the
            // restart settles the pacer's prediction. An armed timeout implies an
            // incomplete pair.
            let dcqcn_transition =
                pfc::host::phase_one(event, flow, full, false, &mut roce.controller);
            let update = qp::timeout(generator, &mut roce, flow, now, stop_time_ns);
            let ((deadline, tick_ns), record) = pfc::host::respond(
                event,
                descriptor,
                None,
                position,
                &mut state.generators,
                state.pfc.as_deref_mut().map(|port| &mut port.pause_parked),
                &roce,
                before,
                update,
            )?;
            (Some(deadline), tick_ns, record, dcqcn_transition)
        };
        pfc::host::publish(
            full,
            dcqcn_transition,
            record,
            &mut self.mechanism_transitions,
        );
        self.emit_roce_timers(node, event, event.payload, tick_ns, timer_ns, children)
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
        event: Event,
        packet: PacketDescriptor,
        header: crate::HpccDataHeader,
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
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let (step, stage_causes) = {
            let (mut state, index) = self.host_parts_mut(node)?;
            let hpcc_state = state
                .pfc
                .as_deref_mut()
                .and_then(crate::HostPfcState::hpcc_state_mut)
                .ok_or(ExecutionError::InconsistentRocePacket {
                    flow: packet.flow,
                    payload: packet.id,
                })?;
            let mut int_record = crate::hpcc::live_int_remove(&mut hpcc_state.live_int, packet.id)
                .ok_or(ExecutionError::InconsistentRocePacket {
                    flow: packet.flow,
                    payload: packet.id,
                })?;
            let unknown = ExecutionError::UnknownGenerator {
                node: node.id,
                flow: packet.flow,
            };
            let receivers = state.roce_receivers.as_deref_mut().ok_or(unknown)?;
            let position = receivers
                .binary_search_by_key(&packet.flow, |receiver| receiver.flow)
                .map_err(|_| unknown)?;
            let receiver = &mut receivers[position];
            let step = hpcc::receive_data(
                node.id,
                node_count,
                receiver,
                packet,
                header,
                now,
                state.received_packets,
                state.next_payload_seq,
                state.sourced_packets,
                state.in_service.is_none(),
                state.tx_ready_pending,
            )?;
            let mut stage_causes = PendingCauses::default();
            record_inbound_progress(
                &state.generators,
                &mut state.stages,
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
                let hpcc_state = state
                    .pfc
                    .as_deref_mut()
                    .and_then(crate::HostPfcState::hpcc_state_mut)
                    .ok_or(ExecutionError::InconsistentRocePacket {
                        flow: packet.flow,
                        payload: reply.id,
                    })?;
                if !crate::hpcc::live_int_insert(&mut hpcc_state.live_int, int_record) {
                    return Err(ExecutionError::DuplicatePayload(reply.id));
                }
            }
            (step, stage_causes)
        };
        record::arrival(
            self,
            node.id,
            packet,
            event.key,
            ArrivalDisposition::Delivered,
        )?;
        self.mark_terminal(packet.id)?;
        if let Some(reply) = step.feedback {
            self.insert_packet(reply, Some(now))?;
            self.enqueue_source_packet(node, &reply, now)?;
            record::sourced(self, node.id, reply)?;
            if step.ready {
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
        if !stage_causes.is_empty() {
            self.activate_ready_collectives::<false>(node, event, stage_causes, children)?;
        }
        Ok(())
    }

    /// An HPCC ACK or NACK arriving at its sender host: consumes the echoed INT vector,
    /// advances Go-Back-N state, updates HPCC window/rate, and restarts timers as needed.
    #[cold]
    #[inline(never)]
    fn host_hpcc_feedback_arrival(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        packet: PacketDescriptor,
        header: crate::RoceAckHeader,
        nack: bool,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let flow = self.flow(packet.flow)?;
        if flow.source != node.id {
            return Err(ExecutionError::FlowRouteMiss {
                flow: flow.id,
                node: node.id,
            });
        }
        let flow_priority = flow.priority;
        let mut switch_links = Vec::with_capacity(flow.route.len().saturating_sub(1));
        for &link_id in flow.route.iter().skip(1) {
            let link = self.link(link_id)?;
            switch_links.push((link.id, link.rate_bps));
        }
        record::arrival(
            self,
            node.id,
            packet,
            event.key,
            ArrivalDisposition::Feedback,
        )?;
        self.mark_terminal(packet.id)?;
        let now = event.key.time_ns;
        let stop_time_ns = self.image.stop_time_ns;
        let (timers, token, int_wire_bytes, completed_stage) = {
            let (mut state, index) = self.host_parts_mut(node)?;
            let position =
                index
                    .first_generator(packet.flow)
                    .ok_or(ExecutionError::UnknownGenerator {
                        node: node.id,
                        flow: packet.flow,
                    })?;
            let generator = &mut state.generators[position];
            let FlowGeneratorKind::Hpcc(mut hpcc_gen) = generator.kind else {
                return Err(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow: packet.flow,
                });
            };
            qp::note_feedback(generator, node.id)?;
            let hpcc_state = state
                .pfc
                .as_deref_mut()
                .and_then(crate::HostPfcState::hpcc_state_mut)
                .ok_or(ExecutionError::InconsistentRocePacket {
                    flow: packet.flow,
                    payload: packet.id,
                })?;
            let int_record = crate::hpcc::live_int_remove(&mut hpcc_state.live_int, packet.id)
                .ok_or(ExecutionError::InconsistentRocePacket {
                    flow: packet.flow,
                    payload: packet.id,
                })?;
            let hist_idx = crate::hpcc::history_index(&hpcc_state.histories, packet.flow).ok_or(
                ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow: packet.flow,
                },
            )?;
            let history = &mut hpcc_state.histories[hist_idx].entries;
            let timers = hpcc::feedback(
                generator,
                &mut hpcc_gen,
                history,
                &switch_links,
                &int_record.hops,
                packet,
                header,
                nack,
                now,
                stop_time_ns,
            )?;
            // Discard any obsolete pause_parked entry if the pair restarted, stopped, or drained.
            let keep_parked = !hpcc_gen.pacer_armed
                && !matches!(generator.next_emission.status, GeneratorStatus::Stopped)
                && hpcc_gen.next_psn < hpcc_gen.pacer.total_bytes
                && hpcc_gen.snd_una < hpcc_gen.pacer.total_bytes;
            if !keep_parked {
                if let Some(pfc) = state.pfc.as_deref_mut() {
                    pfc.pause_parked[usize::from(flow_priority)].remove(&position);
                }
            }
            let total = hpcc_gen.pacer.total_bytes;
            let completed_stage = (timers.snd_una_before < total
                && hpcc_gen.snd_una >= total
                && state.stages.stage(position).is_some())
            .then_some(header.acknowledgment);
            (
                timers,
                hpcc_gen.pacing_timer_payload,
                hpcc_gen.int_wire_bytes,
                completed_stage,
            )
        };
        if let Some(deadline_ns) = timers.superseded_ns {
            self.superseded_timers.push(SupersededTimer {
                target: node.id,
                payload: token,
                deadline_ns,
            });
        }
        self.emit_roce_timers(
            node,
            event,
            token,
            timers.tick_ns,
            timers.timer_ns,
            children,
        )?;
        if let Some(acknowledgment) = completed_stage {
            let forward_bytes = u64::from(header.acknowledged_bytes)
                .checked_add(int_wire_bytes)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
            let completion = CompletionSignal {
                ack_number: acknowledgment,
                origin_ns: header.echoed_sent_time_ns,
                delay_ns: unloaded_round_trip_ns(
                    self.image,
                    packet.flow,
                    forward_bytes,
                    packet.size_bytes,
                )?,
            };
            let mut stage_causes = PendingCauses::default();
            {
                let (mut state, index) = self.host_parts_mut(node)?;
                complete_local_successors(
                    &state.generators,
                    &mut state.stages,
                    index,
                    packet.flow,
                    completion,
                    &mut stage_causes,
                );
            }
            if !stage_causes.is_empty() {
                self.activate_ready_collectives::<false>(node, event, stage_causes, children)?;
            }
        }
        Ok(())
    }

    /// An HPCC queue pair's retransmission timeout: Go-Back-N rewinds to `snd_una` without
    /// cutting the HPCC window, re-arms the fixed RTO, and restarts a parked pacer.
    #[cold]
    #[inline(never)]
    fn host_hpcc_timeout(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let flow = self.packet(event.payload)?.flow;
        let now = event.key.time_ns;
        let stop_time_ns = self.image.stop_time_ns;
        let flow_priority = image_flow_priority(self.image, flow)?;
        let (timer_ns, tick_ns) = {
            let (mut state, index) = self.host_parts_mut(node)?;
            let position = index
                .first_generator(flow)
                .ok_or(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow,
                })?;
            let generator = &mut state.generators[position];
            let FlowGeneratorKind::Hpcc(mut sender) = generator.kind else {
                return Err(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow,
                });
            };
            if !hpcc::live_timeout(generator, &sender, event) {
                #[cfg(debug_assertions)]
                debug_assert!(
                    self.imported_timeout(event),
                    "superseded HPCC retransmission timeout {:?} survived its disarm transition",
                    event.key
                );
                return Ok(());
            }
            let (deadline, tick_ns) =
                hpcc::timeout(generator, &mut sender, flow, now, stop_time_ns)?;
            let keep_parked = !sender.pacer_armed
                && !matches!(generator.next_emission.status, GeneratorStatus::Stopped)
                && sender.next_psn < sender.pacer.total_bytes
                && sender.snd_una < sender.pacer.total_bytes;
            if !keep_parked {
                if let Some(pfc) = state.pfc.as_deref_mut() {
                    pfc.pause_parked[usize::from(flow_priority)].remove(&position);
                }
            }
            (Some(deadline), tick_ns)
        };
        self.emit_roce_timers(node, event, event.payload, tick_ns, timer_ns, children)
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
        event: Event,
        packet: PacketDescriptor,
        header: crate::RoceDataHeader,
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
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let (feedback, schedule_ready, record, stage_causes) = {
            let (mut state, index) = self.host_parts_mut(node)?;
            let unknown = ExecutionError::UnknownGenerator {
                node: node.id,
                flow: packet.flow,
            };
            let receivers = state.roce_receivers.as_deref_mut().ok_or(unknown)?;
            let position = receivers
                .binary_search_by_key(&packet.flow, |receiver| receiver.flow)
                .map_err(|_| unknown)?;
            let receiver = &mut receivers[position];
            let arrival = qp::arrive(receiver, packet, header, now)?;
            let receiver = *receiver;
            // A collective stage waiting on this queue pair counts the receiver's Go-back-N
            // frontier: the packet size for the PSN at the frontier, else 0.
            // Every packet of a pending inbound predecessor is certified. A host without stages
            // returns at the index's one `None` test.
            let mut stage_causes = PendingCauses::default();
            record_inbound_progress(
                &state.generators,
                &mut state.stages,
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
            let (feedback, ready, record) = qp::answer(
                node.id,
                node_count,
                event.key,
                packet,
                header,
                &receiver,
                arrival,
                state.received_packets,
                state.next_payload_seq,
                state.sourced_packets,
                state.in_service.is_none(),
                state.tx_ready_pending,
            )?;
            (feedback, ready, record, stage_causes)
        };
        record::arrival(
            self,
            node.id,
            packet,
            event.key,
            ArrivalDisposition::Delivered,
        )?;
        self.mark_terminal(packet.id)?;
        if self.observation_mode == ObservationMode::Full {
            self.mechanism_transitions.push(record);
        }
        if let Some(feedback) = feedback {
            let reply = qp::reply(packet, header, feedback)?;
            self.insert_packet(reply, Some(now))?;
            self.enqueue_source_packet(node, &reply, now)?;
            record::sourced(self, node.id, reply)?;
            if schedule_ready {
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
        if !stage_causes.is_empty() {
            self.activate_ready_collectives::<false>(node, event, stage_causes, children)?;
        }
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn host_remote_arrival_maybe_selective<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        event: &Event,
        packet: &PacketDescriptor,
        children: &mut Vec<Event>,
    ) -> Result<bool, ExecutionError> {
        match packet.kind {
            PacketKind::RoceSelectiveAck(header) => {
                self.host_roce_selective_ack_arrival::<SPRAY>(
                    node, *event, *packet, header, children,
                )?;
                Ok(true)
            }
            PacketKind::RoceSelectiveNack(header) => {
                self.host_roce_selective_nack_arrival::<SPRAY>(
                    node, *event, *packet, header, children,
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
                if self
                    .host_state(node)?
                    .selective_receiver(packet.flow)
                    .is_some()
                {
                    self.host_roce_selective_data_arrival::<SPRAY>(
                        node, *event, *packet, header, children,
                    )?;
                    return Ok(true);
                }
                Ok(false)
            }
            PacketKind::Pfc(header) => {
                if self.host_state(node)?.roce_selective.is_some() {
                    self.host_pfc_remote_arrival_selective(node, *event, header, children)?;
                    return Ok(true);
                }
                Ok(false)
            }
            PacketKind::CreditReturn(header) => {
                if self.host_state(node)?.roce_selective.is_some() {
                    self.host_credit_return_arrival_dispatch_selective(
                        node, *event, header, children,
                    )?;
                    return Ok(true);
                }
                Ok(false)
            }
            _ => Ok(false),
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
    fn host_roce_timeout_dispatch_selective(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let flow = self.packet(event.payload)?.flow;
        if self.host_state(node)?.selective_sender(flow).is_some() {
            return self.host_roce_selective_timeout(node, event, flow, children);
        }
        self.host_roce_timeout(node, event, children)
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

    #[cold]
    #[inline(never)]
    fn host_roce_selective_ack_arrival<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        packet: PacketDescriptor,
        header: crate::RoceSelectiveAckHeader,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let flow = self.flow(packet.flow)?;
        if flow.source != node.id {
            return Err(ExecutionError::FlowRouteMiss {
                flow: flow.id,
                node: node.id,
            });
        }
        if SPRAY && header.ce_echo {
            if let Some(ev) = self.spray_packet_choice(packet.id) {
                self.spray_record_marked_feedback(packet.flow, event.key.time_ns, ev)?;
            }
        }
        let data_class = flow.priority;
        let full = self.observation_mode == ObservationMode::Full;
        record::arrival(
            self,
            node.id,
            packet,
            event.key,
            ArrivalDisposition::Feedback,
        )?;
        self.mark_terminal_mode::<SPRAY>(packet.id)?;
        let stop_time_ns = self.image.stop_time_ns;
        let (outcome, token) = {
            let (mut state, index) = self.host_parts_mut(node)?;
            let unknown = ExecutionError::UnknownGenerator {
                node: node.id,
                flow: packet.flow,
            };
            let position = index.first_generator(packet.flow).ok_or(unknown)?;
            let is_stage = state.stages.stage(position).is_some();
            let generator = &mut state.generators[position];
            let FlowGeneratorKind::Roce(mut roce) = generator.kind else {
                return Err(unknown);
            };
            let sel =
                selective::find_sender_mut(state.roce_selective, packet.flow).ok_or(unknown)?;
            let token = roce.pacing_timer_payload;
            let outcome = selective::feedback_ack(
                generator,
                &mut roce,
                sel,
                node.id,
                event,
                packet,
                header,
                data_class,
                stop_time_ns,
                is_stage,
                full,
            )?;
            if outcome.remove_pause_park {
                if let Some(pfc) = state.pfc.as_deref_mut() {
                    pfc.pause_parked[usize::from(data_class)].remove(&position);
                }
            }
            (outcome, token)
        };
        if let Some(deadline_ns) = outcome.timers.superseded_ns {
            self.superseded_timers.push(SupersededTimer {
                target: node.id,
                payload: token,
                deadline_ns,
            });
        }
        pfc::host::publish(
            full,
            outcome.dcqcn,
            outcome.record,
            &mut self.mechanism_transitions,
        );
        self.emit_roce_timers(
            node,
            event,
            token,
            outcome.timers.tick_ns,
            outcome.timers.timer_ns,
            children,
        )?;
        if let Some((acknowledgment, origin_ns, trigger_bytes)) = outcome.completed_stage {
            let completion = CompletionSignal {
                ack_number: acknowledgment,
                origin_ns,
                delay_ns: unloaded_round_trip_ns(
                    self.image,
                    packet.flow,
                    trigger_bytes,
                    packet.size_bytes,
                )?,
            };
            let mut stage_causes = PendingCauses::default();
            {
                let (mut state, index) = self.host_parts_mut(node)?;
                complete_local_successors(
                    &state.generators,
                    &mut state.stages,
                    index,
                    packet.flow,
                    completion,
                    &mut stage_causes,
                );
            }
            if !stage_causes.is_empty() {
                self.activate_ready_collectives::<SPRAY>(node, event, stage_causes, children)?;
            }
        }
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn host_roce_selective_nack_arrival<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        packet: PacketDescriptor,
        header: crate::RoceAckHeader,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let flow = self.flow(packet.flow)?;
        if flow.source != node.id {
            return Err(ExecutionError::FlowRouteMiss {
                flow: flow.id,
                node: node.id,
            });
        }
        if SPRAY && header.ce_echo {
            if let Some(ev) = self.spray_packet_choice(packet.id) {
                self.spray_record_marked_feedback(packet.flow, event.key.time_ns, ev)?;
            }
        }
        let data_class = flow.priority;
        let full = self.observation_mode == ObservationMode::Full;
        record::arrival(
            self,
            node.id,
            packet,
            event.key,
            ArrivalDisposition::Feedback,
        )?;
        self.mark_terminal_mode::<SPRAY>(packet.id)?;
        let stop_time_ns = self.image.stop_time_ns;
        let (outcome, token) = {
            let (mut state, index) = self.host_parts_mut(node)?;
            let unknown = ExecutionError::UnknownGenerator {
                node: node.id,
                flow: packet.flow,
            };
            let position = index.first_generator(packet.flow).ok_or(unknown)?;
            let generator = &mut state.generators[position];
            let FlowGeneratorKind::Roce(mut roce) = generator.kind else {
                return Err(unknown);
            };
            let sel =
                selective::find_sender_mut(state.roce_selective, packet.flow).ok_or(unknown)?;
            let token = roce.pacing_timer_payload;
            let outcome = selective::feedback_nack(
                generator,
                &mut roce,
                sel,
                node.id,
                event,
                packet,
                header,
                data_class,
                stop_time_ns,
                full,
            )?;
            if outcome.remove_pause_park {
                if let Some(pfc) = state.pfc.as_deref_mut() {
                    pfc.pause_parked[usize::from(data_class)].remove(&position);
                }
            }
            (outcome, token)
        };
        if let Some(deadline_ns) = outcome.timers.superseded_ns {
            self.superseded_timers.push(SupersededTimer {
                target: node.id,
                payload: token,
                deadline_ns,
            });
        }
        pfc::host::publish(
            full,
            outcome.dcqcn,
            outcome.record,
            &mut self.mechanism_transitions,
        );
        self.emit_roce_timers(
            node,
            event,
            token,
            outcome.timers.tick_ns,
            outcome.timers.timer_ns,
            children,
        )
    }

    #[cold]
    #[inline(never)]
    fn host_roce_selective_timeout(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        flow: FlowId,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let stop_time_ns = self.image.stop_time_ns;
        let full = self.observation_mode == ObservationMode::Full;
        let data_class = image_flow(self.image, flow)?.priority;
        let outcome = {
            let (mut state, index) = self.host_parts_mut(node)?;
            let unknown = ExecutionError::UnknownGenerator {
                node: node.id,
                flow,
            };
            let position = index.first_generator(flow).ok_or(unknown)?;
            let generator = &mut state.generators[position];
            let FlowGeneratorKind::Roce(mut roce) = generator.kind else {
                return Err(unknown);
            };
            let sel = selective::find_sender_mut(state.roce_selective, flow).ok_or(unknown)?;
            let Some(outcome) = selective::timeout(
                generator,
                &mut roce,
                sel,
                node.id,
                event,
                flow,
                data_class,
                stop_time_ns,
                full,
            )?
            else {
                #[cfg(debug_assertions)]
                debug_assert!(
                    self.imported_timeout(event),
                    "superseded selective RoCE retransmission timeout {:?} survived its disarm transition",
                    event.key
                );
                return Ok(());
            };
            if outcome.remove_pause_park {
                if let Some(pfc) = state.pfc.as_deref_mut() {
                    pfc.pause_parked[usize::from(data_class)].remove(&position);
                }
            }
            outcome
        };
        pfc::host::publish(
            full,
            outcome.dcqcn,
            outcome.record,
            &mut self.mechanism_transitions,
        );
        self.emit_roce_timers(
            node,
            event,
            event.payload,
            outcome.tick_ns,
            outcome.timer_ns,
            children,
        )
    }

    #[cold]
    #[inline(never)]
    fn host_roce_selective_data_arrival<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        packet: PacketDescriptor,
        header: crate::RoceDataHeader,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let now = event.key.time_ns;
        let echoed = if SPRAY {
            self.spray_packet_choice(packet.id)
        } else {
            None
        };
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let full = self.observation_mode == ObservationMode::Full;
        let (feedback, schedule_ready, record, stage_causes) = {
            let (mut state, index) = self.host_parts_mut(node)?;
            let unknown = ExecutionError::UnknownGenerator {
                node: node.id,
                flow: packet.flow,
            };
            let receiver =
                selective::find_receiver_mut(state.roce_selective, packet.flow).ok_or(unknown)?;
            let arrival = selective::arrive(receiver, packet, header)?;
            let mut stage_causes = PendingCauses::default();
            record_inbound_progress(
                &state.generators,
                &mut state.stages,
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
            let (feedback, ready, record) = selective::answer(
                node.id,
                node_count,
                event.key,
                packet,
                header,
                receiver,
                arrival,
                state.received_packets,
                state.next_payload_seq,
                state.sourced_packets,
                state.in_service.is_none(),
                state.tx_ready_pending,
                full,
            )?;
            (feedback, ready, record, stage_causes)
        };
        record::arrival(
            self,
            node.id,
            packet,
            event.key,
            ArrivalDisposition::Delivered,
        )?;
        self.mark_terminal_mode::<SPRAY>(packet.id)?;
        if let Some(record) = record {
            self.mechanism_transitions.push(record);
        }
        if let Some(feedback) = feedback {
            let reply = selective::reply(packet, feedback);
            self.insert_packet(reply, Some(now))?;
            if SPRAY {
                if let Some(val) = echoed {
                    self.install_spray_choice(reply.id, val);
                }
            }
            self.enqueue_source_packet(node, &reply, now)?;
            record::sourced(self, node.id, reply)?;
            if schedule_ready {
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
        if !stage_causes.is_empty() {
            self.activate_ready_collectives::<SPRAY>(node, event, stage_causes, children)?;
        }
        Ok(())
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
    // The library model of `?` drops the borrow that the port holds.
    #[allow(clippy::question_mark)]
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

    fn emit_feedback_driven_packet<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        flow: FlowId,
        size_bytes: u64,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let (payload, schedule_ready) = {
            let state = self.host_state_mut(node)?;
            let payload = allocate_payload_id(node.id, node_count, state.next_payload_seq)
                .ok_or(ExecutionError::PayloadSequenceOverflow(node.id))?;
            state.next_payload_seq = state
                .next_payload_seq
                .checked_add(1)
                .ok_or(ExecutionError::PayloadSequenceOverflow(node.id))?;
            state.sourced_packets = state
                .sourced_packets
                .checked_add(1)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
            let schedule_ready = state.in_service.is_none() && !state.tx_ready_pending;
            if schedule_ready {
                state.tx_ready_pending = true;
            }
            (payload, schedule_ready)
        };
        let packet = PacketDescriptor {
            id: payload,
            flow,
            size_bytes,
            ecn_marked: false,
            kind: PacketKind::Data,
        };
        self.insert_packet(packet, Some(parent.key.time_ns))?;
        if SPRAY {
            self.spray_commit_injection(flow, payload, parent.key.time_ns)?;
        }
        self.enqueue_source_packet(node, &packet, parent.key.time_ns)?;
        record::sourced(self, node.id, packet)?;
        if schedule_ready {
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
    // The library model of `?` drops the borrow that the view holds.
    #[allow(clippy::question_mark)]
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
    // The library model of `?` drops the borrow that the port holds.
    #[allow(clippy::question_mark)]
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
        let cursor = &mut self.host_state_mut(origin)?.next_origin_seq;
        emission.emit(origin.id, cursor, parent, children)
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
    pub(super) fn host_swift_timeout(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let flow = self.packet(event.payload)?.flow;
        let stop_time_ns = self.image.stop_time_ns;
        let full = self.observation_mode == ObservationMode::Full;
        let out = {
            let (mut state, index) = self.host_parts_mut(node)?;
            let position = index
                .first_generator(flow)
                .ok_or(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow,
                })?;
            let generator = &mut state.generators[position];
            let FlowGeneratorKind::Swift(mut sender) = generator.kind else {
                return Err(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow,
                });
            };
            if sender.rto_ns == 0
                || sender.snd_una >= generator.bytes_emitted
                || sender.rto_deadline_ns != event.key.time_ns
                || sender.pacing_timer_payload != event.payload
            {
                #[cfg(debug_assertions)]
                debug_assert!(
                    self.imported_timeout(event),
                    "superseded Swift retransmission timeout {:?} survived its disarm transition",
                    event.key
                );
                return Ok(());
            }
            swift::timeout(
                node.id,
                event,
                flow,
                stop_time_ns,
                full,
                generator,
                &mut sender,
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
            Some(out.new_rto_ns),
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
