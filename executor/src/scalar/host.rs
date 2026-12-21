//! Host event handlers shared by Scalar and CPU.

use super::*;

impl TransitionState<'_> {
    pub(super) fn host_packet_arrival(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let packet = self.packet(event.payload)?;
        let (_, index) = self.host_parts_mut(node)?;
        let generator_index = index.first_generator(packet.flow);
        self.set_source_time(event.payload, event.key.time_ns)?;
        let Some(generator_index) = generator_index else {
            return self.host_preloaded_packet_arrival(node, event, packet, children);
        };
        if let PacketKind::TcpData(header) = packet.kind {
            return self.host_tcp_initial_send(
                node,
                event,
                packet,
                header,
                generator_index,
                children,
            );
        }
        let (next_packet, schedule_ready) = {
            let stop_time_ns = self.image.stop_time_ns;
            let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
            let (state, _) = self.host_parts_mut(node)?;
            let HostView {
                mut generators,
                next_payload_seq,
                sourced_packets,
                in_service,
                tx_ready_pending,
                ..
            } = state;
            let next_packet = source::constant(
                node.id,
                node_count,
                stop_time_ns,
                event,
                packet,
                &mut generators[generator_index],
                next_payload_seq,
            )?;
            let schedule_ready =
                source::inject(node.id, sourced_packets, *in_service, tx_ready_pending)?;
            (next_packet, schedule_ready)
        };
        self.enqueue_source_packet(node, &packet, event.key.time_ns)?;

        record::sourced(self, node.id, packet)?;
        if let Some((next_packet, next_departure_ns)) = next_packet {
            self.insert_packet(next_packet, Some(next_departure_ns))?;
            self.emit_from_host(
                node,
                event,
                ChildEmission {
                    target: node.id,
                    kind: EventKind::PacketArrival,
                    payload: next_packet.id,
                    time_ns: next_departure_ns,
                },
                children,
            )?;
        }
        if schedule_ready {
            self.emit_from_host(
                node,
                event,
                ChildEmission {
                    target: node.id,
                    kind: EventKind::TxReady,
                    payload: event.payload,
                    time_ns: event.key.time_ns,
                },
                children,
            )?;
        }

        Ok(())
    }

    fn activate_ready_collectives(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        mut causes: PendingCauses,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let mut ordinal = 0_u64;
        loop {
            let flow = {
                let (mut state, index) = self.host_parts_mut(node)?;
                // The first stage in table order that is ready to activate.
                let Some(position) = index.first_ready(&state.generators, &state.stages) else {
                    break;
                };
                let stage = state
                    .stages
                    .stage_mut(position)
                    .expect("a ready stage carries its record");
                stage.activated = true;
                index.refresh_releasable(position, Some(*stage));
                state.generators[position].flow
            };
            let Some(cause) = causes.take(flow, &mut self.stage_probe) else {
                return Err(ExecutionError::UnexpectedGeneratorEmission {
                    node: node.id,
                    flow,
                    payload: parent.payload,
                });
            };
            self.activate_wrapped_stage(node, parent, flow, cause, ordinal, children)?;
            ordinal = ordinal
                .checked_add(1)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
        }
        // Progress that did not release a stage is recorded after every release of this event,
        // in canonical cause order.
        for cause in causes.into_remaining(&mut self.stage_probe) {
            self.push_stage_progress(node, parent, cause.flow, cause, ordinal, false)?;
            ordinal = ordinal
                .checked_add(1)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
        }
        Ok(())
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
        cause: PendingCollectiveProgress,
        ordinal: u64,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let (kind, compute_duration) = {
            let (state, index) = self.host_parts_mut(node)?;
            let position = index
                .first_generator(flow)
                .ok_or(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow,
                })?;
            (
                state.generators[position].kind,
                state
                    .stages
                    .stage(position)
                    .and_then(|stage| match stage.role {
                        crate::StageRole::Compute(compute) => Some(compute.duration_ns),
                        crate::StageRole::Collective(_) => None,
                    }),
            )
        };
        if let (FlowGeneratorKind::Constant(constant), duration) = (kind, compute_duration) {
            // A compute timer carries zero bytes of `Data`. A stage notify carries the whole chunk
            // to the target once its lead time elapses.
            let (duration_ns, token) = match duration {
                Some(duration_ns) => (duration_ns, (0, PacketKind::Data)),
                None => (
                    constant.interval_ns,
                    (constant.packet_size_bytes, PacketKind::StageNotify),
                ),
            };
            return self.start_compute_stage(
                node,
                parent,
                flow,
                duration_ns,
                token,
                cause,
                ordinal,
                children,
            );
        }
        if let FlowGeneratorKind::Roce(_) = kind {
            return self.start_roce_stage(node, parent, flow, cause, ordinal, children);
        }
        let FlowGeneratorKind::Tcp(_) = kind else {
            return Err(ExecutionError::UnexpectedGeneratorEmission {
                node: node.id,
                flow,
                payload: parent.payload,
            });
        };
        let plan =
            self.prepare_tcp_attempts(node, flow, parent.key.time_ns, tcp::Request::START)?;
        self.push_stage_progress(node, parent, flow, cause, ordinal, true)?;
        self.install_tcp_attempts(node, parent, plan, children)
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
        cause: PendingCollectiveProgress,
        ordinal: u64,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let now = parent.key.time_ns;
        let pacing_token = {
            let (mut state, index) = self.host_parts_mut(node)?;
            let position = index
                .first_generator(flow)
                .ok_or(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow,
                })?;
            let generator = &mut state.generators[position];
            let FlowGeneratorKind::Roce(mut roce) = generator.kind else {
                return Err(ExecutionError::UnexpectedGeneratorEmission {
                    node: node.id,
                    flow,
                    payload: parent.payload,
                });
            };
            roce.pacer.first_pacing_time_ns = now;
            roce.pacer_armed = true;
            let status = match selective::find_sender(state.roce_selective, flow) {
                Some(sel) => crate::roce_selective::selective_armed_status(&roce, sel),
                None => crate::roce::armed_status(&roce),
            };
            generator.next_emission = crate::ScheduledEmission {
                status,
                departure_time_ns: now,
                payload: roce.pacing_timer_payload,
            };
            generator.kind = FlowGeneratorKind::Roce(roce);
            roce.pacing_timer_payload
        };
        self.push_stage_progress(node, parent, flow, cause, ordinal, true)?;
        self.emit_from_host(
            node,
            parent,
            ChildEmission {
                target: node.id,
                kind: EventKind::PacingTimer,
                payload: pacing_token,
                time_ns: now,
            },
            children,
        )?;
        Ok(())
    }

    /// Starts a released compute interval, or a stage notify's lead: a source-local timer fires
    /// `duration_ns` later.
    ///
    /// The token, `(size_bytes, kind)`, names the timer event: a compute stage's zero-byte `Data`
    /// token is never enqueued or transmitted; a stage notify's carries its chunk across its lane
    /// when the timer fires. A deadline beyond the stop time leaves the stage `Stopped` without an
    /// event.
    #[allow(clippy::too_many_arguments)]
    fn start_compute_stage(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        flow: FlowId,
        duration_ns: u64,
        (token_size_bytes, token_kind): (u64, PacketKind),
        cause: PendingCollectiveProgress,
        ordinal: u64,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let stop_time_ns = self.image.stop_time_ns;
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let deadline_ns = parent
            .key
            .time_ns
            .checked_add(duration_ns)
            .ok_or(ExecutionError::GeneratorTimeOverflow(flow))?;
        let token = {
            let (mut state, index) = self.host_parts_mut(node)?;
            let payload = if deadline_ns <= stop_time_ns {
                let payload = allocate_payload_id(node.id, node_count, *state.next_payload_seq)
                    .ok_or(ExecutionError::PayloadSequenceOverflow(node.id))?;
                *state.next_payload_seq = state
                    .next_payload_seq
                    .checked_add(1)
                    .ok_or(ExecutionError::PayloadSequenceOverflow(node.id))?;
                Some(payload)
            } else {
                None
            };
            let generator = &mut state.generators[index.first_generator(flow).ok_or(
                ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow,
                },
            )?];
            generator.next_emission = crate::ScheduledEmission {
                status: if payload.is_some() {
                    GeneratorStatus::Scheduled
                } else {
                    GeneratorStatus::Stopped
                },
                departure_time_ns: deadline_ns,
                payload: payload.unwrap_or(PayloadId(0)),
            };
            payload
        };
        self.push_stage_progress(node, parent, flow, cause, ordinal, true)?;
        if let Some(payload) = token {
            self.insert_packet(
                PacketDescriptor {
                    id: payload,
                    flow,
                    size_bytes: token_size_bytes,
                    ecn_marked: false,
                    kind: token_kind,
                },
                Some(parent.key.time_ns),
            )?;
            self.emit_from_host(
                node,
                parent,
                ChildEmission {
                    target: node.id,
                    kind: EventKind::PacingTimer,
                    payload,
                    time_ns: deadline_ns,
                },
                children,
            )?;
        }
        Ok(())
    }

    /// A compute interval ends: the stage finishes and releases its local successors.
    fn host_compute_timer(
        &mut self,
        node: NodeDescriptor,
        event: Event,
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
            let stage = state.stages.stage(position);
            let generator = &mut state.generators[position];
            if generator.next_emission.status != GeneratorStatus::Scheduled
                || generator.next_emission.payload != event.payload
                || generator.next_emission.departure_time_ns != event.key.time_ns
            {
                return Err(ExecutionError::UnexpectedGeneratorEmission {
                    node: node.id,
                    flow,
                    payload: event.payload,
                });
            }
            generator.next_emission.status = GeneratorStatus::Finished;
            let duration_ns = match stage.map(|stage| stage.role) {
                Some(crate::StageRole::Compute(compute)) => compute.duration_ns,
                _ => {
                    return Err(ExecutionError::UnexpectedGeneratorEmission {
                        node: node.id,
                        flow,
                        payload: event.payload,
                    });
                }
            };
            let completion = CompletionSignal {
                ack_number: 0,
                origin_ns: event
                    .key
                    .time_ns
                    .checked_sub(duration_ns)
                    .ok_or(ExecutionError::GeneratorTimeOverflow(flow))?,
                delay_ns: duration_ns,
            };
            complete_local_successors(
                &state.generators,
                &mut state.stages,
                index,
                flow,
                completion,
                &mut causes,
            );
        }
        self.mark_terminal(event.payload)?;
        if !causes.is_empty() {
            self.activate_ready_collectives(node, event, causes, children)?;
        }
        Ok(())
    }

    /// A stage notify's lead ends: the sender's stage finishes, with its one message
    /// emitted, and its notify leaves on the lane to the target host, arriving `lane` later (the
    /// generator's `first_departure_ns`). Then the stage's local successors are released, after
    /// the transition's own emission, as every stage pass runs.
    #[inline(never)]
    fn host_notify_timer(
        &mut self,
        node: NodeDescriptor,
        event: Event,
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
            let generator = &mut state.generators[position];
            let FlowGeneratorKind::Constant(constant) = generator.kind else {
                return Err(ExecutionError::UnexpectedGeneratorEmission {
                    node: node.id,
                    flow,
                    payload: event.payload,
                });
            };
            if generator.next_emission.status != GeneratorStatus::Scheduled
                || generator.next_emission.payload != event.payload
                || generator.next_emission.departure_time_ns != event.key.time_ns
            {
                return Err(ExecutionError::UnexpectedGeneratorEmission {
                    node: node.id,
                    flow,
                    payload: event.payload,
                });
            }
            generator.next_emission.status = GeneratorStatus::Finished;
            generator.packets_emitted = 1;
            generator.bytes_emitted = constant.packet_size_bytes;
            let completion = CompletionSignal {
                ack_number: 0,
                origin_ns: event.key.time_ns - constant.interval_ns,
                delay_ns: constant.interval_ns,
            };
            complete_local_successors(
                &state.generators,
                &mut state.stages,
                index,
                flow,
                completion,
                &mut causes,
            );
            constant.first_departure_ns
        };
        let target = self.flow(flow)?.target;
        let arrival_ns = event
            .key
            .time_ns
            .checked_add(lane_ns)
            .ok_or(ExecutionError::Time(TimeError::ArrivalOverflow))?;
        self.emit_from_host(
            node,
            event,
            ChildEmission {
                target,
                kind: EventKind::RemoteArrival,
                payload: event.payload,
                time_ns: arrival_ns,
            },
            children,
        )?;
        if !causes.is_empty() {
            self.activate_ready_collectives(node, event, causes, children)?;
        }
        Ok(())
    }

    /// A stage notify arrives at its target: the whole chunk is delivered at once, so
    /// the stages waiting on it as their inbound predecessor advance by it, and are released.
    #[inline(never)]
    fn host_notify_arrival(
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
                InboundProgress::Segment {
                    sequence: 0,
                    bytes: packet.size_bytes,
                    advance: packet.size_bytes,
                },
                node.id,
                &mut causes,
            )?;
        }
        self.mark_terminal(event.payload)?;
        if !causes.is_empty() {
            self.activate_ready_collectives(node, event, causes, children)?;
        }
        Ok(())
    }

    /// Records one prerequisite transition of a wrapped stage under full observation.
    fn push_stage_progress(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        flow: FlowId,
        cause: PendingCollectiveProgress,
        ordinal: u64,
        activated: bool,
    ) -> Result<(), ExecutionError> {
        if self.observation_mode != ObservationMode::Full {
            return Ok(());
        }
        let stop_time_ns = self.image.stop_time_ns;
        let (state, index) = self.host_parts_mut(node)?;
        let position = index
            .first_generator(flow)
            .ok_or(ExecutionError::UnknownGenerator {
                node: node.id,
                flow,
            })?;
        let stage = state.stages.stage(position);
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
        )
        .ok_or(ExecutionError::UnexpectedGeneratorEmission {
            node: node.id,
            flow,
            payload: parent.payload,
        })?;
        self.mechanism_transitions
            .push(crate::MechanismTransitionRecord::Collective(record));
        Ok(())
    }

    fn host_tcp_initial_send(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        packet: PacketDescriptor,
        header: TcpDataHeader,
        generator_index: usize,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        {
            let (mut state, _) = self.host_parts_mut(node)?;
            tcp::initial(
                node.id,
                event.key.time_ns,
                packet,
                header,
                &mut state.generators[generator_index],
                state.sourced_packets,
            )?;
        }
        crate::tcp_ledger::seed_segment(&mut self.tcp_sent_segments, packet)
            .map_err(tcp_segment_conflict_error)?;
        self.enqueue_source_packet(node, &packet, event.key.time_ns)?;
        record::sourced(self, node.id, packet)?;
        let plan =
            self.prepare_tcp_attempts(node, packet.flow, event.key.time_ns, tcp::Request::START)?;
        self.install_tcp_attempts(node, event, plan, children)
    }

    fn host_preloaded_packet_arrival(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        packet: PacketDescriptor,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let schedule_ready = {
            let state = self.host_state_mut(node)?;
            source::inject(
                node.id,
                &mut state.sourced_packets,
                state.in_service,
                &mut state.tx_ready_pending,
            )?
        };
        self.enqueue_source_packet(node, &packet, event.key.time_ns)?;
        record::sourced(self, node.id, packet)?;
        if schedule_ready {
            self.emit_from_host(
                node,
                event,
                ChildEmission {
                    target: node.id,
                    kind: EventKind::TxReady,
                    payload: event.payload,
                    time_ns: event.key.time_ns,
                },
                children,
            )?;
        }
        Ok(())
    }

    pub(super) fn host_tx_ready(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let image = self.image;
        let (state, _) = self.host_parts_mut(node)?;
        let control = state
            .pfc
            .as_deref_mut()
            .map(|link| (&link.paused_by_controller, link.credit.as_deref_mut()));
        let Some((egress_link, payload)) = pfc::host::ready(
            node.id,
            state.egress_link,
            state.queue,
            state.in_service,
            state.tx_ready_pending,
            control,
            |id| resident_packet(state.packets, id),
            |flow| image_flow(image, flow),
        )?
        else {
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
        let arrival_time_ns = link.arrival_time_ns(event.key.time_ns, packet.size_bytes)?;
        let departure_time_ns = arrival_time_ns
            .checked_sub(link.propagation_ns)
            .ok_or(ExecutionError::Time(TimeError::ArrivalOverflow))?;

        // Service has the same completion-before-delivery order at both roles.
        let target = self.packet_remote_target_for(packet, link.id);
        pfc::egress::Suffix::Service {
            payload,
            departure: departure_time_ns,
            delivery: arrival_time_ns,
            target,
        }
        .emit(
            event,
            &mut self.host_state_mut(node)?.next_origin_seq,
            children,
        )
    }

    pub(super) fn host_tx_complete(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let image = self.image;
        let (state, _) = self.host_parts_mut(node)?;
        let control = state
            .pfc
            .as_deref()
            .map(|link| (&link.paused_by_controller, link.credit.as_deref().copied()));
        let completion = pfc::host::complete(
            event,
            state.queue,
            state.in_service,
            state.tx_ready_pending,
            state.departed_packets,
            control,
            |id| resident_packet(state.packets, id),
            |flow| image_flow(image, flow),
        )?;
        let departure = self.host_departure(node.id, event);
        let cursor = &mut self.host_state_mut(node)?.next_origin_seq;
        completion.issue(event, departure, cursor, children)
    }

    #[inline(always)]
    fn host_departure(&mut self, node: NodeId, event: Event) -> Result<(), ExecutionError> {
        let packet = self.packet(event.payload)?;
        record::departure(self, node, packet, event.key)?;
        self.finish_transmission(node, event.payload)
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
        if state.roce_selective.is_some() {
            return self.host_pfc_remote_arrival_selective(node, event, header, children);
        }
        let pause = pfc::reception::controlled(node.id, state.pfc.as_deref_mut())?;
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
            match pfc::scan(left, right, &paused_mask, |id| {
                pfc::reception::class(id, &|pid| resident_packet(state.packets, pid), &|fid| {
                    image_flow(image, fid)
                })
            }) {
                Ok((first, _)) => {
                    if state.in_service.is_none() && !*state.tx_ready_pending {
                        if let Some((_, payload)) = first {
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
                        result = pfc::resume::issue(
                            event,
                            state.next_origin_seq,
                            ready,
                            &timers,
                            children,
                        );
                    }
                }
                Err(err) => result = Err(err),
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
        let (credit, has_selective) = {
            let (state, _) = self.host_parts_mut(node)?;
            let credit = state
                .pfc
                .as_deref_mut()
                .and_then(|pfc| pfc.credit.as_deref_mut())
                .ok_or(ExecutionError::InvalidSchedulerState(node.id))?;
            credit::refund(node.id, state.egress_link, credit, header)?;
            (*credit, state.roce_selective.is_some())
        };
        self.mark_terminal(event.payload)?;
        if has_selective {
            return self.host_credit_return_arrival_selective(node, event, credit, children);
        }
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

    pub(super) fn host_remote_arrival(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
        #[cfg(feature = "viz")] tap: &mut impl crate::viz::Drain,
    ) -> Result<(), ExecutionError> {
        let packet = self.packet(event.payload)?;
        let (flow_id, flow_source, flow_target) = {
            let flow = self.flow(packet.flow)?;
            (flow.id, flow.source, flow.target)
        };
        // The closed-loop kinds own their arrival transitions; the arms are disjoint.
        match packet.kind {
            PacketKind::TcpData(header) => {
                return self.host_tcp_data_arrival(node, event, packet, header, children);
            }
            PacketKind::TcpAck(header) => {
                return self.host_tcp_ack_arrival(node, event, packet, header, children);
            }
            PacketKind::DcqcnCnp(header) => {
                return self.host_dcqcn_cnp_arrival(node, event, packet, header);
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
            PacketKind::RoceSelectiveAck(header) => {
                return self.host_roce_selective_ack_arrival(node, event, packet, header, children);
            }
            PacketKind::RoceSelectiveNack(header) => {
                return self
                    .host_roce_selective_nack_arrival(node, event, packet, header, children);
            }
            // Keep PFC after the triggering flow lookup to preserve TCP/CNP inlining
            // in `dispatch` (see `hostpfc-impl/tooling/inline-probe/`).
            PacketKind::Pfc(header) => {
                #[cfg(feature = "viz")]
                tap.pfc_received();
                return self.host_pfc_remote_arrival(node, event, header, children);
            }
            PacketKind::CreditReturn(header) => {
                return self.host_credit_return_arrival(node, event, header, children);
            }
            PacketKind::StageNotify => {
                return self.host_notify_arrival(node, event, packet, children);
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
            return self.host_dcqcn_data_arrival(node, event, packet, children);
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
        record::arrival(self, node.id, packet, event.key, disposition)?;
        self.mark_terminal(event.payload)?;
        if let GeneratorFeedbackAction::Emit { flow, size_bytes } = feedback_action {
            self.emit_feedback_driven_packet(node, event, flow, size_bytes, children)?;
        }
        Ok(())
    }

    fn host_dcqcn_data_arrival(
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
        self.mark_terminal(packet.id)?;
        if let Some((cnp, schedule_ready)) = cnp {
            self.insert_packet(cnp, Some(event.key.time_ns))?;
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

    fn host_dcqcn_cnp_arrival(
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
        self.mark_terminal(packet.id)
    }

    fn host_tcp_data_arrival(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        packet: PacketDescriptor,
        header: TcpDataHeader,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let flow = self.flow(packet.flow)?;
        if flow.target != node.id {
            return Err(ExecutionError::FlowRouteMiss {
                flow: flow.id,
                node: node.id,
            });
        }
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
        self.mark_terminal(packet.id)?;
        self.insert_packet(ack, Some(event.key.time_ns))?;
        self.enqueue_source_packet(node, &ack, event.key.time_ns)?;
        record::sourced(self, node.id, ack)?;
        let (state, _) = self.host_parts_mut(node)?;
        let ready = source::claim(*state.in_service, state.tx_ready_pending).then_some(ack.id);
        tcp::issue(node.id, event, None, ready, state.next_origin_seq, children)?;
        if !stage_causes.is_empty() {
            self.activate_ready_collectives(node, event, stage_causes, children)?;
        }
        Ok(())
    }

    fn host_tcp_ack_arrival(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        packet: PacketDescriptor,
        header: TcpAckHeader,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let flow = self.flow(packet.flow)?;
        if flow.source != node.id {
            return Err(ExecutionError::FlowRouteMiss {
                flow: flow.id,
                node: node.id,
            });
        }
        record::arrival(
            self,
            node.id,
            packet,
            event.key,
            ArrivalDisposition::Feedback,
        )?;
        self.mark_terminal(packet.id)?;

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
            tcp::feedback(
                node.id,
                event.key,
                packet.flow,
                header,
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
            self.install_tcp_attempts(node, event, plan, children)?;
        }
        if !stage_causes.is_empty() {
            self.activate_ready_collectives(node, event, stage_causes, children)?;
        }
        Ok(())
    }

    pub(super) fn host_retransmission_timeout(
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
            return self.host_roce_timeout(node, event, children);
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
        self.install_tcp_attempts(node, event, plan, children)
    }

    pub(super) fn host_pacing_timer(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let packet = self.packet(event.payload)?;
        // A queue pair's pacing token names its own transition: no generator scan is needed.
        if matches!(packet.kind, PacketKind::RocePacingTimer) {
            return self.host_roce_pacing_timer(node, event, packet, children);
        }
        // A stage notify's token names its sender's timer.
        if matches!(packet.kind, PacketKind::StageNotify) {
            return self.host_notify_timer(node, event, packet.flow, children);
        }
        let stop_time_ns = self.image.stop_time_ns;
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let tick = {
            let (mut state, index) = self.host_parts_mut(node)?;
            let owners = index.generators_of(packet.flow);
            let Some(&(_, generator_index)) = owners.first() else {
                return Ok(());
            };
            // Even on unchecked duplicate flows, any compute stage takes
            // precedence, then any DCQCN sender. Each handler uses the first owner.
            if owners.iter().any(|&(_, position)| {
                state
                    .stages
                    .stage(position)
                    .is_some_and(|stage| matches!(stage.role, crate::StageRole::Compute(_)))
            }) {
                return self.host_compute_timer(node, event, packet.flow, children);
            }
            if owners.iter().any(|&(_, position)| {
                matches!(state.generators[position].kind, FlowGeneratorKind::Dcqcn(_))
            }) {
                return self.host_dcqcn_pacing_timer(
                    node,
                    event,
                    packet,
                    generator_index,
                    children,
                );
            }
            source::rate(
                node.id,
                node_count,
                stop_time_ns,
                event,
                packet,
                &mut state.generators[generator_index],
                state.next_payload_seq,
                state.sourced_packets,
            )?
        };
        let Some(tick) = tick else {
            return Ok(());
        };

        if self.observation_mode == ObservationMode::Full {
            self.mechanism_transitions
                .push(crate::MechanismTransitionRecord::Rate(tick.record));
        }

        if tick.emitted {
            self.set_source_time(packet.id, event.key.time_ns)?;
            self.enqueue_source_packet(node, &packet, event.key.time_ns)?;
            record::sourced(self, node.id, packet)?;
        } else if tick.terminal {
            self.mark_terminal(packet.id)?;
        }
        if let Some(fresh) = tick.fresh {
            self.insert_packet(fresh, None)?;
        }
        if let Some((payload, time_ns)) = tick.next {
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
        if tick.emitted {
            let ready_payload = {
                let (state, _) = self.host_parts_mut(node)?;
                source::claim(*state.in_service, state.tx_ready_pending).then_some(packet.id)
            };
            if let Some(payload) = ready_payload {
                self.emit_from_host(
                    node,
                    event,
                    ChildEmission {
                        target: node.id,
                        kind: EventKind::TxReady,
                        payload,
                        time_ns: event.key.time_ns,
                    },
                    children,
                )?;
            }
        }
        Ok(())
    }

    fn host_dcqcn_pacing_timer(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        packet: PacketDescriptor,
        generator_index: usize,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let stop_time_ns = self.image.stop_time_ns;
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let full = self.observation_mode == ObservationMode::Full;
        let mut record = None;
        let tick = {
            let (mut state, _) = self.host_parts_mut(node)?;
            dcqcn::tick(
                node.id,
                node_count,
                stop_time_ns,
                full,
                event,
                packet,
                &mut state.generators[generator_index],
                state.next_payload_seq,
                state.sourced_packets,
                &mut record,
            )?
        };
        let Some(tick) = tick else {
            return Ok(());
        };

        if self.observation_mode == ObservationMode::Full {
            self.mechanism_transitions
                .extend(record.map(crate::MechanismTransitionRecord::Dcqcn));
        }
        if tick.emitted {
            self.set_source_time(packet.id, event.key.time_ns)?;
            self.enqueue_source_packet(node, &packet, event.key.time_ns)?;
            record::sourced(self, node.id, packet)?;
        } else if tick.terminal {
            self.mark_terminal(packet.id)?;
        }
        if let Some(fresh) = tick.fresh {
            self.insert_packet(fresh, None)?;
        }
        if let Some((payload, time_ns)) = tick.next {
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
        if tick.emitted {
            let ready_payload = {
                let (state, _) = self.host_parts_mut(node)?;
                source::claim(*state.in_service, state.tx_ready_pending).then_some(packet.id)
            };
            if let Some(payload) = ready_payload {
                self.emit_from_host(
                    node,
                    event,
                    ChildEmission {
                        target: node.id,
                        kind: EventKind::TxReady,
                        payload,
                        time_ns: event.key.time_ns,
                    },
                    children,
                )?;
            }
        }
        Ok(())
    }

    /// A RoCE queue pair's pacing tick: one tick of credit at the
    /// controller's current rate; the packet at `next_psn`, a first transmission or a Go-back-N
    /// retransmission, is sent when the credit covers it. The pacer re-arms one interval later
    /// while packets remain, or parks.
    // Out of line: queue-pair transitions must not grow the shared `dispatch` that every
    // event of every image runs through.
    #[inline(never)]
    fn host_roce_pacing_timer(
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
        // Records are kept only under full observation, so only then are they built: a summary
        // run of a queue pair pays for neither the views nor the data-class lookup.
        let full = self.observation_mode == ObservationMode::Full;
        let unexpected = ExecutionError::UnexpectedGeneratorEmission {
            node: node.id,
            flow: packet.flow,
            payload: event.payload,
        };
        let (emission, next_tick_ns, timer_ns, dcqcn_transition, record) = 'tick: {
            let (mut state, index) = self.host_parts_mut(node)?;
            if state.roce_selective.is_some()
                && selective::find_sender(state.roce_selective, packet.flow).is_some()
            {
                return self.host_roce_selective_pacing_timer(node, event, packet, children);
            }
            let position = index.first_generator(packet.flow).ok_or(unexpected)?;
            let generator = &mut state.generators[position];
            let mut roce = *pfc::host::armed(event, packet.flow, generator)?;
            let before = pfc::host::snapshot(full, generator, &roce);
            let dcqcn_transition = pfc::host::activate(event, packet.flow, full, &mut roce);
            let link = state.pfc.as_deref_mut().map(|port| pfc::host::Link {
                controllers: &port.paused_by_controller,
                parked: &mut port.pause_parked,
                credit: port.credit.as_deref().copied(),
            });
            if let Some(step) =
                pfc::host::tick(packet.flow, position, generator, &roce, link, |id| {
                    image_flow(image, id)
                })?
            {
                let record = step.record(event, generator, &roce, before);
                break 'tick (None, None, None, dcqcn_transition, record);
            }
            let step = qp::pace(
                generator,
                &mut roce,
                state.next_payload_seq,
                state.sourced_packets,
                node.id,
                node_count,
                event,
                packet.flow,
                stop_time_ns,
                || image_flow_priority(image, packet.flow),
            )?;
            let record = match before {
                Some(before) => Some(step.record(
                    event,
                    node.id,
                    packet.flow,
                    generator,
                    &roce,
                    before,
                    || image_flow_priority(image, packet.flow),
                )?),
                None => None,
            };
            (
                step.emission,
                step.tick_ns,
                step.timer_ns,
                dcqcn_transition,
                record,
            )
        };
        pfc::host::publish(
            full,
            dcqcn_transition,
            record,
            &mut self.mechanism_transitions,
        );
        self.emit_roce_timers(node, event, event.payload, next_tick_ns, timer_ns, children)?;
        if let Some(emission) = emission {
            let data = qp::data(packet.flow, now, emission);
            self.insert_packet(data, Some(now))?;
            self.enqueue_source_packet(node, &data, now)?;
            record::sourced(self, node.id, data)?;
            self.schedule_host_ready(node, event, data.id, children)?;
        }
        Ok(())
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
                self.activate_ready_collectives(node, event, stage_causes, children)?;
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
            if state.roce_selective.is_some()
                && selective::find_sender(state.roce_selective, flow).is_some()
            {
                return self.host_roce_selective_timeout(node, event, flow, children);
            }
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
        qp::timers(node.id, token, tick_ns, timer_ns, |child| {
            self.emit_from_host(node, parent, child, children)
        })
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
            let receivers = match state.roce_receivers.as_deref_mut() {
                Some(receivers) => {
                    match receivers.binary_search_by_key(&packet.flow, |receiver| receiver.flow) {
                        Ok(position) => (receivers, position),
                        Err(_) if state.roce_selective.is_some() => {
                            return self.host_roce_selective_data_arrival(
                                node, event, packet, header, children,
                            );
                        }
                        Err(_) => return Err(unknown),
                    }
                }
                None if state.roce_selective.is_some() => {
                    return self
                        .host_roce_selective_data_arrival(node, event, packet, header, children);
                }
                None => return Err(unknown),
            };
            let receiver = &mut receivers.0[receivers.1];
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
            self.activate_ready_collectives(node, event, stage_causes, children)?;
        }
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn host_roce_selective_pacing_timer(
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
        let (emission, next_tick_ns, timer_ns, dcqcn_transition, record) = 'tick: {
            let (mut state, index) = self.host_parts_mut(node)?;
            let position = index.first_generator(packet.flow).ok_or(unexpected)?;
            let generator = &mut state.generators[position];
            let mut roce = *pfc::host::armed(event, packet.flow, generator)?;
            let sel =
                selective::find_sender_mut(state.roce_selective, packet.flow).ok_or(unexpected)?;
            let before = selective::snapshot(full, generator, &roce, sel);
            roce.pacer_armed = false;
            let frozen = crate::roce_selective::is_complete(&roce, sel) || sel.exhausted;
            let dcqcn_transition =
                pfc::host::phase_one(event, packet.flow, full, frozen, &mut roce.controller);
            let link = state.pfc.as_deref_mut().map(|port| pfc::host::Link {
                controllers: &port.paused_by_controller,
                parked: &mut port.pause_parked,
                credit: port.credit.as_deref().copied(),
            });
            if let Some(record) = selective::gate_tick(
                event,
                packet.flow,
                position,
                generator,
                &roce,
                sel,
                link,
                |id| image_flow(image, id),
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
                event,
                packet.flow,
                stop_time_ns,
                before,
                || image_flow_priority(image, packet.flow),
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
        self.emit_roce_timers(node, event, event.payload, next_tick_ns, timer_ns, children)?;
        if let Some(emission) = emission {
            let data = qp::data(packet.flow, now, emission);
            self.insert_packet(data, Some(now))?;
            self.enqueue_source_packet(node, &data, now)?;
            record::sourced(self, node.id, data)?;
            self.schedule_host_ready(node, event, data.id, children)?;
        }
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn host_roce_selective_ack_arrival(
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
        let data_class = flow.priority;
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
                self.activate_ready_collectives(node, event, stage_causes, children)?;
            }
        }
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn host_roce_selective_nack_arrival(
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
        let data_class = flow.priority;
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
    fn host_roce_selective_data_arrival(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        packet: PacketDescriptor,
        header: crate::RoceDataHeader,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let now = event.key.time_ns;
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
        self.mark_terminal(packet.id)?;
        if let Some(record) = record {
            self.mechanism_transitions.push(record);
        }
        if let Some(feedback) = feedback {
            let reply = selective::reply(packet, feedback);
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
            self.activate_ready_collectives(node, event, stage_causes, children)?;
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
    fn enqueue_source_packet(
        &mut self,
        node: NodeDescriptor,
        packet: &PacketDescriptor,
        source_time_ns: u64,
    ) -> Result<(), ExecutionError> {
        let slot = self.local_state_slot(node)?;
        let queue = &mut self
            .hosts
            .slices_mut()
            .0
            .get_mut(slot)
            .ok_or(ExecutionError::InvalidStateSlot {
                node: node.id,
                kind: node.kind,
                state_slot: node.state_slot,
            })?
            .queue;
        let position = source::position(queue.as_slices(), &self.packets, packet, source_time_ns);
        if position < queue.len() {
            queue.insert(position, packet.id);
        } else {
            queue.push_back(packet.id);
        }
        Ok(())
    }

    fn emit_feedback_driven_packet(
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
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let retry = tcp::select(&self.tcp_sent_segments, flow, request.retry)?;
        let (mut state, index) = self.host_parts_mut(node)?;
        let generator_index =
            index
                .first_generator(flow)
                .ok_or(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow,
                })?;
        let plan = tcp::prepare(
            tcp::Source {
                node: node.id,
                nodes: node_count,
                flow,
                now: now_ns,
            },
            &mut state.generators[generator_index],
            state.next_payload_seq,
            state.sourced_packets,
            retry,
            request.fill,
            request.reserved,
        )?;
        tcp::record_attempts(&mut self.tcp_sent_segments, &plan.packets)
            .map_err(tcp_segment_conflict_error)?;
        Ok(plan)
    }

    fn install_tcp_attempts(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        plan: TcpSendPlan,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        tcp::publish(&plan.packets, &mut |packet| {
            self.insert_packet(packet, Some(parent.key.time_ns))?;
            self.enqueue_source_packet(node, &packet, parent.key.time_ns)?;
            record::sourced(self, node.id, packet)
        })?;
        let (state, _) = self.host_parts_mut(node)?;
        let ready = tcp::wake(state.queue, *state.in_service, state.tx_ready_pending);
        tcp::issue(
            node.id,
            parent,
            plan.timer,
            ready,
            state.next_origin_seq,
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
}
