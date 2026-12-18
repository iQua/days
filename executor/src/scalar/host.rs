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
        let owns_generator = {
            let (_, index) = self.host_parts_mut(node)?;
            index.first_generator(packet.flow).is_some()
        };
        if !owns_generator {
            return self.host_preloaded_packet_arrival(node, event, children);
        }
        if let PacketKind::TcpData(header) = packet.kind {
            return self.host_tcp_initial_send(node, event, packet, header, children);
        }
        self.set_source_time(event.payload, event.key.time_ns)?;
        let (next_packet, next_departure_ns, schedule_ready) = {
            let stop_time_ns = self.image.stop_time_ns;
            let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
            let (mut state, index) = self.host_parts_mut(node)?;
            let generator_index =
                index
                    .first_generator(packet.flow)
                    .ok_or(ExecutionError::UnknownGenerator {
                        node: node.id,
                        flow: packet.flow,
                    })?;
            let (constant, candidate_departure_ns, next_departure_ns, next_status) = {
                let generator = &mut state.generators[generator_index];
                if generator.next_emission.status != GeneratorStatus::Scheduled
                    || generator.next_emission.departure_time_ns != event.key.time_ns
                    || generator.next_emission.payload != event.payload
                {
                    return Err(ExecutionError::UnexpectedGeneratorEmission {
                        node: node.id,
                        flow: packet.flow,
                        payload: event.payload,
                    });
                }

                generator.packets_emitted = generator
                    .packets_emitted
                    .checked_add(1)
                    .ok_or(ExecutionError::CounterOverflow(node.id))?;
                generator.bytes_emitted = generator
                    .bytes_emitted
                    .checked_add(packet.size_bytes)
                    .ok_or(ExecutionError::CounterOverflow(node.id))?;

                let FlowGeneratorKind::Constant(constant) = generator.kind else {
                    unreachable!("TCP emissions use the closed-loop transition")
                };
                let next_departure_ns = match constant.termination {
                    GeneratorTermination::Bytes(bytes) if generator.bytes_emitted < bytes => Some(
                        event
                            .key
                            .time_ns
                            .checked_add(constant.interval_ns)
                            .ok_or(ExecutionError::GeneratorTimeOverflow(packet.flow))?,
                    ),
                    GeneratorTermination::Bytes(_) => None,
                    GeneratorTermination::DurationNs(duration_ns) => {
                        let end_time_ns = constant
                            .first_departure_ns
                            .checked_add(duration_ns)
                            .ok_or(ExecutionError::GeneratorTimeOverflow(packet.flow))?;
                        let now = event.key.time_ns;
                        (constant.interval_ns < end_time_ns.saturating_sub(now))
                            .then(|| now + constant.interval_ns)
                    }
                };
                let next_status = match next_departure_ns {
                    Some(next) if next <= stop_time_ns => GeneratorStatus::Scheduled,
                    Some(_) => GeneratorStatus::Stopped,
                    None => GeneratorStatus::Finished,
                };
                (
                    constant,
                    next_departure_ns,
                    next_departure_ns.filter(|next| *next <= stop_time_ns),
                    next_status,
                )
            };
            let next_packet = if let Some(next_departure_ns) = next_departure_ns {
                let payload = allocate_payload_id(node.id, node_count, *state.next_payload_seq)
                    .ok_or(ExecutionError::PayloadSequenceOverflow(node.id))?;
                *state.next_payload_seq = state
                    .next_payload_seq
                    .checked_add(1)
                    .ok_or(ExecutionError::PayloadSequenceOverflow(node.id))?;
                state.generators[generator_index].next_emission = crate::ScheduledEmission {
                    status: GeneratorStatus::Scheduled,
                    departure_time_ns: next_departure_ns,
                    payload,
                };
                Some(PacketDescriptor {
                    id: payload,
                    flow: packet.flow,
                    size_bytes: constant.packet_size_bytes,
                    ecn_marked: false,
                    kind: PacketKind::Data,
                })
            } else {
                state.generators[generator_index].next_emission.status = next_status;
                if let Some(candidate) = candidate_departure_ns {
                    state.generators[generator_index]
                        .next_emission
                        .departure_time_ns = candidate;
                }
                None
            };

            *state.sourced_packets = state
                .sourced_packets
                .checked_add(1)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
            let schedule_ready = if state.in_service.is_none() && !*state.tx_ready_pending {
                *state.tx_ready_pending = true;
                true
            } else {
                false
            };
            (next_packet, next_departure_ns, schedule_ready)
        };
        self.enqueue_source_packet(node, event.payload)?;

        self.record_sourced(node.id, packet)?;
        if let Some(next_packet) = next_packet {
            self.insert_packet(next_packet, Some(next_departure_ns.expect("produced time")))?;
            self.emit_from_host(
                node,
                event,
                ChildEmission {
                    target: node.id,
                    kind: EventKind::PacketArrival,
                    payload: next_packet.id,
                    time_ns: next_departure_ns.expect("a produced packet has a departure"),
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
        let plan = self.prepare_tcp_attempts(node, flow, parent.key.time_ns, None, true, false)?;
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
            generator.next_emission = crate::ScheduledEmission {
                status: crate::roce::armed_status(&roce),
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
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        self.set_source_time(event.payload, event.key.time_ns)?;
        {
            let (mut state, index) = self.host_parts_mut(node)?;
            let generator = &mut state.generators[index.first_generator(packet.flow).ok_or(
                ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow: packet.flow,
                },
            )?];
            let FlowGeneratorKind::Tcp(mut tcp) = generator.kind else {
                return Err(ExecutionError::UnexpectedGeneratorEmission {
                    node: node.id,
                    flow: packet.flow,
                    payload: packet.id,
                });
            };
            if generator.next_emission.status != GeneratorStatus::Scheduled
                || generator.next_emission.payload != packet.id
                || generator.next_emission.departure_time_ns != event.key.time_ns
                || header.sequence != tcp.next_sequence
                || header.sent_time_ns != event.key.time_ns
                || header.retransmission
            {
                return Err(ExecutionError::UnexpectedGeneratorEmission {
                    node: node.id,
                    flow: packet.flow,
                    payload: packet.id,
                });
            }
            generator.packets_emitted = generator
                .packets_emitted
                .checked_add(1)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
            generator.bytes_emitted = generator
                .bytes_emitted
                .checked_add(packet.size_bytes)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
            tcp.next_sequence = tcp
                .next_sequence
                .checked_add(packet.size_bytes)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
            tcp.bytes_in_flight = tcp
                .bytes_in_flight
                .checked_add(packet.size_bytes)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
            tcp.last_attempt = packet.id;
            generator.feedback.outstanding_bytes = tcp.bytes_in_flight;
            generator.feedback.unacknowledged_bytes = tcp.bytes_in_flight;
            generator.next_emission.status = GeneratorStatus::Blocked;
            generator.kind = FlowGeneratorKind::Tcp(tcp);
            *state.sourced_packets = state
                .sourced_packets
                .checked_add(1)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
        }
        seed_tcp_segment(&mut self.tcp_sent_segments, packet)?;
        self.enqueue_source_packet(node, packet.id)?;
        self.record_sourced(node.id, packet)?;
        let plan =
            self.prepare_tcp_attempts(node, packet.flow, event.key.time_ns, None, true, false)?;
        self.install_tcp_attempts(node, event, plan, children)
    }

    fn host_preloaded_packet_arrival(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let packet = self.packet(event.payload)?;
        self.set_source_time(event.payload, event.key.time_ns)?;
        let schedule_ready = {
            let state = self.host_state_mut(node)?;
            state.sourced_packets = state
                .sourced_packets
                .checked_add(1)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
            if state.in_service.is_none() && !state.tx_ready_pending {
                state.tx_ready_pending = true;
                true
            } else {
                false
            }
        };
        self.enqueue_source_packet(node, event.payload)?;
        self.record_sourced(node.id, packet)?;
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
        let (egress_link, payload) = {
            let state = self.host_state_mut(node)?;
            state.tx_ready_pending = false;
            if state.in_service.is_some() {
                return Err(ExecutionError::HostAlreadyTransmitting(node.id));
            }

            if state.pfc.is_none() {
                let Some(payload) = state.queue.pop_front() else {
                    return Ok(());
                };
                state.in_service = Some(payload);
                (state.egress_link, payload)
            } else {
                // Host-link PFC: the first queued packet whose class is not paused.
                let Some(selected) = self.host_pfc_start_eligible(node)? else {
                    return Ok(());
                };
                selected
            }
        };

        let link = self.link(egress_link)?;
        if link.source != node.id {
            return Err(ExecutionError::LinkSourceMismatch {
                link: link.id,
                expected_source: node.id,
                actual_source: link.source,
            });
        }

        self.start_transmission(node.id, payload)?;
        let arrival_time_ns =
            link.arrival_time_ns(event.key.time_ns, self.packet_size(payload)?)?;
        let departure_time_ns = arrival_time_ns
            .checked_sub(link.propagation_ns)
            .ok_or(ExecutionError::Time(TimeError::ArrivalOverflow))?;

        // Emission order is semantic: completion first, then the remote message.
        self.emit_from_host(
            node,
            event,
            ChildEmission {
                target: node.id,
                kind: EventKind::TxComplete,
                payload,
                time_ns: departure_time_ns,
            },
            children,
        )?;
        self.emit_from_host(
            node,
            event,
            ChildEmission {
                target: self.packet_remote_target(payload, link.id)?,
                kind: EventKind::RemoteArrival,
                payload,
                time_ns: arrival_time_ns,
            },
            children,
        )
    }

    pub(super) fn host_tx_complete(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let schedule_ready = {
            let state = self.host_state_mut(node)?;
            if state.in_service != Some(event.payload) {
                return Err(ExecutionError::UnexpectedTxComplete {
                    node: node.id,
                    expected: state.in_service,
                    actual: event.payload,
                });
            }

            state.in_service = None;
            state.departed_packets = state
                .departed_packets
                .checked_add(1)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;

            if state.pfc.is_some() {
                None
            } else if !state.queue.is_empty() && !state.tx_ready_pending {
                state.tx_ready_pending = true;
                Some(true)
            } else {
                Some(false)
            }
        };
        // Host-link PFC: service resumes only for a packet whose class is not paused.
        let schedule_ready = match schedule_ready {
            Some(schedule_ready) => schedule_ready,
            None => self.host_pfc_claim_ready(node)?,
        };

        let packet = self.packet(event.payload)?;
        self.record_departure(node.id, packet, event.key)?;
        self.finish_transmission(node.id, event.payload)?;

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

    /// The queue position of the first packet a host may send under host-link PFC or credit flow
    /// control: under PFC, the first whose class (`packet_priority`) is not paused; under credits,
    /// the queue head iff `available_credits >= units(head)`.
    fn host_pfc_first_eligible(
        &self,
        node: NodeDescriptor,
    ) -> Result<Option<usize>, ExecutionError> {
        let state = self.host_state(node)?;
        let Some(pfc) = state.pfc.as_deref() else {
            return Ok((!state.queue.is_empty()).then_some(0));
        };
        if let Some(credit) = pfc.credit.as_deref().copied() {
            let Some(&payload) = state.queue.front() else {
                return Ok(None);
            };
            let packet = self.packet(payload)?;
            return Ok(
                (credit.available_credits >= credit.packet_units(packet.size_bytes)).then_some(0),
            );
        }
        for (position, payload) in state.queue.iter().enumerate() {
            let packet = self.packet(*payload)?;
            let priority = usize::from(self.flow(packet.flow)?.packet_priority(packet.kind));
            if !pfc.is_paused(priority) {
                return Ok(Some(position));
            }
        }
        Ok(None)
    }

    /// Starts serving the first eligible packet of a host with host-link PFC or credit flow
    /// control; `None` when paused or short of credits.
    #[inline(never)]
    fn host_pfc_start_eligible(
        &mut self,
        node: NodeDescriptor,
    ) -> Result<Option<(LinkId, PayloadId)>, ExecutionError> {
        let Some(position) = self.host_pfc_first_eligible(node)? else {
            return Ok(None);
        };
        if self
            .host_state(node)?
            .pfc
            .as_deref()
            .is_some_and(|pfc| pfc.has_credit())
        {
            let payload = self.host_state(node)?.queue[position];
            let packet_size = self.packet(payload)?.size_bytes;
            let state = self.host_state_mut(node)?;
            let credit = state
                .pfc
                .as_deref_mut()
                .and_then(|pfc| pfc.credit.as_deref_mut())
                .ok_or(ExecutionError::InvalidSchedulerState(node.id))?;
            let needed = credit.packet_units(packet_size);
            credit.available_credits = credit
                .available_credits
                .checked_sub(needed)
                .ok_or(ExecutionError::InvalidSchedulerState(node.id))?;
        }
        let state = self.host_state_mut(node)?;
        let payload = state
            .queue
            .remove(position)
            .ok_or(ExecutionError::InvalidSchedulerState(node.id))?;
        state.in_service = Some(payload);
        Ok(Some((state.egress_link, payload)))
    }
    /// Claim the next host TxReady after completion when PFC allows service.
    #[inline(never)]
    fn host_pfc_claim_ready(&mut self, node: NodeDescriptor) -> Result<bool, ExecutionError> {
        let eligible = self.host_pfc_first_eligible(node)?.is_some();
        let state = self.host_state_mut(node)?;
        if eligible && !state.tx_ready_pending {
            state.tx_ready_pending = true;
            Ok(true)
        } else {
            Ok(false)
        }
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
        let priority = usize::from(header.priority);
        let now = event.key.time_ns;
        let stop_time_ns = self.image.stop_time_ns;
        let image = self.image;
        // The validator pins every control lane into a host to the host's egress link.
        let (unpaused, transition) = {
            let (state, _) = self.host_parts_mut(node)?;
            let pfc = state
                .pfc
                .as_deref_mut()
                .ok_or(ExecutionError::InvalidSchedulerState(node.id))?;
            let before_controllers = pfc.paused_by_controller[priority]
                .iter()
                .copied()
                .collect::<Vec<_>>();
            let unpaused = if header.pause {
                pfc.paused_by_controller[priority].insert(event.key.origin_node);
                false
            } else {
                // A duplicate or early resume is an idempotent no-op; another controller may
                // still own the aggregate pause.
                pfc.paused_by_controller[priority].remove(&event.key.origin_node)
                    && !pfc.is_paused(priority)
            };
            let transition =
                crate::MechanismTransitionRecord::PfcControl(crate::PfcControlTransitionRecord {
                    key: event.key,
                    node: node.id,
                    queue_id: 0,
                    controlled_link: header.controlled_link,
                    controller: event.key.origin_node,
                    priority: header.priority,
                    action: if header.pause {
                        crate::PfcControlAction::Pause
                    } else {
                        crate::PfcControlAction::Resume
                    },
                    before_controllers,
                    after_controllers: pfc.paused_by_controller[priority].iter().copied().collect(),
                });
            (unpaused, transition)
        };
        if self.observation_mode == ObservationMode::Full {
            self.mechanism_transitions.push(transition);
        }
        self.mark_terminal(event.payload)?;
        if !unpaused {
            return Ok(());
        }
        let ready_payload = match self.host_pfc_first_eligible(node)? {
            Some(position) => {
                let (state, _) = self.host_parts_mut(node)?;
                if state.in_service.is_none() && !*state.tx_ready_pending {
                    *state.tx_ready_pending = true;
                    Some(state.queue[position])
                } else {
                    None
                }
            }
            None => None,
        };
        // Restart the pause-parked queue pairs of this class.
        let mut restarts = Vec::new();
        let mut records = Vec::new();
        {
            let (mut state, _) = self.host_parts_mut(node)?;
            let parked = std::mem::take(
                &mut state
                    .pfc
                    .as_deref_mut()
                    .ok_or(ExecutionError::InvalidSchedulerState(node.id))?
                    .pause_parked[priority],
            );
            for position in parked {
                // The validator pins every listed position to a queue pair of this host.
                let generator = &mut state.generators[position];
                let FlowGeneratorKind::Roce(mut roce) = generator.kind else {
                    return Err(ExecutionError::InvalidSchedulerState(node.id));
                };
                let before = crate::roce::RoceSenderView::of(generator, &roce);
                let flow = generator.flow;
                // A phase-0 transition: the controller instants before `now` apply first.
                let complete = roce.snd_una >= roce.pacer.total_bytes;
                let materialized = dcqcn_materialize(&mut roce.controller, complete, now)
                    .filter(|(_, advance)| advance.applied_rate_change());
                if let Some((controller_before, advance)) = materialized {
                    records.push(crate::MechanismTransitionRecord::Dcqcn(dcqcn_record(
                        event.key,
                        node.id,
                        flow,
                        crate::DcqcnTransitionKind::Advance,
                        now,
                        advance,
                        false,
                        controller_before,
                        roce.controller,
                    )));
                }
                let tick_ns = restart_roce_pacer(generator, &mut roce, now, stop_time_ns, false)?;
                settle_roce_sender(generator, &roce, generator.next_emission.status);
                generator.kind = FlowGeneratorKind::Roce(roce);
                records.push(roce_sender_record(
                    event.key,
                    node.id,
                    flow,
                    crate::RoceSenderKind::Resume,
                    None,
                    image_flow_priority(image, flow)?,
                    &roce,
                    None,
                    None,
                    None,
                    before,
                    crate::roce::RoceSenderView::of(generator, &roce),
                ));
                restarts.extend(tick_ns.map(|time_ns| (roce.pacing_timer_payload, time_ns)));
            }
        }
        if self.observation_mode == ObservationMode::Full {
            self.mechanism_transitions.extend(records);
        }
        if let Some(payload) = ready_payload {
            self.emit_from_host(
                node,
                event,
                ChildEmission {
                    target: node.id,
                    kind: EventKind::TxReady,
                    payload,
                    time_ns: now,
                },
                children,
            )?;
        }
        for (payload, time_ns) in restarts {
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
        if header.credits == 0 {
            return Err(ExecutionError::InvalidSchedulerState(node.id));
        }
        let now = event.key.time_ns;
        let stop_time_ns = self.image.stop_time_ns;
        let image = self.image;
        let available_credits = {
            let (state, _) = self.host_parts_mut(node)?;
            if state.egress_link != header.controlled_link {
                return Err(ExecutionError::InvalidSchedulerState(node.id));
            }
            let credit = state
                .pfc
                .as_deref_mut()
                .and_then(|pfc| pfc.credit.as_deref_mut())
                .ok_or(ExecutionError::InvalidSchedulerState(node.id))?;
            let updated = credit
                .available_credits
                .checked_add(header.credits)
                .filter(|&credits| credits <= credit.initial_credits)
                .ok_or(ExecutionError::InvalidSchedulerState(node.id))?;
            credit.available_credits = updated;
            updated
        };
        self.mark_terminal(event.payload)?;
        let ready_payload = match self.host_pfc_first_eligible(node)? {
            Some(position) => {
                let (state, _) = self.host_parts_mut(node)?;
                if state.in_service.is_none() && !*state.tx_ready_pending {
                    *state.tx_ready_pending = true;
                    Some(state.queue[position])
                } else {
                    None
                }
            }
            None => None,
        };
        // Restart every credit-parked RoCE queue pair whose next packet now fits available_credits,
        // in canonical generator-position (`FlowId`) order across all classes.
        let mut restarts = Vec::new();
        let mut records = Vec::new();
        {
            let (mut state, _) = self.host_parts_mut(node)?;
            let credit = state
                .pfc
                .as_deref()
                .and_then(|pfc| pfc.credit.as_deref().copied())
                .ok_or(ExecutionError::InvalidSchedulerState(node.id))?;
            let mut eligible = Vec::new();
            {
                let pfc = state
                    .pfc
                    .as_deref()
                    .ok_or(ExecutionError::InvalidSchedulerState(node.id))?;
                for (class, set) in pfc.pause_parked.iter().enumerate() {
                    for &position in set {
                        let generator = &state.generators[position];
                        let FlowGeneratorKind::Roce(roce) = generator.kind else {
                            return Err(ExecutionError::InvalidSchedulerState(node.id));
                        };
                        let needed = if roce.next_psn < roce.pacer.total_bytes {
                            credit.packet_units(crate::roce::packet_size(&roce, roce.next_psn))
                        } else {
                            0
                        };
                        if available_credits >= needed {
                            eligible.push((position, class));
                        }
                    }
                }
            }
            eligible.sort_unstable_by_key(|&(position, _)| position);
            for (position, class) in eligible {
                state
                    .pfc
                    .as_deref_mut()
                    .ok_or(ExecutionError::InvalidSchedulerState(node.id))?
                    .pause_parked[class]
                    .remove(&position);
                let generator = &mut state.generators[position];
                let FlowGeneratorKind::Roce(mut roce) = generator.kind else {
                    return Err(ExecutionError::InvalidSchedulerState(node.id));
                };
                let before = crate::roce::RoceSenderView::of(generator, &roce);
                let flow = generator.flow;
                let complete = roce.snd_una >= roce.pacer.total_bytes;
                let materialized = dcqcn_materialize(&mut roce.controller, complete, now)
                    .filter(|(_, advance)| advance.applied_rate_change());
                if let Some((controller_before, advance)) = materialized {
                    records.push(crate::MechanismTransitionRecord::Dcqcn(dcqcn_record(
                        event.key,
                        node.id,
                        flow,
                        crate::DcqcnTransitionKind::Advance,
                        now,
                        advance,
                        false,
                        controller_before,
                        roce.controller,
                    )));
                }
                let tick_ns = restart_roce_pacer(generator, &mut roce, now, stop_time_ns, false)?;
                settle_roce_sender(generator, &roce, generator.next_emission.status);
                generator.kind = FlowGeneratorKind::Roce(roce);
                records.push(roce_sender_record(
                    event.key,
                    node.id,
                    flow,
                    crate::RoceSenderKind::Resume,
                    None,
                    image_flow_priority(image, flow)?,
                    &roce,
                    None,
                    None,
                    None,
                    before,
                    crate::roce::RoceSenderView::of(generator, &roce),
                ));
                restarts.extend(tick_ns.map(|time_ns| (roce.pacing_timer_payload, time_ns)));
            }
        }
        if self.observation_mode == ObservationMode::Full {
            self.mechanism_transitions.extend(records);
        }
        if let Some(payload) = ready_payload {
            self.emit_from_host(
                node,
                event,
                ChildEmission {
                    target: node.id,
                    kind: EventKind::TxReady,
                    payload,
                    time_ns: now,
                },
                children,
            )?;
        }
        for (payload, time_ns) in restarts {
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
                .dcqcn_receivers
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
        self.record_arrival(node.id, packet, event.key, disposition)?;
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
        let cnp_plan = {
            let state = self.host_state_mut(node)?;
            let receiver = state
                .dcqcn_receivers
                .iter_mut()
                .find(|receiver| receiver.flow == packet.flow)
                .ok_or(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow: packet.flow,
                })?;
            state.received_packets = state
                .received_packets
                .checked_add(1)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
            if !crate::roce::notification_point_sends_cnp(
                receiver,
                event.key.time_ns,
                packet.ecn_codepoint() == crate::EcnCodepoint::Ce,
            ) {
                None
            } else {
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
                Some((payload, receiver.cnp_size_bytes, schedule_ready))
            }
        };
        self.record_arrival(node.id, packet, event.key, ArrivalDisposition::Delivered)?;
        self.mark_terminal(packet.id)?;
        if let Some((payload, size_bytes, schedule_ready)) = cnp_plan {
            let cnp = PacketDescriptor {
                id: payload,
                flow: packet.flow,
                size_bytes,
                ecn_marked: false,
                kind: PacketKind::DcqcnCnp(crate::DcqcnCnpHeader {
                    trigger_payload: packet.id,
                }),
            };
            self.insert_packet(cnp, Some(event.key.time_ns))?;
            self.enqueue_source_packet(node, payload)?;
            self.record_sourced(node.id, cnp)?;
            if schedule_ready {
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
            let generator = &mut state.generators[position];
            generator.feedback.arrivals = generator
                .feedback
                .arrivals
                .checked_add(1)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
            // Apply controller updates strictly before `now`, then feedback. A completed flow
            // ignores feedback because its controller is frozen. A rate change also updates
            // the prediction for an armed tick.
            let now = event.key.time_ns;
            let applied = match generator.kind {
                FlowGeneratorKind::Dcqcn(mut dcqcn) => {
                    if !matches!(
                        generator.next_emission.status,
                        GeneratorStatus::Scheduled | GeneratorStatus::Blocked
                    ) {
                        None
                    } else {
                        let before = dcqcn.controller;
                        let advance = dcqcn.controller.on_feedback(now);
                        if dcqcn.controller.current_rate_bps != before.current_rate_bps {
                            let rate = &mut dcqcn.rate;
                            rate.rate_numerator_bits_per_second = dcqcn.controller.current_rate_bps;
                            let size = rate
                                .packet_size_bytes
                                .min(rate.total_bytes - generator.bytes_emitted);
                            generator.next_emission.status = dcqcn_tick_status(rate, size);
                        }
                        generator.kind = FlowGeneratorKind::Dcqcn(dcqcn);
                        Some((before, advance, dcqcn.controller))
                    }
                }
                _ => {
                    return Err(ExecutionError::UnknownGenerator {
                        node: node.id,
                        flow: packet.flow,
                    });
                }
            };
            applied.map(|(before, advance, after)| {
                dcqcn_record(
                    event.key,
                    node.id,
                    packet.flow,
                    crate::DcqcnTransitionKind::Feedback,
                    now,
                    advance,
                    false,
                    before,
                    after,
                )
            })
        };
        if self.observation_mode == ObservationMode::Full {
            self.mechanism_transitions
                .extend(transition.map(crate::MechanismTransitionRecord::Dcqcn));
        }
        self.record_arrival(node.id, packet, event.key, ArrivalDisposition::Feedback)?;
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
        let (ack_payload, acknowledgment, ack_size_bytes, stage_causes) = {
            let (mut state, index) = self.host_parts_mut(node)?;
            let receiver = &mut state.tcp_receivers[index.first_receiver(packet.flow).ok_or(
                ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow: packet.flow,
                },
            )?];
            let end = header
                .sequence
                .checked_add(packet.size_bytes)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
            let frontier_before = receiver.next_expected_sequence;
            tcp_receive_range(receiver, header.sequence, end);
            let advanced = receiver.next_expected_sequence - frontier_before;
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
            let payload = allocate_payload_id(node.id, node_count, *state.next_payload_seq)
                .ok_or(ExecutionError::PayloadSequenceOverflow(node.id))?;
            *state.next_payload_seq = state
                .next_payload_seq
                .checked_add(1)
                .ok_or(ExecutionError::PayloadSequenceOverflow(node.id))?;
            *state.received_packets = state
                .received_packets
                .checked_add(1)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
            *state.sourced_packets = state
                .sourced_packets
                .checked_add(1)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
            (
                payload,
                receiver.next_expected_sequence,
                receiver.ack_size_bytes,
                stage_causes,
            )
        };
        self.record_arrival(node.id, packet, event.key, ArrivalDisposition::Delivered)?;
        self.mark_terminal(packet.id)?;
        let ack = PacketDescriptor {
            id: ack_payload,
            flow: packet.flow,
            size_bytes: ack_size_bytes,
            ecn_marked: false,
            kind: PacketKind::TcpAck(TcpAckHeader {
                acknowledgment,
                acknowledged_bytes: packet.size_bytes,
                echoed_sent_time_ns: header.sent_time_ns,
            }),
        };
        self.insert_packet(ack, Some(event.key.time_ns))?;
        self.enqueue_source_packet(node, ack.id)?;
        self.record_sourced(node.id, ack)?;
        let ready = {
            let (state, _) = self.host_parts_mut(node)?;
            if state.in_service.is_none() && !*state.tx_ready_pending {
                *state.tx_ready_pending = true;
                true
            } else {
                false
            }
        };
        if ready {
            self.emit_from_host(
                node,
                event,
                ChildEmission {
                    target: node.id,
                    kind: EventKind::TxReady,
                    payload: ack.id,
                    time_ns: event.key.time_ns,
                },
                children,
            )?;
        }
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
        self.record_arrival(node.id, packet, event.key, ArrivalDisposition::Feedback)?;
        self.mark_terminal(packet.id)?;

        let (
            retransmit_sequence,
            fill_window,
            acknowledged_through,
            transition,
            scheduled_send_pending,
            superseded_timer,
            stage_completed,
        ) = {
            let (mut state, index) = self.host_parts_mut(node)?;
            let position =
                index
                    .first_generator(packet.flow)
                    .ok_or(ExecutionError::UnknownGenerator {
                        node: node.id,
                        flow: packet.flow,
                    })?;
            let is_stage = state.stages.stage(position).is_some();
            let generator = &mut state.generators[position];
            let FlowGeneratorKind::Tcp(mut tcp) = generator.kind else {
                return Err(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow: packet.flow,
                });
            };
            apply_generator_feedback(generator, node.id)?;
            let acknowledgment = header.acknowledgment.min(tcp.next_sequence);
            let before = tcp.control;
            let mut input = None;
            let mut retransmit = None;
            let mut fill = false;
            let mut acknowledged_through = None;
            // Every `Some -> None` transition reports the disarmed timer's identity. The queue
            // owner removes its event in the same transition, so it cannot appear in a later
            // checkpoint.
            let mut superseded = None;
            if acknowledgment > tcp.highest_ack {
                let acknowledged_bytes = acknowledgment - tcp.highest_ack;
                let flight_before = tcp.bytes_in_flight;
                let rtt_sample = event
                    .key
                    .time_ns
                    .saturating_sub(header.echoed_sent_time_ns)
                    .max(1);
                tcp.rto_ns =
                    crate::tcp::update_rto_ns(&mut tcp.srtt_ns, &mut tcp.rtt_var_ns, rtt_sample);
                tcp.control.on_new_ack(
                    acknowledged_bytes,
                    event.key.time_ns,
                    rtt_sample,
                    flight_before,
                    acknowledgment,
                );
                input = Some(TcpTransitionInput::NewAck {
                    acknowledged_bytes,
                    rtt_sample_ns: rtt_sample,
                    flight_size_bytes: flight_before,
                    acknowledgment,
                });
                tcp.bytes_in_flight = tcp.bytes_in_flight.saturating_sub(acknowledged_bytes);
                tcp.highest_ack = acknowledgment;
                acknowledged_through = Some(acknowledgment);
                tcp.duplicate_acks = 0;
                tcp.recovery_high_sequence = tcp.control.recovery_high_sequence();
                superseded = tcp.active_timer.take();
                if tcp.control.phase() == crate::TcpPhase::FastRecovery
                    && acknowledgment < tcp.recovery_high_sequence
                {
                    retransmit = Some(acknowledgment);
                }
                fill = acknowledgment < tcp.total_bytes;
            } else if acknowledgment == tcp.highest_ack
                && tcp.highest_ack < tcp.total_bytes
                && tcp.bytes_in_flight != 0
            {
                input = Some(TcpTransitionInput::DuplicateAck {
                    flight_size_bytes: tcp.bytes_in_flight,
                    recovery_high_sequence: tcp.next_sequence,
                });
                let fast_retransmit = tcp
                    .control
                    .on_duplicate_ack(tcp.bytes_in_flight, event.key.time_ns);
                tcp.duplicate_acks = tcp.control.duplicate_acks();
                if fast_retransmit {
                    tcp.recovery_high_sequence = tcp.next_sequence;
                    tcp.control
                        .set_recovery_high_sequence(tcp.recovery_high_sequence);
                    superseded = tcp.active_timer.take();
                    retransmit = Some(tcp.highest_ack);
                } else if tcp.control.phase() == crate::TcpPhase::FastRecovery {
                    fill = true;
                }
            }
            generator.feedback.outstanding_bytes = tcp.bytes_in_flight;
            generator.feedback.unacknowledged_bytes = tcp.bytes_in_flight;
            generator.kind = FlowGeneratorKind::Tcp(tcp);
            let scheduled_send_pending =
                generator.next_emission.status == GeneratorStatus::Scheduled;
            let transition = input.map(|input| TcpTransitionRecord {
                key: event.key,
                node: node.id,
                flow: packet.flow,
                mss_bytes: tcp.mss_bytes,
                input,
                before,
                after: tcp.control,
            });
            // A wrapped stage's local successors wait for its last byte to be acknowledged. Only
            // the new ACK that first reaches the total advances `highest_ack` to it.
            let stage_completed = is_stage
                && acknowledged_through.is_some_and(|acknowledged| acknowledged >= tcp.total_bytes);
            (
                retransmit,
                fill,
                acknowledged_through,
                transition,
                scheduled_send_pending,
                superseded,
                stage_completed,
            )
        };
        let mut stage_causes = PendingCauses::default();
        if stage_completed {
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
                ack_number: acknowledged_through.expect("a completing ACK advances the sender"),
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
        if let Some(timer) = superseded_timer {
            self.cancel_superseded_timer(node.id, timer);
        }
        if let Some(acknowledgment) = acknowledged_through {
            acknowledge_tcp_segments(&mut self.tcp_sent_segments, packet.flow, acknowledgment)?;
        }
        let sender_transition = transition.is_some();
        if self.observation_mode == ObservationMode::Full {
            self.tcp_transitions.extend(transition);
        }
        // A Scheduled TCP descriptor already reserves next_sequence and owns its pending
        // PacketArrival. ACKs may update the sender and ledger, and loss recovery may retransmit
        // an older sequence, but fresh window fill must wait for the reserved event.
        if sender_transition && !(scheduled_send_pending && retransmit_sequence.is_none()) {
            let plan = self.prepare_tcp_attempts(
                node,
                packet.flow,
                event.key.time_ns,
                retransmit_sequence,
                fill_window && !scheduled_send_pending,
                scheduled_send_pending,
            )?;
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
        let mut timed_out = None;
        {
            let state = self.host_state_mut(node)?;
            for generator in &mut state.generators {
                let FlowGeneratorKind::Tcp(mut tcp) = generator.kind else {
                    continue;
                };
                let Some(timer) = tcp.active_timer else {
                    continue;
                };
                if timer.attempt != event.payload || timer.deadline_ns != event.key.time_ns {
                    continue;
                }
                tcp.active_timer = None;
                let before = tcp.control;
                let flight_size_bytes = tcp.bytes_in_flight;
                tcp.control
                    .on_timeout(tcp.bytes_in_flight, event.key.time_ns);
                tcp.duplicate_acks = 0;
                tcp.recovery_high_sequence = tcp.next_sequence;
                tcp.control.set_recovery_high_sequence(tcp.next_sequence);
                tcp.rto_ns = timer.rto_ns.saturating_mul(2).min(60_000_000_000);
                let sequence = tcp.highest_ack;
                generator.kind = FlowGeneratorKind::Tcp(tcp);
                timed_out = Some((
                    generator.flow,
                    sequence,
                    TcpTransitionRecord {
                        key: event.key,
                        node: node.id,
                        flow: generator.flow,
                        mss_bytes: tcp.mss_bytes,
                        input: TcpTransitionInput::Timeout {
                            flight_size_bytes,
                            recovery_high_sequence: tcp.next_sequence,
                        },
                        before,
                        after: tcp.control,
                    },
                ));
                break;
            }
        }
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
        let plan =
            self.prepare_tcp_attempts(node, flow, event.key.time_ns, Some(sequence), false, false)?;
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
        let compute_stage_owns = {
            let (state, index) = self.host_parts_mut(node)?;
            index
                .generators_of(packet.flow)
                .iter()
                .any(|(_, position)| {
                    state
                        .stages
                        .stage(*position)
                        .is_some_and(|stage| matches!(stage.role, crate::StageRole::Compute(_)))
                })
        };
        if compute_stage_owns {
            return self.host_compute_timer(node, event, packet.flow, children);
        }
        let dcqcn_owns = {
            let (state, index) = self.host_parts_mut(node)?;
            index
                .generators_of(packet.flow)
                .iter()
                .any(|(_, position)| {
                    matches!(
                        state.generators[*position].kind,
                        FlowGeneratorKind::Dcqcn(_)
                    )
                })
        };
        if dcqcn_owns {
            return self.host_dcqcn_pacing_timer(node, event, packet, children);
        }
        let stop_time_ns = self.image.stop_time_ns;
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let mut emitted = false;
        let mut next_packet = None;
        let mut next_timer = None;
        let mut terminal_unused_token = false;
        let transition;

        {
            let (mut state, index) = self.host_parts_mut(node)?;
            let Some(generator_index) = index.first_generator(packet.flow) else {
                return Ok(());
            };
            let generator = &mut state.generators[generator_index];
            let FlowGeneratorKind::Rate(mut rate) = generator.kind else {
                return Ok(());
            };
            if !matches!(
                generator.next_emission.status,
                GeneratorStatus::Scheduled | GeneratorStatus::Blocked
            ) || generator.next_emission.payload != event.payload
                || generator.next_emission.departure_time_ns != event.key.time_ns
            {
                return Ok(());
            }

            let config = crate::RateReplayConfig {
                pacing_interval_ns: rate.pacing_interval_ns,
                packet_size_bytes: rate.packet_size_bytes,
                total_bytes: rate.total_bytes,
                rate_numerator_bits_per_second: rate.rate_numerator_bits_per_second,
                rate_denominator: rate.rate_denominator,
            };
            let before = crate::RateReplayState {
                packets_emitted: generator.packets_emitted,
                bytes_emitted: generator.bytes_emitted,
                credit_quanta: rate.credit_quanta,
                status: generator.next_emission.status,
                next_time_ns: generator.next_emission.departure_time_ns,
            };

            let scale = pacing_credit_scale(rate.rate_denominator)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
            let tick_credit =
                pacing_tick_credit(rate.rate_numerator_bits_per_second, rate.pacing_interval_ns)
                    .ok_or(ExecutionError::CounterOverflow(node.id))?;
            let packet_cost = paced_packet_cost(packet.size_bytes, scale)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
            rate.credit_quanta = rate
                .credit_quanta
                .checked_add(tick_credit)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
            if rate.credit_quanta >= packet_cost {
                rate.credit_quanta -= packet_cost;
                generator.packets_emitted = generator
                    .packets_emitted
                    .checked_add(1)
                    .ok_or(ExecutionError::CounterOverflow(node.id))?;
                generator.bytes_emitted = generator
                    .bytes_emitted
                    .checked_add(packet.size_bytes)
                    .ok_or(ExecutionError::CounterOverflow(node.id))?;
                *state.sourced_packets = state
                    .sourced_packets
                    .checked_add(1)
                    .ok_or(ExecutionError::CounterOverflow(node.id))?;
                emitted = true;
            }

            let finished = generator.bytes_emitted >= rate.total_bytes;
            let candidate_time = (!finished)
                .then(|| {
                    event
                        .key
                        .time_ns
                        .checked_add(rate.pacing_interval_ns)
                        .ok_or(ExecutionError::GeneratorTimeOverflow(packet.flow))
                })
                .transpose()?;
            if let Some(next_time) = candidate_time.filter(|time| *time <= stop_time_ns) {
                let (payload, size_bytes) = if emitted {
                    let payload = allocate_payload_id(node.id, node_count, *state.next_payload_seq)
                        .ok_or(ExecutionError::PayloadSequenceOverflow(node.id))?;
                    *state.next_payload_seq = state
                        .next_payload_seq
                        .checked_add(1)
                        .ok_or(ExecutionError::PayloadSequenceOverflow(node.id))?;
                    let remaining = rate.total_bytes - generator.bytes_emitted;
                    (payload, rate.packet_size_bytes.min(remaining))
                } else {
                    (packet.id, packet.size_bytes)
                };
                let next_cost = paced_packet_cost(size_bytes, scale)
                    .ok_or(ExecutionError::CounterOverflow(node.id))?;
                generator.next_emission = crate::ScheduledEmission {
                    status: if rate
                        .credit_quanta
                        .checked_add(tick_credit)
                        .is_some_and(|credit| credit >= next_cost)
                    {
                        GeneratorStatus::Scheduled
                    } else {
                        GeneratorStatus::Blocked
                    },
                    departure_time_ns: next_time,
                    payload,
                };
                if emitted {
                    next_packet = Some(PacketDescriptor {
                        id: payload,
                        flow: packet.flow,
                        size_bytes,
                        ecn_marked: false,
                        kind: PacketKind::Data,
                    });
                }
                next_timer = Some((payload, next_time));
            } else {
                generator.next_emission.status = if finished {
                    GeneratorStatus::Finished
                } else {
                    GeneratorStatus::Stopped
                };
                if let Some(candidate_time) = candidate_time {
                    generator.next_emission.departure_time_ns = candidate_time;
                }
                terminal_unused_token = !emitted;
            }
            generator.kind = FlowGeneratorKind::Rate(rate);
            transition = crate::MechanismTransitionRecord::Rate(crate::RateTransitionRecord {
                key: event.key,
                node: node.id,
                flow: packet.flow,
                payload: packet.id,
                stop_time_ns,
                current_packet_size_bytes: packet.size_bytes,
                config,
                before,
                after: crate::RateReplayState {
                    packets_emitted: generator.packets_emitted,
                    bytes_emitted: generator.bytes_emitted,
                    credit_quanta: rate.credit_quanta,
                    status: generator.next_emission.status,
                    next_time_ns: generator.next_emission.departure_time_ns,
                },
            });
        }

        if self.observation_mode == ObservationMode::Full {
            self.mechanism_transitions.push(transition);
        }

        if emitted {
            self.set_source_time(packet.id, event.key.time_ns)?;
            self.enqueue_source_packet(node, packet.id)?;
            self.record_sourced(node.id, packet)?;
        } else if terminal_unused_token {
            self.mark_terminal(packet.id)?;
        }
        if let Some(next_packet) = next_packet {
            self.insert_packet(next_packet, None)?;
        }
        if let Some((payload, time_ns)) = next_timer {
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
        if emitted {
            let ready_payload = {
                let (state, _) = self.host_parts_mut(node)?;
                if state.in_service.is_none() && !*state.tx_ready_pending {
                    *state.tx_ready_pending = true;
                    Some(packet.id)
                } else {
                    None
                }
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
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let stop_time_ns = self.image.stop_time_ns;
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let mut emitted = false;
        let mut next_packet = None;
        let mut next_timer = None;
        let mut terminal_unused_token = false;
        let mut tick_transition = None;
        let full = self.observation_mode == ObservationMode::Full;

        {
            let state = self.host_state_mut(node)?;
            let generator = state
                .generators
                .iter_mut()
                .find(|generator| generator.flow == packet.flow)
                .ok_or(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow: packet.flow,
                })?;
            let FlowGeneratorKind::Dcqcn(mut dcqcn) = generator.kind else {
                return Ok(());
            };
            if !matches!(
                generator.next_emission.status,
                GeneratorStatus::Scheduled | GeneratorStatus::Blocked
            ) || generator.next_emission.payload != event.payload
                || generator.next_emission.departure_time_ns != event.key.time_ns
            {
                return Ok(());
            }

            // A phase-1 transition: the controller instants at or before `now` apply before the
            // tick reads the rate.
            let bound = event.key.time_ns.saturating_add(1);
            let controller_before = dcqcn.controller;
            let mut advance = dcqcn_materialize(&mut dcqcn.controller, false, bound)
                .map_or(crate::DcqcnAdvance::default(), |(_, advance)| advance);
            let scale = pacing_credit_scale(dcqcn.rate.rate_denominator)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
            let tick_credit = pacing_tick_credit(
                dcqcn.controller.current_rate_bps,
                dcqcn.rate.pacing_interval_ns,
            )
            .ok_or(ExecutionError::CounterOverflow(node.id))?;
            let packet_cost = paced_packet_cost(packet.size_bytes, scale)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
            dcqcn.rate.credit_quanta = dcqcn
                .rate
                .credit_quanta
                .checked_add(tick_credit)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
            if dcqcn.rate.credit_quanta >= packet_cost {
                dcqcn.rate.credit_quanta -= packet_cost;
                generator.packets_emitted = generator
                    .packets_emitted
                    .checked_add(1)
                    .ok_or(ExecutionError::CounterOverflow(node.id))?;
                generator.bytes_emitted = generator
                    .bytes_emitted
                    .checked_add(packet.size_bytes)
                    .ok_or(ExecutionError::CounterOverflow(node.id))?;
                state.sourced_packets = state
                    .sourced_packets
                    .checked_add(1)
                    .ok_or(ExecutionError::CounterOverflow(node.id))?;
                emitted = true;
            }
            dcqcn.rate.rate_numerator_bits_per_second = dcqcn.controller.current_rate_bps;

            let finished = generator.bytes_emitted >= dcqcn.rate.total_bytes;
            let candidate_time = (!finished)
                .then(|| {
                    event
                        .key
                        .time_ns
                        .checked_add(dcqcn.rate.pacing_interval_ns)
                        .ok_or(ExecutionError::GeneratorTimeOverflow(packet.flow))
                })
                .transpose()?;
            if let Some(next_time) = candidate_time.filter(|time| *time <= stop_time_ns) {
                let (payload, size_bytes) = if emitted {
                    let payload = allocate_payload_id(node.id, node_count, state.next_payload_seq)
                        .ok_or(ExecutionError::PayloadSequenceOverflow(node.id))?;
                    state.next_payload_seq = state
                        .next_payload_seq
                        .checked_add(1)
                        .ok_or(ExecutionError::PayloadSequenceOverflow(node.id))?;
                    let remaining = dcqcn.rate.total_bytes - generator.bytes_emitted;
                    (payload, dcqcn.rate.packet_size_bytes.min(remaining))
                } else {
                    (packet.id, packet.size_bytes)
                };
                generator.next_emission = crate::ScheduledEmission {
                    status: dcqcn_tick_status(&dcqcn.rate, size_bytes),
                    departure_time_ns: next_time,
                    payload,
                };
                if emitted {
                    next_packet = Some(PacketDescriptor {
                        id: payload,
                        flow: packet.flow,
                        size_bytes,
                        ecn_marked: false,
                        kind: PacketKind::Data,
                    });
                }
                next_timer = Some((payload, next_time));
            } else {
                generator.next_emission.status = if finished {
                    GeneratorStatus::Finished
                } else {
                    GeneratorStatus::Stopped
                };
                // The flow is complete: its controller freezes at this tick.
                let settled = dcqcn.controller.settle(bound);
                advance.alpha_ticks += settled.alpha_ticks;
                advance.increase_fires += settled.increase_fires;
                advance.decrease_cuts += settled.decrease_cuts;
                if let Some(candidate_time) = candidate_time {
                    generator.next_emission.departure_time_ns = candidate_time;
                }
                terminal_unused_token = !emitted;
            }
            dcqcn.rate.rate_numerator_bits_per_second = dcqcn.controller.current_rate_bps;
            // Every tick of an unreliable flow is a row; the rate it read is the
            // row's `after.current_rate_bps`, unchanged by a freeze.
            if full {
                tick_transition = Some(dcqcn_record(
                    event.key,
                    node.id,
                    packet.flow,
                    crate::DcqcnTransitionKind::Tick,
                    bound,
                    advance,
                    !matches!(
                        generator.next_emission.status,
                        GeneratorStatus::Scheduled | GeneratorStatus::Blocked
                    ),
                    controller_before,
                    dcqcn.controller,
                ));
            }
            generator.kind = FlowGeneratorKind::Dcqcn(dcqcn);
        }

        if self.observation_mode == ObservationMode::Full {
            self.mechanism_transitions
                .extend(tick_transition.map(crate::MechanismTransitionRecord::Dcqcn));
        }
        if emitted {
            self.set_source_time(packet.id, event.key.time_ns)?;
            self.enqueue_source_packet(node, packet.id)?;
            self.record_sourced(node.id, packet)?;
        } else if terminal_unused_token {
            self.mark_terminal(packet.id)?;
        }
        if let Some(packet) = next_packet {
            self.insert_packet(packet, None)?;
        }
        if let Some((payload, time_ns)) = next_timer {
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
        if emitted {
            let ready_payload = {
                let state = self.host_state_mut(node)?;
                if state.in_service.is_none() && !state.tx_ready_pending {
                    state.tx_ready_pending = true;
                    Some(packet.id)
                } else {
                    None
                }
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
            let position = index.first_generator(packet.flow).ok_or(unexpected)?;
            let generator = &mut state.generators[position];
            let FlowGeneratorKind::Roce(mut roce) = generator.kind else {
                return Err(unexpected);
            };
            if !roce.pacer_armed
                || roce.pacing_timer_payload != event.payload
                || generator.next_emission.departure_time_ns != now
            {
                return Err(unexpected);
            }
            let before = full.then(|| crate::roce::RoceSenderView::of(generator, &roce));
            roce.pacer_armed = false;
            // A phase-1 transition: the controller instants at or before `now` apply before the
            // tick reads the rate or settles its prediction.
            let bound = now.saturating_add(1);
            let complete = roce.snd_una >= roce.pacer.total_bytes;
            let dcqcn_transition = dcqcn_materialize(&mut roce.controller, complete, bound)
                .filter(|(_, advance)| full && advance.applied_rate_change())
                .map(|(controller_before, advance)| {
                    dcqcn_record(
                        event.key,
                        node.id,
                        packet.flow,
                        crate::DcqcnTransitionKind::Advance,
                        bound,
                        advance,
                        false,
                        controller_before,
                        roce.controller,
                    )
                });
            let total = roce.pacer.total_bytes;
            // Check link flow control before the window. A PFC pause or insufficient link
            // credits blocks the tick before it sends or earns pacing credit. Pacers with data
            // left join the class's parked list (see `leanguard.md` §12 for the PFC contract).
            // A host without either form of link flow control pays one `None` test.
            let paused_class = match state.pfc.as_deref_mut() {
                None => None,
                Some(pfc) => {
                    let class = image_flow_priority(image, packet.flow)?;
                    let blocked = if let Some(credit) = pfc.credit.as_deref().copied() {
                        let needed = if roce.next_psn < total {
                            credit.packet_units(crate::roce::packet_size(&roce, roce.next_psn))
                        } else {
                            0
                        };
                        credit.available_credits < needed
                    } else {
                        pfc.is_paused(usize::from(class))
                    };
                    blocked.then_some((pfc, class))
                }
            };
            if let Some((pfc, class)) = paused_class {
                if roce.next_psn < total && roce.snd_una < total {
                    pfc.pause_parked[usize::from(class)].insert(position);
                }
                let generator = &mut state.generators[position];
                settle_roce_sender(generator, &roce, GeneratorStatus::Blocked);
                generator.kind = FlowGeneratorKind::Roce(roce);
                let record = before.map(|before| {
                    roce_sender_record(
                        event.key,
                        node.id,
                        packet.flow,
                        crate::RoceSenderKind::Tick,
                        Some(crate::roce::TickPark::ClassPaused),
                        class,
                        &roce,
                        None,
                        None,
                        None,
                        before,
                        crate::roce::RoceSenderView::of(generator, &roce),
                    )
                });
                break 'tick (None, None, None, dcqcn_transition, record);
            }
            // At the current rate, a closed window blocks the tick before it sends or earns
            // pacing credit. Feedback or a retransmission timeout can restart the pacer.
            // A windowless pair pays one zero test.
            if roce.window_bytes != 0 && roce.next_psn < total && crate::roce::window_bound(&roce) {
                roce.window_parked = true;
                let class = image_flow_priority(image, packet.flow)?;
                let generator = &mut state.generators[position];
                settle_roce_sender(generator, &roce, GeneratorStatus::Blocked);
                generator.kind = FlowGeneratorKind::Roce(roce);
                let record = before.map(|before| {
                    roce_sender_record(
                        event.key,
                        node.id,
                        packet.flow,
                        crate::RoceSenderKind::Tick,
                        Some(crate::roce::TickPark::WindowBlocked),
                        class,
                        &roce,
                        None,
                        None,
                        None,
                        before,
                        crate::roce::RoceSenderView::of(generator, &roce),
                    )
                });
                break 'tick (None, None, None, dcqcn_transition, record);
            }
            let mut rate_bps = None;
            let mut emission = None;
            let mut timer_ns = None;
            let overflow = ExecutionError::CounterOverflow(node.id);
            if roce.next_psn < total {
                rate_bps = Some(roce.controller.current_rate_bps);
                let scale = pacing_credit_scale(1).ok_or(overflow)?;
                let tick = pacing_tick_credit(
                    roce.controller.current_rate_bps,
                    roce.pacer.pacing_interval_ns,
                )
                .ok_or(overflow)?;
                roce.pacer.credit_quanta =
                    roce.pacer.credit_quanta.checked_add(tick).ok_or(overflow)?;
                let psn = roce.next_psn;
                let size = crate::roce::packet_size(&roce, psn);
                let cost = paced_packet_cost(size, scale).ok_or(overflow)?;
                if roce.pacer.credit_quanta >= cost {
                    roce.pacer.credit_quanta -= cost;
                    let retransmission = psn < generator.bytes_emitted;
                    let outstanding_before = roce.snd_una < generator.bytes_emitted;
                    let payload = allocate_payload_id(node.id, node_count, *state.next_payload_seq)
                        .ok_or(ExecutionError::PayloadSequenceOverflow(node.id))?;
                    *state.next_payload_seq = state
                        .next_payload_seq
                        .checked_add(1)
                        .ok_or(ExecutionError::PayloadSequenceOverflow(node.id))?;
                    *state.sourced_packets =
                        state.sourced_packets.checked_add(1).ok_or(overflow)?;
                    let generator = &mut state.generators[position];
                    roce.next_psn = psn + size;
                    if !retransmission {
                        // First transmissions only: the high-water mark, as TCP counts them.
                        generator.bytes_emitted = roce.next_psn;
                        generator.packets_emitted =
                            generator.packets_emitted.checked_add(1).ok_or(overflow)?;
                    }
                    if roce.rto_ns != 0 && !outstanding_before {
                        let deadline = now
                            .checked_add(roce.rto_ns)
                            .ok_or(ExecutionError::GeneratorTimeOverflow(packet.flow))?;
                        roce.rto_deadline_ns = deadline;
                        timer_ns = Some(deadline);
                    }
                    emission = Some(crate::RoceEmission {
                        psn,
                        bytes: size,
                        retransmission,
                        payload,
                    });
                }
            }
            let generator = &mut state.generators[position];
            let (parked_status, next_tick_ns) = if roce.next_psn < total {
                let next = now
                    .checked_add(roce.pacer.pacing_interval_ns)
                    .ok_or(ExecutionError::GeneratorTimeOverflow(packet.flow))?;
                generator.next_emission.departure_time_ns = next;
                if next <= stop_time_ns {
                    // A send that closes the window parks the pacer with `next` as its earliest
                    // restart time. Keep the tick if a variable window can change by then or the
                    // retransmission deadline coincides with it, including a deadline armed by this
                    // send. Windowless pairs skip the check and fixed windows that remain open skip
                    // the helper.
                    if roce.window_bytes != 0
                        && emission.is_some()
                        && (roce.variable_window
                            || roce.next_psn.saturating_sub(roce.snd_una) >= roce.window_bytes)
                        && closing_send_should_park(&roce, next)
                    {
                        roce.window_parked = true;
                        (GeneratorStatus::Blocked, None)
                    } else {
                        roce.pacer_armed = true;
                        (GeneratorStatus::Blocked, Some(next))
                    }
                } else {
                    (GeneratorStatus::Stopped, None)
                }
            } else {
                (GeneratorStatus::Blocked, None)
            };
            settle_roce_sender(generator, &roce, parked_status);
            generator.kind = FlowGeneratorKind::Roce(roce);
            let record = match before {
                Some(before) => Some(roce_sender_record(
                    event.key,
                    node.id,
                    packet.flow,
                    crate::RoceSenderKind::Tick,
                    None,
                    image_flow_priority(image, packet.flow)?,
                    &roce,
                    rate_bps,
                    None,
                    emission,
                    before,
                    crate::roce::RoceSenderView::of(generator, &roce),
                )),
                None => None,
            };
            (emission, next_tick_ns, timer_ns, dcqcn_transition, record)
        };
        if full {
            self.mechanism_transitions
                .extend(dcqcn_transition.map(crate::MechanismTransitionRecord::Dcqcn));
            self.mechanism_transitions.extend(record);
        }
        if let Some(time_ns) = next_tick_ns {
            self.emit_from_host(
                node,
                event,
                ChildEmission {
                    target: node.id,
                    kind: EventKind::PacingTimer,
                    payload: event.payload,
                    time_ns,
                },
                children,
            )?;
        }
        if let Some(time_ns) = timer_ns {
            self.emit_from_host(
                node,
                event,
                ChildEmission {
                    target: node.id,
                    kind: EventKind::RetransmissionTimeout,
                    payload: event.payload,
                    time_ns,
                },
                children,
            )?;
        }
        if let Some(emission) = emission {
            let data = PacketDescriptor {
                id: emission.payload,
                flow: packet.flow,
                size_bytes: emission.bytes,
                ecn_marked: false,
                kind: PacketKind::RoceData(crate::RoceDataHeader {
                    psn: emission.psn,
                    sent_time_ns: now,
                    retransmission: emission.retransmission,
                }),
            };
            self.insert_packet(data, Some(now))?;
            self.enqueue_source_packet(node, data.id)?;
            self.record_sourced(node.id, data)?;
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
        let data_class = flow.priority;
        let full = self.observation_mode == ObservationMode::Full;
        self.record_arrival(node.id, packet, event.key, ArrivalDisposition::Feedback)?;
        self.mark_terminal(packet.id)?;
        let now = event.key.time_ns;
        let stop_time_ns = self.image.stop_time_ns;
        let (superseded_ns, timer_ns, tick_ns, token, record, dcqcn_transition, completed_stage) = {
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
            generator.feedback.arrivals = generator
                .feedback
                .arrivals
                .checked_add(1)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
            let before = full.then(|| crate::roce::RoceSenderView::of(generator, &roce));
            // The ACK runs before same-time timers. Apply controller updates strictly before `now`,
            // then freeze the controller if this ACK completes the pair.
            let total = roce.pacer.total_bytes;
            let controller_before = roce.controller;
            let mut advance = dcqcn_materialize(&mut roce.controller, roce.snd_una >= total, now)
                .map_or(crate::DcqcnAdvance::default(), |(_, advance)| advance);
            let acknowledgment = header.acknowledgment;
            if acknowledgment > generator.bytes_emitted {
                return Err(ExecutionError::InconsistentRocePacket {
                    flow: packet.flow,
                    payload: packet.id,
                });
            }
            let stale = if nack {
                acknowledgment < roce.snd_una
            } else {
                acknowledgment <= roce.snd_una
            };
            let mut superseded_ns = None;
            let mut timer_ns = None;
            let mut tick_ns = None;
            let snd_una_before = roce.snd_una;
            if !stale {
                let outstanding_before = roce.snd_una < generator.bytes_emitted;
                roce.snd_una = roce.snd_una.max(acknowledgment);
                // After a spurious timeout an older copy can advance the acknowledgment past
                // the rewound next PSN.
                roce.next_psn = roce.next_psn.max(roce.snd_una);
                if nack {
                    roce.next_psn = roce.snd_una;
                }
                if roce.rto_ns != 0 {
                    if outstanding_before {
                        superseded_ns = Some(roce.rto_deadline_ns);
                    }
                    if roce.snd_una < generator.bytes_emitted {
                        let deadline = now
                            .checked_add(roce.rto_ns)
                            .ok_or(ExecutionError::GeneratorTimeOverflow(packet.flow))?;
                        roce.rto_deadline_ns = deadline;
                        timer_ns = Some(deadline);
                    } else {
                        roce.rto_deadline_ns = 0;
                    }
                }
                // Skip `restart_roce_pacer` when the pacer is already armed (`pacer_armed`
                // implies `!window_parked`, pinned in `validate.rs`) or has no packets left to
                // send (clearing `window_parked` inline on rewind-then-complete ACKs), so armed
                // windowless ACKs pay no call or register-save overhead.
                if !roce.pacer_armed {
                    if roce.next_psn < total && roce.snd_una < total {
                        tick_ns =
                            restart_roce_pacer(generator, &mut roce, now, stop_time_ns, true)?;
                    } else {
                        roce.window_parked = false;
                    }
                }
            }
            // A pair without congestion control has no controller to freeze or feed: its
            // inert controller is never armed, and its sender ignores the ECN echo, so neither
            // transition runs and no DCQCN record is written. The mode is tested last, so a DCQCN
            // pair pays for it only at its completion and on an echoing ACK or NACK.
            let froze = snd_una_before < total
                && roce.snd_una >= total
                && roce.congestion_control == crate::RoceCongestionControl::Dcqcn;
            if froze {
                let settled = roce.controller.settle(now);
                advance.alpha_ticks += settled.alpha_ticks;
                advance.increase_fires += settled.increase_fires;
                advance.decrease_cuts += settled.decrease_cuts;
            }
            // The ECN echo is the pair's congestion feedback, ignored once the pair is
            // complete, as HPCC's `QpComplete` precedes `cnp_received_mlx`.
            let feedback = header.ce_echo
                && roce.snd_una < total
                && roce.congestion_control == crate::RoceCongestionControl::Dcqcn;
            if feedback {
                let fed = roce.controller.on_feedback(now);
                advance.alpha_ticks += fed.alpha_ticks;
                advance.increase_fires += fed.increase_fires;
                advance.decrease_cuts += fed.decrease_cuts;
                // Feedback can schedule a rate decrease by the parked pacer's floor. Re-arm the
                // tick there to apply that change and recheck the variable window.
                if roce.variable_window && roce.window_parked {
                    debug_assert!(tick_ns.is_none());
                    tick_ns = recheck_window_park_due(generator, &mut roce, now, stop_time_ns);
                }
            }
            let dcqcn_transition = (full && (feedback || froze || advance.applied_rate_change()))
                .then(|| {
                    dcqcn_record(
                        event.key,
                        node.id,
                        packet.flow,
                        if feedback {
                            crate::DcqcnTransitionKind::Feedback
                        } else {
                            crate::DcqcnTransitionKind::Advance
                        },
                        now,
                        advance,
                        froze,
                        controller_before,
                        roce.controller,
                    )
                });
            settle_roce_sender(generator, &roce, generator.next_emission.status);
            generator.kind = FlowGeneratorKind::Roce(roce);
            leave_parked_list(state.pfc, data_class, position, generator, &roce);
            let generator = &state.generators[position];
            let record = before.map(|before| {
                roce_sender_record(
                    event.key,
                    node.id,
                    packet.flow,
                    if nack {
                        crate::RoceSenderKind::Nack
                    } else {
                        crate::RoceSenderKind::Ack
                    },
                    None,
                    data_class,
                    &roce,
                    None,
                    Some(header),
                    None,
                    before,
                    crate::roce::RoceSenderView::of(generator, &roce),
                )
            });
            // A collective stage completes on the ACK that brings the cumulative acknowledgment
            // to its total; a NACK carries the receiver's frontier, which stays
            // below the total, and later ACKs at the total are stale, so exactly one ACK does.
            // The stage record is read only then, once per pair.
            let completed_stage = (snd_una_before < total
                && roce.snd_una >= total
                && state.stages.stage(position).is_some())
            .then_some(acknowledgment);
            (
                superseded_ns,
                timer_ns,
                tick_ns,
                roce.pacing_timer_payload,
                record,
                dcqcn_transition,
                completed_stage,
            )
        };
        if let Some(deadline_ns) = superseded_ns {
            self.superseded_timers.push(SupersededTimer {
                target: node.id,
                payload: token,
                deadline_ns,
            });
        }
        if self.observation_mode == ObservationMode::Full {
            self.mechanism_transitions
                .extend(dcqcn_transition.map(crate::MechanismTransitionRecord::Dcqcn));
            self.mechanism_transitions.extend(record);
        }
        self.emit_roce_timers(node, event, token, tick_ns, timer_ns, children)?;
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
        let data_class = image_flow_priority(self.image, flow)?;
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
            let armed = roce.rto_ns != 0
                && roce.snd_una < generator.bytes_emitted
                && roce.rto_deadline_ns == now
                && roce.pacing_timer_payload == event.payload;
            if !armed {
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
            let before = full.then(|| crate::roce::RoceSenderView::of(generator, &roce));
            // A phase-1 transition: the controller instants at or before `now` apply before the
            // restart settles the pacer's prediction. An armed timeout implies an
            // incomplete pair.
            let bound = now.saturating_add(1);
            let dcqcn_transition = dcqcn_materialize(&mut roce.controller, false, bound)
                .filter(|(_, advance)| full && advance.applied_rate_change())
                .map(|(controller_before, advance)| {
                    dcqcn_record(
                        event.key,
                        node.id,
                        flow,
                        crate::DcqcnTransitionKind::Advance,
                        bound,
                        advance,
                        false,
                        controller_before,
                        roce.controller,
                    )
                });
            roce.next_psn = roce.snd_una;
            let deadline = now
                .checked_add(roce.rto_ns)
                .ok_or(ExecutionError::GeneratorTimeOverflow(flow))?;
            roce.rto_deadline_ns = deadline;
            let tick_ns = restart_roce_pacer(generator, &mut roce, now, stop_time_ns, false)?;
            settle_roce_sender(generator, &roce, generator.next_emission.status);
            generator.kind = FlowGeneratorKind::Roce(roce);
            leave_parked_list(state.pfc, data_class, position, generator, &roce);
            let generator = &state.generators[position];
            let record = before.map(|before| {
                roce_sender_record(
                    event.key,
                    node.id,
                    flow,
                    crate::RoceSenderKind::Timeout,
                    None,
                    data_class,
                    &roce,
                    None,
                    None,
                    None,
                    before,
                    crate::roce::RoceSenderView::of(generator, &roce),
                )
            });
            (Some(deadline), tick_ns, record, dcqcn_transition)
        };
        if full {
            self.mechanism_transitions
                .extend(dcqcn_transition.map(crate::MechanismTransitionRecord::Dcqcn));
            self.mechanism_transitions.extend(record);
        }
        self.emit_roce_timers(node, event, event.payload, tick_ns, timer_ns, children)
    }

    /// Emits a queue pair's restarted pacing tick, then its re-armed timeout.
    fn emit_roce_timers(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        token: PayloadId,
        tick_ns: Option<u64>,
        timer_ns: Option<u64>,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        for (kind, time_ns) in [
            (EventKind::PacingTimer, tick_ns),
            (EventKind::RetransmissionTimeout, timer_ns),
        ] {
            if let Some(time_ns) = time_ns {
                self.emit_from_host(
                    node,
                    parent,
                    ChildEmission {
                        target: node.id,
                        kind,
                        payload: token,
                        time_ns,
                    },
                    children,
                )?;
            }
        }
        Ok(())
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
        let congestion_experienced = packet.ecn_codepoint() == crate::EcnCodepoint::Ce;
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
            if header
                .psn
                .checked_add(packet.size_bytes)
                .is_none_or(|end| end > receiver.total_bytes)
            {
                return Err(ExecutionError::InconsistentRocePacket {
                    flow: packet.flow,
                    payload: packet.id,
                });
            }
            let before = crate::roce::RoceReceiverView::of(receiver);
            let action = crate::roce::receive(receiver, header.psn, packet.size_bytes, now);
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
                    advance: receiver.expected_psn - before.expected_psn,
                },
                node.id,
                &mut stage_causes,
            )?;
            *state.received_packets = state
                .received_packets
                .checked_add(1)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
            let mut allocate = || -> Result<PayloadId, ExecutionError> {
                let payload = allocate_payload_id(node.id, node_count, *state.next_payload_seq)
                    .ok_or(ExecutionError::PayloadSequenceOverflow(node.id))?;
                *state.next_payload_seq = state
                    .next_payload_seq
                    .checked_add(1)
                    .ok_or(ExecutionError::PayloadSequenceOverflow(node.id))?;
                *state.sourced_packets = state
                    .sourced_packets
                    .checked_add(1)
                    .ok_or(ExecutionError::CounterOverflow(node.id))?;
                Ok(payload)
            };
            let feedback = action
                .sends_feedback()
                .then(&mut allocate)
                .transpose()?
                .map(|payload| (payload, receiver.ack_size_bytes, action));
            let schedule_ready =
                feedback.is_some() && state.in_service.is_none() && !*state.tx_ready_pending;
            if schedule_ready {
                *state.tx_ready_pending = true;
            }
            let record = crate::MechanismTransitionRecord::Roce(
                crate::RoceTransitionRecord::Receiver(crate::RoceReceiverRecord {
                    key: event.key,
                    node: node.id,
                    flow: packet.flow,
                    total_bytes: receiver.total_bytes,
                    ack_every_packets: receiver.ack_every_packets,
                    nack_interval_ns: receiver.nack_interval_ns,
                    duplicate_ack: receiver.duplicate_ack,
                    ack_size_bytes: receiver.ack_size_bytes,
                    packet_psn: header.psn,
                    packet_bytes: packet.size_bytes,
                    packet_sent_time_ns: header.sent_time_ns,
                    packet_retransmission: header.retransmission,
                    packet_ce: congestion_experienced,
                    action,
                    feedback_acknowledgment: feedback.map(|_| receiver.expected_psn),
                    feedback_payload: feedback.map(|(payload, ..)| payload),
                    feedback_ce_echo: feedback.map(|_| congestion_experienced),
                    before,
                    after: crate::roce::RoceReceiverView::of(&receiver),
                }),
            );
            (
                feedback.map(|feedback| (feedback, receiver.expected_psn)),
                schedule_ready,
                record,
                stage_causes,
            )
        };
        self.record_arrival(node.id, packet, event.key, ArrivalDisposition::Delivered)?;
        self.mark_terminal(packet.id)?;
        if self.observation_mode == ObservationMode::Full {
            self.mechanism_transitions.push(record);
        }
        let mut first = None;
        if let Some(((payload, size_bytes, action), frontier)) = feedback {
            // The ECN echo of the packet that triggered the ACK or NACK.
            let header = crate::RoceAckHeader {
                acknowledgment: frontier,
                echoed_sent_time_ns: header.sent_time_ns,
                acknowledged_bytes: u32::try_from(packet.size_bytes).map_err(|_| {
                    ExecutionError::InconsistentRocePacket {
                        flow: packet.flow,
                        payload: packet.id,
                    }
                })?,
                ce_echo: congestion_experienced,
            };
            let reply = PacketDescriptor {
                id: payload,
                flow: packet.flow,
                size_bytes,
                ecn_marked: false,
                kind: if action == crate::RoceReceiverAction::Nack {
                    PacketKind::RoceNack(header)
                } else {
                    PacketKind::RoceAck(header)
                },
            };
            self.insert_packet(reply, Some(now))?;
            self.enqueue_source_packet(node, payload)?;
            self.record_sourced(node.id, reply)?;
            first.get_or_insert(payload);
        }
        if let (true, Some(payload)) = (schedule_ready, first) {
            self.emit_from_host(
                node,
                event,
                ChildEmission {
                    target: node.id,
                    kind: EventKind::TxReady,
                    payload,
                    time_ns: now,
                },
                children,
            )?;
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

    fn enqueue_source_packet(
        &mut self,
        node: NodeDescriptor,
        payload: PayloadId,
    ) -> Result<(), ExecutionError> {
        let packet = self.packet(payload)?;
        let source_time_ns = self
            .packets
            .get(&payload)
            .and_then(|resident| resident.source_time_ns)
            .ok_or(ExecutionError::UnknownPacket(payload))?;
        let slot = self.local_state_slot(node)?;
        let queue = &self
            .hosts
            .slices()
            .0
            .get(slot)
            .ok_or(ExecutionError::InvalidStateSlot {
                node: node.id,
                kind: node.kind,
                state_slot: node.state_slot,
            })?
            .queue;
        // The queue key is `(rank, has_source_time, source_time_ns, flow, id)`. RoCE ACKs, RoCE
        // NACKs and DCQCN CNPs have rank 0. All other packets have rank 1. Control packets thus go
        // first without preempting the packet already in service. Rank comes from packet kind.
        // Restoring a checkpoint clears the source time and leaves the key at `(rank, 0, 0, ..)`.
        let key = (1, source_time_ns, packet.flow, packet.id);
        let queued_key = |resident: &ResidentPacket| {
            (
                u8::from(resident.source_time_ns.is_some()),
                resident.source_time_ns.unwrap_or(0),
                resident.descriptor.flow,
                resident.descriptor.id,
            )
        };
        let position = if packet.kind.is_roce_control() {
            // After the leading run of control packets whose key is not greater, counted from the
            // head: the control packets lead the queue, so this costs the queued control packets
            // (usually none or one), never the data behind them.
            // Every backend counts the same run (the device kernels' `source_queue_insert`).
            #[cfg(feature = "planner-test-hooks")]
            let mut inspected = 0_u64;
            let position = queue
                .iter()
                .position(|queued| {
                    #[cfg(feature = "planner-test-hooks")]
                    {
                        inspected += 1;
                    }
                    !self.packets.get(queued).is_some_and(|resident| {
                        resident.descriptor.kind.is_roce_control() && queued_key(resident) <= key
                    })
                })
                .unwrap_or(queue.len());
            #[cfg(feature = "planner-test-hooks")]
            note_control_insert(inspected, queue.len());
            position
        } else {
            // After the last packet from the tail whose key is not greater; a queued control
            // packet ranks first, so the scan stops at it. The tail itself is that packet unless
            // packets were sourced at this instant with greater keys, so it is tested first.
            let precedes = |queued: &PayloadId| {
                self.packets.get(queued).is_some_and(|resident| {
                    resident.descriptor.kind.is_roce_control() || queued_key(resident) <= key
                })
            };
            if queue.back().is_none_or(precedes) {
                queue.len()
            } else {
                queue
                    .iter()
                    .rposition(precedes)
                    .map_or(0, |position| position + 1)
            }
        };
        let state = self.host_state_mut(node)?;
        if position < state.queue.len() {
            state.queue.insert(position, payload);
        } else {
            state.queue.push_back(payload);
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
        self.enqueue_source_packet(node, payload)?;
        self.record_sourced(node.id, packet)?;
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
        retransmit_sequence: Option<u64>,
        fill_window: bool,
        preserve_scheduled_send: bool,
    ) -> Result<TcpSendPlan, ExecutionError> {
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let retransmit_segment = retransmit_sequence
            .map(|sequence| {
                self.tcp_sent_segments
                    .get(&flow)
                    .and_then(|segments| segments.get(&sequence))
                    .map(|packet| (sequence, packet.size_bytes))
                    .ok_or(ExecutionError::MissingTcpSegment { flow, sequence })
            })
            .transpose()?;
        let (mut state, index) = self.host_parts_mut(node)?;
        let generator_index =
            index
                .first_generator(flow)
                .ok_or(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow,
                })?;
        let FlowGeneratorKind::Tcp(mut tcp) = state.generators[generator_index].kind else {
            return Err(ExecutionError::UnknownGenerator {
                node: node.id,
                flow,
            });
        };
        let mut packets = Vec::new();

        if let Some((sequence, size_bytes)) =
            retransmit_segment.filter(|(sequence, _)| *sequence < tcp.total_bytes)
        {
            let payload = allocate_payload_id(node.id, node_count, *state.next_payload_seq)
                .ok_or(ExecutionError::PayloadSequenceOverflow(node.id))?;
            *state.next_payload_seq = state
                .next_payload_seq
                .checked_add(1)
                .ok_or(ExecutionError::PayloadSequenceOverflow(node.id))?;
            tcp.last_attempt = payload;
            packets.push(PacketDescriptor {
                id: payload,
                flow,
                size_bytes,
                ecn_marked: false,
                kind: PacketKind::TcpData(TcpDataHeader {
                    sequence,
                    sent_time_ns: now_ns,
                    retransmission: true,
                }),
            });
        }

        if fill_window {
            loop {
                let cwnd = tcp.control.cwnd_bytes(tcp.mss_bytes);
                let allowance = cwnd.saturating_sub(tcp.bytes_in_flight);
                if allowance == 0 || tcp.next_sequence >= tcp.total_bytes {
                    break;
                }
                // CUBIC keeps fractional credit until the next segment (or tail)
                // fits. Reno uses its existing byte window.
                let segment = tcp.mss_bytes.min(tcp.total_bytes - tcp.next_sequence);
                if segment > allowance
                    && matches!(tcp.control, crate::TcpCongestionControl::Cubic(_))
                {
                    break;
                }
                let size_bytes = segment.min(allowance);
                let payload = allocate_payload_id(node.id, node_count, *state.next_payload_seq)
                    .ok_or(ExecutionError::PayloadSequenceOverflow(node.id))?;
                *state.next_payload_seq = state
                    .next_payload_seq
                    .checked_add(1)
                    .ok_or(ExecutionError::PayloadSequenceOverflow(node.id))?;
                let sequence = tcp.next_sequence;
                tcp.next_sequence = tcp
                    .next_sequence
                    .checked_add(size_bytes)
                    .ok_or(ExecutionError::CounterOverflow(node.id))?;
                tcp.bytes_in_flight = tcp
                    .bytes_in_flight
                    .checked_add(size_bytes)
                    .ok_or(ExecutionError::CounterOverflow(node.id))?;
                tcp.last_attempt = payload;
                state.generators[generator_index].packets_emitted = state.generators
                    [generator_index]
                    .packets_emitted
                    .checked_add(1)
                    .ok_or(ExecutionError::CounterOverflow(node.id))?;
                state.generators[generator_index].bytes_emitted = state.generators[generator_index]
                    .bytes_emitted
                    .checked_add(size_bytes)
                    .ok_or(ExecutionError::CounterOverflow(node.id))?;
                packets.push(PacketDescriptor {
                    id: payload,
                    flow,
                    size_bytes,
                    ecn_marked: false,
                    kind: PacketKind::TcpData(TcpDataHeader {
                        sequence,
                        sent_time_ns: now_ns,
                        retransmission: false,
                    }),
                });
                // A recovery duplicate or partial ACK permits one fresh segment.
                if tcp.control.phase() == crate::TcpPhase::FastRecovery {
                    break;
                }
            }
        }

        let timer =
            if !preserve_scheduled_send && tcp.active_timer.is_none() && tcp.bytes_in_flight != 0 {
                tcp.timer_generation = tcp
                    .timer_generation
                    .checked_add(1)
                    .ok_or(ExecutionError::CounterOverflow(node.id))?;
                let deadline_ns = now_ns
                    .checked_add(tcp.rto_ns)
                    .ok_or(ExecutionError::GeneratorTimeOverflow(flow))?;
                let timer = TcpTimerState {
                    attempt: tcp.last_attempt,
                    sequence: tcp.highest_ack,
                    deadline_ns,
                    generation: tcp.timer_generation,
                    rto_ns: tcp.rto_ns,
                };
                tcp.active_timer = Some(timer);
                Some(timer)
            } else {
                None
            };

        let generator = &mut state.generators[generator_index];
        generator.feedback.outstanding_bytes = tcp.bytes_in_flight;
        generator.feedback.unacknowledged_bytes = tcp.bytes_in_flight;
        if !preserve_scheduled_send {
            generator.next_emission.status = if tcp.highest_ack >= tcp.total_bytes {
                GeneratorStatus::Finished
            } else {
                GeneratorStatus::Blocked
            };
        }
        generator.kind = FlowGeneratorKind::Tcp(tcp);
        *state.sourced_packets = state
            .sourced_packets
            .checked_add(u64::try_from(packets.len()).unwrap_or(u64::MAX))
            .ok_or(ExecutionError::CounterOverflow(node.id))?;
        for packet in packets.iter().copied() {
            seed_tcp_segment(&mut self.tcp_sent_segments, packet)?;
        }
        Ok(TcpSendPlan { packets, timer })
    }

    fn install_tcp_attempts(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        plan: TcpSendPlan,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        for packet in plan.packets {
            self.insert_packet(packet, Some(parent.key.time_ns))?;
            self.enqueue_source_packet(node, packet.id)?;
            self.record_sourced(node.id, packet)?;
        }
        let ready_payload = {
            let (state, _) = self.host_parts_mut(node)?;
            if state.in_service.is_none() && !*state.tx_ready_pending {
                let ready = state.queue.front().copied();
                if ready.is_some() {
                    *state.tx_ready_pending = true;
                }
                ready
            } else {
                None
            }
        };
        if let Some(timer) = plan.timer {
            self.emit_from_host(
                node,
                parent,
                ChildEmission {
                    target: node.id,
                    kind: EventKind::RetransmissionTimeout,
                    payload: timer.attempt,
                    time_ns: timer.deadline_ns,
                },
                children,
            )?;
        }
        if let Some(payload) = ready_payload {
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

    fn emit_from_host(
        &mut self,
        origin: NodeDescriptor,
        parent: Event,
        emission: ChildEmission,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let origin_seq = {
            let state = self.host_state_mut(origin)?;
            let origin_seq = state.next_origin_seq;
            state.next_origin_seq = origin_seq
                .checked_add(1)
                .ok_or(ExecutionError::OriginSequenceOverflow(origin.id))?;
            origin_seq
        };
        Self::insert_child(
            parent,
            Event {
                key: EventKey {
                    time_ns: emission.time_ns,
                    phase: event_phase(emission.kind),
                    origin_node: origin.id,
                    origin_seq,
                },
                target: emission.target,
                kind: emission.kind,
                payload: emission.payload,
            },
            children,
        )
    }
}
