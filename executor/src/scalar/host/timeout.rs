//! A host's retransmission timeouts: TCP, Go-back-N and selective RoCE, HPCC and Swift.

use super::*;

impl TransitionState<'_> {
    #[inline(always)]
    pub(in crate::scalar) fn dispatch_host_retransmission_timeout<
        const HPCC: bool,
        const SPRAY: bool,
    >(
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

    #[inline(never)]
    pub(in crate::scalar) fn host_swift_timeout(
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
}
