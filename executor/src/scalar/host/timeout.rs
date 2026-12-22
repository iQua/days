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
        // A queue pair's timer token names its protocol, and no TCP attempt has a token's id
        // (`validate_generators`). A TCP timer's payload is a data packet, which may have left this LP.
        let token = self
            .packets
            .get(&event.payload)
            .map(|resident| resident.descriptor.kind);
        match token {
            Some(PacketKind::RocePacingTimer) => {
                return if SELECTIVE {
                    self.host_roce_timeout_dispatch_selective(node, event, children)
                } else {
                    self.host_roce_timeout(node, event, children)
                };
            }
            Some(PacketKind::HpccPacingTimer) if HPCC => {
                return self.host_hpcc_timeout(node, event, children);
            }
            _ => {}
        }
        // The library model of `?` drops the borrow that `host_state_mut` returns.
        #[allow(clippy::question_mark)]
        let timed_out = match self.host_state_mut(node) {
            Ok(state) => tcp::expire(&mut state.generators, node.id, event),
            Err(error) => return Err(error),
        };
        let Some((flow, sequence, transition)) = timed_out else {
            self.retire_stale_timeout(event);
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

    /// A timeout that finds no armed timer does nothing. Disarming a live timer removes its event
    /// in the same transition, so only an imported event can arrive here.
    fn retire_stale_timeout(&self, event: Event) {
        debug_assert!(
            imported(&self.image.initial_events, event),
            "a superseded retransmission timeout survived its disarm transition"
        );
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
                    imported(&self.image.initial_events, event),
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
        if !self.hpcc_expire(node, event, children)? {
            self.retire_stale_timeout(event);
        }
        Ok(())
    }

    /// The timeout in its host's own state. Returns whether the timer was armed.
    #[inline(always)]
    fn hpcc_expire(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
    ) -> Result<bool, ExecutionError> {
        let flow = self.packet(event.payload)?.flow;
        let now = event.key.time_ns;
        let stop_time_ns = self.image.stop_time_ns;
        let class = image_flow_priority(self.image, flow)?;
        let unknown = ExecutionError::UnknownGenerator {
            node: node.id,
            flow,
        };
        let (position, state) = match self.flow_source_mut(node, flow) {
            Ok(Some(source)) => source,
            Ok(None) => return Err(unknown),
            Err(error) => return Err(error),
        };
        let generator = state.generator;
        let FlowGeneratorKind::Hpcc(mut sender) = generator.kind else {
            return Err(unknown);
        };
        if !hpcc::live_timeout(generator, &sender, event) {
            return Ok(false);
        }
        let (deadline, tick_ns) = hpcc::timeout(generator, &mut sender, flow, now, stop_time_ns)?;
        let keep_parked = !sender.pacer_armed
            && !matches!(generator.next_emission.status, GeneratorStatus::Stopped)
            && sender.next_psn < sender.pacer.total_bytes
            && sender.snd_una < sender.pacer.total_bytes;
        if !keep_parked {
            unpark(state.pfc, class, position);
        }
        qp::timers(
            node.id,
            event,
            event.payload,
            tick_ns,
            Some(deadline),
            state.port.next_origin_seq,
            children,
        )?;
        Ok(true)
    }

    /// A flow without a selective sender uses Go-back-N, also on a host that has some.
    #[cold]
    #[inline(never)]
    fn host_roce_timeout_dispatch_selective(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let flow = self.packet(event.payload)?.flow;
        let host = self.host_state(node)?;
        if selective::find_sender(&host.roce_selective, flow).is_some() {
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
        let mut rows = RoceRows {
            controller: None,
            sender: None,
        };
        if !self.selective_expire(node, event, flow, &mut rows, children)? {
            self.retire_stale_timeout(event);
        }
        pfc::host::publish(
            self.observation_mode == ObservationMode::Full,
            rows.controller,
            rows.sender,
            &mut self.mechanism_transitions,
        );
        Ok(())
    }

    /// The timeout in its host's own state. Returns whether the timer was armed.
    #[inline(always)]
    fn selective_expire(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        flow: FlowId,
        rows: &mut RoceRows,
        children: &mut Vec<Event>,
    ) -> Result<bool, ExecutionError> {
        let stop_time_ns = self.image.stop_time_ns;
        let full = self.observation_mode == ObservationMode::Full;
        let class = image_flow_priority(self.image, flow)?;
        let unknown = ExecutionError::UnknownGenerator {
            node: node.id,
            flow,
        };
        let (position, state) = match self.flow_source_mut(node, flow) {
            Ok(Some(source)) => source,
            Ok(None) => return Err(unknown),
            Err(error) => return Err(error),
        };
        let generator = state.generator;
        let FlowGeneratorKind::Roce(mut roce) = generator.kind else {
            return Err(unknown);
        };
        let Some(selective) = selective::find_sender_mut(state.selective, flow) else {
            return Err(unknown);
        };
        let Some(outcome) = selective::timeout(
            generator,
            &mut roce,
            selective,
            node.id,
            event,
            flow,
            class,
            stop_time_ns,
            full,
        )?
        else {
            return Ok(false);
        };
        if outcome.remove_pause_park {
            unpark(state.pfc, class, position);
        }
        rows.controller = outcome.dcqcn;
        rows.sender = outcome.record;
        qp::timers(
            node.id,
            event,
            event.payload,
            outcome.tick_ns,
            outcome.timer_ns,
            state.port.next_origin_seq,
            children,
        )?;
        Ok(true)
    }

    #[inline(never)]
    pub(in crate::scalar) fn host_swift_timeout(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let mut record = None;
        if !self.swift_expire(node, event, &mut record, children)? {
            self.retire_stale_timeout(event);
        }
        if let Some(record) = record {
            self.mechanism_transitions.push(record);
        }
        Ok(())
    }

    /// The timeout in its host's own state. Returns whether the timer was armed.
    #[inline(always)]
    fn swift_expire(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        record: &mut Option<crate::MechanismTransitionRecord>,
        children: &mut Vec<Event>,
    ) -> Result<bool, ExecutionError> {
        let flow = self.packet(event.payload)?.flow;
        let stop_time_ns = self.image.stop_time_ns;
        let full = self.observation_mode == ObservationMode::Full;
        let unknown = ExecutionError::UnknownGenerator {
            node: node.id,
            flow,
        };
        let state = match self.flow_source_mut(node, flow) {
            Ok(Some((_, state))) => state,
            Ok(None) => return Err(unknown),
            Err(error) => return Err(error),
        };
        let generator = state.generator;
        let FlowGeneratorKind::Swift(mut sender) = generator.kind else {
            return Err(unknown);
        };
        if !crate::swift::live_timeout(&sender, generator.bytes_emitted, event.key.time_ns)
            || sender.pacing_timer_payload != event.payload
        {
            return Ok(false);
        }
        let out = swift::timeout(
            node.id,
            event,
            flow,
            stop_time_ns,
            full,
            generator,
            &mut sender,
        )?;
        *record = out.record;
        qp::timers(
            node.id,
            event,
            event.payload,
            out.pace_timer_ns,
            Some(out.new_rto_ns),
            state.port.next_origin_seq,
            children,
        )?;
        Ok(true)
    }
}

/// Drops the queue pair at `position` from the pairs that wait for its class or for credit.
#[inline(always)]
fn unpark(link: &mut Option<Box<crate::HostPfcState>>, class: u8, position: usize) {
    if let Some(link) = link {
        link.pause_parked[usize::from(class)].remove(&position);
    }
}

/// Whether `event` is an imported timeout. One can become the canonical owner on rearm. In that
/// case the later, newly emitted event inherits the import's residue status.
fn imported(initial: &[Event], event: Event) -> bool {
    let mut i = 0;
    while i < initial.len() {
        let candidate = initial[i];
        if candidate.kind == EventKind::RetransmissionTimeout
            && candidate.target == event.target
            && candidate.payload == event.payload
            && candidate.key.time_ns == event.key.time_ns
            && candidate.key <= event.key
        {
            return true;
        }
        i += 1;
    }
    false
}
