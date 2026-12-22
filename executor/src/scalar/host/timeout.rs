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
        parent: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        if self.has_selective_roce {
            return self.host_retransmission_timeout_selective::<SPRAY>(node, parent, children);
        }
        self.host_retransmission_timeout::<HPCC, SPRAY, false>(node, parent, children)
    }

    #[cold]
    #[inline(never)]
    fn host_retransmission_timeout_selective<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        self.host_retransmission_timeout::<false, SPRAY, true>(node, parent, children)
    }

    #[inline(always)]
    fn host_retransmission_timeout<const HPCC: bool, const SPRAY: bool, const SELECTIVE: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        // A queue pair's timer token names its protocol, and no TCP attempt has a token's id
        // (`validate_generators`). A TCP timer's payload is a data packet, which may have left this LP.
        let token = self
            .packets
            .get(&parent.payload)
            .map(|resident| resident.descriptor.kind);
        match token {
            Some(PacketKind::RocePacingTimer) => {
                if SELECTIVE {
                    self.host_roce_timeout_dispatch_selective(node, parent, children)
                } else {
                    self.host_roce_timeout(node, parent, children)
                }
            }
            Some(PacketKind::HpccPacingTimer) if HPCC => {
                self.host_hpcc_timeout(node, parent, children)
            }
            _ => self.host_tcp_timeout::<SPRAY>(node, parent, children),
        }
    }

    /// A TCP retransmission timer: the sender shrinks its window and sends the segment again.
    #[inline(always)]
    fn host_tcp_timeout<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        // The library model of `?` drops the borrow that `host_state_mut` returns.
        #[allow(clippy::question_mark)]
        let timed_out = match self.host_state_mut(node) {
            Ok(state) => tcp::expire(&mut state.generators, node.id, parent),
            Err(error) => return Err(error),
        };
        let Some((flow, sequence, transition)) = timed_out else {
            self.retire_stale_timeout(parent);
            return Ok(());
        };
        if self.observation_mode == ObservationMode::Full {
            self.tcp_transitions.push(transition);
        }
        let plan = self.prepare_tcp_attempts(
            node,
            flow,
            parent.key.time_ns,
            tcp::Request {
                retry: Some(sequence),
                fill: false,
                reserved: false,
            },
        )?;
        self.install_tcp_attempts::<SPRAY>(node, parent, plan, children)
    }

    /// A timeout that finds no armed timer does nothing. Disarming a live timer removes its event
    /// in the same transition, so only an imported event can arrive here.
    fn retire_stale_timeout(&self, parent: Event) {
        debug_assert!(
            imported(&self.image.initial_events, parent),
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
        parent: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let mut rows = RoceRows {
            controller: None,
            sender: None,
        };
        if !self.roce_expire(node, parent, &mut rows, children)? {
            self.retire_stale_timeout(parent);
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
    fn roce_expire(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        rows: &mut RoceRows,
        children: &mut Vec<Event>,
    ) -> Result<bool, ExecutionError> {
        let flow = self.packet(parent.payload)?.flow;
        let now = parent.key.time_ns;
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
        if !qp::live_timeout(generator, &roce, parent) {
            return Ok(false);
        }
        let before = pfc::host::snapshot(full, generator, &roce);
        // The controller instants at or before `now` apply before the restart settles the
        // pacer's prediction. An armed timeout implies an incomplete pair.
        rows.controller = pfc::host::phase_one(parent, flow, full, false, &mut roce.controller);
        let (deadline, tick_ns) = qp::timeout(generator, &mut roce, flow, now, stop_time_ns)?;
        let tracked = state.pfc.is_some().then_some(position);
        let (parked, record) =
            pfc::Response::Timeout.finish(parent, class, tracked, generator, &roce, before);
        rows.sender = record;
        if let Some(position) = parked {
            unpark(state.pfc, class, position);
        }
        qp::timers(
            node.id,
            parent,
            parent.payload,
            tick_ns,
            Some(deadline),
            state.port.next_origin_seq,
            children,
        )?;
        Ok(true)
    }

    /// An HPCC queue pair's retransmission timeout: Go-Back-N rewinds to `snd_una` without
    /// cutting the HPCC window, re-arms the fixed RTO, and restarts a parked pacer.
    #[cold]
    #[inline(never)]
    fn host_hpcc_timeout(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        if !self.hpcc_expire(node, parent, children)? {
            self.retire_stale_timeout(parent);
        }
        Ok(())
    }

    /// The timeout in its host's own state. Returns whether the timer was armed.
    #[inline(always)]
    fn hpcc_expire(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        children: &mut Vec<Event>,
    ) -> Result<bool, ExecutionError> {
        let flow = self.packet(parent.payload)?.flow;
        let now = parent.key.time_ns;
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
        if !hpcc::live_timeout(generator, &sender, parent) {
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
            parent,
            parent.payload,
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
        parent: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let flow = self.packet(parent.payload)?.flow;
        let recorded = match self.flow_source_mut(node, flow) {
            Ok(Some((_, state))) => selective::find_sender(state.selective, flow).is_some(),
            Ok(None) => {
                return Err(ExecutionError::UnknownGenerator {
                    node: node.id,
                    flow,
                });
            }
            Err(error) => return Err(error),
        };
        if recorded {
            return self.host_roce_selective_timeout(node, parent, flow, children);
        }
        self.host_roce_timeout(node, parent, children)
    }

    #[cold]
    #[inline(never)]
    fn host_roce_selective_timeout(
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
        if !self.selective_expire(node, parent, flow, &mut rows, children)? {
            self.retire_stale_timeout(parent);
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
        parent: Event,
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
            parent,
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
            parent,
            parent.payload,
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
        parent: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let mut record = None;
        if !self.swift_expire(node, parent, &mut record, children)? {
            self.retire_stale_timeout(parent);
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
        parent: Event,
        record: &mut Option<crate::MechanismTransitionRecord>,
        children: &mut Vec<Event>,
    ) -> Result<bool, ExecutionError> {
        let flow = self.packet(parent.payload)?.flow;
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
        if !crate::swift::live_timeout(&sender, generator.bytes_emitted, parent.key.time_ns)
            || sender.pacing_timer_payload != parent.payload
        {
            return Ok(false);
        }
        let out = swift::timeout(
            node.id,
            parent,
            flow,
            stop_time_ns,
            full,
            generator,
            &mut sender,
        )?;
        *record = out.record;
        qp::timers(
            node.id,
            parent,
            parent.payload,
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

/// Whether `parent` is an imported timeout. One can become the canonical owner on rearm. In that
/// case the later, newly emitted event inherits the import's residue status.
fn imported(initial: &[Event], parent: Event) -> bool {
    let mut i = 0;
    while i < initial.len() {
        let candidate = initial[i];
        if candidate.kind == EventKind::RetransmissionTimeout
            && candidate.target == parent.target
            && candidate.payload == parent.payload
            && candidate.key.time_ns == parent.key.time_ns
            && candidate.key <= parent.key
        {
            return true;
        }
        i += 1;
    }
    false
}
