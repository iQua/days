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
            Ok(state) => {
                if let Some(flow) = sack::expired(state, parent) {
                    if self.bbr_endpoint(node, flow)? {
                        let expiry = bbr::Input::Expiry;
                        return self.host_bbr::<SPRAY>(node, parent, flow, expiry, children);
                    }
                    let step =
                        self.sack_step(node, flow, parent.key.time_ns, sack::Input::Expiry)?;
                    return self.install_tcp_attempts::<SPRAY>(node, parent, step.plan, children);
                }
                tcp::expire(&mut state.generators, node.id, parent)
            }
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
    pub(super) fn retire_stale_timeout(&self, parent: Event) {
        debug_assert!(
            imported(&self.image.initial_events, parent),
            "a superseded retransmission timeout survived its disarm transition"
        );
    }

    /// A RoCE queue pair's retransmission timeout: Go-back-N rewinds to
    /// the cumulative acknowledgment, the fixed timeout re-arms, and the sender sends again when its turn comes.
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
            return Ok(());
        }
        self.publish_rows(rows);
        self.ask_card(node, parent, children)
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
        let FlowGeneratorKind::Roce(mut sender) = generator.kind else {
            return Err(unknown);
        };
        if !qp::live_timeout(generator, &sender, parent) {
            return Ok(false);
        }
        let waited = card::waits(generator);
        let before = pfc::host::snapshot(full, generator, &sender);
        // The controller instants at or before `now` apply before the sender decides what it does
        // next. An armed timeout implies an incomplete pair.
        rows.controller = pfc::host::phase_one(parent, flow, full, false, &mut sender.controller);
        let (deadline, tick_ns) = qp::timeout(generator, &mut sender, flow, now, stop_time_ns)?;
        rows.sender = roce_sender_record(
            parent.key,
            node.id,
            flow,
            crate::RoceSenderKind::Timeout,
            class,
            &sender,
            None,
            None,
            None,
            before,
            generator,
        );
        reseat(node.id, state.pfc, class, position, waited, generator)?;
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
    /// cutting the HPCC window, re-arms the fixed RTO, and sends again when its turn comes.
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
            return Ok(());
        }
        self.ask_card(node, parent, children)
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
        let waited = card::waits(generator);
        let (deadline, tick_ns) = hpcc::timeout(generator, &mut sender, flow, now, stop_time_ns)?;
        reseat(node.id, state.pfc, class, position, waited, generator)?;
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
            return Ok(());
        }
        self.publish_rows(rows);
        self.ask_card(node, parent, children)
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
        let Some((pair, control)) = selective::find_sender_mut(state.selective, flow) else {
            return Err(unknown);
        };
        let waited = card::waits(generator);
        let Some(outcome) = selective::timeout(
            generator,
            &mut roce,
            pair,
            control,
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
        reseat(node.id, state.pfc, class, position, waited, generator)?;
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
            return Ok(());
        }
        if let Some(record) = record {
            self.mechanism_transitions.push(record);
        }
        self.ask_card(node, parent, children)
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
        let FlowGeneratorKind::Swift(mut sender) = generator.kind else {
            return Err(unknown);
        };
        if !crate::swift::live_timeout(&sender, parent.key.time_ns)
            || sender.pacing_timer_payload != parent.payload
        {
            return Ok(false);
        }
        let waited = card::waits(generator);
        let before = sender;
        let tick_ns = swift::timeout(node.id, parent, flow, stop_time_ns, generator, &mut sender)?;
        if full {
            *record = Some(swift::sender_row(
                parent.key,
                node.id,
                flow,
                crate::SwiftTransitionKind::Timeout,
                &before,
                &sender,
                Some(parent.payload),
            ));
        }
        reseat(node.id, state.pfc, class, position, waited, generator)?;
        qp::timers(
            node.id,
            parent,
            parent.payload,
            tick_ns,
            None,
            state.port.next_origin_seq,
            children,
        )?;
        Ok(true)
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
