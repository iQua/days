//! Switch egress parent handlers shared by Scalar and CPU.

use super::pfc::egress;
use super::*;
use crate::SwitchLinkControl;

#[cfg(test)]
mod tests;

impl TransitionState<'_> {
    pub(super) fn switch_remote_arrival<
        const HPCC: bool,
        const SPRAY: bool,
        const TRIM_OR_DEPARTURE: bool,
    >(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        children: &mut Vec<Event>,
        #[cfg(feature = "viz")] tap: &mut impl crate::viz::Drain,
    ) -> Result<(), ExecutionError> {
        let packet = self.packet(parent.payload)?;
        match packet.kind {
            PacketKind::Pfc(header) => {
                #[cfg(feature = "viz")]
                tap.pfc_received();
                self.switch_pfc_remote_arrival(node, parent, header, children)
            }
            PacketKind::CreditReturn(header) => {
                self.switch_credit_return_arrival(node, parent, header, children)
            }
            _ => self.queued_arrival::<HPCC, SPRAY, TRIM_OR_DEPARTURE>(
                node,
                parent,
                packet,
                children,
                #[cfg(feature = "viz")]
                tap,
            ),
        }
    }

    /// The arrival of a packet that waits in a queue: data and feedback.
    #[inline(always)]
    fn queued_arrival<const HPCC: bool, const SPRAY: bool, const TRIM_OR_DEPARTURE: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: PacketDescriptor,
        children: &mut Vec<Event>,
        #[cfg(feature = "viz")] tap: &mut impl crate::viz::Drain,
    ) -> Result<(), ExecutionError> {
        let (state_slot, queue_slot) = self.switch_port(node, parent.payload)?;
        let queue = &self.switch_states[state_slot].queues[queue_slot];
        if SwitchLinkControl::credit_in::<HPCC>(&queue.pfc).is_some() {
            let marked = self.switch_credit_remote_arrival::<HPCC, SPRAY>(
                node, parent, packet, state_slot, queue_slot, children,
            )?;
            #[cfg(feature = "viz")]
            if marked {
                tap.mark();
            }
            let _ = marked;
            return Ok(());
        }
        let queue_bytes = self.switch_queue_bytes[state_slot][queue_slot];
        let admission = self.decide_arrival::<HPCC, SPRAY, TRIM_OR_DEPARTURE>(
            node, parent, packet, state_slot, queue_slot,
        )?;
        self.debug_assert_switch_queue_aux(node, state_slot, queue_slot);
        #[cfg(feature = "viz")]
        if admission.mark {
            tap.mark();
        }
        let (pfc_plan, pfc_transition) = admission.update;
        if egress::record(self, pfc_transition)
            && (!TRIM_OR_DEPARTURE
                || packet.kind.is_data()
                || self.switch_states[state_slot].queues[queue_slot]
                    .trim_state()
                    .is_none())
        {
            self.observe_ramp(
                parent,
                state_slot,
                queue_slot,
                queue_bytes,
                packet,
                admission.choice,
            );
        }
        self.record_admission::<TRIM_OR_DEPARTURE>(node.id, parent, packet, &admission)?;
        if !admission.kept {
            self.drop_arrival::<HPCC, SPRAY, TRIM_OR_DEPARTURE>(state_slot, queue_slot, packet)?;
        }

        self.publish_switch_children(
            state_slot,
            parent,
            pfc_plan,
            egress::Suffix::Wake(admission.token),
            children,
        )
    }

    #[inline(always)]
    fn record_admission<const TRIM_OR_DEPARTURE: bool>(
        &mut self,
        node: NodeId,
        parent: Event,
        packet: PacketDescriptor,
        admission: &egress::Admission,
    ) -> Result<(), ExecutionError> {
        if TRIM_OR_DEPARTURE && matches!(admission.choice, Some(QueueAdmissionAction::Trim)) {
            // The resident copy has already been shortened. Keep the original in the trace.
            let size = self.packet(packet.id)?.size_bytes;
            return record::trimmed(self, node, packet, parent.key, size);
        }
        record::decided(self, node, parent, packet, admission.kept, admission.mark)
    }

    /// The queue's decision on an arrival, and the packet's place in the queue when it is kept.
    #[inline(always)]
    fn decide_arrival<const HPCC: bool, const SPRAY: bool, const TRIM_OR_DEPARTURE: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: PacketDescriptor,
        state_slot: usize,
        queue_slot: usize,
    ) -> Result<egress::Admission, ExecutionError> {
        let queue = &self.switch_states[state_slot].queues[queue_slot];
        let queue_id = queue_slot as u64;
        let (place, rate_bps) = self.arrival_place(node, queue, packet.flow)?;
        let flow = self.flow(packet.flow)?;
        let incoming_link = if SwitchLinkControl::pfc_in::<HPCC>(&queue.pfc).is_some() {
            self.packet_ingress::<SPRAY>(flow, packet, node.id, queue.egress_link)?
        } else {
            None
        };
        let ecn_seed = self.image.seed;

        let state = &mut self.switch_states[state_slot];
        state.arrived_packets = state
            .arrived_packets
            .checked_add(1)
            .ok_or(ExecutionError::CounterOverflow(node.id))?;
        let queue = &mut state.queues[queue_slot];
        let bytes = &mut self.switch_queue_bytes[state_slot][queue_slot];
        let decided = if TRIM_OR_DEPARTURE && queue.trim_state().is_some() {
            Some(queue::trim(
                self.image,
                queue,
                parent,
                packet,
                *bytes,
                queue_id,
                &mut self.packets,
            )?)
        } else {
            None
        };
        let mut unmonitored = [];
        let admission = match SwitchLinkControl::pfc_in_mut::<HPCC>(&mut queue.pfc) {
            None => queue::arrive(
                parent,
                queue_id,
                packet,
                flow,
                None,
                &queue.drop_mark,
                queue.queue_capacity_packets,
                ecn_seed,
                egress::Buffer {
                    ingresses: &mut unmonitored,
                    order: None::<&mut PfcClassOrder>,
                    bytes,
                },
                egress::PortState {
                    sets: None::<&[BTreeSet<NodeId>; 8]>,
                    link: queue.egress_link,
                    busy: queue.in_service,
                },
                &mut queue.tx_ready_pending,
                &mut state.dropped_packets,
                &mut queue.queue,
                place,
                decided,
            )?,
            Some(pfc) => queue::arrive(
                parent,
                queue_id,
                packet,
                flow,
                incoming_link,
                &queue.drop_mark,
                queue.queue_capacity_packets,
                ecn_seed,
                egress::Buffer {
                    ingresses: &mut pfc.ingresses,
                    order: PfcClassOrders::entry_mut(
                        &mut self.switch_pfc_orders,
                        state_slot,
                        queue_slot,
                    ),
                    bytes,
                },
                egress::PortState {
                    sets: Some(&pfc.paused_by_controller),
                    link: queue.egress_link,
                    busy: queue.in_service,
                },
                &mut queue.tx_ready_pending,
                &mut state.dropped_packets,
                &mut queue.queue,
                place,
                None,
            )?,
        };
        if admission.kept {
            rank(queue, packet, parent.key.time_ns, rate_bps, node.id)?;
        }
        Ok(admission)
    }

    /// Where an admitted packet of `flow` joins the queue, and the rate of the port, which only a
    /// WFQ clock reads (zero for the other disciplines).
    #[inline(always)]
    fn arrival_place(
        &self,
        node: NodeDescriptor,
        queue: &crate::SwitchQueueState,
        flow: FlowId,
    ) -> Result<(queue::Place, u64), ExecutionError> {
        match &queue.scheduler {
            SchedulerKind::Fifo
            | SchedulerKind::DeficitRoundRobin(_)
            | SchedulerKind::WeightedRoundRobin(_) => Ok((queue::Place::Tail, 0)),
            SchedulerKind::StaticPriority { priorities } => {
                let position = self.switch_sp_insertion_position(node, queue, priorities, flow)?;
                Ok((queue::Place::At(position), 0))
            }
            SchedulerKind::WeightedFairQueue(_) => match queue.egress_link {
                Some(link) => Ok((queue::Place::Ranked, self.link(link)?.rate_bps)),
                None => Err(ExecutionError::InvalidSchedulerState(node.id)),
            },
        }
    }

    /// Full observation only: records an ECN ramp's decision. The PFC monitor's veto comes before the
    /// ramp and leaves no record.
    #[cold]
    #[inline(never)]
    fn observe_ramp(
        &mut self,
        parent: Event,
        state_slot: usize,
        queue_slot: usize,
        queue_bytes: u64,
        packet: PacketDescriptor,
        choice: Option<QueueAdmissionAction>,
    ) {
        let queue = &self.switch_states[state_slot].queues[queue_slot];
        let Some(action) = choice else { return };
        let policy = match queue.drop_mark {
            crate::DropMarkPolicy::EcnRamp(policy) => policy,
            crate::DropMarkPolicy::EcnRampAtDeparture(policy)
                if matches!(
                    action,
                    QueueAdmissionAction::Drop | QueueAdmissionAction::Trim
                ) =>
            {
                policy
            }
            _ => return,
        };
        self.aqm_transitions.push(queue::aqm_record(
            parent,
            queue_slot as u64,
            queue_bytes,
            packet,
            policy,
            action,
        ));
    }

    /// A dropped packet leaves the network here, with its INT prefix under HPCC.
    #[inline(always)]
    fn drop_arrival<const HPCC: bool, const SPRAY: bool, const PORTS: bool>(
        &mut self,
        state_slot: usize,
        queue_slot: usize,
        packet: PacketDescriptor,
    ) -> Result<(), ExecutionError> {
        if PORTS && sack::carries_option(packet.kind) {
            if let Some(SwitchLinkControl::Sack(port)) =
                &mut self.switch_states[state_slot].queues[0].pfc
            {
                port.live
                    .remove(&packet.id)
                    .ok_or(ExecutionError::UnknownPacket(packet.id))?;
            }
        }
        if HPCC
            && self.switch_states[state_slot].queues[queue_slot]
                .int_state()
                .is_some()
        {
            self.switch_hpcc_drop(state_slot, queue_slot, packet)?;
        }
        self.mark_terminal_mode::<SPRAY>(packet.id)
    }

    /// Keep the PFC handler out of line. Inlining it into `dispatch` increases the instruction
    /// count even for open-loop traffic without PFC.
    #[inline(never)]
    fn switch_pfc_remote_arrival(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        header: crate::PfcHeader,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let (state_slot, _) = self.switch_slot_and_state(node)?;
        pfc::reception::switch(self, state_slot, node, parent, header, children)
    }

    /// Arrival at a credit-controlled queue. It reports a congestion mark.
    #[cold]
    #[inline(never)]
    fn switch_credit_remote_arrival<const HPCC: bool, const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: PacketDescriptor,
        state_slot: usize,
        queue_slot: usize,
        children: &mut Vec<Event>,
    ) -> Result<bool, ExecutionError> {
        let queue_bytes = self.switch_queue_bytes[state_slot][queue_slot];
        let (action, admission) =
            self.admit_credit::<HPCC, SPRAY>(node, parent, packet, state_slot, queue_slot)?;
        self.debug_assert_switch_queue_aux(node, state_slot, queue_slot);
        if self.observation_mode == ObservationMode::Full {
            self.observe_ramp(
                parent,
                state_slot,
                queue_slot,
                queue_bytes,
                packet,
                Some(action),
            );
        }
        record::decided(
            self,
            node.id,
            parent,
            packet,
            admission.kept,
            admission.mark,
        )?;
        if !admission.kept {
            self.drop_arrival::<HPCC, SPRAY, true>(state_slot, queue_slot, packet)?;
        }
        match admission.wake {
            credit::Wake::None => {}
            credit::Wake::Direct => egress::Suffix::Wake(Some(parent.payload)).emit(
                parent,
                &mut self.switch_states[state_slot].next_origin_seq,
                children,
            )?,
            credit::Wake::Select => {
                self.switch_credit_claim_and_emit(node, parent, state_slot, queue_slot, children)?;
            }
        }
        Ok(admission.mark)
    }

    /// The queue's decision on an arrival under credits, and the packet's place in the queue when it
    /// is kept.
    #[inline(always)]
    fn admit_credit<const HPCC: bool, const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        packet: PacketDescriptor,
        state_slot: usize,
        queue_slot: usize,
    ) -> Result<(QueueAdmissionAction, credit::Admission), ExecutionError> {
        let queue = &self.switch_states[state_slot].queues[queue_slot];
        let queue_bytes = self.switch_queue_bytes[state_slot][queue_slot];
        let (place, rate_bps) = self.arrival_place(node, queue, packet.flow)?;
        let flow = self.flow(packet.flow)?;
        let incoming_link =
            self.packet_ingress::<SPRAY>(flow, packet, node.id, queue.egress_link)?;
        let ecn_seed = self.image.seed;

        let state = &mut self.switch_states[state_slot];
        state.arrived_packets = state
            .arrived_packets
            .checked_add(1)
            .ok_or(ExecutionError::CounterOverflow(node.id))?;
        let queue = &mut state.queues[queue_slot];
        let action = queue::decide(
            &queue.drop_mark,
            queue.queue_capacity_packets,
            queue::Waiting::count(&queue.queue),
            queue_bytes,
            packet,
            ecn_seed,
            parent,
            queue_slot as u64,
        )?;
        let single = match action {
            QueueAdmissionAction::High | QueueAdmissionAction::Trim => {
                return Err(ExecutionError::InvalidSchedulerState(node.id));
            }
            QueueAdmissionAction::Drop => false,
            QueueAdmissionAction::Enqueue | QueueAdmissionAction::Mark => {
                let now = parent.key.time_ns;
                join(queue, place, packet, now, rate_bps, node.id)?;
                queue::Waiting::count(&queue.queue) == 1
            }
        };
        let Some(control) = SwitchLinkControl::credit_in_mut::<HPCC>(&mut queue.pfc) else {
            return Err(ExecutionError::InvalidSchedulerState(node.id));
        };
        let admission = credit::arrive(
            parent,
            packet,
            action,
            incoming_link,
            &mut control.ingresses,
            control.egress,
            queue.egress_link.is_some(),
            queue.in_service,
            &mut queue.tx_ready_pending,
            &mut state.dropped_packets,
            &mut self.switch_queue_bytes[state_slot][queue_slot],
            single,
        )?;
        Ok((action, admission))
    }

    /// Hop-by-hop credit return arriving at a switch egress LP. Kept out of line so
    /// non-credit runs keep `dispatch` and `switch_remote_arrival` unchanged.
    #[cold]
    #[inline(never)]
    fn switch_credit_return_arrival(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        header: crate::CreditReturnHeader,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        if header.credits == 0 {
            return Err(ExecutionError::InvalidSchedulerState(node.id));
        }
        let state_slot = self.local_state_slot(node)?;
        let queues = &mut self.switch_states[state_slot].queues;
        let queue_slot = egress_slot(queues, header.controlled_link);
        if queue_slot >= queues.len() {
            return Err(ExecutionError::MissingSwitchQueue {
                node: node.id,
                egress_link: Some(header.controlled_link),
            });
        }
        let queue = &mut queues[queue_slot];
        let Some(credit) = queue.credit_state_mut() else {
            return Err(ExecutionError::InvalidSchedulerState(node.id));
        };
        let Some(egress) = &mut credit.egress else {
            return Err(ExecutionError::InvalidSchedulerState(node.id));
        };
        credit::refund(node.id, header.controlled_link, egress, header)?;
        self.mark_terminal(parent.payload)?;
        self.switch_credit_claim_and_emit(node, parent, state_slot, queue_slot, children)
    }

    /// Returns the payload of the next packet a credit-controlled switch queue can serve right
    /// now, or `None` when empty or short of credits.
    #[cold]
    #[inline(never)]
    fn switch_credit_next_eligible(
        &self,
        node: NodeDescriptor,
        queue: &crate::SwitchQueueState,
        credit: &crate::CreditQueueState,
    ) -> Result<Option<PayloadId>, ExecutionError> {
        let packets = &self.packets;
        credit::next(
            pfc::host::Queue::head(&queue.queue),
            credit.egress,
            &queue.scheduler,
            move |id| resident_packet(packets, id),
            move || credit_trial(packets, queue, node.id),
        )
    }

    /// Claims a `TxReady` on an idle credit-controlled switch queue that has none pending, when it
    /// has an eligible packet, and emits it. Kept cold and out of line so non-credit `switch_remote_arrival` pays nothing.
    #[cold]
    #[inline(never)]
    fn switch_credit_claim_and_emit(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        state_slot: usize,
        queue_slot: usize,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let queue = &self.switch_states[state_slot].queues[queue_slot];
        if queue.in_service.is_some() || queue.tx_ready_pending {
            return Ok(());
        }
        let Some(credit) = queue.credit_state() else {
            return Err(ExecutionError::InvalidSchedulerState(node.id));
        };
        let next = self.switch_credit_next_eligible(node, queue, credit)?;
        let state = &mut self.switch_states[state_slot];
        let queue = &mut state.queues[queue_slot];
        if next.is_some() {
            queue.tx_ready_pending = true;
        }
        egress::Suffix::Wake(next).emit(parent, &mut state.next_origin_seq, children)
    }

    /// The queue position and payload of the first queued packet whose PFC class `pfc` does not
    /// pause, with the number of queued entries read to find it.
    ///
    /// This is position zero of the eligible packets. With no class paused it
    /// is the head, and nothing is read. A FIFO queue with a paused class keeps a
    /// `PfcClassOrder`, which answers without reading the queue. Static priority and WFQ insert
    /// by rank, so queue order is not arrival order there; their search reads from the head up to
    /// the packet, as their admission already does. DRR and WRR choose from the whole eligible
    /// list on `TxReady`; after a transmission or a resume they search from the head likewise.
    fn pfc_first_eligible(
        &self,
        node: NodeDescriptor,
        state_slot: usize,
        queue_slot: usize,
        queue: &crate::SwitchQueueState,
        pfc: &crate::PfcQueueState,
    ) -> Result<(Option<(usize, PayloadId)>, usize), ExecutionError> {
        // Only a paused queue consults its class order.
        let order = if pfc::order::any_paused(&pfc.paused_by_controller) {
            let order = self.pfc_order(state_slot, queue_slot);
            debug_assert!(
                order.is_some() || !matches!(queue.scheduler, SchedulerKind::Fifo),
                "switch {:?}: a paused FIFO queue needs its class order",
                node.id,
            );
            order
        } else {
            None
        };
        let (image, packets) = (self.image, &self.packets);
        let result = pfc::order::first(
            node.id,
            &queue.queue,
            &pfc.paused_by_controller,
            order,
            |id| resident_packet(packets, id),
            |flow, kind| flow_class(image, flow, kind),
        );
        #[cfg(debug_assertions)]
        if let Ok((selected, _)) = &result {
            if pfc::order::any_paused(&pfc.paused_by_controller)
                && self.pfc_order(state_slot, queue_slot).is_some()
            {
                let (left, right) = queue.queue.as_slices();
                let paused = pfc::reception::mask(&pfc.paused_by_controller);
                let scan = pfc::scan(left, right, &paused, |id| {
                    self.packet_pfc_class(self.packet(id)?)
                })?;
                debug_assert_eq!(*selected, scan.0, "the class order and the queue disagree");
            }
        }
        result
    }

    #[cfg(test)]
    pub(super) fn switch_tx_ready<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        if image_has_hpcc(self.image) {
            self.switch_tx_ready_with::<true, SPRAY, true>(node, parent, children, None)?;
        } else {
            self.switch_tx_ready_with::<false, SPRAY, true>(node, parent, children, None)?;
        }
        Ok(())
    }

    /// Returns whether the ramp marked the selected packet at this service.
    pub(super) fn switch_tx_ready_with<
        const HPCC: bool,
        const SPRAY: bool,
        const TRIM_OR_DEPARTURE: bool,
    >(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        children: &mut Vec<Event>,
        hpcc_outbound: Option<&mut Vec<hpcc::OutboundHpccInt>>,
    ) -> Result<bool, ExecutionError> {
        // The wakeup names the port, not the packet to serve: a resume or a priority change can
        // select a different one.
        let (state_slot, queue_slot) = self.switch_port(node, parent.payload)?;
        let queue = &self.switch_states[state_slot].queues[queue_slot];
        let Some(egress_link) = queue.egress_link else {
            return Err(ExecutionError::MissingSwitchQueue {
                node: node.id,
                egress_link: None,
            });
        };
        let port = SwitchPort {
            state_slot,
            queue_slot,
            egress_link,
        };
        if SwitchLinkControl::credit_in::<HPCC>(&queue.pfc).is_some() {
            self.switch_credit_tx_ready::<HPCC, SPRAY>(
                node,
                parent,
                port,
                children,
                hpcc_outbound,
            )?;
            return Ok(false);
        }
        let Some(ServedPacket {
            mut packet,
            target,
            update: (pfc_plan, pfc_transition),
            row,
        }) = self.serve::<HPCC, SPRAY, TRIM_OR_DEPARTURE>(node, parent, port)?
        else {
            return Ok(false);
        };
        self.debug_assert_switch_queue_aux(node, state_slot, queue_slot);
        let mut marked = false;
        if TRIM_OR_DEPARTURE {
            let queue = &self.switch_states[state_slot].queues[queue_slot];
            if let crate::DropMarkPolicy::EcnRampAtDeparture(policy) = queue.drop_mark {
                if queue.trim_state().is_none() || packet.kind.is_data() {
                    marked = self.mark_leaving(parent, port, &mut packet, policy)?;
                }
            }
        }
        self.observe_service(node, parent, queue_slot, &packet, pfc_transition, row)?;
        if TRIM_OR_DEPARTURE && sack::carries_option(packet.kind) {
            self.forward_sack(node, &target, &packet)?;
        }
        let suffix = self.launch::<HPCC>(node, parent, port, packet, target, hpcc_outbound)?;
        self.publish_switch_children(state_slot, parent, pfc_plan, suffix, children)?;
        Ok(marked)
    }

    /// Moves the packet that the port may serve now, if there is one, from the queue to the wire.
    #[inline(always)]
    fn serve<const HPCC: bool, const SPRAY: bool, const TRIM_OR_DEPARTURE: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        port: SwitchPort,
    ) -> Result<Option<ServedPacket>, ExecutionError> {
        let queue = &self.switch_states[port.state_slot].queues[port.queue_slot];
        let high = if TRIM_OR_DEPARTURE {
            match queue.trim_state() {
                Some(port) => crate::trim::next_high(port),
                None => None,
            }
        } else {
            None
        };
        if let Some(head) = high {
            Ok(Some(self.serve_high::<SPRAY>(parent, port, head)?))
        } else if !scheduler_serves_head(&queue.scheduler) {
            self.serve_round_robin::<HPCC, SPRAY>(node, parent, port)
        } else if SwitchLinkControl::pfc_in::<HPCC>(&queue.pfc).is_some() {
            self.serve_first::<HPCC, SPRAY>(node, parent, port)
        } else {
            self.serve_head::<SPRAY>(parent, port)
        }
    }

    /// All disciplines have debited the chosen packet. The wake token may
    /// name another packet, so use the actual payload for both draw and row.
    #[inline(never)]
    fn mark_leaving(
        &mut self,
        parent: Event,
        port: SwitchPort,
        packet: &mut PacketDescriptor,
        policy: crate::EcnRampPolicy,
    ) -> Result<bool, ExecutionError> {
        use crate::ecn_ramp::{EcnRampAction, ecn_draw, ecn_queue_key};
        let behind = self.switch_queue_bytes[port.state_slot][port.queue_slot];
        let queue_id = port.queue_slot as u64;
        let action = crate::mark_point::leaving(&policy, behind, packet.kind.is_data(), || {
            ecn_draw(
                ecn_queue_key(self.image.seed, parent.target.0, queue_id),
                packet.id.0,
            )
        });
        let before = *packet;
        let decision = match action {
            EcnRampAction::Mark => {
                *packet = record::marked(self, packet.id, *packet)?;
                QueueAdmissionAction::Mark
            }
            EcnRampAction::Enqueue => QueueAdmissionAction::Enqueue,
            EcnRampAction::Drop => {
                return Err(ExecutionError::InvalidSchedulerState(parent.target));
            }
        };
        if self.observation_mode == ObservationMode::Full {
            record::observe(self, *packet)?;
            self.aqm_transitions.push(queue::aqm_record(
                parent, queue_id, behind, before, policy, decision,
            ));
        }
        Ok(action == EcnRampAction::Mark)
    }

    /// The high FIFO shares the wire but never spends a data class's turn.
    #[inline(never)]
    fn serve_high<const SPRAY: bool>(
        &mut self,
        parent: Event,
        port: SwitchPort,
        head: PayloadId,
    ) -> Result<ServedPacket, ExecutionError> {
        let queue = &mut self.switch_states[port.state_slot].queues[port.queue_slot];
        egress::claim(
            parent,
            port.egress_link,
            queue.in_service,
            &mut queue.tx_ready_pending,
        )?;
        let packet = residency::start(&mut self.packets, parent.target, head)?;
        let Some(high) = SwitchLinkControl::trim_mut(&mut queue.pfc) else {
            return Err(ExecutionError::InvalidSchedulerState(parent.target));
        };
        if crate::trim::take_high(high, packet.size_bytes) != Some(head) {
            return Err(ExecutionError::InvalidSchedulerState(parent.target));
        }
        queue.in_service = Some(head);
        let step = self.packet_step::<SPRAY>(packet, port.egress_link)?;
        Ok(ServedPacket {
            packet,
            target: step.target,
            update: (None, None),
            row: None,
        })
    }

    /// Records a service: the PFC threshold it crossed, the round-robin choice, and the packet with
    /// its completion time.
    #[inline(always)]
    fn observe_service(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        queue_slot: usize,
        packet: &PacketDescriptor,
        pfc_transition: Option<crate::PfcThresholdTransitionRecord>,
        row: Option<crate::MechanismTransitionRecord>,
    ) -> Result<(), ExecutionError> {
        if egress::record(self, pfc_transition) {
            if let Some(row) = row {
                self.mechanism_transitions.push(row);
            }
            self.observe_service_start(node, queue_slot, parent.key, packet)?;
        }
        Ok(())
    }

    /// The completion of the packet on the wire and its arrival at `target`, by the port's rate and
    /// delay. Under HPCC the packet takes the port's telemetry with it.
    #[inline(always)]
    fn launch<const HPCC: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        port: SwitchPort,
        packet: PacketDescriptor,
        target: Result<NodeId, ExecutionError>,
        hpcc_outbound: Option<&mut Vec<hpcc::OutboundHpccInt>>,
    ) -> Result<egress::Suffix, ExecutionError> {
        let link = self.link(port.egress_link)?;
        if link.source != node.id {
            return Err(ExecutionError::LinkSourceMismatch {
                link: link.id,
                expected_source: node.id,
                actual_source: link.source,
            });
        }
        let delivery = link.arrival_time_ns(parent.key.time_ns, packet.size_bytes)?;
        let departure = delivery
            .checked_sub(link.propagation_ns)
            .ok_or(ExecutionError::Time(TimeError::ArrivalOverflow))?;
        if HPCC
            && self.switch_states[port.state_slot].queues[port.queue_slot]
                .int_state()
                .is_some()
        {
            if let Ok(target) = target {
                self.switch_hpcc_dequeue(
                    node.id,
                    port,
                    target,
                    packet,
                    parent.key.time_ns,
                    hpcc_outbound,
                )?;
            }
        }
        Ok(egress::Suffix::Service {
            payload: packet.id,
            departure,
            delivery,
            target,
        })
    }

    /// Serves the head of a queue without a PFC monitor or credits, under a discipline that keeps
    /// its service order in the queue itself. Every packet there is eligible, so only the head is
    /// read.
    #[inline(always)]
    fn serve_head<const SPRAY: bool>(
        &mut self,
        parent: Event,
        port: SwitchPort,
    ) -> Result<Option<ServedPacket>, ExecutionError> {
        let queue = &mut self.switch_states[port.state_slot].queues[port.queue_slot];
        egress::claim(
            parent,
            port.egress_link,
            queue.in_service,
            &mut queue.tx_ready_pending,
        )?;
        let Some(head) = pfc::host::Queue::head(&queue.queue) else {
            return Ok(None);
        };
        let packet = residency::start(&mut self.packets, parent.target, head)?;
        let scheduler = &queue.scheduler;
        queue::head(
            parent.target,
            &mut queue.queue,
            &mut queue.in_service,
            &mut self.switch_queue_bytes[port.state_slot][port.queue_slot],
            packet.size_bytes,
            #[inline(always)]
            |payload| wfq_selected(scheduler, payload, parent.target),
        )?;
        let step = self.packet_step::<SPRAY>(packet, port.egress_link)?;
        Ok(Some(ServedPacket {
            packet,
            target: step.target,
            update: (None, None),
            row: None,
        }))
    }

    /// Serves the first packet whose class is not paused: position zero of the eligible packets,
    /// which the head-serving disciplines select. Only that packet is read.
    #[inline(always)]
    fn serve_first<const HPCC: bool, const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        port: SwitchPort,
    ) -> Result<Option<ServedPacket>, ExecutionError> {
        let queue = &self.switch_states[port.state_slot].queues[port.queue_slot];
        let Some(pfc) = SwitchLinkControl::pfc_in::<HPCC>(&queue.pfc) else {
            return Err(ExecutionError::InvalidSchedulerState(node.id));
        };
        let (first, reads) =
            self.pfc_first_eligible(node, port.state_slot, port.queue_slot, queue, pfc)?;
        self.pfc_service_probe.note_first(first, reads);
        let queue = &mut self.switch_states[port.state_slot].queues[port.queue_slot];
        egress::claim(
            parent,
            port.egress_link,
            queue.in_service,
            &mut queue.tx_ready_pending,
        )?;
        let Some((position, payload)) = first else {
            return Ok(None);
        };
        let packet = residency::start(&mut self.packets, parent.target, payload)?;
        let step = self.packet_step::<SPRAY>(packet, port.egress_link)?;
        let queue = &mut self.switch_states[port.state_slot].queues[port.queue_slot];
        let Some(pfc) = SwitchLinkControl::pfc_in_mut::<HPCC>(&mut queue.pfc) else {
            return Err(ExecutionError::InvalidSchedulerState(node.id));
        };
        let scheduler = &queue.scheduler;
        let (_, update) = egress::start(
            parent,
            port.queue_slot as u64,
            PfcSelection {
                position,
                packet,
                priority: step.class,
                incoming_link: step.incoming,
            },
            egress::Buffer {
                ingresses: &mut pfc.ingresses,
                order: PfcClassOrders::entry_mut(
                    &mut self.switch_pfc_orders,
                    port.state_slot,
                    port.queue_slot,
                ),
                bytes: &mut self.switch_queue_bytes[port.state_slot][port.queue_slot],
            },
            &mut queue.queue,
            &mut queue.in_service,
            #[inline(always)]
            |_, payload| wfq_selected(scheduler, payload, parent.target),
        )?;
        Ok(Some(ServedPacket {
            packet,
            target: step.target,
            update,
            row: None,
        }))
    }

    /// Serves the packet that a round-robin discipline selects over all eligible packets. Only the
    /// winner's route is read.
    #[inline(always)]
    fn serve_round_robin<const HPCC: bool, const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        port: SwitchPort,
    ) -> Result<Option<ServedPacket>, ExecutionError> {
        let eligible = self.eligible_packets::<HPCC>(port)?;
        let full = self.observation_mode == ObservationMode::Full;
        let queue = &mut self.switch_states[port.state_slot].queues[port.queue_slot];
        egress::claim(
            parent,
            port.egress_link,
            queue.in_service,
            &mut queue.tx_ready_pending,
        )?;
        let Some(choice) =
            round_robin::choose(&mut queue.scheduler, &eligible.packets, node.id, full)?
        else {
            return Ok(None);
        };
        let step = self.packet_step::<SPRAY>(eligible.packets[choice.rank], port.egress_link)?;
        let queue = &mut self.switch_states[port.state_slot].queues[port.queue_slot];
        // DRR distinguishes a drained class from one with only paused waiters.
        let packets = &self.packets;
        let mut unmonitored = [];
        let service = round_robin::serve(
            parent,
            port.queue_slot as u64,
            &mut queue.scheduler,
            &eligible,
            choice,
            step.incoming,
            egress::Buffer {
                ingresses: ingresses_mut::<HPCC>(&mut queue.pfc, &mut unmonitored),
                order: PfcClassOrders::entry_mut(
                    &mut self.switch_pfc_orders,
                    port.state_slot,
                    port.queue_slot,
                ),
                bytes: &mut self.switch_queue_bytes[port.state_slot][port.queue_slot],
            },
            &mut queue.queue,
            &mut queue.in_service,
            |id| packets.get(&id).map(|packet| packet.descriptor.flow),
        )?;
        self.start_transmission(parent.target, service.payload)?;
        Ok(Some(ServedPacket {
            packet: service.packet,
            target: step.target,
            update: service.update,
            row: service.row,
        }))
    }

    /// The packets that a round-robin discipline chooses from. Only a PFC monitor needs their
    /// classes.
    #[inline(always)]
    fn eligible_packets<const HPCC: bool>(
        &mut self,
        port: SwitchPort,
    ) -> Result<pfc::order::Eligible, ExecutionError> {
        let queue = &self.switch_states[port.state_slot].queues[port.queue_slot];
        match SwitchLinkControl::pfc_in::<HPCC>(&queue.pfc) {
            Some(pfc) => {
                self.pfc_service_probe
                    .note_decision(queue.queue.len(), None);
                pfc::order::candidates(
                    &queue.queue,
                    Some(&pfc.paused_by_controller),
                    |id| resident_packet(&self.packets, id),
                    |flow, kind| flow_class(self.image, flow, kind),
                )
            }
            None => unpaused_packets(&self.packets, queue),
        }
    }

    /// What the completion of `payload` reads before it commits. The packet in service names its
    /// queue, so its route is not read.
    #[inline(always)]
    fn switch_completion(
        &self,
        node: NodeDescriptor,
        payload: PayloadId,
    ) -> Result<SwitchCompletion, ExecutionError> {
        let (state_slot, state) = self.switch_slot_and_state(node)?;
        let queue_slot = serving_queue(&state.queues, payload);
        if queue_slot >= state.queues.len() {
            return Err(ExecutionError::UnexpectedTxComplete {
                node: node.id,
                expected: if state.queues.is_empty() {
                    None
                } else {
                    state.queues[0].in_service
                },
                actual: payload,
            });
        }
        let queue = &state.queues[queue_slot];
        let rate_bps = match (&queue.scheduler, queue.egress_link) {
            (SchedulerKind::WeightedFairQueue(_), Some(link)) => self.link(link)?.rate_bps,
            (SchedulerKind::WeightedFairQueue(_), None) => {
                return Err(ExecutionError::InvalidSchedulerState(node.id));
            }
            _ => 0,
        };
        // Without a PFC monitor no priority can be paused, so the first eligible packet is
        // the queue head and no per-packet inspection is observable.
        let (next, reads) = match &queue.pfc {
            None | Some(SwitchLinkControl::Int(_)) => (queue.queue.front().copied(), 0),
            Some(SwitchLinkControl::Trim(port)) => match crate::trim::next_high(port) {
                Some(head) => (Some(head), 0),
                None => (queue.queue.front().copied(), 0),
            },
            Some(SwitchLinkControl::Sack(port)) => {
                if let Some(pfc) = &port.pfc {
                    let (first, reads) =
                        self.pfc_first_eligible(node, state_slot, queue_slot, queue, pfc)?;
                    (first.map(|(_, payload)| payload), reads)
                } else {
                    let high = match &port.trim {
                        Some(state) => crate::trim::next_high(state),
                        None => None,
                    };
                    match high {
                        Some(head) => (Some(head), 0),
                        None => (queue.queue.front().copied(), 0),
                    }
                }
            }
            Some(SwitchLinkControl::Pfc(pfc)) => {
                let (first, reads) =
                    self.pfc_first_eligible(node, state_slot, queue_slot, queue, pfc)?;
                (first.map(|(_, payload)| payload), reads)
            }
            Some(SwitchLinkControl::PfcInt(both)) => {
                let (first, reads) =
                    self.pfc_first_eligible(node, state_slot, queue_slot, queue, &both.pfc)?;
                (first.map(|(_, payload)| payload), reads)
            }
            Some(SwitchLinkControl::Credit(credit)) => {
                (self.switch_credit_next_eligible(node, queue, credit)?, 0)
            }
            Some(SwitchLinkControl::CreditInt(both)) => (
                self.switch_credit_next_eligible(node, queue, &both.credit)?,
                0,
            ),
        };
        Ok(SwitchCompletion {
            state_slot,
            queue_slot,
            rate_bps,
            next,
            reads,
        })
    }

    pub(super) fn switch_tx_complete<const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let packet = self.finish_transmission_mode::<SPRAY>(node.id, parent.payload)?;
        let SwitchCompletion {
            state_slot,
            queue_slot,
            rate_bps,
            next,
            reads,
        } = self.switch_completion(node, parent.payload)?;
        self.pfc_service_probe.note_reads(reads);
        let next = {
            let state = &mut self.switch_states[state_slot];
            let queue = &mut state.queues[queue_slot];
            // `switch_completion` found this packet in service, so the port accepts it.
            if let SchedulerKind::WeightedFairQueue(wfq) = &mut queue.scheduler {
                wfq::complete::<wfq::Exact>(wfq, packet, parent.key.time_ns, rate_bps, node.id)?;
            }
            egress::complete(
                parent,
                next,
                &mut queue.in_service,
                &mut queue.tx_ready_pending,
                &mut state.departed_packets,
                || Ok(()),
            )?
        };

        record::departure(self, node.id, packet, parent.key)?;

        egress::Suffix::Wake(next).emit(
            parent,
            &mut self.switch_states[state_slot].next_origin_seq,
            children,
        )
    }

    #[inline(always)]
    fn publish_switch_children(
        &mut self,
        state_slot: usize,
        parent: Event,
        plan: Option<PfcFramePlan>,
        suffix: egress::Suffix,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        // The crossing has already changed this port's monitor. Its own contribution
        // is one on PAUSE and zero on RESUME. Only the first PAUSE and last RESUME
        // spend an origin sequence number and create a frame.
        let plan = match plan {
            Some(frame) => {
                let queues = &self.switch_states[state_slot].queues;
                let header = frame.header;
                if queues.len() > 1
                    && crate::adaptive::pause_requests(
                        queues,
                        header.controlled_link,
                        usize::from(header.priority),
                    ) > usize::from(header.pause)
                {
                    None
                } else {
                    Some(frame)
                }
            }
            None => None,
        };
        egress::publish(
            parent,
            plan,
            suffix,
            &self.image.channels,
            u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX),
            &mut self.switch_states[state_slot].next_origin_seq,
            &mut self.packets,
            children,
        )
    }

    /// Start service on a credit-controlled switch egress queue. Keep this out of line to preserve
    /// the layout of `switch_tx_ready` for queues without credits.
    #[cold]
    #[inline(never)]
    fn switch_credit_tx_ready<const HPCC: bool, const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        parent: Event,
        port: SwitchPort,
        children: &mut Vec<Event>,
        hpcc_outbound: Option<&mut Vec<hpcc::OutboundHpccInt>>,
    ) -> Result<(), ExecutionError> {
        let SwitchPort {
            state_slot,
            queue_slot,
            egress_link,
        } = port;
        let (
            candidate,
            incoming_link,
            scheduler_before,
            candidate_scheduler,
            scan_steps,
            eligible_packets,
        ) = {
            let queue = &self.switch_states[state_slot].queues[queue_slot];
            if queue.in_service.is_some() {
                return Err(ExecutionError::SwitchAlreadyTransmitting {
                    node: node.id,
                    link: egress_link,
                });
            }
            let Some(payload) = pfc::host::Queue::head(&queue.queue) else {
                self.switch_states[state_slot].queues[queue_slot].tx_ready_pending = false;
                return Ok(());
            };
            if scheduler_serves_head(&queue.scheduler) {
                let packet = self.packet(payload)?;
                let incoming_link = self.packet_incoming_link(packet, node.id)?;
                (
                    (0_usize, packet),
                    incoming_link,
                    None,
                    None,
                    0_u128,
                    Vec::new(),
                )
            } else {
                let packets = waiting_packets(&self.packets, queue)?;
                let before = round_robin::snapshot(
                    &queue.scheduler,
                    self.observation_mode == ObservationMode::Full,
                );
                let mut candidate_sched = queue.scheduler.clone();
                let Some((position, scan_steps)) =
                    scheduler_select_position(&mut candidate_sched, &packets, node.id)?
                else {
                    self.switch_states[state_slot].queues[queue_slot].tx_ready_pending = false;
                    return Ok(());
                };
                let packet = packets[position];
                let incoming_link = self.packet_incoming_link(packet, node.id)?;
                (
                    (position, packet),
                    incoming_link,
                    before,
                    Some(candidate_sched),
                    scan_steps,
                    packets,
                )
            }
        };
        let (position, selected_packet) = candidate;
        let (payload, return_plan, scheduler_transition) = {
            let queue = &mut self.switch_states[state_slot].queues[queue_slot];
            let Some(control) = SwitchLinkControl::credit_in_mut::<HPCC>(&mut queue.pfc) else {
                return Err(ExecutionError::InvalidSchedulerState(node.id));
            };
            let Some((payload, return_plan)) = credit::start(
                node.id,
                position,
                selected_packet,
                incoming_link,
                &mut queue.tx_ready_pending,
                &mut control.egress,
                &mut control.ingresses,
                &mut queue.queue,
                &mut queue.in_service,
                &mut self.switch_queue_bytes[state_slot][queue_slot],
            )?
            else {
                return Ok(());
            };
            if let Some(updated) = candidate_scheduler {
                queue.scheduler = updated;
            }
            let packets = &self.packets;
            round_robin::drain(&mut queue.scheduler, &queue.queue, |id| {
                packets.get(&id).map(|packet| packet.descriptor.flow)
            });
            wfq_selected(&queue.scheduler, payload, node.id)?;
            let queue_id = u64::try_from(queue_slot).unwrap_or(u64::MAX);
            let scheduler_transition = round_robin::record(
                parent,
                queue_id,
                scheduler_before,
                &queue.scheduler,
                &eligible_packets,
                payload,
                scan_steps,
            );
            (payload, return_plan, scheduler_transition)
        };

        self.debug_assert_switch_queue_aux(node, state_slot, queue_slot);
        self.observe_service(
            node,
            parent,
            queue_slot,
            &selected_packet,
            None,
            scheduler_transition,
        )?;
        let packet = self.start_transmission(node.id, payload)?;
        let target = self.packet_remote_target_for_mode::<SPRAY>(packet, egress_link);
        let suffix = self.launch::<HPCC>(node, parent, port, packet, target, hpcc_outbound)?;
        self.emit_credit_return(state_slot, parent, return_plan, suffix, children)
    }

    #[cold]
    #[inline(never)]
    fn emit_credit_return(
        &mut self,
        state_slot: usize,
        parent: Event,
        plan: Option<CreditReturnPlan>,
        suffix: egress::Suffix,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        credit::publish(
            parent,
            plan,
            suffix,
            &self.image.channels,
            u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX),
            &mut self.switch_states[state_slot].next_origin_seq,
            &mut self.packets,
            children,
        )
    }

    /// Retire a dropped HPCC packet's live INT prefix on a participating switch egress.
    #[cold]
    #[inline(never)]
    fn switch_hpcc_drop(
        &mut self,
        state_slot: usize,
        queue_slot: usize,
        packet: PacketDescriptor,
    ) -> Result<(), ExecutionError> {
        let egress_link = self.switch_states[state_slot].queues[queue_slot].egress_link;
        let is_first_switch_hop = matches!(packet.kind, PacketKind::HpccData(_))
            && leaves_first_switch(self.flow(packet.flow)?, egress_link);
        if let Some(int) = self.switch_states[state_slot].queues[queue_slot].int_state_mut() {
            hpcc::switch_int_drop(int, packet, is_first_switch_hop)?;
        }
        Ok(())
    }

    /// Charge switch egress `tx_bytes`, stamp departing `HpccData` packets, and transfer any
    /// live INT prefix to `target`.
    #[cold]
    #[inline(never)]
    fn switch_hpcc_dequeue(
        &mut self,
        node: NodeId,
        port: SwitchPort,
        target: NodeId,
        packet: PacketDescriptor,
        now_ns: u64,
        hpcc_outbound: Option<&mut Vec<hpcc::OutboundHpccInt>>,
    ) -> Result<(), ExecutionError> {
        let SwitchPort {
            state_slot,
            queue_slot,
            egress_link,
        } = port;
        let is_first_switch_hop = matches!(packet.kind, PacketKind::HpccData(_))
            && leaves_first_switch(self.flow(packet.flow)?, Some(egress_link));
        let waiting_after_dequeue = self.switch_queue_bytes[state_slot][queue_slot];
        let carried = {
            let Some(int) = self.switch_states[state_slot].queues[queue_slot].int_state_mut()
            else {
                return Ok(());
            };
            hpcc::switch_int_dequeue(
                node,
                int,
                packet,
                waiting_after_dequeue,
                now_ns,
                is_first_switch_hop,
            )?
        };
        if let Some(record) = carried {
            self.deliver_hpcc_int(target, packet, record, hpcc_outbound)?;
        }
        Ok(())
    }
}

/// One egress queue of a switch and the link it feeds.
#[derive(Clone, Copy)]
struct SwitchPort {
    state_slot: usize,
    queue_slot: usize,
    egress_link: LinkId,
}

/// The packet a port has put into service, the LP it goes to, the PFC control frame and record its
/// departure from the queue caused, and the round-robin record. A malformed route is an error only
/// after the control and completion children.
struct ServedPacket {
    packet: PacketDescriptor,
    target: Result<NodeId, ExecutionError>,
    update: pfc::threshold::Update,
    row: Option<crate::MechanismTransitionRecord>,
}

/// The ingress counters of a PFC monitor. Without one, `none`.
#[inline(always)]
fn ingresses_mut<'a, const HPCC: bool>(
    control: &'a mut Option<SwitchLinkControl>,
    none: &'a mut [crate::PfcIngressState; 0],
) -> &'a mut [crate::PfcIngressState] {
    match SwitchLinkControl::pfc_in_mut::<HPCC>(control) {
        Some(pfc) => &mut pfc.ingresses,
        None => none,
    }
}

/// WFQ checks that the packet it serves has a finish tag. The other disciplines check nothing.
#[inline(always)]
fn wfq_selected(
    scheduler: &SchedulerKind,
    payload: PayloadId,
    node: NodeId,
) -> Result<(), ExecutionError> {
    match scheduler {
        SchedulerKind::WeightedFairQueue(wfq) => {
            wfq::selected(&wfq.packet_finish_times, payload, node)
        }
        _ => Ok(()),
    }
}

/// Whether data of `flow` that leaves by `egress` is at the first switch of its route.
fn leaves_first_switch(flow: &crate::FlowDescriptor, egress: Option<LinkId>) -> bool {
    flow.route.len() > 1 && Some(flow.route[1]) == egress
}

/// The queue a completion commits to, its WFQ clock rate (zero for the other disciplines), the next
/// packet it could serve and the queued entries read to find it.
struct SwitchCompletion {
    state_slot: usize,
    queue_slot: usize,
    rate_bps: u64,
    next: Option<PayloadId>,
    reads: usize,
}

/// The slot of the queue that has `payload` in service, or the number of queues.
#[inline(always)]
pub(super) fn serving_queue(queues: &[crate::SwitchQueueState], payload: PayloadId) -> usize {
    let mut slot = 0;
    while slot < queues.len() && queues[slot].in_service != Some(payload) {
        slot += 1;
    }
    slot
}

/// The packet a round-robin discipline would serve, on a copy of its state.
fn credit_trial(
    store: &PacketStore<ResidentPacket>,
    queue: &crate::SwitchQueueState,
    node: NodeId,
) -> Result<Option<PacketDescriptor>, ExecutionError> {
    let packets = waiting_packets(store, queue)?;
    let mut candidate = queue.scheduler.clone();
    match scheduler_select_position(&mut candidate, &packets, node)? {
        Some((position, _)) => Ok(Some(packets[position])),
        None => Ok(None),
    }
}

/// Under WFQ, tags an admitted packet and puts it at its rank. Other disciplines do nothing.
#[inline(always)]
fn rank(
    queue: &mut crate::SwitchQueueState,
    packet: PacketDescriptor,
    now: u64,
    rate_bps: u64,
    node: NodeId,
) -> Result<(), ExecutionError> {
    if let SchedulerKind::WeightedFairQueue(wfq) = &mut queue.scheduler {
        wfq::enqueue::<wfq::Exact>(wfq, &mut queue.queue, packet, now, rate_bps, node)?;
    }
    Ok(())
}

/// Puts an admitted packet at its place in the queue.
#[inline(always)]
fn join(
    queue: &mut crate::SwitchQueueState,
    place: queue::Place,
    packet: PacketDescriptor,
    now: u64,
    rate_bps: u64,
    node: NodeId,
) -> Result<(), ExecutionError> {
    let waiting = &mut queue.queue;
    match place {
        queue::Place::Tail => queue::Waiting::append(waiting, packet.id),
        queue::Place::At(position) => {
            queue::Waiting::put(waiting, position, packet.id);
        }
        queue::Place::Ranked => rank(queue, packet, now, rate_bps, node)?,
    }
    Ok(())
}

/// The choice of a round-robin discipline without a PFC monitor: every waiting packet.
#[inline(always)]
fn unpaused_packets(
    store: &PacketStore<ResidentPacket>,
    queue: &crate::SwitchQueueState,
) -> Result<pfc::order::Eligible, ExecutionError> {
    pfc::order::candidates(
        &queue.queue,
        None::<&[BTreeSet<NodeId>; 8]>,
        |id| resident_packet(store, id),
        |_, _| Ok(0),
    )
}

/// The packets that wait in a queue, in queue order.
fn waiting_packets(
    store: &PacketStore<ResidentPacket>,
    queue: &crate::SwitchQueueState,
) -> Result<Vec<PacketDescriptor>, ExecutionError> {
    let (left, right) = queue.queue.as_slices();
    let mut packets = Vec::new();
    let mut missing = None;
    let mut i = 0;
    while i < left.len() + right.len() {
        let id = pfc::at(left, right, i);
        match store.get(&id) {
            Some(packet) => packets.push(packet.descriptor),
            None => {
                missing = Some(id);
                break;
            }
        }
        i += 1;
    }
    match missing {
        Some(id) => Err(ExecutionError::UnknownPacket(id)),
        None => Ok(packets),
    }
}

impl ChildEmission {
    pub(super) fn emit(
        self,
        origin: NodeId,
        cursor: &mut u64,
        parent: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let origin_seq = *cursor;
        *cursor = origin_seq
            .checked_add(1)
            .ok_or(ExecutionError::OriginSequenceOverflow(origin))?;
        TransitionState::insert_child(
            parent,
            Event {
                key: EventKey {
                    time_ns: self.time_ns,
                    phase: event_phase(self.kind),
                    origin_node: origin,
                    origin_seq,
                },
                target: self.target,
                kind: self.kind,
                payload: self.payload,
            },
            children,
        )
    }
}
