//! Switch egress event handlers shared by Scalar and CPU.

use super::pfc::egress;
use super::*;
use crate::SwitchLinkControl;

#[cfg(test)]
mod tests;

impl TransitionState<'_> {
    pub(super) fn switch_remote_arrival<const HPCC: bool, const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
        #[cfg(feature = "viz")] tap: &mut impl crate::viz::Drain,
    ) -> Result<(), ExecutionError> {
        let packet = self.packet(event.payload)?;
        match packet.kind {
            PacketKind::Pfc(header) => {
                #[cfg(feature = "viz")]
                tap.pfc_received();
                return self.switch_pfc_remote_arrival(node, event, header, children);
            }
            PacketKind::CreditReturn(header) => {
                return self.switch_credit_return_arrival(node, event, header, children);
            }
            _ => {}
        }
        let hop = self.packet_hop_at_mode::<SPRAY>(packet, node.id)?;
        let egress_link = hop.egress.map(|link| link.id);
        let rate_bps = hop.egress.map(|link| link.rate_bps);
        let (state_slot, state) = self.switch_slot_and_state(node)?;
        let (queue_id, queue_slot, queue_bytes, queue_has_pfc, sp_position) = {
            let (queue_slot, queue) = state
                .queues
                .iter()
                .enumerate()
                .find(|(_, queue)| queue.egress_link == egress_link)
                .ok_or(ExecutionError::MissingSwitchQueue {
                    node: node.id,
                    egress_link,
                })?;
            let sp_position = self.switch_sp_insertion_position(node, queue, packet.flow)?;
            let queue_bytes = self.switch_queue_bytes[state_slot][queue_slot];
            let queue_has_pfc = if crate::SwitchLinkControl::credit_in::<HPCC>(&queue.pfc).is_some()
            {
                let marked = self.switch_credit_remote_arrival::<HPCC, SPRAY>(
                    node,
                    event,
                    queue_slot,
                    sp_position,
                    rate_bps,
                    children,
                )?;
                #[cfg(feature = "viz")]
                if marked {
                    tap.mark();
                }
                let _ = marked;
                return Ok(());
            } else {
                crate::SwitchLinkControl::pfc_in::<HPCC>(&queue.pfc).is_some()
            };
            (
                u64::try_from(queue_slot).unwrap_or(u64::MAX),
                queue_slot,
                queue_bytes,
                queue_has_pfc,
                sp_position,
            )
        };
        let incoming_link = if queue_has_pfc {
            // An unchecked route can start at the switch.
            match hop.incoming {
                Some(link) => Some(link),
                None => self.packet_ingress::<SPRAY>(hop.flow, packet, node.id, None)?,
            }
        } else {
            None
        };
        let ecn_seed = self.image.seed;
        let (admission, aqm_transition) = {
            // We resolved this exact queue while reading its byte count.
            let state = &mut self.switch_states[state_slot];
            state.arrived_packets = state
                .arrived_packets
                .checked_add(1)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;

            let queue = &mut state.queues[queue_slot];
            let place = match &queue.scheduler {
                SchedulerKind::Fifo
                | SchedulerKind::DeficitRoundRobin(_)
                | SchedulerKind::WeightedRoundRobin(_) => queue::Place::Tail,
                SchedulerKind::StaticPriority { .. } => queue::Place::At(
                    sp_position.ok_or(ExecutionError::InvalidSchedulerState(node.id))?,
                ),
                SchedulerKind::WeightedFairQueue(_) => queue::Place::Ranked,
            };
            let (sets, ingresses) =
                match crate::SwitchLinkControl::pfc_in_mut::<HPCC>(&mut queue.pfc) {
                    Some(pfc) => (
                        Some(&pfc.paused_by_controller),
                        pfc.ingresses.as_mut_slice(),
                    ),
                    None => (None, &mut [][..]),
                };
            let order = if queue_has_pfc {
                PfcClassOrders::entry_mut(&mut self.switch_pfc_orders, state_slot, queue_slot)
            } else {
                None
            };
            let admission = queue::arrive(
                event,
                queue_id,
                packet,
                hop.flow,
                incoming_link,
                &queue.drop_mark,
                queue.queue_capacity_packets,
                ecn_seed,
                egress::Buffer {
                    ingresses,
                    order,
                    bytes: &mut self.switch_queue_bytes[state_slot][queue_slot],
                },
                egress::PortState {
                    sets,
                    link: queue.egress_link,
                    busy: queue.in_service,
                },
                &mut queue.tx_ready_pending,
                &mut state.dropped_packets,
                &mut queue.queue,
                place,
            )?;
            if admission.kept {
                if let SchedulerKind::WeightedFairQueue(wfq) = &mut queue.scheduler {
                    let rate_bps =
                        rate_bps.ok_or(ExecutionError::InvalidSchedulerState(node.id))?;
                    wfq::enqueue::<wfq::Exact>(
                        wfq,
                        &mut queue.queue,
                        packet,
                        event.key.time_ns,
                        rate_bps,
                        node.id,
                    )?;
                }
            }
            let aqm_transition = match (&queue.drop_mark, admission.choice) {
                (crate::DropMarkPolicy::EcnRamp(policy), Some(action)) => Some((*policy, action)),
                _ => None,
            };
            (admission, aqm_transition)
        };
        if admission.kept {
            self.debug_assert_switch_queue_aux(node, state_slot, queue_slot);
        }
        #[cfg(feature = "viz")]
        if admission.mark {
            tap.mark();
        }
        let (pfc_plan, pfc_transition) = admission.update;
        if egress::record(self, pfc_transition) {
            if let Some((policy, action)) = aqm_transition {
                self.aqm_transitions.push(queue::aqm_record(
                    event,
                    queue_id,
                    queue_bytes,
                    packet,
                    policy,
                    action,
                ));
            }
        }

        record::decided(self, node.id, event, packet, admission.kept, admission.mark)?;
        if !admission.kept {
            if HPCC
                && self.switch_states[state_slot].queues[queue_slot]
                    .int_state()
                    .is_some()
            {
                self.switch_hpcc_drop(state_slot, queue_slot, packet, egress_link)?;
            }
            self.mark_terminal_mode::<SPRAY>(event.payload)?;
        }

        self.publish_switch_children(
            state_slot,
            event,
            pfc_plan,
            egress::Suffix::Wake(admission.token),
            children,
        )
    }

    /// Keep the PFC handler out of line. Inlining it into `dispatch` increases the instruction
    /// count even for open-loop traffic without PFC.
    #[inline(never)]
    fn switch_pfc_remote_arrival(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        header: crate::PfcHeader,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let (state_slot, _) = self.switch_slot_and_state(node)?;
        pfc::reception::switch(self, state_slot, node, event, header, children)
    }

    /// Credit arrival continues with the queue and insertion position already resolved.
    #[cold]
    #[inline(never)]
    fn switch_credit_remote_arrival<const HPCC: bool, const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        queue_slot: usize,
        sp_position: Option<usize>,
        rate_bps: Option<u64>,
        children: &mut Vec<Event>,
    ) -> Result<bool, ExecutionError> {
        let packet = self.packet(event.payload)?;
        let state_slot = self.local_state_slot(node)?;
        let queue_id = u64::try_from(queue_slot).unwrap_or(u64::MAX);
        let queue_bytes = self.switch_queue_bytes[state_slot][queue_slot];
        let egress_link = self.switch_states[state_slot].queues[queue_slot].egress_link;
        let flow = self.flow(packet.flow)?;
        let incoming_link = self.packet_ingress::<SPRAY>(flow, packet, node.id, egress_link)?;
        let ecn_seed = self.image.seed;
        let (admission, aqm_transition) = {
            let state = &mut self.switch_states[state_slot];
            state.arrived_packets = state
                .arrived_packets
                .checked_add(1)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
            let queue = &mut state.queues[queue_slot];
            let queue_len = u64::try_from(queue.queue.len()).unwrap_or(u64::MAX);
            let action = queue::decide(
                &queue.drop_mark,
                queue.queue_capacity_packets,
                queue_len,
                queue_bytes,
                packet,
                ecn_seed,
                event,
                queue_id,
            )?;
            let aqm_transition = match &queue.drop_mark {
                crate::DropMarkPolicy::EcnRamp(policy) => Some((*policy, action)),
                crate::DropMarkPolicy::TailDrop => None,
            };
            let Some(control) = crate::SwitchLinkControl::credit_in_mut::<HPCC>(&mut queue.pfc)
            else {
                return Err(ExecutionError::InvalidSchedulerState(node.id));
            };
            let admission = credit::arrive(
                event,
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
                &mut || {
                    match &mut queue.scheduler {
                        SchedulerKind::Fifo
                        | SchedulerKind::DeficitRoundRobin(_)
                        | SchedulerKind::WeightedRoundRobin(_) => {
                            queue.queue.push_back(event.payload)
                        }
                        SchedulerKind::StaticPriority { .. } => {
                            queue.queue.insert(
                                sp_position
                                    .ok_or(ExecutionError::InvalidSchedulerState(node.id))?,
                                event.payload,
                            );
                        }
                        SchedulerKind::WeightedFairQueue(wfq) => {
                            let rate =
                                rate_bps.ok_or(ExecutionError::InvalidSchedulerState(node.id))?;
                            wfq::enqueue::<wfq::Exact>(
                                wfq,
                                &mut queue.queue,
                                packet,
                                event.key.time_ns,
                                rate,
                                node.id,
                            )?;
                        }
                    }
                    Ok(queue.queue.len() == 1)
                },
            )?;
            (admission, aqm_transition)
        };
        if admission.kept {
            self.debug_assert_switch_queue_aux(node, state_slot, queue_slot);
        }
        if self.observation_mode == ObservationMode::Full {
            if let Some((policy, action)) = aqm_transition {
                self.aqm_transitions.push(queue::aqm_record(
                    event,
                    queue_id,
                    queue_bytes,
                    packet,
                    policy,
                    action,
                ));
            }
        }
        record::decided(self, node.id, event, packet, admission.kept, admission.mark)?;
        if !admission.kept {
            if HPCC
                && self.switch_states[state_slot].queues[queue_slot]
                    .int_state()
                    .is_some()
            {
                let egress_link = self.switch_states[state_slot].queues[queue_slot].egress_link;
                self.switch_hpcc_drop(state_slot, queue_slot, packet, egress_link)?;
            }
            self.mark_terminal_mode::<SPRAY>(event.payload)?;
        }
        match admission.wake {
            credit::Wake::None => {}
            credit::Wake::Direct => egress::Suffix::Wake(Some(event.payload)).emit(
                event,
                &mut self.switch_states[state_slot].next_origin_seq,
                children,
            )?,
            credit::Wake::Select => {
                self.switch_credit_claim_and_emit(node, event, queue_slot, children)?;
            }
        }
        Ok(admission.mark)
    }

    /// Hop-by-hop credit return arriving at a switch egress LP. Kept out of line so
    /// non-credit runs keep `dispatch` and `switch_remote_arrival` unchanged.
    #[cold]
    #[inline(never)]
    fn switch_credit_return_arrival(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        header: crate::CreditReturnHeader,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        if header.credits == 0 {
            return Err(ExecutionError::InvalidSchedulerState(node.id));
        }
        let (queue_slot, may_schedule) = {
            let state = self.switch_state_mut(node)?;
            let (queue_id, queue) = state
                .queues
                .iter_mut()
                .enumerate()
                .find(|(_, queue)| queue.egress_link == Some(header.controlled_link))
                .ok_or(ExecutionError::MissingSwitchQueue {
                    node: node.id,
                    egress_link: Some(header.controlled_link),
                })?;
            let link = queue
                .egress_link
                .ok_or(ExecutionError::InvalidSchedulerState(node.id))?;
            let egress = queue
                .credit_state_mut()
                .and_then(|credit| credit.egress.as_mut())
                .ok_or(ExecutionError::InvalidSchedulerState(node.id))?;
            credit::refund(node.id, link, egress, header)?;
            (
                queue_id,
                queue.in_service.is_none() && !queue.tx_ready_pending && !queue.queue.is_empty(),
            )
        };
        self.mark_terminal(event.payload)?;
        if may_schedule {
            self.switch_credit_claim_and_emit(node, event, queue_slot, children)?;
        }
        Ok(())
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

    /// Claims a `TxReady` on a credit-controlled switch queue when it has an eligible packet and
    /// emits it. Kept cold and out of line so non-credit `switch_remote_arrival` pays nothing.
    #[cold]
    #[inline(never)]
    fn switch_credit_claim_and_emit(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        queue_slot: usize,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let payload = {
            let queue = &self.switch_state(node)?.queues[queue_slot];
            let credit = queue
                .credit_state()
                .ok_or(ExecutionError::InvalidSchedulerState(node.id))?;
            self.switch_credit_next_eligible(node, queue, credit)?
        };
        let state = self.switch_state_mut(node)?;
        let queue = &mut state.queues[queue_slot];
        let claimed = credit::claim(payload, queue.in_service, &mut queue.tx_ready_pending);
        egress::Suffix::Wake(claimed).emit(event, &mut state.next_origin_seq, children)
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
        event: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        if image_has_hpcc(self.image) {
            self.switch_tx_ready_with::<true, SPRAY>(node, event, children, None)
        } else {
            self.switch_tx_ready_with::<false, SPRAY>(node, event, children, None)
        }
    }

    pub(super) fn switch_tx_ready_with<const HPCC: bool, const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
        hpcc_outbound: Option<&mut Vec<hpcc::OutboundHpccInt>>,
    ) -> Result<(), ExecutionError> {
        // The wakeup names the port, not the packet to serve: a resume or a priority change can
        // select a different one.
        let (state_slot, queue_slot) = self.switch_port(node, event.payload)?;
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
            return self.switch_credit_tx_ready::<HPCC, SPRAY>(
                node,
                event,
                port,
                children,
                hpcc_outbound,
            );
        }
        let Some(ServedPacket {
            packet,
            target,
            update: (pfc_plan, pfc_transition),
            row,
        }) = self.serve::<HPCC, SPRAY>(node, event, port)?
        else {
            return Ok(());
        };
        self.debug_assert_switch_queue_aux(node, state_slot, queue_slot);
        self.observe_service(node, event, queue_slot, &packet, pfc_transition, row)?;
        let suffix = self.launch::<HPCC>(node, event, port, packet, target, hpcc_outbound)?;
        self.publish_switch_children(state_slot, event, pfc_plan, suffix, children)
    }

    /// Moves the packet that the port may serve now, if there is one, from the queue to the wire.
    #[inline(always)]
    fn serve<const HPCC: bool, const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        port: SwitchPort,
    ) -> Result<Option<ServedPacket>, ExecutionError> {
        let queue = &self.switch_states[port.state_slot].queues[port.queue_slot];
        if !scheduler_serves_head(&queue.scheduler) {
            self.serve_round_robin::<HPCC, SPRAY>(node, event, port)
        } else if SwitchLinkControl::pfc_in::<HPCC>(&queue.pfc).is_some() {
            self.serve_first::<HPCC, SPRAY>(node, event, port)
        } else {
            self.serve_head::<SPRAY>(event, port)
        }
    }

    /// Records a service: the PFC threshold it crossed, the round-robin choice, and the packet with
    /// its completion time.
    #[inline(always)]
    fn observe_service(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        queue_slot: usize,
        packet: &PacketDescriptor,
        pfc_transition: Option<crate::PfcThresholdTransitionRecord>,
        row: Option<crate::MechanismTransitionRecord>,
    ) -> Result<(), ExecutionError> {
        if egress::record(self, pfc_transition) {
            if let Some(row) = row {
                self.mechanism_transitions.push(row);
            }
            self.observe_service_start(node, queue_slot, event.key, packet)?;
        }
        Ok(())
    }

    /// The completion of the packet on the wire and its arrival at `target`, by the port's rate and
    /// delay. Under HPCC the packet takes the port's telemetry with it.
    #[inline(always)]
    fn launch<const HPCC: bool>(
        &mut self,
        node: NodeDescriptor,
        event: Event,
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
        let delivery = link.arrival_time_ns(event.key.time_ns, packet.size_bytes)?;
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
                    event.key.time_ns,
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
        event: Event,
        port: SwitchPort,
    ) -> Result<Option<ServedPacket>, ExecutionError> {
        let queue = &mut self.switch_states[port.state_slot].queues[port.queue_slot];
        egress::claim(
            event,
            port.egress_link,
            queue.in_service,
            &mut queue.tx_ready_pending,
        )?;
        let Some(head) = pfc::host::Queue::head(&queue.queue) else {
            return Ok(None);
        };
        let packet = residency::start(&mut self.packets, event.target, head)?;
        let scheduler = &queue.scheduler;
        queue::head(
            event.target,
            &mut queue.queue,
            &mut queue.in_service,
            &mut self.switch_queue_bytes[port.state_slot][port.queue_slot],
            packet.size_bytes,
            #[inline(always)]
            |payload| wfq_selected(scheduler, payload, event.target),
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
        event: Event,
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
            event,
            port.egress_link,
            queue.in_service,
            &mut queue.tx_ready_pending,
        )?;
        let Some((position, payload)) = first else {
            return Ok(None);
        };
        let packet = residency::start(&mut self.packets, event.target, payload)?;
        let step = self.packet_step::<SPRAY>(packet, port.egress_link)?;
        let queue = &mut self.switch_states[port.state_slot].queues[port.queue_slot];
        let Some(pfc) = SwitchLinkControl::pfc_in_mut::<HPCC>(&mut queue.pfc) else {
            return Err(ExecutionError::InvalidSchedulerState(node.id));
        };
        let scheduler = &queue.scheduler;
        let (_, update) = egress::start(
            event,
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
            |_, payload| wfq_selected(scheduler, payload, event.target),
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
        event: Event,
        port: SwitchPort,
    ) -> Result<Option<ServedPacket>, ExecutionError> {
        let eligible = self.eligible_packets::<HPCC>(port)?;
        let full = self.observation_mode == ObservationMode::Full;
        let queue = &mut self.switch_states[port.state_slot].queues[port.queue_slot];
        egress::claim(
            event,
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
            event,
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
        self.start_transmission(event.target, service.payload)?;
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
            None => pfc::order::candidates(
                &queue.queue,
                None::<&[BTreeSet<NodeId>; 8]>,
                |id| resident_packet(&self.packets, id),
                |_, _| Ok(0),
            ),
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
        let packets = &mut self.packets;
        egress::publish(
            parent,
            plan,
            suffix,
            &self.image.channels,
            u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX),
            &mut self.switch_states[state_slot].next_origin_seq,
            &mut |packet, now| residency::enter(packets, packet, Some(now)),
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
        event: Event,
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
            mut candidate_scheduler,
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
            if queue.queue.is_empty() {
                self.switch_states[state_slot].queues[queue_slot].tx_ready_pending = false;
                return Ok(());
            }
            if scheduler_serves_head(&queue.scheduler) {
                let Some(payload) = pfc::host::Queue::head(&queue.queue) else {
                    return Err(ExecutionError::InvalidSchedulerState(node.id));
                };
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
                control.egress.as_mut(),
                &mut control.ingresses,
                &mut queue.queue,
                &mut queue.in_service,
                &mut self.switch_queue_bytes[state_slot][queue_slot],
                &mut |waiting, payload| {
                    if let Some(updated) = candidate_scheduler.take() {
                        queue.scheduler = updated;
                    }
                    round_robin::drain(&mut queue.scheduler, waiting, |id| {
                        self.packets.get(&id).map(|packet| packet.descriptor.flow)
                    });
                    if let SchedulerKind::WeightedFairQueue(wfq) = &mut queue.scheduler {
                        wfq::selected(&wfq.packet_finish_times, payload, node.id)?;
                    }
                    Ok(())
                },
            )?
            else {
                return Ok(());
            };
            let queue_id = u64::try_from(queue_slot).unwrap_or(u64::MAX);
            let scheduler_transition = round_robin::record(
                event,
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
            event,
            queue_slot,
            &selected_packet,
            None,
            scheduler_transition,
        )?;
        let packet = self.start_transmission(node.id, payload)?;
        let target = self.packet_remote_target_for_mode::<SPRAY>(packet, egress_link);
        let suffix = self.launch::<HPCC>(node, event, port, packet, target, hpcc_outbound)?;
        self.emit_credit_return(state_slot, event, return_plan, suffix, children)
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
        let packets = &mut self.packets;
        credit::publish(
            parent,
            plan,
            suffix,
            &self.image.channels,
            u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX),
            &mut self.switch_states[state_slot].next_origin_seq,
            &mut |packet, now| residency::enter(packets, packet, Some(now)),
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
        egress_link: Option<LinkId>,
    ) -> Result<(), ExecutionError> {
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
fn serving_queue(queues: &[crate::SwitchQueueState], payload: PayloadId) -> usize {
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
