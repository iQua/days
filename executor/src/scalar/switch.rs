//! Switch egress event handlers shared by Scalar and CPU.

use super::pfc::egress;
use super::*;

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
            let queue_has_pfc = match &queue.pfc {
                None => false,
                Some(control) if control.credit_in::<HPCC>().is_some() => {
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
                }
                Some(control) => control.pfc_in::<HPCC>().is_some(),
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
                None => self.packet_incoming_link_mode::<SPRAY>(packet, node.id)?,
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
            let (sets, ingresses) = match queue.pfc.as_mut().and_then(|c| c.pfc_in_mut::<HPCC>()) {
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
        #[cfg(debug_assertions)]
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
        let incoming_link = self.packet_incoming_link_mode::<SPRAY>(packet, node.id)?;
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
            let Some(control) = queue.pfc.as_mut().and_then(|c| c.as_credit_mut()) else {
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
        #[cfg(debug_assertions)]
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
    /// This is the packet the eligible-packet plan's position zero names. With no class paused it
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
        // A delayed imported wakeup may fire after delivery and ACK.
        let wakeup = self.packets.get(&event.payload);
        let hop = wakeup
            .map(|packet| self.packet_hop_at_mode::<SPRAY>(packet.descriptor, node.id))
            .transpose()?;
        let egress_link = match &hop {
            Some(hop) => hop.egress.map(|link| link.id),
            None => crate::validate::event_egress(self.image, &event),
        };
        let Some(egress_link) = egress_link else {
            return Err(ExecutionError::MissingSwitchQueue {
                node: node.id,
                egress_link: None,
            });
        };

        let (state_slot, state) = self.switch_slot_and_state(node)?;
        let mut probed_entries = None;
        let (queue_slot, plan) = {
            let (queue_slot, queue) = state
                .queues
                .iter()
                .enumerate()
                .find(|(_, queue)| queue.egress_link == Some(egress_link))
                .ok_or(ExecutionError::MissingSwitchQueue {
                    node: node.id,
                    egress_link: Some(egress_link),
                })?;
            // A resume or a priority change can select a different packet.
            let selected = |payload| match wakeup {
                Some(packet) if payload == event.payload => Ok(packet.descriptor),
                _ => self.packet(payload),
            };
            let control = queue.pfc.as_ref();
            let pfc_state = control.and_then(|c| c.pfc_in::<HPCC>());
            let plan = if queue_serves_head::<HPCC>(queue) {
                SwitchServicePlan::Head(queue.queue.front().copied().map(selected).transpose()?)
            } else if let Some(pfc) = pfc_state.filter(|_| scheduler_serves_head(&queue.scheduler))
            {
                // The discipline serves position zero of the eligible packets: the first queued
                // packet whose class is not paused. Only that packet is read.
                let (first, reads) =
                    self.pfc_first_eligible(node, state_slot, queue_slot, queue, pfc)?;
                let selection = pfc::order::selected(first, selected, |packet| {
                    if let Some(hop) = &hop {
                        if packet.id == event.payload && hop.incoming.is_some() {
                            return Ok((hop.flow, hop.incoming));
                        }
                    }
                    let flow = self.flow(packet.flow)?;
                    let incoming = if SPRAY {
                        self.packet_incoming_link_mode::<true>(packet, node.id)?
                    } else {
                        self.packet_incoming_link_at(flow, packet.kind, node.id)?
                    };
                    Ok((flow, incoming))
                })?;
                probed_entries = Some((
                    reads + usize::from(selection.is_some()),
                    selection.map(|selection| selection.position),
                ));
                SwitchServicePlan::PfcFirst(selection)
            } else if control.is_some_and(|c| c.credit_in::<HPCC>().is_some()) {
                return self.switch_credit_tx_ready::<HPCC, SPRAY>(
                    node,
                    event,
                    children,
                    hpcc_outbound,
                );
            } else {
                if pfc_state.is_some() {
                    probed_entries = Some((queue.queue.len(), None));
                }
                if SPRAY {
                    SwitchServicePlan::Eligible(pfc::order::candidates_by_packet(
                        &queue.queue,
                        pfc_state.map(|s| &s.paused_by_controller),
                        |id| self.packet(id),
                        |flow| self.flow(flow),
                        |pkt| self.packet_incoming_link_mode::<true>(pkt, node.id),
                    )?)
                } else {
                    SwitchServicePlan::Eligible(pfc::order::candidates(
                        &queue.queue,
                        pfc_state.map(|s| &s.paused_by_controller),
                        |id| self.packet(id),
                        |flow| self.flow(flow),
                        |flow, kind| self.packet_incoming_link_at(flow, kind, node.id),
                    )?)
                }
            };
            (queue_slot, plan)
        };
        if let Some((entries, served)) = probed_entries {
            self.pfc_service_probe.note_decision(entries, served);
        }
        let (payload, selected_packet, pfc_plan, pfc_transition, scheduler_transition) = {
            // The plan above checked the slot. Borrow packets separately so DRR
            // can distinguish a drained class from one with only paused waiters.
            let state = &mut self.switch_states[state_slot];
            let queue = &mut state.queues[queue_slot];
            egress::claim(
                event,
                egress_link,
                queue.in_service,
                &mut queue.tx_ready_pending,
            )?;
            let queue_id = queue_slot as u64;
            let bytes = &mut self.switch_queue_bytes[state_slot][queue_slot];
            // Both PFC plans build this view in the service hot path.
            let buffer = {
                let monitor = (&mut queue.pfc, &mut self.switch_pfc_orders);
                #[inline(always)]
                move |bytes| {
                    let (control, orders) = monitor;
                    let ingresses = match control.as_mut().and_then(|c| c.pfc_in_mut::<HPCC>()) {
                        Some(pfc) => pfc.ingresses.as_mut_slice(),
                        None => &mut [][..],
                    };
                    egress::Buffer {
                        ingresses,
                        order: PfcClassOrders::entry_mut(orders, state_slot, queue_slot),
                        bytes,
                    }
                }
            };
            match &plan {
                SwitchServicePlan::Head(head) => {
                    // Position zero of a queue whose every packet is eligible. The selection,
                    // the removal and the state updates here are exactly what the
                    // eligible-packet path computes; no PFC monitor and no round-robin
                    // discipline is present, so both transition records are `None`.
                    let Some(packet) = *head else {
                        return Ok(());
                    };
                    let scheduler = &queue.scheduler;
                    let payload = queue::head(
                        node.id,
                        &mut queue.queue,
                        &mut queue.in_service,
                        bytes,
                        packet.size_bytes,
                        #[inline(always)]
                        |payload| {
                            if let SchedulerKind::WeightedFairQueue(wfq) = scheduler {
                                wfq::selected(&wfq.packet_finish_times, payload, node.id)?;
                            }
                            Ok(())
                        },
                    )?;
                    (payload, packet, None, None, None)
                }
                SwitchServicePlan::PfcFirst(selection) => {
                    // What the eligible-packet path computes for a head-serving discipline:
                    // `scheduler_select_position` answers position zero of the eligible packets
                    // without touching the scheduler, and the scheduler record is `None`.
                    let Some(selection) = *selection else {
                        return Ok(());
                    };
                    let (payload, (plan, transition)) = egress::start(
                        event,
                        queue_id,
                        selection,
                        buffer(bytes),
                        &mut queue.queue,
                        &mut queue.in_service,
                        #[inline(always)]
                        |_, payload| {
                            if let SchedulerKind::WeightedFairQueue(wfq) = &queue.scheduler {
                                wfq::selected(&wfq.packet_finish_times, payload, node.id)?;
                            }
                            Ok(())
                        },
                    )?;
                    (payload, selection.packet, plan, transition, None)
                }
                SwitchServicePlan::Eligible(eligible) => {
                    let Some(service) = round_robin::serve(
                        event,
                        queue_id,
                        &mut queue.scheduler,
                        eligible,
                        buffer(bytes),
                        &mut queue.queue,
                        &mut queue.in_service,
                        |id| self.packets.get(&id).map(|packet| packet.descriptor.flow),
                        self.observation_mode == ObservationMode::Full,
                    )?
                    else {
                        return Ok(());
                    };
                    let (plan, transition) = service.update;
                    (
                        service.payload,
                        service.packet,
                        plan,
                        transition,
                        service.row,
                    )
                }
            }
        };

        #[cfg(debug_assertions)]
        self.debug_assert_switch_queue_aux(node, state_slot, queue_slot);

        if egress::record(self, pfc_transition) {
            self.mechanism_transitions.extend(scheduler_transition);
            self.observe_service_start(node, queue_slot, event.key, &selected_packet)?;
        }

        let link = match hop.as_ref().and_then(|hop| hop.egress) {
            Some(link) => link,
            None => self.link(egress_link)?,
        };
        if link.source != node.id {
            return Err(ExecutionError::LinkSourceMismatch {
                link: link.id,
                expected_source: node.id,
                actual_source: link.source,
            });
        }
        self.start_transmission(node.id, payload)?;
        let arrival_time_ns =
            link.arrival_time_ns(event.key.time_ns, selected_packet.size_bytes)?;
        let departure_time_ns = arrival_time_ns
            .checked_sub(link.propagation_ns)
            .ok_or(ExecutionError::Time(TimeError::ArrivalOverflow))?;

        // This lookup reads only the immutable route. Consume its result
        // after committing the control and completion children.
        let target = match &hop {
            Some(hop) if payload == event.payload => {
                self.route_target(hop.flow, selected_packet.kind, hop.next)
            }
            _ => self.packet_remote_target_for_mode::<SPRAY>(selected_packet, link.id),
        };
        if HPCC
            && self.switch_states[state_slot].queues[queue_slot]
                .int_state()
                .is_some()
        {
            if let Ok(target_id) = target {
                self.switch_hpcc_dequeue(
                    node.id,
                    state_slot,
                    queue_slot,
                    target_id,
                    selected_packet,
                    egress_link,
                    event.key.time_ns,
                    hpcc_outbound,
                )?;
            }
        }
        self.publish_switch_children(
            state_slot,
            event,
            pfc_plan,
            egress::Suffix::Service {
                payload,
                departure: departure_time_ns,
                delivery: arrival_time_ns,
                target,
            },
            children,
        )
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
            None | Some(crate::SwitchLinkControl::Int(_)) => (queue.queue.front().copied(), 0),
            Some(crate::SwitchLinkControl::Pfc(pfc)) => {
                let (first, reads) =
                    self.pfc_first_eligible(node, state_slot, queue_slot, queue, pfc)?;
                (first.map(|(_, payload)| payload), reads)
            }
            Some(crate::SwitchLinkControl::PfcInt(both)) => {
                let (first, reads) =
                    self.pfc_first_eligible(node, state_slot, queue_slot, queue, &both.pfc)?;
                (first.map(|(_, payload)| payload), reads)
            }
            Some(crate::SwitchLinkControl::Credit(credit)) => {
                (self.switch_credit_next_eligible(node, queue, credit)?, 0)
            }
            Some(crate::SwitchLinkControl::CreditInt(both)) => (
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
        children: &mut Vec<Event>,
        hpcc_outbound: Option<&mut Vec<hpcc::OutboundHpccInt>>,
    ) -> Result<(), ExecutionError> {
        let egress_link = self
            .packet_egress_link(self.packet(event.payload)?, node.id)?
            .ok_or(ExecutionError::MissingSwitchQueue {
                node: node.id,
                egress_link: None,
            })?;
        let state_slot = self.local_state_slot(node)?;
        let queue_slot = self
            .switch_state(node)?
            .queues
            .iter()
            .position(|queue| queue.egress_link == Some(egress_link))
            .ok_or(ExecutionError::MissingSwitchQueue {
                node: node.id,
                egress_link: Some(egress_link),
            })?;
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
                let payload = queue.queue[0];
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
                let packets = queue
                    .queue
                    .iter()
                    .map(|payload| self.packet(*payload))
                    .collect::<Result<Vec<_>, _>>()?;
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
            let Some(control) = queue.pfc.as_mut().and_then(|c| c.as_credit_mut()) else {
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

        #[cfg(debug_assertions)]
        self.debug_assert_switch_queue_aux(node, state_slot, queue_slot);

        if self.observation_mode == ObservationMode::Full {
            self.mechanism_transitions.extend(scheduler_transition);
            self.observe_service_start(node, queue_slot, event.key, &selected_packet)?;
        }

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
            link.arrival_time_ns(event.key.time_ns, selected_packet.size_bytes)?;
        let departure_time_ns = arrival_time_ns
            .checked_sub(link.propagation_ns)
            .ok_or(ExecutionError::Time(TimeError::ArrivalOverflow))?;

        let target = self.packet_remote_target_for_mode::<SPRAY>(selected_packet, link.id);
        if HPCC
            && self.switch_states[state_slot].queues[queue_slot]
                .int_state()
                .is_some()
        {
            if let Ok(target_id) = target {
                self.switch_hpcc_dequeue(
                    node.id,
                    state_slot,
                    queue_slot,
                    target_id,
                    selected_packet,
                    egress_link,
                    event.key.time_ns,
                    hpcc_outbound,
                )?;
            }
        }
        self.emit_credit_return(
            state_slot,
            event,
            return_plan,
            egress::Suffix::Service {
                payload,
                departure: departure_time_ns,
                delivery: arrival_time_ns,
                target,
            },
            children,
        )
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
            && self
                .flow(packet.flow)?
                .route
                .get(1)
                .copied()
                .is_some_and(|first| Some(first) == egress_link);
        if let Some(int) = self.switch_states[state_slot].queues[queue_slot].int_state_mut() {
            hpcc::switch_int_drop(int, packet, is_first_switch_hop)?;
        }
        Ok(())
    }

    /// Charge switch egress `tx_bytes`, stamp departing `HpccData` packets, and transfer any
    /// live INT prefix to `target`.
    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn switch_hpcc_dequeue(
        &mut self,
        node: NodeId,
        state_slot: usize,
        queue_slot: usize,
        target: NodeId,
        packet: PacketDescriptor,
        egress_link: LinkId,
        now_ns: u64,
        hpcc_outbound: Option<&mut Vec<hpcc::OutboundHpccInt>>,
    ) -> Result<(), ExecutionError> {
        let is_first_switch_hop = matches!(packet.kind, PacketKind::HpccData(_))
            && self.flow(packet.flow)?.route.get(1).copied() == Some(egress_link);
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
    if let Some(id) = missing {
        return Err(ExecutionError::UnknownPacket(id));
    }
    let mut candidate = queue.scheduler.clone();
    match scheduler_select_position(&mut candidate, &packets, node)? {
        Some((position, _)) => Ok(Some(packets[position])),
        None => Ok(None),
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
