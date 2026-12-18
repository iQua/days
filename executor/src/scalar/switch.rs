//! Switch egress event handlers shared by Scalar and CPU.

use super::*;

impl TransitionState<'_> {
    pub(super) fn switch_remote_arrival(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
        #[cfg(feature = "viz")] tap: &mut impl crate::viz::Drain,
    ) -> Result<(), ExecutionError> {
        let mut packet = self.packet(event.payload)?;
        let packet_ecn_before = packet.ecn_marked;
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
        let egress_link = self.packet_egress_at(packet, node.id)?;
        let rate_bps = egress_link
            .map(|link| self.link(link).map(|descriptor| descriptor.rate_bps))
            .transpose()?;
        let sp_position = self.switch_sp_insertion_position(node, egress_link, packet.flow)?;
        let state_slot = self.local_state_slot(node)?;
        let (queue_id, queue_slot, queue_bytes, queue_has_pfc) = {
            let state = self.switch_state(node)?;
            let (queue_slot, queue) = state
                .queues
                .iter()
                .enumerate()
                .find(|(_, queue)| queue.egress_link == egress_link)
                .ok_or(ExecutionError::MissingSwitchQueue {
                    node: node.id,
                    egress_link,
                })?;
            let queue_bytes = self.switch_queue_bytes[state_slot][queue_slot];
            let queue_has_pfc = match &queue.pfc {
                None => false,
                Some(crate::SwitchLinkControl::Pfc(_)) => true,
                Some(crate::SwitchLinkControl::Credit(_)) => {
                    let marked = self.switch_credit_remote_arrival(node, event, children)?;
                    #[cfg(feature = "viz")]
                    if marked {
                        tap.mark();
                    }
                    let _ = marked;
                    return Ok(());
                }
            };
            (
                u64::try_from(queue_slot).unwrap_or(u64::MAX),
                queue_slot,
                queue_bytes,
                queue_has_pfc,
            )
        };
        // Only a PFC monitor needs these. Use the same flow for the packet's
        // data or feedback priority and the incoming hop.
        let (priority, incoming_link) = if queue_has_pfc {
            let flow = self.flow(packet.flow)?;
            (
                usize::from(flow.packet_priority(packet.kind)),
                self.packet_incoming_link_at(flow, packet.kind, node.id)?,
            )
        } else {
            (0, None)
        };

        let ecn_seed = self.image.seed;
        let (disposition, schedule_ready, mark_packet, pfc_plan, pfc_transition, aqm_transition) = {
            let state = self.switch_state_mut(node)?;
            state.arrived_packets = state
                .arrived_packets
                .checked_add(1)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;

            let queue = state
                .queues
                .iter_mut()
                .find(|queue| queue.egress_link == egress_link)
                .ok_or(ExecutionError::MissingSwitchQueue {
                    node: node.id,
                    egress_link,
                })?;
            let queue_len = u64::try_from(queue.queue.len()).unwrap_or(u64::MAX);
            let pfc_overflow = queue
                .pfc_state()
                .and_then(|pfc| {
                    pfc.ingresses
                        .iter()
                        .find(|ingress| Some(ingress.controlled_link) == incoming_link)
                })
                .is_some_and(|ingress| {
                    ingress.xoff_threshold_bytes[priority] != 0
                        && ingress.occupancy_bytes[priority]
                            .checked_add(packet.size_bytes)
                            .is_none_or(|depth| depth > ingress.buffer_capacity_bytes[priority])
                });
            let (action, aqm_transition) = if pfc_overflow {
                (QueueAdmissionAction::Drop, None)
            } else {
                match &queue.drop_mark {
                    crate::DropMarkPolicy::TailDrop => (
                        taildrop_action(
                            queue.queue_capacity_packets,
                            queue_len,
                            queue_bytes,
                            packet.size_bytes,
                            node.id,
                        )?,
                        None,
                    ),
                    crate::DropMarkPolicy::EcnRamp(policy) => {
                        let action = ecn_ramp_action(
                            policy,
                            queue_bytes,
                            packet,
                            ecn_seed,
                            node.id,
                            queue_id,
                            event.payload,
                        );
                        (action, Some((*policy, action)))
                    }
                }
            };
            if action == QueueAdmissionAction::Drop {
                state.dropped_packets = state
                    .dropped_packets
                    .checked_add(1)
                    .ok_or(ExecutionError::CounterOverflow(node.id))?;
                (
                    ArrivalDisposition::Dropped,
                    false,
                    false,
                    None,
                    None,
                    aqm_transition,
                )
            } else {
                match &mut queue.scheduler {
                    SchedulerKind::Fifo => queue.queue.push_back(event.payload),
                    SchedulerKind::StaticPriority { .. } => {
                        queue.queue.insert(
                            sp_position.ok_or(ExecutionError::InvalidSchedulerState(node.id))?,
                            event.payload,
                        );
                    }
                    SchedulerKind::WeightedFairQueue(wfq) => {
                        let rate_bps =
                            rate_bps.ok_or(ExecutionError::InvalidSchedulerState(node.id))?;
                        wfq_enqueue(
                            wfq,
                            &mut queue.queue,
                            packet,
                            event.key.time_ns,
                            rate_bps,
                            node.id,
                        )?;
                    }
                    SchedulerKind::DeficitRoundRobin(_) | SchedulerKind::WeightedRoundRobin(_) => {
                        queue.queue.push_back(event.payload);
                    }
                }
                let priority_paused = queue.pfc_state().is_some_and(|pfc| pfc.is_paused(priority));
                let schedule_ready = queue.egress_link.is_some()
                    && queue.in_service.is_none()
                    && !queue.tx_ready_pending
                    && !priority_paused;
                if schedule_ready {
                    queue.tx_ready_pending = true;
                }
                let ingress = queue.pfc_state_mut().and_then(|pfc| {
                    pfc.ingresses
                        .iter_mut()
                        .find(|ingress| Some(ingress.controlled_link) == incoming_link)
                });
                let (pfc_plan, pfc_transition) = if let Some(ingress) = ingress {
                    let xoff = ingress.xoff_threshold_bytes[priority];
                    if xoff == 0 {
                        (None, None)
                    } else {
                        let before_occupancy = ingress.occupancy_bytes[priority];
                        let before_asserted = ingress.pause_asserted[priority];
                        let depth = before_occupancy
                            .checked_add(packet.size_bytes)
                            .ok_or(ExecutionError::CounterOverflow(node.id))?;
                        ingress.occupancy_bytes[priority] = depth;
                        let plan = if depth < xoff || before_asserted {
                            None
                        } else {
                            ingress.pause_asserted[priority] = true;
                            Some(PfcFramePlan {
                                channel_index: ingress.control_channel_index,
                                flow: packet.flow,
                                header: crate::PfcHeader {
                                    controlled_link: ingress.controlled_link,
                                    priority: priority as u8,
                                    pause: true,
                                },
                            })
                        };
                        let transition = crate::MechanismTransitionRecord::PfcThreshold(
                            crate::PfcThresholdTransitionRecord {
                                key: event.key,
                                node: node.id,
                                queue_id,
                                controlled_link: ingress.controlled_link,
                                priority: priority as u8,
                                xon_bytes: ingress.xon_threshold_bytes[priority],
                                xoff_bytes: xoff,
                                buffer_capacity_bytes: ingress.buffer_capacity_bytes[priority],
                                amount_bytes: packet.size_bytes,
                                action: crate::PfcOccupancyAction::Admit,
                                before_occupancy_bytes: before_occupancy,
                                before_asserted,
                                after_occupancy_bytes: depth,
                                after_asserted: ingress.pause_asserted[priority],
                                emitted: plan.map(|_| crate::PfcControlAction::Pause),
                            },
                        );
                        (plan, Some(transition))
                    }
                } else {
                    (None, None)
                };
                (
                    ArrivalDisposition::Admitted,
                    schedule_ready,
                    action == QueueAdmissionAction::Mark,
                    pfc_plan,
                    pfc_transition,
                    aqm_transition,
                )
            }
        };

        if disposition == ArrivalDisposition::Admitted {
            let counter = &mut self.switch_queue_bytes[state_slot][queue_slot];
            *counter = counter
                .checked_add(packet.size_bytes)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
            // Only a FIFO PFC queue keeps an order, and it appended the packet.
            if queue_has_pfc {
                if let Some(order) = self.pfc_order_mut(state_slot, queue_slot) {
                    order.push(priority);
                }
            }
            #[cfg(debug_assertions)]
            self.debug_assert_switch_queue_aux(node, state_slot, queue_slot);
        }
        if mark_packet {
            #[cfg(feature = "viz")]
            tap.mark();
            self.set_packet_marked(event.payload)?;
            packet.ecn_marked = true;
        }
        if self.observation_mode == ObservationMode::Full {
            self.mechanism_transitions.extend(pfc_transition);
            if let Some((policy, action)) = aqm_transition {
                self.aqm_transitions.push(AqmTransitionRecord {
                    key: event.key,
                    node: node.id,
                    queue_id,
                    payload: event.payload,
                    queued_bytes_before: queue_bytes,
                    packet_size_bytes: packet.size_bytes,
                    ecn_before: packet_ecn_before,
                    ecn_after: packet.ecn_marked,
                    policy,
                    action: match action {
                        QueueAdmissionAction::Enqueue => AqmTransitionAction::Enqueue,
                        QueueAdmissionAction::Mark => AqmTransitionAction::Mark,
                        QueueAdmissionAction::Drop => AqmTransitionAction::Drop,
                    },
                });
            }
        }

        self.record_arrival(node.id, packet, event.key, disposition)?;
        if disposition == ArrivalDisposition::Dropped {
            self.mark_terminal(event.payload)?;
        }

        if let Some(plan) = pfc_plan {
            self.emit_pfc_frame(node, event, plan, children)?;
        }

        if schedule_ready {
            self.emit_from_switch(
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
        let state_slot = self.local_state_slot(node)?;
        let state = self.switch_state(node)?;
        let (queue_slot, queue) = state
            .queues
            .iter()
            .enumerate()
            .find(|(_, queue)| queue.egress_link == Some(header.controlled_link))
            .ok_or(ExecutionError::MissingSwitchQueue {
                node: node.id,
                egress_link: Some(header.controlled_link),
            })?;
        let mask = &queue
            .pfc_state()
            .ok_or(ExecutionError::InvalidSchedulerState(node.id))?
            .paused_by_controller;
        let port = pfc::Port {
            queue_id: u64::try_from(queue_slot).unwrap_or(u64::MAX),
            controllers: mask[usize::from(header.priority)].iter().copied().collect(),
            paused: mask.each_ref().map(|set| !set.is_empty()),
            in_service: queue.in_service,
            ready: queue.tx_ready_pending,
            cursor: state.next_origin_seq,
        };
        let step = port.receive(
            event,
            header,
            pfc::Waiting::new(queue, self.pfc_order(state_slot, queue_slot)),
            |payload| self.packet_pfc_class(self.packet(payload)?),
            children,
        )?;

        // Apply the ordered record's single controller edit to persistent storage.
        let state = self.switch_state_mut(node)?;
        state.next_origin_seq = step.cursor;
        let queue = &mut state.queues[queue_slot];
        queue.tx_ready_pending = step.ready;
        let controllers = &mut queue
            .pfc_state_mut()
            .ok_or(ExecutionError::InvalidSchedulerState(node.id))?
            .paused_by_controller[usize::from(step.record.priority)];
        let pause = match step.record.action {
            crate::PfcControlAction::Pause => {
                controllers.insert(step.record.controller);
                true
            }
            crate::PfcControlAction::Resume => {
                controllers.remove(&step.record.controller);
                false
            }
        };
        debug_assert!(controllers.iter().eq(&step.record.after_controllers));
        let reads = if pause {
            self.ensure_pfc_order(state_slot, queue_slot)?
        } else {
            step.reads
        };
        self.pfc_service_probe.note_reads(reads);
        #[cfg(debug_assertions)]
        self.debug_assert_switch_queue_aux(node, state_slot, queue_slot);
        if self.observation_mode == ObservationMode::Full {
            self.mechanism_transitions
                .push(crate::MechanismTransitionRecord::PfcControl(step.record));
        }
        self.mark_terminal(step.terminal)?;
        step.emission
    }

    /// Packet arrival at a credit-controlled switch queue. Kept cold and out of line so
    /// non-credit and PFC `switch_remote_arrival` paths keep exact `main` codegen.
    #[cold]
    #[inline(never)]
    fn switch_credit_remote_arrival(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
    ) -> Result<bool, ExecutionError> {
        let mut packet = self.packet(event.payload)?;
        let packet_ecn_before = packet.ecn_marked;
        let egress_link = self.packet_egress_at(packet, node.id)?;
        let rate_bps = egress_link
            .map(|link| self.link(link).map(|descriptor| descriptor.rate_bps))
            .transpose()?;
        let sp_position = self.switch_sp_insertion_position(node, egress_link, packet.flow)?;
        let state_slot = self.local_state_slot(node)?;
        let queue_slot = self
            .switch_state(node)?
            .queues
            .iter()
            .position(|queue| queue.egress_link == egress_link)
            .ok_or(ExecutionError::MissingSwitchQueue {
                node: node.id,
                egress_link,
            })?;
        let queue_id = u64::try_from(queue_slot).unwrap_or(u64::MAX);
        let queue_bytes = self.switch_queue_bytes[state_slot][queue_slot];
        let incoming_link = self.packet_incoming_link(packet, node.id)?;
        let ecn_seed = self.image.seed;
        let (disposition, ready_direct, check_ready, mark_packet, aqm_transition) = {
            let state = &mut self.switch_states[state_slot];
            state.arrived_packets = state
                .arrived_packets
                .checked_add(1)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
            let queue = &mut state.queues[queue_slot];
            let queue_len = u64::try_from(queue.queue.len()).unwrap_or(u64::MAX);
            let (action, aqm_transition) = match &queue.drop_mark {
                crate::DropMarkPolicy::TailDrop => (
                    taildrop_action(
                        queue.queue_capacity_packets,
                        queue_len,
                        queue_bytes,
                        packet.size_bytes,
                        node.id,
                    )?,
                    None,
                ),
                crate::DropMarkPolicy::EcnRamp(policy) => {
                    let action = ecn_ramp_action(
                        policy,
                        queue_bytes,
                        packet,
                        ecn_seed,
                        node.id,
                        queue_id,
                        event.payload,
                    );
                    (action, Some((*policy, action)))
                }
            };
            if action == QueueAdmissionAction::Drop {
                state.dropped_packets = state
                    .dropped_packets
                    .checked_add(1)
                    .ok_or(ExecutionError::CounterOverflow(node.id))?;
                (
                    ArrivalDisposition::Dropped,
                    false,
                    false,
                    false,
                    aqm_transition,
                )
            } else {
                match &mut queue.scheduler {
                    SchedulerKind::Fifo => queue.queue.push_back(event.payload),
                    SchedulerKind::StaticPriority { .. } => {
                        queue.queue.insert(
                            sp_position.ok_or(ExecutionError::InvalidSchedulerState(node.id))?,
                            event.payload,
                        );
                    }
                    SchedulerKind::WeightedFairQueue(wfq) => {
                        let rate_bps =
                            rate_bps.ok_or(ExecutionError::InvalidSchedulerState(node.id))?;
                        wfq_enqueue(
                            wfq,
                            &mut queue.queue,
                            packet,
                            event.key.time_ns,
                            rate_bps,
                            node.id,
                        )?;
                    }
                    SchedulerKind::DeficitRoundRobin(_) | SchedulerKind::WeightedRoundRobin(_) => {
                        queue.queue.push_back(event.payload);
                    }
                }
                let can_start = queue.egress_link.is_some()
                    && queue.in_service.is_none()
                    && !queue.tx_ready_pending;
                let credit = queue
                    .credit_state_mut()
                    .ok_or(ExecutionError::InvalidSchedulerState(node.id))?;
                if let Some(ingress) = credit
                    .ingresses
                    .iter_mut()
                    .find(|ingress| Some(ingress.controlled_link) == incoming_link)
                {
                    let units = ingress.packet_units(packet.size_bytes);
                    ingress.occupancy_units = ingress
                        .occupancy_units
                        .checked_add(units)
                        .ok_or(ExecutionError::CounterOverflow(node.id))?;
                }
                let (ready_direct, check_ready) = if !can_start {
                    (false, false)
                } else if let Some(egress) = credit.egress {
                    if queue.queue.len() == 1 {
                        (
                            egress.available_credits >= egress.packet_units(packet.size_bytes),
                            false,
                        )
                    } else {
                        (false, true)
                    }
                } else {
                    (true, false)
                };
                if ready_direct {
                    queue.tx_ready_pending = true;
                }
                (
                    ArrivalDisposition::Admitted,
                    ready_direct,
                    check_ready,
                    action == QueueAdmissionAction::Mark,
                    aqm_transition,
                )
            }
        };
        if disposition == ArrivalDisposition::Admitted {
            let counter = &mut self.switch_queue_bytes[state_slot][queue_slot];
            *counter = counter
                .checked_add(packet.size_bytes)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
            #[cfg(debug_assertions)]
            self.debug_assert_switch_queue_aux(node, state_slot, queue_slot);
        }
        if mark_packet {
            self.set_packet_marked(event.payload)?;
            packet.ecn_marked = true;
        }
        if self.observation_mode == ObservationMode::Full {
            if let Some((policy, action)) = aqm_transition {
                self.aqm_transitions.push(AqmTransitionRecord {
                    key: event.key,
                    node: node.id,
                    queue_id,
                    payload: event.payload,
                    queued_bytes_before: queue_bytes,
                    packet_size_bytes: packet.size_bytes,
                    ecn_before: packet_ecn_before,
                    ecn_after: packet.ecn_marked,
                    policy,
                    action: match action {
                        QueueAdmissionAction::Enqueue => AqmTransitionAction::Enqueue,
                        QueueAdmissionAction::Mark => AqmTransitionAction::Mark,
                        QueueAdmissionAction::Drop => AqmTransitionAction::Drop,
                    },
                });
            }
        }
        self.record_arrival(node.id, packet, event.key, disposition)?;
        if disposition == ArrivalDisposition::Dropped {
            self.mark_terminal(event.payload)?;
        }
        if ready_direct {
            self.emit_from_switch(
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
        } else if check_ready {
            self.switch_credit_claim_and_emit(node, event, queue_slot, children)?;
        }
        Ok(mark_packet)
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
            let egress = queue
                .credit_state_mut()
                .and_then(|credit| credit.egress.as_mut())
                .ok_or(ExecutionError::InvalidSchedulerState(node.id))?;
            let updated = egress
                .available_credits
                .checked_add(header.credits)
                .filter(|&credits| credits <= egress.initial_credits)
                .ok_or(ExecutionError::InvalidSchedulerState(node.id))?;
            egress.available_credits = updated;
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
        let Some(&head) = queue.queue.front() else {
            return Ok(None);
        };
        let Some(egress) = credit.egress else {
            return Ok(Some(head));
        };
        if egress.available_credits == 0 {
            return Ok(None);
        }
        if scheduler_serves_head(&queue.scheduler) {
            let packet = self.packet(head)?;
            return Ok(
                (egress.available_credits >= egress.packet_units(packet.size_bytes))
                    .then_some(head),
            );
        }
        let packets = queue
            .queue
            .iter()
            .map(|payload| self.packet(*payload))
            .collect::<Result<Vec<_>, _>>()?;
        let mut candidate = queue.scheduler.clone();
        let Some((position, _)) = scheduler_select_position(&mut candidate, &packets, node.id)?
        else {
            return Ok(None);
        };
        let packet = packets[position];
        Ok(
            (egress.available_credits >= egress.packet_units(packet.size_bytes))
                .then_some(packet.id),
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
        let Some(payload) = payload else {
            return Ok(());
        };
        let claimed = {
            let queue = &mut self.switch_state_mut(node)?.queues[queue_slot];
            if queue.in_service.is_none() && !queue.tx_ready_pending {
                queue.tx_ready_pending = true;
                true
            } else {
                false
            }
        };
        if claimed {
            self.emit_from_switch(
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
        Ok(())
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
        queue_slot: usize,
        queue: &crate::SwitchQueueState,
        pfc: &crate::PfcQueueState,
    ) -> Result<(Option<(usize, PayloadId)>, usize), ExecutionError> {
        let Some(head) = queue.queue.front().copied() else {
            return Ok((None, 0));
        };
        if !pfc_any_paused(pfc) {
            return Ok((Some((0, head)), 0));
        }
        self.pfc_eligible_while_paused(node, queue_slot, queue, pfc)
    }

    // Keep the eight split class views out of the common, unpaused service path.
    #[inline(never)]
    fn pfc_eligible_while_paused(
        &self,
        node: NodeDescriptor,
        queue_slot: usize,
        queue: &crate::SwitchQueueState,
        pfc: &crate::PfcQueueState,
    ) -> Result<(Option<(usize, PayloadId)>, usize), ExecutionError> {
        let order = self.pfc_order(self.local_state_slot(node)?, queue_slot);
        debug_assert!(
            order.is_some() || !matches!(queue.scheduler, SchedulerKind::Fifo),
            "switch {:?}: a FIFO PFC queue with a paused class keeps a class order",
            node.id,
        );
        let paused = pfc
            .paused_by_controller
            .each_ref()
            .map(|set| !set.is_empty());
        let class = |payload| self.packet_pfc_class(self.packet(payload)?);
        let search = || {
            let (left, right) = queue.queue.as_slices();
            // A pause can force a full scan. Select the packet store once for the run.
            if let Some(read) = self.packets.indexed_reader() {
                return pfc::scan(left, right, &paused, |payload| {
                    let packet = read(payload).ok_or(ExecutionError::UnknownPacket(payload))?;
                    self.packet_pfc_class(packet.descriptor)
                });
            }
            pfc::scan(left, right, &paused, class)
        };
        let Some(order) = order else {
            return search();
        };
        let result = pfc::Waiting::new(queue, Some(order)).first(node.id, &paused, class)?;
        debug_assert_eq!(
            result.0,
            search()?.0,
            "switch {:?}: the class order and the search disagree on the first eligible packet",
            node.id,
        );
        Ok(result)
    }

    pub(super) fn switch_tx_ready(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        // A delayed imported wakeup may fire after delivery and ACK.
        let egress_link = match self.packets.get(&event.payload) {
            Some(packet) => self.packet_egress_at(packet.descriptor, node.id)?,
            None => crate::validate::event_egress(self.image, &event),
        };
        let Some(egress_link) = egress_link else {
            return Err(ExecutionError::MissingSwitchQueue {
                node: node.id,
                egress_link: None,
            });
        };

        let state_slot = self.local_state_slot(node)?;
        let mut probed_entries = None;
        let plan = {
            let state = self.switch_state(node)?;
            let (queue_slot, queue) = state
                .queues
                .iter()
                .enumerate()
                .find(|(_, queue)| queue.egress_link == Some(egress_link))
                .ok_or(ExecutionError::MissingSwitchQueue {
                    node: node.id,
                    egress_link: Some(egress_link),
                })?;
            if queue_serves_head(queue) {
                SwitchServicePlan::Head(
                    queue
                        .queue
                        .front()
                        .map(|payload| self.packet(*payload))
                        .transpose()?,
                )
            } else if let Some(pfc) = queue
                .pfc_state()
                .filter(|_| scheduler_serves_head(&queue.scheduler))
            {
                // The discipline serves position zero of the eligible packets: the first queued
                // packet whose class is not paused. Only that packet is read.
                let (first, reads) = self.pfc_first_eligible(node, queue_slot, queue, pfc)?;
                let selection = first
                    .map(|(position, payload)| {
                        let packet = self.packet(payload)?;
                        let flow = self.flow(packet.flow)?;
                        Ok::<_, ExecutionError>(PfcSelection {
                            position,
                            packet,
                            priority: usize::from(flow.packet_priority(packet.kind)),
                            incoming_link: self.packet_incoming_link_at(
                                flow,
                                packet.kind,
                                node.id,
                            )?,
                        })
                    })
                    .transpose()?;
                probed_entries = Some((
                    reads + usize::from(selection.is_some()),
                    selection.map(|selection| selection.position),
                ));
                SwitchServicePlan::PfcFirst(selection)
            } else if queue.credit_state().is_some() {
                return self.switch_credit_tx_ready(node, event, children);
            } else {
                if queue.pfc_state().is_some() {
                    probed_entries = Some((queue.queue.len(), None));
                }
                let mut positions = Vec::new();
                let mut packets = Vec::new();
                let mut priorities = Vec::new();
                let mut incoming_links = Vec::new();
                for (position, payload) in queue.queue.iter().enumerate() {
                    let packet = self.packet(*payload)?;
                    let flow = self.flow(packet.flow)?;
                    let priority = usize::from(flow.packet_priority(packet.kind));
                    let paused = queue.pfc_state().is_some_and(|pfc| pfc.is_paused(priority));
                    if !paused {
                        positions.push(position);
                        packets.push(packet);
                        priorities.push(priority);
                        incoming_links.push(self.packet_incoming_link_at(
                            flow,
                            packet.kind,
                            node.id,
                        )?);
                    }
                }
                SwitchServicePlan::Eligible {
                    positions,
                    packets,
                    priorities,
                    incoming_links,
                }
            }
        };
        if let Some((entries, served)) = probed_entries {
            self.pfc_service_probe.note_decision(entries, served);
        }
        let (
            payload,
            selected_packet,
            selected_priority,
            queue_slot,
            pfc_plan,
            pfc_transition,
            scheduler_transition,
        ) = 'service: {
            // The plan above checked the slot. Borrow packets separately so DRR
            // can distinguish a drained class from one with only paused waiters.
            let state = &mut self.switch_states[state_slot];
            let (queue_slot, queue) = state
                .queues
                .iter_mut()
                .enumerate()
                .find(|(_, queue)| queue.egress_link == Some(egress_link))
                .ok_or(ExecutionError::MissingSwitchQueue {
                    node: node.id,
                    egress_link: Some(egress_link),
                })?;
            queue.tx_ready_pending = false;
            if queue.in_service.is_some() {
                return Err(ExecutionError::SwitchAlreadyTransmitting {
                    node: node.id,
                    link: egress_link,
                });
            }

            let (
                position,
                packet,
                priority,
                incoming_link,
                scheduler_before,
                scan_steps,
                eligible_packets,
            ) = match &plan {
                SwitchServicePlan::Head(head) => {
                    // Position zero of a queue whose every packet is eligible. The selection,
                    // the removal and the state updates here are exactly what the
                    // eligible-packet path computes; no PFC monitor and no round-robin
                    // discipline is present, so both transition records are `None`.
                    let Some(packet) = *head else {
                        return Ok(());
                    };
                    let payload = queue
                        .queue
                        .pop_front()
                        .ok_or(ExecutionError::InvalidSchedulerState(node.id))?;
                    if let SchedulerKind::WeightedFairQueue(wfq) = &mut queue.scheduler {
                        wfq.packet_finish_times.get(&payload).ok_or(
                            ExecutionError::MissingWfqFinishTag {
                                node: node.id,
                                payload,
                            },
                        )?;
                    }
                    queue.in_service = Some(payload);
                    break 'service (payload, packet, None, queue_slot, None, None, None);
                }
                SwitchServicePlan::PfcFirst(selection) => {
                    // What the eligible-packet path computes for a head-serving discipline:
                    // `scheduler_select_position` answers position zero of the eligible packets
                    // without touching the scheduler, and the scheduler record is `None`.
                    let Some(selection) = *selection else {
                        return Ok(());
                    };
                    (
                        selection.position,
                        selection.packet,
                        selection.priority,
                        selection.incoming_link,
                        None,
                        0,
                        &[][..],
                    )
                }
                SwitchServicePlan::Eligible {
                    positions,
                    packets,
                    priorities,
                    incoming_links,
                } => {
                    let scheduler_before = matches!(
                        queue.scheduler,
                        SchedulerKind::DeficitRoundRobin(_) | SchedulerKind::WeightedRoundRobin(_)
                    )
                    .then(|| queue.scheduler.clone());
                    let Some((eligible_position, scan_steps)) =
                        scheduler_select_position(&mut queue.scheduler, packets, node.id)?
                    else {
                        return Ok(());
                    };
                    (
                        positions[eligible_position],
                        packets[eligible_position],
                        priorities[eligible_position],
                        incoming_links[eligible_position],
                        scheduler_before,
                        scan_steps,
                        &packets[..],
                    )
                }
            };
            let payload = queue
                .queue
                .remove(position)
                .ok_or(ExecutionError::InvalidSchedulerState(node.id))?;
            if let SchedulerKind::DeficitRoundRobin(drr) = &mut queue.scheduler {
                let class = drr.current_class as usize;
                if drr.deficits_bytes[class] != 0
                    && !queue.queue.iter().any(|id| {
                        self.packets.get(id).is_some_and(|packet| {
                            scheduler_class(packet.descriptor.flow, drr.quanta_bytes.len())
                                == Some(class)
                        })
                    })
                {
                    drr.deficits_bytes[class] = 0;
                }
            }
            if let SchedulerKind::WeightedFairQueue(wfq) = &mut queue.scheduler {
                wfq.packet_finish_times.get(&payload).ok_or(
                    ExecutionError::MissingWfqFinishTag {
                        node: node.id,
                        payload,
                    },
                )?;
            }
            queue.in_service = Some(payload);
            let queue_id = u64::try_from(queue_slot).unwrap_or(u64::MAX);
            let ingress = queue.pfc_state_mut().and_then(|pfc| {
                pfc.ingresses
                    .iter_mut()
                    .find(|ingress| Some(ingress.controlled_link) == incoming_link)
            });
            let (pfc_plan, pfc_transition) = if let Some(ingress) = ingress {
                let xoff = ingress.xoff_threshold_bytes[priority];
                if xoff == 0 {
                    (None, None)
                } else {
                    let before_occupancy = ingress.occupancy_bytes[priority];
                    let before_asserted = ingress.pause_asserted[priority];
                    let depth = before_occupancy
                        .checked_sub(packet.size_bytes)
                        .ok_or(ExecutionError::CounterOverflow(node.id))?;
                    ingress.occupancy_bytes[priority] = depth;
                    let xon = ingress.xon_threshold_bytes[priority];
                    let plan = if !before_asserted || depth > xon {
                        None
                    } else {
                        ingress.pause_asserted[priority] = false;
                        Some(PfcFramePlan {
                            channel_index: ingress.control_channel_index,
                            flow: packet.flow,
                            header: crate::PfcHeader {
                                controlled_link: ingress.controlled_link,
                                priority: priority as u8,
                                pause: false,
                            },
                        })
                    };
                    let transition = crate::MechanismTransitionRecord::PfcThreshold(
                        crate::PfcThresholdTransitionRecord {
                            key: event.key,
                            node: node.id,
                            queue_id,
                            controlled_link: ingress.controlled_link,
                            priority: priority as u8,
                            xon_bytes: xon,
                            xoff_bytes: xoff,
                            buffer_capacity_bytes: ingress.buffer_capacity_bytes[priority],
                            amount_bytes: packet.size_bytes,
                            action: crate::PfcOccupancyAction::Drain,
                            before_occupancy_bytes: before_occupancy,
                            before_asserted,
                            after_occupancy_bytes: depth,
                            after_asserted: ingress.pause_asserted[priority],
                            emitted: plan.map(|_| crate::PfcControlAction::Resume),
                        },
                    );
                    (plan, Some(transition))
                }
            } else {
                (None, None)
            };
            let scheduler_transition = match (&scheduler_before, &queue.scheduler) {
                (
                    Some(SchedulerKind::DeficitRoundRobin(before)),
                    SchedulerKind::DeficitRoundRobin(after),
                ) => Some(crate::MechanismTransitionRecord::Drr(
                    crate::DrrTransitionRecord {
                        key: event.key,
                        node: node.id,
                        queue_id,
                        class_count: u64::try_from(before.quanta_bytes.len()).unwrap_or(u64::MAX),
                        quanta_bytes: before.quanta_bytes.clone(),
                        before_deficits_bytes: before.deficits_bytes.clone(),
                        before_current_class: before.current_class,
                        scan_steps,
                        eligible_packets: scheduler_packets(eligible_packets),
                        selected_payload: payload,
                        after_deficits_bytes: after.deficits_bytes.clone(),
                        after_current_class: after.current_class,
                    },
                )),
                (
                    Some(SchedulerKind::WeightedRoundRobin(before)),
                    SchedulerKind::WeightedRoundRobin(after),
                ) => Some(crate::MechanismTransitionRecord::Wrr(
                    crate::WrrTransitionRecord {
                        key: event.key,
                        node: node.id,
                        queue_id,
                        class_count: u64::try_from(before.weights.len()).unwrap_or(u64::MAX),
                        weights: before.weights.clone(),
                        before_packets_sent: before.packets_sent_in_round.clone(),
                        before_current_class: before.current_class,
                        eligible_packets: scheduler_packets(eligible_packets),
                        selected_payload: payload,
                        after_packets_sent: after.packets_sent_in_round.clone(),
                        after_current_class: after.current_class,
                    },
                )),
                _ => None,
            };
            (
                payload,
                packet,
                Some(priority),
                queue_slot,
                pfc_plan,
                pfc_transition,
                scheduler_transition,
            )
        };

        let counter = &mut self.switch_queue_bytes[state_slot][queue_slot];
        *counter = counter
            .checked_sub(selected_packet.size_bytes)
            .ok_or(ExecutionError::CounterOverflow(node.id))?;
        // A queue keeps an order only under FIFO, where the served packet is the first of its
        // class: the head, or the packet the order selected (`PfcClassOrder`).
        if let Some(priority) = selected_priority {
            if let Some(order) = self.pfc_order_mut(state_slot, queue_slot) {
                let served = order.pop(priority);
                debug_assert!(
                    served.is_some(),
                    "a FIFO PFC queue served a class it holds no packet of"
                );
            }
        }
        #[cfg(debug_assertions)]
        self.debug_assert_switch_queue_aux(node, state_slot, queue_slot);

        if self.observation_mode == ObservationMode::Full {
            self.mechanism_transitions.extend(pfc_transition);
            self.mechanism_transitions.extend(scheduler_transition);
            self.observe_service_start(node, queue_slot, event.key)?;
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

        if let Some(plan) = pfc_plan {
            self.emit_pfc_frame(node, event, plan, children)?;
        }

        self.emit_from_switch(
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
        self.emit_from_switch(
            node,
            event,
            ChildEmission {
                target: self.packet_remote_target_for(selected_packet, link.id)?,
                kind: EventKind::RemoteArrival,
                payload,
                time_ns: arrival_time_ns,
            },
            children,
        )
    }

    pub(super) fn switch_tx_complete(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let packet = self.packet(event.payload)?;
        let egress_link = self.packet_egress_at(packet, node.id)?;
        let Some(egress_link) = egress_link else {
            return Err(ExecutionError::MissingSwitchQueue {
                node: node.id,
                egress_link: None,
            });
        };
        let rate_bps = self.link(egress_link)?.rate_bps;

        let (eligible_next_payload, probed_reads) = {
            let state = self.switch_state(node)?;
            let (queue_slot, queue) = state
                .queues
                .iter()
                .enumerate()
                .find(|(_, queue)| queue.egress_link == Some(egress_link))
                .ok_or(ExecutionError::MissingSwitchQueue {
                    node: node.id,
                    egress_link: Some(egress_link),
                })?;
            // Without a PFC monitor no priority can be paused, so the first eligible packet is
            // the queue head and no per-packet inspection is observable.
            match &queue.pfc {
                None => (queue.queue.front().copied(), 0),
                Some(crate::SwitchLinkControl::Pfc(pfc)) => {
                    let (first, reads) = self.pfc_first_eligible(node, queue_slot, queue, pfc)?;
                    (first.map(|(_, payload)| payload), reads)
                }
                Some(crate::SwitchLinkControl::Credit(credit)) => {
                    (self.switch_credit_next_eligible(node, queue, credit)?, 0)
                }
            }
        };
        self.pfc_service_probe.note_reads(probed_reads);
        let next_payload = {
            let state = self.switch_state_mut(node)?;
            let queue = state
                .queues
                .iter_mut()
                .find(|queue| queue.egress_link == Some(egress_link))
                .ok_or(ExecutionError::MissingSwitchQueue {
                    node: node.id,
                    egress_link: Some(egress_link),
                })?;
            if queue.in_service != Some(event.payload) {
                return Err(ExecutionError::UnexpectedTxComplete {
                    node: node.id,
                    expected: queue.in_service,
                    actual: event.payload,
                });
            }
            if let SchedulerKind::WeightedFairQueue(wfq) = &mut queue.scheduler {
                wfq_complete(wfq, packet, event.key.time_ns, rate_bps, node.id)?;
            }
            queue.in_service = None;

            let schedule_payload = if eligible_next_payload.is_some() && !queue.tx_ready_pending {
                queue.tx_ready_pending = true;
                eligible_next_payload
            } else {
                None
            };
            state.departed_packets = state
                .departed_packets
                .checked_add(1)
                .ok_or(ExecutionError::CounterOverflow(node.id))?;
            schedule_payload
        };

        self.record_departure(node.id, packet, event.key)?;
        self.finish_transmission(node.id, event.payload)?;

        if let Some(payload) = next_payload {
            self.emit_from_switch(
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
        Ok(())
    }

    fn emit_pfc_frame(
        &mut self,
        origin: NodeDescriptor,
        parent: Event,
        plan: PfcFramePlan,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let channel = self
            .image
            .channels
            .get(plan.channel_index as usize)
            .copied()
            .ok_or(ExecutionError::UnknownLink(plan.header.controlled_link))?;
        let sequence = self.switch_state(origin)?.next_origin_seq;
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let payload = PayloadId::from_node_sequence(origin.id, node_count, sequence)
            .ok_or(ExecutionError::PayloadSequenceOverflow(origin.id))?;
        self.insert_packet(
            PacketDescriptor {
                id: payload,
                flow: plan.flow,
                size_bytes: 64,
                ecn_marked: false,
                kind: PacketKind::Pfc(plan.header),
            },
            Some(parent.key.time_ns),
        )?;
        let arrival_time_ns = parent
            .key
            .time_ns
            .checked_add(channel.min_delay_ns)
            .ok_or(ExecutionError::Time(TimeError::ArrivalOverflow))?;
        self.emit_from_switch(
            origin,
            parent,
            ChildEmission {
                target: channel.target,
                kind: EventKind::RemoteArrival,
                payload,
                time_ns: arrival_time_ns,
            },
            children,
        )
    }

    /// Start service on a credit-controlled switch egress queue. Keep this out of line to preserve
    /// the layout of `switch_tx_ready` for queues without credits.
    #[cold]
    #[inline(never)]
    fn switch_credit_tx_ready(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let egress_link = self
            .packet_egress_at(self.packet(event.payload)?, node.id)?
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
                let before = queue.scheduler.clone();
                let mut candidate_sched = before.clone();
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
                    Some(before),
                    Some(candidate_sched),
                    scan_steps,
                    packets,
                )
            }
        };
        let (position, selected_packet) = candidate;
        let (payload, return_plan, scheduler_transition) = {
            let queue = &mut self.switch_states[state_slot].queues[queue_slot];
            queue.tx_ready_pending = false;
            let credit = queue
                .credit_state_mut()
                .ok_or(ExecutionError::InvalidSchedulerState(node.id))?;
            if let Some(egress) = credit.egress.as_mut() {
                let needed = egress.packet_units(selected_packet.size_bytes);
                if egress.available_credits < needed {
                    // Insufficient credits: park without mutating queue or scheduler state.
                    return Ok(());
                }
                egress.available_credits -= needed;
            }
            if let Some(updated) = candidate_scheduler {
                queue.scheduler = updated;
            }
            let payload = queue
                .queue
                .remove(position)
                .ok_or(ExecutionError::InvalidSchedulerState(node.id))?;
            if let SchedulerKind::DeficitRoundRobin(drr) = &mut queue.scheduler {
                let class = drr.current_class as usize;
                if drr.deficits_bytes[class] != 0
                    && !queue.queue.iter().any(|id| {
                        self.packets.get(id).is_some_and(|packet| {
                            scheduler_class(packet.descriptor.flow, drr.quanta_bytes.len())
                                == Some(class)
                        })
                    })
                {
                    drr.deficits_bytes[class] = 0;
                }
            }
            if let SchedulerKind::WeightedFairQueue(wfq) = &mut queue.scheduler {
                wfq.packet_finish_times.get(&payload).ok_or(
                    ExecutionError::MissingWfqFinishTag {
                        node: node.id,
                        payload,
                    },
                )?;
            }
            queue.in_service = Some(payload);
            let credit = queue
                .credit_state_mut()
                .ok_or(ExecutionError::InvalidSchedulerState(node.id))?;
            let return_plan = credit
                .ingresses
                .iter_mut()
                .find(|ingress| Some(ingress.controlled_link) == incoming_link)
                .map(
                    |ingress| -> Result<Option<CreditReturnPlan>, ExecutionError> {
                        let units = ingress.packet_units(selected_packet.size_bytes);
                        ingress.occupancy_units = ingress
                            .occupancy_units
                            .checked_sub(units)
                            .ok_or(ExecutionError::CounterOverflow(node.id))?;
                        ingress.pending_return_units = ingress
                            .pending_return_units
                            .checked_add(units)
                            .ok_or(ExecutionError::CounterOverflow(node.id))?;
                        if ingress.pending_return_units >= ingress.coalesce_units
                            || ingress.occupancy_units == 0
                        {
                            let credits = ingress.pending_return_units;
                            ingress.pending_return_units = 0;
                            Ok(Some(CreditReturnPlan {
                                channel_index: ingress.control_channel_index,
                                flow: selected_packet.flow,
                                header: crate::CreditReturnHeader {
                                    controlled_link: ingress.controlled_link,
                                    credits,
                                },
                            }))
                        } else {
                            Ok(None)
                        }
                    },
                )
                .transpose()?
                .flatten();
            let queue_id = u64::try_from(queue_slot).unwrap_or(u64::MAX);
            let scheduler_transition = match (&scheduler_before, &queue.scheduler) {
                (
                    Some(SchedulerKind::DeficitRoundRobin(before)),
                    SchedulerKind::DeficitRoundRobin(after),
                ) => Some(crate::MechanismTransitionRecord::Drr(
                    crate::DrrTransitionRecord {
                        key: event.key,
                        node: node.id,
                        queue_id,
                        class_count: u64::try_from(before.quanta_bytes.len()).unwrap_or(u64::MAX),
                        quanta_bytes: before.quanta_bytes.clone(),
                        before_deficits_bytes: before.deficits_bytes.clone(),
                        before_current_class: before.current_class,
                        scan_steps,
                        eligible_packets: scheduler_packets(&eligible_packets),
                        selected_payload: payload,
                        after_deficits_bytes: after.deficits_bytes.clone(),
                        after_current_class: after.current_class,
                    },
                )),
                (
                    Some(SchedulerKind::WeightedRoundRobin(before)),
                    SchedulerKind::WeightedRoundRobin(after),
                ) => Some(crate::MechanismTransitionRecord::Wrr(
                    crate::WrrTransitionRecord {
                        key: event.key,
                        node: node.id,
                        queue_id,
                        class_count: u64::try_from(before.weights.len()).unwrap_or(u64::MAX),
                        weights: before.weights.clone(),
                        before_packets_sent: before.packets_sent_in_round.clone(),
                        before_current_class: before.current_class,
                        eligible_packets: scheduler_packets(&eligible_packets),
                        selected_payload: payload,
                        after_packets_sent: after.packets_sent_in_round.clone(),
                        after_current_class: after.current_class,
                    },
                )),
                _ => None,
            };
            (payload, return_plan, scheduler_transition)
        };

        let counter = &mut self.switch_queue_bytes[state_slot][queue_slot];
        *counter = counter
            .checked_sub(selected_packet.size_bytes)
            .ok_or(ExecutionError::CounterOverflow(node.id))?;
        #[cfg(debug_assertions)]
        self.debug_assert_switch_queue_aux(node, state_slot, queue_slot);

        if self.observation_mode == ObservationMode::Full {
            self.mechanism_transitions.extend(scheduler_transition);
            self.observe_service_start(node, queue_slot, event.key)?;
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

        if let Some(plan) = return_plan {
            self.emit_credit_return(node, event, plan, children)?;
        }

        self.emit_from_switch(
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
        self.emit_from_switch(
            node,
            event,
            ChildEmission {
                target: self.packet_remote_target_for(selected_packet, link.id)?,
                kind: EventKind::RemoteArrival,
                payload,
                time_ns: arrival_time_ns,
            },
            children,
        )
    }

    #[cold]
    #[inline(never)]
    fn emit_credit_return(
        &mut self,
        origin: NodeDescriptor,
        parent: Event,
        plan: CreditReturnPlan,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let channel = self
            .image
            .channels
            .get(plan.channel_index as usize)
            .copied()
            .ok_or(ExecutionError::UnknownLink(plan.header.controlled_link))?;
        let sequence = self.switch_state(origin)?.next_origin_seq;
        let node_count = u64::try_from(self.image.nodes.len()).unwrap_or(u64::MAX);
        let payload = PayloadId::from_node_sequence(origin.id, node_count, sequence)
            .ok_or(ExecutionError::PayloadSequenceOverflow(origin.id))?;
        self.insert_packet(
            PacketDescriptor {
                id: payload,
                flow: plan.flow,
                size_bytes: crate::CREDIT_RETURN_FRAME_BYTES,
                ecn_marked: false,
                kind: PacketKind::CreditReturn(plan.header),
            },
            Some(parent.key.time_ns),
        )?;
        let arrival_time_ns = parent
            .key
            .time_ns
            .checked_add(channel.min_delay_ns)
            .ok_or(ExecutionError::Time(TimeError::ArrivalOverflow))?;
        self.emit_from_switch(
            origin,
            parent,
            ChildEmission {
                target: channel.target,
                kind: EventKind::RemoteArrival,
                payload,
                time_ns: arrival_time_ns,
            },
            children,
        )
    }

    fn emit_from_switch(
        &mut self,
        origin: NodeDescriptor,
        parent: Event,
        emission: ChildEmission,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let cursor = &mut self.switch_state_mut(origin)?.next_origin_seq;
        emission.emit(origin.id, cursor, parent, children)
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
