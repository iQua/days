#!/usr/bin/env bash
# The production loop must include events exactly at the configured stop.
# The partitioned slot selector must map the local node to slot zero.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Dispatch
mutate exclude-stop executor/src/scalar.rs Drive.drive_guard \
  '        time_ns <= stop_time_ns' '        time_ns < stop_time_ns' ''
mutate local-slot executor/src/scalar.rs Local.local_slot_self \
  '        Some(local) if local == node => Ok(0),' '        Some(local) if local == node => Ok(1),' ''
# The header scan must reject a key that does not exceed its predecessor.
mutate header-order executor/src/validate/structure.rs Admitted.header_facts \
  '    if index > 0 && current.key <= events[index - 1].key {' \
  '    if index > 0 && current.key < events[index - 1].key {' ''
# A run must start with the TCP segments that are on a wire.
mutate wire-segments executor/src/scalar.rs Started.import_loop \
  '        if !matches!(packet.kind, PacketKind::TcpData(_)) || live.contains_key(&packet.id) {' \
  '        if !matches!(packet.kind, PacketKind::TcpData(_)) || !live.contains_key(&packet.id) {' ''
# A later run needs every packet that stays, also the one with the smallest id.
mutate first-resident executor/src/scalar.rs Resumed.resumable \
  '    let mut descriptors = Vec::with_capacity(packets.len());
    let mut i = 0;' \
  '    let mut descriptors = Vec::with_capacity(packets.len());
    let mut i = 1;' ''
# A CPU LP must hold the switch state its own descriptor names.
mutate local-switch executor/src/scalar.rs Started.new_local_starts \
  '                state.switch_states = vec![network.switch_states[slot].clone()];' \
  '                state.switch_states = vec![network.switch_states[0].clone()];' ''
# A packet in flight must not wait anywhere.
mutate waiting-owner executor/src/validate/ownership.rs Owners.check_events_loop \
  '                    if owner.waiting {' \
  '                    if !owner.waiting {' ''
# A port may have one pending completion, not several.
mutate two-completions executor/src/validate/placement.rs Placed.port \
  '        Some(payload) if service.completions == 1 && service.payload == payload => Ok(()),' \
  '        Some(payload) if service.completions >= 1 && service.payload == payload => Ok(()),' ''
# A packet in transmission has its arrival among the events.
mutate lone-completion executor/src/validate/placement.rs Placed.compatible \
  '        (Some(_), None) => Err(PositionRefusal::Lone(payload)),' \
  '        (Some(_), None) if payload.0 == 0 => Err(PositionRefusal::Lone(payload)),' ''
# The arrival of a transmission is the event right after its completion.
mutate sibling-order executor/src/validate/placement.rs Transmission.one_transmission \
  '        && adds(completion.key.origin_seq, 1, arrival.key.origin_seq)' \
  '        && adds(completion.key.origin_seq, 0, arrival.key.origin_seq)' ''
# A switch wakes for the packet it may serve next, not for the one that completed.
mutate wake-payload executor/src/scalar/switch.rs Completion.arm_split \
  '        egress::Suffix::Wake(next).emit(
            parent,' \
  '        egress::Suffix::Wake(Some(parent.payload)).emit(
            parent,' ''
# The WFQ clock runs at the rate of the port's link.
mutate wfq-rate executor/src/scalar/switch.rs Completion.decided \
  '(SchedulerKind::WeightedFairQueue(_), Some(link)) => self.link(link)?.rate_bps,' \
  '(SchedulerKind::WeightedFairQueue(_), Some(link)) => self.link(link)?.propagation_ns,' ''
# A route may not come back to a physical node that it has left.
mutate route-revisit executor/src/validate/route.rs Route.hop \
  '    if seen(visited, place) {' '    if seen(&visited[..1], place) {' ''
# Under PFC a completion may pass over a head whose class is paused.
mutate pfc-head executor/src/scalar/switch.rs Completion.decided \
  '                (first.map(|(_, payload)| payload), reads)
            }
            Some(SwitchLinkControl::PfcInt(both)) => {' \
  '                (queue.queue.front().copied(), reads)
            }
            Some(SwitchLinkControl::PfcInt(both)) => {' ''
# A host wakes after a service only if somebody may send next.
mutate host-control executor/src/scalar/host.rs HostComplete.effect \
  '        Ok(choice.is_some())' \
  '        Ok(true)' ''
# A packet keeps its sprayed path while the packet table holds it.
mutate spray-drop executor/src/scalar.rs Completion.finish_mode \
  '        let packet = self.finish_transmission(node, payload)?;
        if SPRAY && self.packets.get(&payload).is_none() {' \
  '        let packet = self.finish_transmission(node, payload)?;
        if SPRAY {' ''
# Both ends of a link must be declared.
mutate link-source executor/src/validate/structure.rs LinkTable.links_loop_facts \
  '        if node_at(nodes, link.source).is_none() {' \
  '        if node_at(nodes, link.target).is_none() {' ''
# Every service channel has a latency.
mutate channel-zero executor/src/validate/channel.rs Channel.channel_passed \
  '    if channel.min_delay_ns == 0 {' '    if channel.min_delay_ns == u64::MAX {' ''
# A host pair with stage notifies has one direct channel, not several.
mutate lane-count executor/src/validate/channel.rs Channel.accept_found \
  '        if count != 1 {' '        if count == 0 {' ''
# The arrival follows the completion by the propagation delay of the host's link.
mutate host-departure executor/src/scalar/host.rs HostReady.took \
  '            departure: departure_time_ns,' '            departure: arrival_time_ns,' ''
# A packet goes to the source of the link after the egress on its route.
mutate next-lp executor/src/scalar.rs HostReady.behind_found \
  '            Some(route[position + 1])' '            Some(route[position])' ''
# The cursor of a node passes its latest initial event, not the first one.
mutate origin-latest executor/src/validate/pfc/reserve.rs Reserved.latest_from \
  '            if seen.is_none_or(|seen| seen < sequence) {' \
  '            if seen.is_none_or(|seen| seen > sequence) {' ''
# A packet belongs to the node that its ID names.
mutate packet-owner executor/src/validate/pfc/reserve.rs Reserved.owned_from \
  '        owned[(id % nodes as u64) as usize].push(id / nodes as u64);' \
  '        owned[(id % nodes as u64) as usize].push(id % nodes as u64);' ''
# Each hop has the delay of its own link.
mutate hop-walk executor/src/validate/route.rs Covered.walk_notes \
  '        let link = link_at(links, path[step]).expect("route links were resolved before validation");' \
  '        let link = link_at(links, path[0]).expect("route links were resolved before validation");' ''
# The last packet of a flow carries the bytes that are left.
mutate last-packet executor/src/scalar/source.rs Sizes.successor \
  '                (payload, rate.packet_size_bytes.min(remaining))' \
  '                (payload, rate.packet_size_bytes)' ''
# An ACK has the size that the receiver declares, not that of the data.
mutate ack-size executor/src/scalar/tcp.rs Sizes.tcp_ack \
  '        size_bytes: receiver.ack_size_bytes,' '        size_bytes: packet.size_bytes,' ''
# A Swift ACK has the size that the receiver declares.
mutate swift-ack-size executor/src/scalar/swift.rs Sizes.swift_answer \
  'feedback_packet(id, packet.flow, receiver.ack_size_bytes, fb.kind, fb.header);' \
  'feedback_packet(id, packet.flow, packet.size_bytes, fb.kind, fb.header);' ''
# The superseded timers move out of the state, not into it.
mutate timers-taken executor/src/scalar.rs Into.take \
  '        sink.append(&mut self.superseded_timers);' '        self.superseded_timers.append(sink);' ''
# The dispatcher passes the spraying of the run to the pacing timer.
mutate dispatch-spray executor/src/scalar.rs Routed.pacing \
  '                self.dispatch_host_pacing_timer::<SPRAY>(node, parent, children)' \
  '                self.dispatch_host_pacing_timer::<false>(node, parent, children)' ''
# Each call of the dispatcher starts from an empty buffer.
mutate children-kept executor/src/scalar.rs Routed.enters \
  '        children.clear();' '' ''
mutate timers-kept executor/src/scalar.rs Routed.takes \
  '        timers.clear();' '' ''
# A Go-back-N timeout acts on an armed timer only.
mutate timeout-stale executor/src/scalar/host/timeout.rs RoceTimeout.roce_rung \
  '        if !qp::live_timeout(generator, &sender, parent) {' \
  '        if qp::live_timeout(generator, &sender, parent) {' ''
# An HPCC timeout arms the next one.
mutate timeout-rearm executor/src/scalar/host/timeout.rs HpccTimeout.hpcc_rung \
  '        let (deadline, tick_ns) = hpcc::timeout(generator, &mut sender, flow, now, stop_time_ns)?;
        reseat(node.id, state.pfc, class, position, waited, generator)?;
        qp::timers(
            node.id,
            parent,
            parent.payload,
            tick_ns,
            Some(deadline),' \
  '        let (deadline, tick_ns) = hpcc::timeout(generator, &mut sender, flow, now, stop_time_ns)?;
        reseat(node.id, state.pfc, class, position, waited, generator)?;
        qp::timers(
            node.id,
            parent,
            parent.payload,
            tick_ns,
            None,' ''
# A Swift timeout belongs to the pair that its token names.
mutate timeout-token executor/src/scalar/host/timeout.rs SwiftTimeout.swift_rung \
  '
            || sender.pacing_timer_payload != parent.payload' '' ''
# A TCP timeout repeats one segment and sends no new data.
mutate timeout-fill executor/src/scalar/host/timeout.rs TcpTimeout.split \
  '                fill: false,' '                fill: true,' ''
# A pending input is data, and it stands at the source of its flow.
mutate pending-input executor/src/validate/senders.rs SenderChecks.input \
  '    packet.kind.is_data() && target == source' \
  '    packet.kind.is_data() || target == source' ''
# A host has not yet issued the id that its counter names.
mutate issued-id executor/src/validate/senders.rs SenderChecks.allocated \
  'offset / nodes < next,' 'offset / nodes <= next,' ''
# The packets of a WFQ port wait in the order of their finish tags.
mutate tag-order executor/src/validate/wfq.rs Stamps.Stamped \
  '        Some(previous) => !A::less(finish, previous),' \
  '        Some(previous) => !A::less(previous, finish),' ''
# A DCTCP sender sees the CE echo. (A sender without DCTCP never reads it, so
# dropping `DCTCP &` would change nothing.)
mutate tcp-ack-echo executor/src/scalar/host.rs TcpAck.credited \
  '                ece: DCTCP & packet.ecn_marked,' '                ece: false,' 'Type mismatch'
# Without DCTCP a receiver does not echo the CE bit.
mutate tcp-data-echo executor/src/scalar/host.rs TcpData.tcp_received \
  '                header.sent_time_ns,
                DCTCP,' \
  '                header.sent_time_ns,
                true,' 'Type mismatch'
# The timer that an ACK replaces is withdrawn.
mutate timer-kept executor/src/scalar/host.rs RoceFeedback.roce_heard \
  '        self.supersede(node.id, settled.token, settled.superseded_ns);
        self.publish_rows(rows);' \
  '        self.supersede(node.id, settled.token, None);
        self.publish_rows(rows);' ''
# A host counts each data packet once.
mutate data-twice executor/src/scalar/host.rs PlainArrival.counted \
  '            .checked_add(1)
            .ok_or(ExecutionError::CounterOverflow(node.id))?;
        Ok(ArrivalDisposition::Delivered)' \
  '            .checked_add(2)
            .ok_or(ExecutionError::CounterOverflow(node.id))?;
        Ok(ArrivalDisposition::Delivered)' \
  'invalid projection'
# The timer that an HPCC ACK replaces is withdrawn.
mutate hpcc-timer executor/src/scalar/host.rs HpccFeedback.hpcc_heard \
  '        self.supersede(node.id, settled.token, settled.superseded_ns);
        self.ask_card(' \
  '        self.supersede(node.id, settled.token, None);
        self.ask_card(' ''
# The timer that a selective ACK replaces is withdrawn.
mutate selective-timer executor/src/scalar/host.rs SelectiveFeedback.heard_settled \
  '        self.supersede(node.id, token, outcome.timers.superseded_ns);' \
  '        self.supersede(node.id, token, None);' \
  ''
# A CNP ends at the source.
mutate cnp-kept executor/src/scalar/host.rs FeedbackArrival.cnp_does \
  '                    .push(crate::MechanismTransitionRecord::Dcqcn(row));
            }
        }
        self.deliver::<SPRAY>(node.id, parent, packet, ArrivalDisposition::Feedback)' \
  '                    .push(crate::MechanismTransitionRecord::Dcqcn(row));
            }
        }
        Ok(())' \
  'Application type mismatch'
# A CNP wakes a host only if no packet is in service.
mutate cnp-wake executor/src/scalar/host.rs DcqcnData.dcqcn_does \
  '                &mut state.sourced_packets,
                state.in_service,
                &mut state.tx_ready_pending,
            )?
        };
        self.deliver::<SPRAY>(node.id, parent, packet, ArrivalDisposition::Delivered)?;
        match cnp {' \
  '                &mut state.sourced_packets,
                None,
                &mut state.tx_ready_pending,
            )?
        };
        self.deliver::<SPRAY>(node.id, parent, packet, ArrivalDisposition::Delivered)?;
        match cnp {' \
  'Application type mismatch'
# An ACK wakes a host only if no packet is in service.
mutate reply-wake executor/src/scalar/host.rs RoceData.roce_data_does \
  '                state.in_service.is_none(),
                state.tx_ready_pending,
            )?
        };
        self.deliver::<false>(node.id, parent, packet, ArrivalDisposition::Delivered)?;
        if self.observation_mode == ObservationMode::Full {
            self.mechanism_transitions.push(record);' \
  '                true,
                state.tx_ready_pending,
            )?
        };
        self.deliver::<false>(node.id, parent, packet, ArrivalDisposition::Delivered)?;
        if self.observation_mode == ObservationMode::Full {
            self.mechanism_transitions.push(record);' \
  'Tactic `rewrite` failed'
# A selective ACK wakes a host only if no packet is in service.
mutate selective-wake executor/src/scalar/host.rs SelectiveData.selective_data_does \
  '                state.in_service.is_none(),
                state.tx_ready_pending,
                full,' \
  '                true,
                state.tx_ready_pending,
                full,' \
  'Tactic `rewrite` failed'
# A stage counts the new bytes of a segment, not its length: a repeated segment has none.
mutate roce-stage-bytes executor/src/scalar/host.rs RoceData.roce_data_does \
  '                    advance: arrival.advance,' \
  '                    advance: packet.size_bytes,' \
  'Application type mismatch'
mutate hpcc-stage-bytes executor/src/scalar/host.rs HpccData.hpcc_data_does \
  '                    advance: step.advance,' \
  '                    advance: u64::from(header.payload_bytes),' \
  'Application type mismatch'
mutate selective-stage-bytes executor/src/scalar/host.rs SelectiveData.selective_data_does \
  '                    advance: arrival.outcome.frontier_advance,' \
  '                    advance: packet.size_bytes,' \
  'Application type mismatch'
# The round trip of an ended pair has the ACK on its way back, not a second data packet.
mutate pair-stage-size executor/src/scalar/host.rs StagePair.pair_ended \
  'unloaded_round_trip_ns(network, ack.flow, data_bytes, ack.size_bytes)' \
  'unloaded_round_trip_ns(network, ack.flow, data_bytes, data_bytes)' \
  'Application type mismatch'
# With one packet at a port with credits, the discipline does not choose.
mutate switch-credit-single executor/src/scalar/switch.rs SwitchLent.lent_at \
  '                queue::Waiting::count(&queue.queue) == 1' '                queue::Waiting::count(&queue.queue) == 2' ''
# An idle port with a paused class does not wake for a packet of that class.
mutate switch-pause-held executor/src/scalar/switch.rs SwitchWeighed.weighed_at \
  '                    sets: Some(&pfc.paused_by_controller),' '                    sets: None::<&[BTreeSet<NodeId>; 8]>,' ''
# WFQ ranks a packet with the rate of the egress link.
mutate switch-rank-rate executor/src/scalar/switch.rs SwitchArrive.place_joins \
  'Some(link) => Ok((queue::Place::Ranked, self.link(link)?.rate_bps)),' \
  'Some(link) => Ok((queue::Place::Ranked, self.link(link)?.propagation_ns)),' ''
# A port with PFC finds the incoming link of a sprayed packet on the path of that packet.
mutate switch-spray-ingress executor/src/scalar/switch.rs SwitchWeighed.weighed_at \
  'pfc_in::<HPCC>(&queue.pfc).is_some() {
            self.packet_ingress::<SPRAY>(' \
  'pfc_in::<HPCC>(&queue.pfc).is_some() {
            self.packet_ingress::<false>(' 'Application type mismatch'
# The INT record has the queue length and the time, each in its own field.
mutate hpcc-stamp-swap executor/src/scalar/switch.rs SwitchTelemetry.dequeued_int \
  '                waiting_after_dequeue,
                now_ns,
' '                now_ns,
                waiting_after_dequeue,
' 'Application type mismatch'
# The round robin state moves on when a packet leaves a port with credits.
mutate switch-credit-round executor/src/scalar/switch.rs SwitchCreditArm.credited_took \
  '                queue.scheduler = updated;' '                let _ = updated;' ''
# The packet of a compute interval leaves the store when the interval ends.
mutate compute-token executor/src/scalar/host.rs StageDone.compute_ticked \
  '        self.finish_compute(node, parent, flow, &mut causes)?;
        self.mark_terminal(parent.payload)?;' \
  '        self.finish_compute(node, parent, flow, &mut causes)?;
        self.mark_terminal(crate::PayloadId(0))?;' 'unsolved goals'
# A stage message goes to the target of its flow.
mutate message-target executor/src/scalar/host.rs StageDone.notify_ticked \
  '        let child = stage::delivery(parent, target, lane_ns)?;' \
  '        let child = stage::delivery(parent, node.id, lane_ns)?;' 'Application type mismatch'
# A DCQCN source that has more to send arms its next tick.
mutate dcqcn-next executor/src/scalar/host.rs SourceHost.dcqcn_hosted \
  '            record,
        )?;
        let next = pacing_tick(node.id, tick.next);' \
  '            record,
        )?;
        let next = pacing_tick(node.id, None);' 'Application type mismatch'
# The card looks at all eight classes.
mutate card-classes executor/src/scalar/card.rs HostCard.first_from_refines \
  '    while class < 8 {' \
  '    while class < 7 {' ''
# Behind the last waiting sender the round starts again.
mutate card-round executor/src/scalar/card.rs HostCard.choose_refines \
  '        (None, None) => first_from(link, 0),' \
  '        (None, None) => None,' ''
# A control packet goes first.
mutate card-control executor/src/scalar/card.rs HostCard.choose_refines \
  '        (Some(_), Some((_, payload))) if packet(payload)?.kind.is_roce_control() => {' \
  '        (Some(_), Some((_, payload))) if !packet(payload)?.kind.is_roce_control() => {' ''
# The credit may be just enough.
mutate card-credit executor/src/scalar/card.rs HostChoice.sends_refines \
  '    if units <= credit.available_credits {' \
  '    if units < credit.available_credits {' ''
# A sender that waits has its place at the card.
mutate card-seat executor/src/scalar/card.rs HostCard.seated \
  '    if waits {
        waiting.insert(place);' \
  '    if !waits {
        waiting.insert(place);' ''
# The next round starts behind the sender that was served.
mutate card-next executor/src/scalar/card.rs HostDraft.served_rest \
  '        link.next = place + 1;' \
  '        link.next = place;' ''
# The wake-up for a sender names the token of this sender.
mutate card-token executor/src/scalar/card.rs HostToken.ask_at \
  '        Some(Choice::Sender { place, .. }) => token(&generators[place]),' \
  '        Some(Choice::Sender { place: _, .. }) => token(&generators[0]),' ''
# After a packet of the queue the round starts again, but not after a control packet.
mutate card-queue executor/src/scalar/host.rs HostPick.round_at \
  'link.next != 0 && !resident_packet(packets, payload)?.kind.is_roce_control()' \
  'link.next != 0 && resident_packet(packets, payload)?.kind.is_roce_control()' ''
# The sender that the card has chosen builds the packet.
mutate card-place executor/src/scalar/host/pair.rs HostFrame.placement \
  '        let generator = &mut state.generators[place];' \
  '        let generator = &mut state.generators[0];' ''
# A sender that began or stopped to wait changes its place at the card.
mutate card-reseat executor/src/scalar/host.rs Reseat.Attended \
  '    if waits == waited {' \
  '    if waits != waited {' ''
# The token of an HPCC pair is a tick.
mutate hpcc-token-step executor/src/scalar/host.rs Paces.paced \
  '            PacketKind::RocePacingTimer | PacketKind::HpccPacingTimer
        ) {
            return self.host_pair_tick(' \
  '            PacketKind::RocePacingTimer
        ) {
            return self.host_pair_tick(' ''
# A credit return gives its credits back before the host asks its card.
mutate credit-balance executor/src/scalar/host.rs CreditArrival.repaid \
  '                Some(credit) => credit::refund(node.id, egress, credit, header)?,' \
  '                Some(credit) => {
                    credit::refund(node.id, egress, credit, crate::CreditReturnHeader { credits: 0, ..header })?
                }' ''
# The host does not ask for a wake-up while it serves a packet.
mutate credit-busy executor/src/scalar/card.rs HostAsk.ask_spec \
  '    if host.in_service.is_some() || host.tx_ready_pending {' \
  '    if host.tx_ready_pending {' ''
# The host does not ask for a second wake-up.
mutate pause-pending executor/src/scalar/card.rs HostAsk.ask_spec \
  '    if host.in_service.is_some() || host.tx_ready_pending {' \
  '    if host.in_service.is_some() {' ''
# A resume frame that ends the last pause of its class asks the card.
mutate pause-class executor/src/scalar/host.rs PauseArrival.pause_heard \
  '        if released {' \
  '        if !released {' ''
# A stage message ends at its host.
mutate notice-ends executor/src/scalar/host.rs StageArrival.told \
  '        self.mark_terminal(parent.payload)?;
        self.activate_causes::<SPRAY>(node, parent, causes, children)
    }

    /// Records one prerequisite' \
  '        self.activate_causes::<SPRAY>(node, parent, causes, children)
    }

    /// Records one prerequisite' ''
# The stages count the bytes that the message stands for.
mutate notice-bytes executor/src/scalar/host.rs StageArrival.told \
  'stage::arrival(packet.size_bytes)' 'stage::arrival(0)' ''
# A released timer starts at the time of the event.
mutate stage-start-time executor/src/scalar/host.rs StageRelease.prepare_took \
  '            flow,
            parent.key.time_ns,
            stop_time_ns,
            node_count,' \
  '            flow,
            stop_time_ns,
            stop_time_ns,
            node_count,' ''
# The number of ways is that between the switches of the source and the destination.
mutate spray-ways executor/src/scalar.rs Injection.injected \
  '        let dst_sw = fabric.host_switch[sf.dst_slot as usize];
        let m = crate::spray::candidate_count(' \
  '        let dst_sw = fabric.host_switch[sf.src_slot as usize];
        let m = crate::spray::candidate_count(' ''
# The choice is stored for the packet that is sent.
mutate spray-choice-packet executor/src/scalar.rs Injection.injected \
  '        runtime.packets.insert(SprayPacketEntry {
            payload,
            value: choice,' \
  '        runtime.packets.insert(SprayPacketEntry {
            payload: PayloadId(0),
            value: choice,' ''
# A constant source injects the packet that arrives.
mutate spray-arrival executor/src/scalar/host.rs Arrival.constant_stored \
  '        let next = self.constant_departure(node, parent, packet, position, children)?;
        if SPRAY {
            self.spray_commit_injection(packet.flow, packet.id, parent.key.time_ns)?;' \
  '        let next = self.constant_departure(node, parent, packet, position, children)?;
        if SPRAY {
            self.spray_commit_injection(packet.flow, crate::PayloadId(0), parent.key.time_ns)?;' ''
# A packet that arrives at its source leaves on the first link of its path.
mutate first-step executor/src/validate/placement.rs StartSpray.Offered \
  '    let mut step = 0;
    while step < path.len() {
        if leaves(' \
  '    let mut step = 1;
    while step < path.len() {
        if leaves(' ''
# The tick of a rate source injects the packet of the timer.
mutate spray-tick executor/src/scalar/host.rs SprayTick.stored_tick \
  '                self.spray_commit_injection(packet.flow, packet.id, parent.key.time_ns)?;
            }
            record::sourced(self, node, packet)?;
        } else if terminal {' \
  '                self.spray_commit_injection(packet.flow, crate::PayloadId(0), parent.key.time_ns)?;
            }
            record::sourced(self, node, packet)?;
        } else if terminal {' ''
# A queue pair injects its new packet, not the one that the wake-up names.
mutate spray-pair executor/src/scalar/host/pair.rs HostFrame.frame_left \
  '            self.spray_commit_injection(data.flow, data.id, now)?;' \
  '            self.spray_commit_injection(data.flow, parent.payload, now)?;' ''
# A queue pair keeps the spraying flag.
mutate spray-selective executor/src/scalar/host.rs HostReady.took \
  'self.host_frame::<SPRAY>(node, parent, place, class, children)?;' \
  'self.host_frame::<false>(node, parent, place, class, children)?;' ''
# A segment of a TCP sender gets a path for its own id.
mutate spray-tcp-segment executor/src/scalar/host.rs TcpSend.segment \
  '            self.spray_commit_injection(packet.flow, packet.id, now_ns)?;' \
  '            self.spray_commit_injection(packet.flow, crate::PayloadId(0), now_ns)?;' ''
# The first segment of a TCP flow gets a path too.
mutate spray-tcp-first executor/src/scalar/host.rs TcpSend.started \
  '            return Err(tcp_segment_conflict_error(conflict));
        }
        if SPRAY {
            self.spray_commit_injection(packet.flow, packet.id, parent.key.time_ns)?;' \
  '            return Err(tcp_segment_conflict_error(conflict));
        }
        if SPRAY {
            self.spray_commit_injection(packet.flow, crate::PayloadId(0), parent.key.time_ns)?;' ''
# The answer to an acknowledgment and the timeout keep the spraying flag.
mutate spray-tcp-ack executor/src/scalar/host.rs TcpAck.credited \
  '            self.install_tcp_attempts::<SPRAY>(node, parent, plan, children)?;' \
  '            self.install_tcp_attempts::<false>(node, parent, plan, children)?;' ''
mutate spray-tcp-timeout executor/src/scalar/host/timeout.rs TcpTimeout.split \
  'self.install_tcp_attempts::<SPRAY>(node, parent, plan, children)' \
  'self.install_tcp_attempts::<false>(node, parent, plan, children)' ''
# The first window of a TCP stage keeps it too.
mutate spray-tcp-stage executor/src/scalar/host.rs StageBurst.burst \
  'self.install_tcp_attempts::<SPRAY>(work.node, work.parent, plan, &mut work.children)' \
  'self.install_tcp_attempts::<false>(work.node, work.parent, plan, &mut work.children)' ''
# A queue pair records the packet that it sends.
mutate record-pair executor/src/scalar/host/pair.rs HostFrame.frame_left \
  '        record::sourced(self, node.id, data)' \
  '        record::sourced(self, node.id, PacketDescriptor { ecn_marked: true, ..data })' ''
# A packet that arrives at its source is recorded once. A first segment is recorded too.
mutate record-source executor/src/scalar/host.rs Arrival.constant_stored \
  '        record::sourced(self, node.id, packet)?;
        match next {' \
  '        match next {' ''
mutate record-segment executor/src/scalar/host.rs TcpSend.segment \
  '        self.enqueue_source_packet(node, &packet, now_ns)?;
        record::sourced(self, node.id, packet)' \
  '        self.enqueue_source_packet(node, &packet, now_ns)' ''
# A pause frame, a credit return and a stage message are not recorded.
mutate record-pause executor/src/scalar/host.rs PauseArrival.pause_heard \
  '        self.mark_terminal(parent.payload)?;
        if released {' \
  '        let frame = self.packet(parent.payload)?;
        record::arrival(self, node.id, frame, parent.key, ArrivalDisposition::Feedback)?;
        self.mark_terminal(parent.payload)?;
        if released {' ''
mutate record-credit executor/src/scalar/host.rs CreditArrival.repaid \
  '        self.mark_terminal(parent.payload)?;
        {
            let state = match self.host_state_mut(node) {' \
  '        let frame = self.packet(parent.payload)?;
        record::arrival(self, node.id, frame, parent.key, ArrivalDisposition::Feedback)?;
        self.mark_terminal(parent.payload)?;
        {
            let state = match self.host_state_mut(node) {' ''
mutate record-notice executor/src/scalar/host.rs StageArrival.told \
  '            )?;
        }
        self.mark_terminal(parent.payload)?;
        self.activate_causes::<SPRAY>(node, parent, causes, children)' \
  '            )?;
        }
        record::arrival(self, node.id, *packet, parent.key, ArrivalDisposition::Delivered)?;
        self.mark_terminal(parent.payload)?;
        self.activate_causes::<SPRAY>(node, parent, causes, children)' ''
# Data is recorded as delivered, and what answers it as feedback.
mutate record-tcp-data executor/src/scalar/host.rs TcpData.tcp_received \
  '        self.deliver::<SPRAY>(node.id, parent, packet, ArrivalDisposition::Delivered)?;
        self.send_reply::<SPRAY>(node, parent, &ack, echoed, ready, children)?;' \
  '        self.deliver::<SPRAY>(node.id, parent, packet, ArrivalDisposition::Feedback)?;
        self.send_reply::<SPRAY>(node, parent, &ack, echoed, ready, children)?;' ''
mutate record-tcp-ack executor/src/scalar/host.rs TcpAck.credited \
  '        self.deliver::<SPRAY>(node.id, parent, packet, ArrivalDisposition::Feedback)?;
        let unknown = ExecutionError::UnknownGenerator {' \
  '        self.deliver::<SPRAY>(node.id, parent, packet, ArrivalDisposition::Delivered)?;
        let unknown = ExecutionError::UnknownGenerator {' ''
mutate record-cnp executor/src/scalar/host.rs FeedbackArrival.cnp_does \
  '        self.deliver::<SPRAY>(node.id, parent, packet, ArrivalDisposition::Feedback)
' \
  '        self.deliver::<SPRAY>(node.id, parent, packet, ArrivalDisposition::Delivered)
' ''
mutate record-plain executor/src/scalar/host.rs FeedbackArrival.feedback_does \
  '            return Ok(ArrivalDisposition::Feedback);' \
  '            return Ok(ArrivalDisposition::Delivered);' ''
# An answer is recorded when it is sent, with its own CE bit.
mutate record-answer executor/src/scalar/host.rs HostRecords.replied_wrote \
  '        record::sourced(self, node.id, *reply)?;' \
  '        record::sourced(self, node.id, PacketDescriptor { ecn_marked: true, ..*reply })?;' ''
# Data of RoCE, HPCC and DCQCN is recorded as delivered, and their feedback as feedback.
mutate record-roce-data executor/src/scalar/host.rs RoceData.roce_data_does \
  '        self.deliver::<false>(node.id, parent, packet, ArrivalDisposition::Delivered)?;
        if self.observation_mode' \
  '        self.deliver::<false>(node.id, parent, packet, ArrivalDisposition::Feedback)?;
        if self.observation_mode' ''
mutate record-roce-ack executor/src/scalar/host.rs RoceFeedback.roce_heard \
  '        self.deliver::<false>(node.id, parent, packet, ArrivalDisposition::Feedback)?;
        let mut rows = RoceRows {' \
  '        self.deliver::<false>(node.id, parent, packet, ArrivalDisposition::Delivered)?;
        let mut rows = RoceRows {' ''
mutate record-hpcc-data executor/src/scalar/host.rs HpccData.hpcc_data_does \
  '        self.deliver::<false>(node.id, parent, packet, ArrivalDisposition::Delivered)?;
        if let Some(reply) = step.feedback {' \
  '        self.deliver::<false>(node.id, parent, packet, ArrivalDisposition::Feedback)?;
        if let Some(reply) = step.feedback {' ''
mutate record-hpcc-ack executor/src/scalar/host.rs HpccFeedback.hpcc_heard \
  '        self.deliver::<false>(node.id, parent, packet, ArrivalDisposition::Feedback)?;
        let (settled, int_wire_bytes) =' \
  '        self.deliver::<false>(node.id, parent, packet, ArrivalDisposition::Delivered)?;
        let (settled, int_wire_bytes) =' ''
mutate record-selective-data executor/src/scalar/host.rs SelectiveData.selective_data_does \
  '        self.deliver::<SPRAY>(node.id, parent, packet, ArrivalDisposition::Delivered)?;
        if let Some(record) = record {' \
  '        self.deliver::<SPRAY>(node.id, parent, packet, ArrivalDisposition::Feedback)?;
        if let Some(record) = record {' ''
mutate record-selective-ack executor/src/scalar/host.rs SelectiveFeedback.heard_settled \
  '        self.deliver::<SPRAY>(node.id, parent, packet, ArrivalDisposition::Feedback)?;
        let (outcome, token) =' \
  '        self.deliver::<SPRAY>(node.id, parent, packet, ArrivalDisposition::Delivered)?;
        let (outcome, token) =' ''
mutate record-dcqcn-data executor/src/scalar/host.rs DcqcnData.dcqcn_does \
  '        self.deliver::<SPRAY>(node.id, parent, packet, ArrivalDisposition::Delivered)?;
        match cnp {' \
  '        self.deliver::<SPRAY>(node.id, parent, packet, ArrivalDisposition::Feedback)?;
        match cnp {' ''
# A packet that a switch drops is recorded as dropped.
mutate record-drop executor/src/scalar/switch.rs SwitchArrive.bare_touched \
  '                admission.choice,
            );
        }
        record::decided(
            self,
            node.id,
            parent,
            packet,
            admission.kept,' \
  '                admission.choice,
            );
        }
        record::decided(
            self,
            node.id,
            parent,
            packet,
            true,' ''
mutate record-drop-credit executor/src/scalar/switch.rs SwitchCreditArrival.credited_touched \
  '                Some(action),
            );
        }
        record::decided(
            self,
            node.id,
            parent,
            packet,
            admission.kept,' \
  '                Some(action),
            );
        }
        record::decided(
            self,
            node.id,
            parent,
            packet,
            true,' ''
# The records of a completion have the CE bit of the packet.
mutate host-departure-mark executor/src/scalar/host.rs HostComplete.effect \
  '        record::departure(self, node, packet, parent.key)' \
  '        record::departure(self, node, PacketDescriptor { ecn_marked: false, ..packet }, parent.key)' ''
mutate switch-departure-mark executor/src/scalar/switch.rs Completion.arm_split \
  '        record::departure(self, node.id, packet, parent.key)?;' \
  '        record::departure(self, node.id, PacketDescriptor { ecn_marked: false, ..packet }, parent.key)?;' ''
# The time stamp of Swift adds the CE bit of the packet table to the record.
mutate swift-stamp-mark executor/src/scalar/host.rs SwiftStamp.stamp_left \
  '                observed.ecn_marked |= ecn;' \
  '                observed.ecn_marked = ecn;' ''
# The start of a service records nothing.
mutate host-ready-record executor/src/scalar/host.rs HostReady.took \
  '        // Service has the same completion-before-delivery order at both roles.
        let target' \
  '        // Service has the same completion-before-delivery order at both roles.
        record::departure(self, node.id, packet, parent.key)?;
        let target' ''
mutate switch-ready-record executor/src/scalar/switch.rs SwitchTook.serve_took \
  '        self.observe_service(node, parent, queue_slot, &packet, pfc_transition, row)?;
        let suffix' \
  '        self.observe_service(node, parent, queue_slot, &packet, pfc_transition, row)?;
        record::departure(self, node.id, packet, parent.key)?;
        let suffix' ''
# A Swift receiver records the answer that it sends, not the data again.
mutate record-swift-answer executor/src/scalar/host.rs SwiftData.swift_data_does \
  '            record::sourced(self, node.id, reply)?;
            if out.schedule_ready {' \
  '            record::sourced(self, node.id, packet)?;
            if out.schedule_ready {' ''
# The class of a flow's replies is below 8.
mutate reply-class executor/src/validate/flows.rs TableChecks.flows_classed \
  '    if flow.feedback_priority > 7 {' '    if flow.feedback_priority > 8 {' ''
# The link of a switch port starts at the LP of the port.
mutate foreign-port executor/src/validate/ports.rs TableChecks.ports_homed \
  '    if link.source != owner.id {' '    if link.source != link.source {' ''
# The lane check runs for each PFC monitor of a port, also for the first one.
mutate first-monitor executor/src/validate/monitors.rs MonitorLanes.paused_queue_lanes \
  '    let mut next = 0;
    while next < state.ingresses.len() {
        let ingress = &state.ingresses[next];
        let lane = pfc::lane(' \
  '    let mut next = 1;
    while next < state.ingresses.len() {
        let ingress = &state.ingresses[next];
        let lane = pfc::lane(' ''
# The reply channels are needed as long as the image has data of the flow.
mutate silent-replies executor/src/validate/packets.rs PacketWalks.sent_of \
  '        let live = live || caused || data(flow.id);' \
  '        let live = live || caused || (caused && data(flow.id));' ''
# The LP after a link inside a route is a switch.
mutate inner-host executor/src/validate/route.rs Returned.hop_relays \
  '    if !last && !forwards(nodes, target) {' '    if !last && !forwards(nodes, link.source) {' ''
# Feedback of Swift arms the timers with the token of the sender.
mutate swift-feedback-token executor/src/scalar/host.rs SwiftFeedback.swift_heard \
  '                token,
                out.tick_ns,' \
  '                packet.id,
                out.tick_ns,' ''
# The drain timer of a receiver names its token and is a pacing timer.
mutate swift-drain-token executor/src/scalar/host.rs SwiftData.swift_data_does \
  'payload: out.drain_token,' 'payload: packet.id,' ''
mutate swift-drain-kind executor/src/scalar/host.rs SwiftDrain.drain_does \
  '        let tick = ChildEmission {
            target: node.id,
            kind: EventKind::PacingTimer,' \
  '        let tick = ChildEmission {
            target: node.id,
            kind: EventKind::TxReady,' ''
# A drain timer goes to the receiver and not to a sender.
mutate swift-drain-route executor/src/scalar.rs SwiftRoutes.swift_drain \
  'return self.host_swift_drain_timer(node, parent, packet, children);' \
  'return self.host_swift_pacing_timer(node, parent, packet, children);' ''
# The time stamp goes into the packet that starts service.
mutate swift-stamp-packet executor/src/scalar/host.rs SwiftReady.swift_ready_routes \
  '        let in_service = state.in_service;' \
  '        let in_service = state.queue.front().copied();' ''
# A released TCP stage fills its first window.
mutate tcp-stage-window executor/src/scalar/host.rs StageBurst.burst \
  '                match self.prepare_tcp_attempts(node, flow, now, tcp::Request::START) {' \
  '                match self.prepare_tcp_attempts(node, flow, now, tcp::Request { fill: false, ..tcp::Request::START }) {' \
  'Application type mismatch'
# The acknowledgment of the last byte ends the pair with the bytes of the acknowledged segment.
mutate tcp-stage-end executor/src/scalar/host.rs TcpAck.credited \
  '                acknowledgment,
                header.echoed_sent_time_ns,
                header.acknowledged_bytes,
                &mut stage_causes,' \
  '                acknowledgment,
                header.echoed_sent_time_ns,
                acknowledgment,
                &mut stage_causes,' 'Type mismatch'
# The stages that an acknowledgment made ready start in the same call.
mutate tcp-stage-start executor/src/scalar/host.rs TcpAck.credited \
  '            self.install_tcp_attempts::<SPRAY>(node, parent, plan, children)?;
        }
        self.activate_causes::<SPRAY>(node, parent, stage_causes, children)' \
  '            self.install_tcp_attempts::<SPRAY>(node, parent, plan, children)?;
        }
        self.activate_causes::<SPRAY>(node, parent, PendingCauses::default(), children)' ''
# The stages at a TCP receiver count the bytes that the frontier passed.
mutate tcp-stage-bytes executor/src/scalar/host.rs TcpData.tcp_received \
  '                    advance: advanced,' '                    advance: packet.size_bytes,' ''
