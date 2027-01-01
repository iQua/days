//! The choice of a switch under adaptive routing (R27), before its port admits the packet.
//!
//! The choice sets the rank of the packet's path, from which every handler finds the port. So the
//! handlers of a switch are those of the other policies.

use super::switch::serving_queue;
use super::*;
use crate::adaptive::{AdaptiveState, Route, choose, refine, route, uplink};
use crate::spray::SprayFabric;

/// The number of `node` in the fabric, and its switch state here.
#[derive(Clone, Copy)]
struct Chooser {
    switch: u32,
    slot: usize,
}

impl TransitionState<'_> {
    /// With several shortest ways on, chooses one for the packet that arrives at `node`.
    #[inline(always)]
    pub(super) fn adaptive_choice(
        &mut self,
        node: NodeDescriptor,
        payload: PayloadId,
    ) -> Result<(), ExecutionError> {
        match &self.image.spray {
            Some(plan) if plan.adaptive() => self.choose_uplink(node, payload),
            _ => Ok(()),
        }
    }

    #[inline(never)]
    fn choose_uplink(
        &mut self,
        node: NodeDescriptor,
        payload: PayloadId,
    ) -> Result<(), ExecutionError> {
        let Some(plan) = &self.image.spray else {
            return Ok(());
        };
        let slot = self.local_state_slot(node)?;
        let at = Chooser {
            switch: node.state_slot,
            slot,
        };
        let packet = self.packet(payload)?;
        // A link-local frame has no path rank and never makes a routing decision.
        if packet.kind.is_control_frame() {
            return Ok(());
        }
        let ends = &plan.flows[packet.flow.0 as usize];
        let (_, end) = ends.slots(!packet.kind.travels_forward());
        let leaf = plan.fabric.host_switch[end];
        let state = self.adaptive_state(slot, node.id)?;
        let seed = self.image.seed;
        let (first, second) = match route(
            &plan.fabric,
            seed,
            at.switch,
            state.decisions,
            end as u64,
            leaf,
        ) {
            Some(Route::Compare(first, second)) => (first, second),
            Some(_) => return Ok(()),
            None => return Err(ExecutionError::CounterOverflow(node.id)),
        };
        let first_bytes = self.uplink_load(&plan.fabric, at, first, node.id)?;
        let second_bytes = self.uplink_load(&plan.fabric, at, second, node.id)?;
        let memory_bytes = match state.memory {
            Some(port) => self.uplink_load(&plan.fabric, at, port, node.id)?,
            None => 0,
        };
        let Some((port, next)) = choose(
            state,
            first,
            second,
            first_bytes,
            second_bytes,
            memory_bytes,
        ) else {
            return Err(ExecutionError::CounterOverflow(node.id));
        };
        let Some(rank) = self.spray_packet_choice(payload) else {
            return Err(ExecutionError::UnknownPacket(payload));
        };
        self.install_spray_choice(payload, refine(&plan.fabric, at.switch, leaf, rank, port));
        if let Some(runtime) = &mut self.spray {
            runtime.switches[slot] = next;
        }
        Ok(())
    }

    fn adaptive_state(&self, slot: usize, node: NodeId) -> Result<AdaptiveState, ExecutionError> {
        match &self.spray {
            Some(runtime) if slot < runtime.switches.len() => Ok(runtime.switches[slot]),
            _ => Err(ExecutionError::InvalidSchedulerState(node)),
        }
    }

    /// The bytes at the port of `at` to the switch `port`: those of all classes that wait, and the
    /// whole packet in service until its last bit has left.
    fn uplink_load(
        &self,
        fabric: &SprayFabric,
        at: Chooser,
        port: u32,
        node: NodeId,
    ) -> Result<u64, ExecutionError> {
        let link = uplink(fabric, at.switch, port);
        let queues = &self.switch_states[at.slot].queues;
        let queue_slot = port_slot(queues, link);
        if queue_slot >= queues.len() {
            return Err(ExecutionError::MissingSwitchQueue {
                node,
                egress_link: link,
            });
        }
        let queue = &queues[queue_slot];
        let high = match queue.trim_state() {
            Some(trim) => trim.high_bytes,
            None => 0,
        };
        let on_the_wire = match queue.in_service {
            Some(payload) => self.sent_bytes(link, payload)?,
            None => 0,
        };
        let waiting = self.switch_queue_bytes[at.slot][queue_slot];
        Ok(waiting + high + on_the_wire)
    }

    /// The size of the packet that this switch sends over `link`. With no propagation delay, the
    /// next switch can have trimmed it in the nanosecond in which its last bit leaves. In a round,
    /// this switch can also have trimmed it, before the one before has counted its transmission as
    /// complete: then two switches send it, and the next is not one of them.
    fn sent_bytes(&self, link: Option<LinkId>, payload: PayloadId) -> Result<u64, ExecutionError> {
        let Some(packet) = self.packets.get(&payload) else {
            return Err(ExecutionError::UnknownPacket(payload));
        };
        if let (Some(link), true) = (link, packet.before_trim != 0) {
            let next = self.image.links[link.0 as usize].target;
            let slot = self.image.nodes[next.0 as usize].state_slot as usize;
            let queues = &self.switch_states[slot].queues;
            if packet.transmitters == 1 || serving_queue(queues, payload) < queues.len() {
                return Ok(packet.before_trim as u64);
            }
        }
        Ok(packet.descriptor.size_bytes)
    }
}
