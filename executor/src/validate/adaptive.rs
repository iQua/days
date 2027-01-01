//! What an image needs under adaptive routing, and the consistency of a switch at a checkpoint.

use crate::adaptive::{AdaptiveState, next_hops, switch_valid};
use crate::spray::{SprayFabric, SprayImage};
use crate::{LinkDescriptor, LinkId, SimulationImage, SwitchQueueState, SwitchState};

/// The first rule of adaptive routing that an image breaks. Its plan and the links of its fabric
/// are valid. [`super::spray`] refuses Swift, HPCC, Falcon and Go-back-N.
pub(super) fn refusal(im: &SimulationImage, plan: &SprayImage) -> Option<&'static str> {
    if !plan.adaptive() {
        return if plan.switches.is_empty() {
            None
        } else {
            Some("only Adaptive routing keeps choices of switches")
        };
    }
    if im.has_plb() {
        return Some("Adaptive routing cannot be used with PLB");
    }
    if im.has_bbr() {
        return Some("Adaptive routing cannot be used with BBR");
    }
    if crate::device_pfc::image_has_credit(im) {
        return Some("Adaptive routing cannot be used with link credits");
    }
    if has_pfc(&im.switch_states) {
        return Some("Adaptive routing cannot be used with PFC");
    }
    let fabric = &plan.fabric;
    if !uniform(&im.links, &fabric.link_a, &fabric.link_b)
        || !uniform(&im.links, &fabric.link_c, &fabric.link_d)
    {
        return Some("Adaptive routing needs equal rates and delays in each stage of the fabric");
    }
    if plan.switches.len() != im.switch_states.len()
        || !switches_valid(fabric, &im.switch_states, &plan.switches)
    {
        return Some("invalid Adaptive state of a switch");
    }
    None
}

/// PFC always has a monitor at a switch. A host has PFC state also for its queue pairs alone.
fn has_pfc(switches: &[SwitchState]) -> bool {
    let mut i = 0;
    while i < switches.len() {
        if monitors(&switches[i].queues) {
            return true;
        }
        i += 1;
    }
    false
}

fn monitors(queues: &[SwitchQueueState]) -> bool {
    let mut i = 0;
    while i < queues.len() {
        if queues[i].pfc_state().is_some() {
            return true;
        }
        i += 1;
    }
    false
}

/// The cables of one stage are alike in both directions.
fn uniform(links: &[LinkDescriptor], up: &[LinkId], down: &[LinkId]) -> bool {
    if up.is_empty() {
        return true;
    }
    let first = &links[up[0].0 as usize];
    alike(links, up, first) && alike(links, down, first)
}

fn alike(links: &[LinkDescriptor], ids: &[LinkId], first: &LinkDescriptor) -> bool {
    let mut i = 0;
    while i < ids.len() {
        let link = &links[ids[i].0 as usize];
        if link.rate_bps != first.rate_bps || link.propagation_ns != first.propagation_ns {
            return false;
        }
        i += 1;
    }
    true
}

/// Each state slot belongs to the switch with its number in the fabric.
fn switches_valid(
    fabric: &SprayFabric,
    switches: &[SwitchState],
    memory: &[AdaptiveState],
) -> bool {
    let mut i = 0;
    while i < switches.len() {
        if switches[i].physical_switch != i as u64
            || !state_valid(fabric, i as u32, switches[i].arrived_packets, memory[i])
        {
            return false;
        }
        i += 1;
    }
    true
}

/// Every switch that ever has a choice has it towards the first or last leaf.
/// All such choices have identical candidates (AdaptiveSpec.nextHops_choice).
/// A full counter is a legal cut. The next decision will fail without wrapping.
pub const fn state_valid(
    fabric: &SprayFabric,
    switch: u32,
    arrived_packets: u64,
    state: AdaptiveState,
) -> bool {
    if state.decisions > arrived_packets || !switch_valid(fabric, switch) {
        return false;
    }
    let Some(memory) = state.memory else {
        return state.decisions == 0;
    };
    let first = next_hops(fabric, switch, 0);
    let hops = if first.count > 1 {
        first
    } else {
        next_hops(fabric, switch, fabric.param_a - 1)
    };
    state.decisions > 0
        && hops.count > 1
        && memory >= hops.first
        && memory - hops.first < hops.count
}
