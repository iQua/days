//! DRILL(2, 1), as specified in Proof/Adaptive/Spec.lean. Data and feedback
//! share one switch state. Link-local control frames never enter this rule.

// Aeneas does not model the question-mark operator on Option.
#![allow(clippy::question_mark)]

use crate::LinkId;
use crate::spray::{SprayFabric, SprayFabricKind, hash2};

/// The two hash domains, "DRILL_S1" and "DRILL_S2".
pub const TAG_FIRST: u64 = 0x4452_494c_4c5f_5331;
pub const TAG_SECOND: u64 = 0x4452_494c_4c5f_5332;

/// One per physical switch, independent of destination and flow count.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct AdaptiveState {
    /// The physical switch at the far end of the last chosen uplink.
    pub memory: Option<u32>,
    pub decisions: u64,
}

/// Both fabrics number shortest next hops consecutively in ascending order.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NextHops {
    pub first: u32,
    pub count: u32,
}

/// Direct delivery leaves the state unchanged. Only Compare needs queue reads.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Route {
    Host(u64),
    Switch(u32),
    Compare(u32, u32),
}

/// Check the switch number and that every candidate fits in a port word.
/// The fabric's wiring is checked once at admission.
pub(crate) const fn switch_valid(fabric: &SprayFabric, switch: u32) -> bool {
    let a = fabric.param_a as u64;
    let b = fabric.param_b as u64;
    let nodes = match fabric.kind {
        SprayFabricKind::FatTree => 2 * a + b * b,
        SprayFabricKind::Rail => a + b,
    };
    a > 0 && b > 0 && nodes <= 0x1_0000_0000 && (switch as u64) < nodes
}

/// Next switches, not complete paths. A cross-pod packet draws separately
/// at the leaf and at the aggregation switch, each from just one row.
pub const fn next_hops(fabric: &SprayFabric, switch: u32, leaf: u32) -> NextHops {
    let leaves = fabric.param_a;
    let width = fabric.param_b;
    if leaf >= leaves || switch == leaf || !switch_valid(fabric, switch) {
        return NextHops { first: 0, count: 0 };
    }
    match fabric.kind {
        SprayFabricKind::Rail => {
            if switch < leaves {
                NextHops {
                    first: leaves,
                    count: width,
                }
            } else {
                NextHops {
                    first: leaf,
                    count: 1,
                }
            }
        }
        SprayFabricKind::FatTree => {
            if switch < leaves {
                NextHops {
                    first: leaves + switch / width * width,
                    count: width,
                }
            } else if switch < 2 * leaves {
                let row = switch - leaves;
                if row / width == leaf / width {
                    NextHops {
                        first: leaf,
                        count: 1,
                    }
                } else {
                    NextHops {
                        first: 2 * leaves + row % width * width,
                        count: width,
                    }
                }
            } else {
                NextHops {
                    first: leaves + leaf / width * width + (switch - 2 * leaves) / width,
                    count: 1,
                }
            }
        }
    }
}

/// Draw two distinct positions by skipping the first in the second draw.
pub const fn samples(seed: u64, switch: u32, decisions: u64, count: u32) -> Option<(u32, u32)> {
    if count < 2 {
        return None;
    }
    let i = hash2(seed, TAG_FIRST, switch as u64, decisions) % count as u64;
    let j = hash2(seed, TAG_SECOND, switch as u64, decisions) % (count - 1) as u64;
    Some((i as u32, if j < i { j as u32 } else { (j + 1) as u32 }))
}

/// Probe for an arriving packet. The target is the receiver for data and the
/// sender for feedback. Read the loads only for a pair, then call [`choose`].
pub const fn route(
    fabric: &SprayFabric,
    seed: u64,
    switch: u32,
    decisions: u64,
    host: u64,
    leaf: u32,
) -> Option<Route> {
    if switch == leaf {
        return Some(Route::Host(host));
    }
    let hops = next_hops(fabric, switch, leaf);
    if hops.count == 1 {
        return Some(Route::Switch(hops.first));
    }
    if decisions == u64::MAX {
        return None;
    }
    let Some((i, j)) = samples(seed, switch, decisions, hops.count) else {
        return None;
    };
    Some(Route::Compare(hops.first + i, hops.first + j))
}

/// The place of `port` among the uplinks of `switch`, in ascending order.
pub const fn uplink_position(fabric: &SprayFabric, switch: u32, port: u32) -> u32 {
    if switch < fabric.param_a {
        (port - fabric.param_a) % fabric.param_b
    } else {
        (port - 2 * fabric.param_a) % fabric.param_b
    }
}

/// The link from `switch` to `port`, which [`next_hops`] has offered beside others.
pub fn uplink(fabric: &SprayFabric, switch: u32, port: u32) -> Option<LinkId> {
    let position = uplink_position(fabric, switch, port) as u64;
    let width = fabric.param_b as u64;
    let (table, row) = if switch < fabric.param_a {
        (&fabric.link_a, switch as u64)
    } else {
        (&fabric.link_c, (switch - fabric.param_a) as u64)
    };
    let index = (row * width + position) as usize;
    if index < table.len() {
        Some(table[index])
    } else {
        None
    }
}

/// The rank of the path of a packet to `leaf` after `switch` has chosen `port`. It keeps every
/// earlier choice, and no later one lowers it. Between two pods of a fat tree, the leaf switch
/// chooses the first digit of the rank and the aggregation switch the second.
pub const fn refine(fabric: &SprayFabric, switch: u32, leaf: u32, rank: u32, port: u32) -> u32 {
    let position = uplink_position(fabric, switch, port);
    let width = fabric.param_b;
    if switch >= fabric.param_a {
        rank / width * width + position
    } else if matches!(fabric.kind, SprayFabricKind::FatTree) && switch / width != leaf / width {
        position * width
    } else {
        position
    }
}

/// Commit the choice before admission, even on a drop. Each current load
/// includes all waiting classes and the entire packet in service. With no
/// memory, the final argument is ignored.
pub const fn choose(
    state: AdaptiveState,
    first: u32,
    second: u32,
    first_bytes: u64,
    second_bytes: u64,
    memory_bytes: u64,
) -> Option<(u32, AdaptiveState)> {
    if state.decisions == u64::MAX {
        return None;
    }
    let (best, bytes) = if second_bytes < first_bytes {
        (second, second_bytes)
    } else {
        (first, first_bytes)
    };
    let out = match state.memory {
        Some(port) if memory_bytes < bytes => port,
        _ => best,
    };
    Some((
        out,
        AdaptiveState {
            memory: Some(out),
            decisions: state.decisions + 1,
        },
    ))
}

fn port_asks(queue: &crate::SwitchQueueState, link: LinkId, priority: usize) -> bool {
    match queue.pfc_state() {
        None => false,
        Some(state) => {
            let mut j = 0;
            while j < state.ingresses.len() && state.ingresses[j].controlled_link != link {
                j += 1;
            }
            j < state.ingresses.len() && state.ingresses[j].pause_asserted[priority]
        }
    }
}

/// Number of ports asking for a pause of this link and priority. Only consulted on a
/// crossing or when validating a held pause. Each port has at most one such monitor.
pub(crate) fn pause_requests(
    queues: &[crate::SwitchQueueState],
    link: LinkId,
    priority: usize,
) -> usize {
    let mut requests = 0;
    let mut i = 0;
    while i < queues.len() {
        if port_asks(&queues[i], link, priority) {
            requests += 1;
        }
        i += 1;
    }
    requests
}
