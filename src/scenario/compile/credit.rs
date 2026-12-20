//! Admission and monitor selection for packet credit domains.

use super::{CreditLowering, TopologyProfile};

pub(super) enum Setting {
    Grant,
    Unit,
    Threshold,
    Oversized(u64),
}

pub(super) fn settings(
    initial_credits: u64,
    unit_bytes: u64,
    coalesce: Option<u64>,
) -> Result<CreditLowering, Setting> {
    let coalesce_units = coalesce.unwrap_or(1);
    if initial_credits == 0 {
        return Err(Setting::Grant);
    }
    if unit_bytes == 0 {
        return Err(Setting::Unit);
    }
    if coalesce_units == 0 {
        return Err(Setting::Threshold);
    }
    if coalesce_units > initial_credits {
        return Err(Setting::Oversized(coalesce_units));
    }
    Ok(CreditLowering {
        initial_credits,
        unit_bytes,
        coalesce_units,
    })
}

pub(super) fn topology(
    profile: TopologyProfile,
    nodes: usize,
    edges: usize,
    components: impl FnOnce() -> usize,
) -> bool {
    if nodes <= 1 {
        return true;
    }
    match profile {
        TopologyProfile::FatTree { .. } | TopologyProfile::Rail(_) => true,
        TopologyProfile::Torus | TopologyProfile::Dragonfly { .. } => false,
        TopologyProfile::Custom => edges + components() == nodes,
    }
}

pub(super) enum PathError {
    Identity,
    FatTree,
    Rail,
    Repeated(u64),
}

/// Carry the last tier and whether a descent has already occurred.
fn advance(
    previous: Option<(u8, bool)>,
    tier: u8,
    violation: PathError,
) -> Result<Option<(u8, bool)>, PathError> {
    if let Some((prev, descending)) = previous {
        if tier == prev || (descending && tier > prev) {
            return Err(violation);
        }
        return Ok(Some((tier, tier < prev)));
    }
    Ok(Some((tier, false)))
}

/// The first link starts at a host. Check the physical switches at the
/// remaining link sources in order, with no intermediate path allocation.
pub(super) fn route<L: Copy>(
    profile: TopologyProfile,
    path: &[L],
    switch_at: impl Fn(L) -> Option<u64>,
    mut insert: impl FnMut(u64) -> bool,
) -> Result<(), PathError> {
    let mut previous = None;
    let mut i = 1;
    while i < path.len() {
        let link = path[i];
        i += 1;
        let Some(switch) = switch_at(link) else {
            continue;
        };
        let (tier, violation) = match profile {
            TopologyProfile::FatTree {
                edge_switches,
                aggregation_switches,
                ..
            } => {
                let tier = if switch < edge_switches {
                    0
                } else if switch < edge_switches.saturating_add(aggregation_switches) {
                    1
                } else {
                    2
                };
                (tier, PathError::FatTree)
            }
            TopologyProfile::Rail(rail) => {
                if switch > u64::from(u32::MAX) {
                    return Err(PathError::Identity);
                }
                (u8::from(!rail.is_asw(switch as u32)), PathError::Rail)
            }
            TopologyProfile::Custom => {
                if !insert(switch) {
                    return Err(PathError::Repeated(switch));
                }
                continue;
            }
            TopologyProfile::Torus | TopologyProfile::Dragonfly { .. } => {
                unreachable!("rejected by validate_credit_topology_scope")
            }
        };
        previous = advance(previous, tier, violation)?;
    }
    Ok(())
}

/// Each input is monitored at the queue for its next hop. Multiple flows
/// and directions can declare the same pair in the caller's ordered set.
pub(super) fn monitors<L: Copy, N>(
    route: &[L],
    reverse: &[L],
    feedback: bool,
    source: impl Fn(L) -> (N, bool),
    mut add: impl FnMut(L, N),
) {
    pairs(route, &source, &mut add);
    if feedback {
        pairs(reverse, &source, &mut add);
    }
}

fn pairs<L: Copy, N>(route: &[L], source: &impl Fn(L) -> (N, bool), add: &mut impl FnMut(L, N)) {
    let mut i = 1;
    while i < route.len() {
        let (downstream, switch) = source(route[i]);
        if switch {
            add(route[i - 1], downstream);
        }
        i += 1;
    }
}
