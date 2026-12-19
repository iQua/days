//! The FatTree builder's admission, cables and host attachments.
//!
//! The k-ary fat tree has `k²/2` edge switches, as many aggregation switches and `k²/4` cores,
//! numbered in that order. Edge switch `e` links the `k/2` aggregation switches of its pod
//! `e / (k/2)`, and aggregation switch `a` links row `a mod (k/2)` of the core grid. The graph
//! numbers switches and cables in 32 bits, so every count must fit.

use super::HostAttachment;

/// Why a FatTree configuration is refused, in the order the builder checks.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Refusal {
    /// `k` does not fit 32 bits.
    Wide,
    Odd,
    Zero,
    /// `hosts_per_edge` is outside `1..=k/2`.
    Hosts,
    /// `k²` does not fit 32 bits.
    Layer,
    /// The switch count `k² + k²/4` does not fit 32 bits.
    Switches,
    /// The cable count `k³/2` does not fit 32 bits.
    Cables,
}

/// The admitted tree as `(edge switches, cores, cables)`, or the first refusal.
pub(super) fn admission(k: usize, hosts_per_edge: usize) -> Result<(u32, u32, u32), Refusal> {
    if k > u32::MAX as usize {
        return Err(Refusal::Wide);
    }
    let k = k as u32;
    if !k.is_multiple_of(2) {
        return Err(Refusal::Odd);
    }
    if k == 0 {
        return Err(Refusal::Zero);
    }
    if hosts_per_edge == 0 || hosts_per_edge > (k / 2) as usize {
        return Err(Refusal::Hosts);
    }
    let Some(square) = k.checked_mul(k) else {
        return Err(Refusal::Layer);
    };
    let cores = square / 4;
    if square.checked_add(cores).is_none() {
        return Err(Refusal::Switches);
    }
    let leaves = square / 2;
    let Some(cables) = leaves.checked_mul(k) else {
        return Err(Refusal::Cables);
    };
    Ok((leaves, cores, cables))
}

/// Every cable of the fat tree with `leaves` edge switches and pods of `width`: each edge switch
/// to its pod's aggregation switches, then each aggregation switch to its core row, in switch and
/// port order.
pub(super) fn cables(leaves: u32, width: u32, count: usize) -> Vec<(u32, u32)> {
    let mut cables = Vec::with_capacity(count);
    let mut edge = 0;
    while edge < leaves {
        cables = uplinks(cables, edge, leaves + edge / width * width, width);
        edge += 1;
    }
    let mut aggregation = 0;
    while aggregation < leaves {
        let row = 2 * leaves + aggregation % width * width;
        cables = uplinks(cables, leaves + aggregation, row, width);
        aggregation += 1;
    }
    cables
}

/// `cables` with switch `from` linked to each of the `width` switches from `first` on.
fn uplinks(mut cables: Vec<(u32, u32)>, from: u32, first: u32, width: u32) -> Vec<(u32, u32)> {
    let mut offset = 0;
    while offset < width {
        cables.push((from, first + offset));
        offset += 1;
    }
    cables
}

/// `hosts` followed by `hosts_per_switch` hosts on each of `switch_count` switches, numbered
/// ordinal-major: host `ordinal · switch_count + switch` attaches to `switch`. Every builder that
/// attaches a uniform number of hosts to its leaf switches numbers them this way. The caller
/// checks that the host count fits.
pub(super) fn attachments(
    mut hosts: Vec<HostAttachment>,
    switch_count: usize,
    hosts_per_switch: usize,
) -> Vec<HostAttachment> {
    let mut ordinal = 0;
    while ordinal < hosts_per_switch {
        hosts = rack(hosts, ordinal * switch_count, switch_count);
        ordinal += 1;
    }
    hosts
}

/// `hosts` followed by host `base + switch` on each of `switch_count` switches.
fn rack(mut hosts: Vec<HostAttachment>, base: usize, switch_count: usize) -> Vec<HostAttachment> {
    let mut switch_id = 0;
    while switch_id < switch_count {
        hosts.push(HostAttachment {
            host_id: base + switch_id,
            switch_id,
        });
        switch_id += 1;
    }
    hosts
}
