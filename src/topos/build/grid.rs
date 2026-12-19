//! Structural pairing in attachment-switch rank and host ordinal coordinates.

use thiserror::Error;

use super::{HostAttachment, PairingPolicy};

/// Sort the attachments by switch and the resulting positions by host ID.
pub(crate) trait GridSort {
    fn by_switch(&self, entries: &[HostAttachment]) -> Vec<HostAttachment>;
    fn by_host(&self, grid: &[HostAttachment]) -> Vec<usize>;
}

pub(crate) struct StdGridSort;

impl GridSort for StdGridSort {
    fn by_switch(&self, entries: &[HostAttachment]) -> Vec<HostAttachment> {
        let mut grid = entries.to_vec();
        grid.sort_unstable_by_key(|a| (a.switch_id, a.host_id));
        grid
    }

    fn by_host(&self, grid: &[HostAttachment]) -> Vec<usize> {
        let mut positions: Vec<_> = (0..grid.len()).collect();
        positions.sort_unstable_by_key(|&i| grid[i].host_id);
        positions
    }
}

#[derive(Debug, Error)]
pub(crate) enum GridError {
    #[error("structural pairing requires at least one host attachment")]
    Empty,
    #[error("structural pairing requires the same host count on every attachment switch")]
    Ragged,
    #[error("structural flow-set count {count} exceeds the {hosts} configured host attachments")]
    TooManySources { count: usize, hosts: usize },
    #[error("random pairing is not a structural policy")]
    Random,
    #[error("SwitchOffsetHalf pairing requires an even attachment-switch count, got {0}")]
    OddSwitches(usize),
    #[error("SameSwitchNext pairing requires at least two hosts per attachment switch")]
    TooFewOrdinals,
}

fn first_width(grid: &[HostAttachment]) -> usize {
    let mut width = 1;
    while width < grid.len() && grid[width].switch_id == grid[0].switch_id {
        width += 1;
    }
    width
}

// The switch must change at every row boundary and nowhere else.
fn uniform(grid: &[HostAttachment], width: usize) -> bool {
    let mut valid = grid.len().is_multiple_of(width);
    let mut i = 1;
    while valid && i < grid.len() {
        let changed = grid[i].switch_id != grid[i - 1].switch_id;
        valid = changed == i.is_multiple_of(width);
        i += 1;
    }
    valid
}

fn partner(i: usize, hosts: usize, width: usize, across: bool) -> usize {
    if across {
        let half = hosts / 2;
        if i < half { i + half } else { i - half }
    } else {
        let next = i + 1;
        if next.is_multiple_of(width) {
            next - width
        } else {
            next
        }
    }
}

fn prefix(
    grid: &[HostAttachment],
    positions: &[usize],
    width: usize,
    across: bool,
    count: usize,
) -> Vec<(usize, usize)> {
    let mut out = Vec::with_capacity(count);
    while out.len() < count {
        let i = positions[out.len()];
        let j = partner(i, grid.len(), width, across);
        out.push((grid[i].host_id, grid[j].host_id));
    }
    out
}

pub(crate) fn pairs(
    order: &impl GridSort,
    entries: &[HostAttachment],
    policy: PairingPolicy,
    count: usize,
) -> Result<Vec<(usize, usize)>, GridError> {
    if entries.is_empty() {
        return Err(GridError::Empty);
    }
    let grid = order.by_switch(entries);
    let width = first_width(&grid);
    if !uniform(&grid, width) {
        return Err(GridError::Ragged);
    }
    let hosts = grid.len();
    if count > hosts {
        return Err(GridError::TooManySources { count, hosts });
    }
    let switches = hosts / width;
    let across = match policy {
        PairingPolicy::Random => return Err(GridError::Random),
        PairingPolicy::SwitchOffsetHalf if !switches.is_multiple_of(2) => {
            return Err(GridError::OddSwitches(switches));
        }
        PairingPolicy::SameSwitchNext if width < 2 => return Err(GridError::TooFewOrdinals),
        PairingPolicy::SwitchOffsetHalf => true,
        PairingPolicy::SameSwitchNext => false,
    };

    let positions = order.by_host(&grid);
    Ok(prefix(&grid, &positions, width, across, count))
}
