//! The delay-only segments shared by workload lowering paths.

use crate::scenario::collective_shapes::CollectiveShape;
use crate::topos::rail::ServerLocality;

/// Compute delay and server-local collectives accumulated before an operation boundary.
#[derive(Default)]
pub(super) struct PendingSegment {
    delay_ns: u64,
    local_ops: Vec<usize>,
}

impl PendingSegment {
    #[inline]
    pub(super) fn add_delay(&mut self, ns: u64) -> Option<()> {
        self.delay_ns = self.delay_ns.checked_add(ns)?;
        Some(())
    }

    #[inline]
    pub(super) fn add_local(&mut self, op: usize) {
        self.local_ops.push(op);
    }

    /// Take a nonempty segment and reset the accumulator for the next boundary.
    #[inline]
    pub(super) fn take(&mut self) -> Option<(u64, Vec<usize>)> {
        if self.delay_ns == 0 && self.local_ops.is_empty() {
            return None;
        }
        Some((
            std::mem::take(&mut self.delay_ns),
            std::mem::take(&mut self.local_ops),
        ))
    }
}

pub(super) enum DelayOverflow {
    LocalCollective,
    Segment,
}

/// Concurrent same-server sends sharing a rank's NVLink port per fused step:
/// `ranks - 1` peer sends for a uniform all-to-all, or `channels` for a ring.
#[inline]
pub(super) const fn local_port_concurrency(
    shape: CollectiveShape,
    ranks: u32,
    channels: u32,
) -> u32 {
    match shape {
        CollectiveShape::AllToAll => ranks.saturating_sub(1),
        CollectiveShape::AllGather
        | CollectiveShape::ReduceScatter
        | CollectiveShape::AllReduce => channels,
    }
}

/// Add the server-local costs in issue order. Each shape supplies steps, message bytes and port concurrency.
#[inline]
pub(super) fn fused_duration_ns(
    mut duration_ns: u64,
    local_shapes: impl Iterator<Item = (u32, u64, u32)>,
    locality: &ServerLocality,
    mtu_bytes: u64,
) -> Result<u64, DelayOverflow> {
    for (steps, message_bytes, port_concurrency) in local_shapes {
        let delay = locality
            .single_server_collective_delay_ns(
                u64::from(steps),
                message_bytes,
                u64::from(port_concurrency),
                mtu_bytes,
            )
            .ok_or(DelayOverflow::LocalCollective)?;
        duration_ns = duration_ns
            .checked_add(delay)
            .ok_or(DelayOverflow::Segment)?;
    }
    Ok(duration_ns)
}
