//! The delay-only segments shared by workload lowering paths.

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

/// Add the server-local costs in issue order. Each shape supplies steps, message bytes and channels.
#[inline]
pub(super) fn fused_duration_ns(
    mut duration_ns: u64,
    local_shapes: impl Iterator<Item = (u32, u64, u32)>,
    locality: &ServerLocality,
    mtu_bytes: u64,
) -> Result<u64, DelayOverflow> {
    for (steps, message_bytes, channels) in local_shapes {
        let delay = locality
            .single_server_collective_delay_ns(
                u64::from(steps),
                message_bytes,
                u64::from(channels),
                mtu_bytes,
            )
            .ok_or(DelayOverflow::LocalCollective)?;
        duration_ns = duration_ns
            .checked_add(delay)
            .ok_or(DelayOverflow::Segment)?;
    }
    Ok(duration_ns)
}
