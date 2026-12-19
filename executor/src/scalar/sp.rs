//! Static priority. The physical deque stays sorted across a wrap.

use super::{ExecutionError, FlowId, NodeId, PayloadId, scheduler_class};

/// Equal priorities stay ahead, including ties between different classes.
// Keep this loop out of the large dispatcher so both lookups can inline.
#[inline(never)]
pub(super) fn rank(
    node: NodeId,
    priorities: &[u64],
    incoming: FlowId,
    left: &[PayloadId],
    right: &[PayloadId],
    flow: impl Fn(PayloadId) -> Option<FlowId>,
) -> Result<usize, ExecutionError> {
    let class = scheduler_class(incoming, priorities.len())
        .ok_or(ExecutionError::InvalidSchedulerState(node))?;
    let priority = priorities[class];
    let pos = scan(node, priorities, priority, left, &flow)?;
    if pos < left.len() {
        return Ok(pos);
    }
    Ok(pos + scan(node, priorities, priority, right, &flow)?)
}

#[inline(always)]
fn scan(
    node: NodeId,
    priorities: &[u64],
    incoming: u64,
    part: &[PayloadId],
    flow: &impl Fn(PayloadId) -> Option<FlowId>,
) -> Result<usize, ExecutionError> {
    let mut i = 0;
    while i < part.len() {
        let id = part[i];
        let queued = flow(id).ok_or(ExecutionError::UnknownPacket(id))?;
        let class = scheduler_class(queued, priorities.len())
            .ok_or(ExecutionError::InvalidSchedulerState(node))?;
        if priorities[class] < incoming {
            break;
        }
        i += 1;
    }
    Ok(i)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rank_keeps_the_lookup_inline_and_the_loop_out_of_dispatch() {
        let source = include_str!("sp.rs").split("#[cfg(test)]").next().unwrap();
        assert!(source.contains("#[inline(never)]\npub(super) fn rank("));
        assert!(source.contains("#[inline(always)]\nfn scan("));
        let (_, rank) = include_str!("../scalar.rs")
            .split_once("sp::rank(")
            .unwrap();
        let (lookup, _) = rank.split_once("|id|").unwrap();
        assert!(lookup.trim_end().ends_with("#[inline(always)]"));
    }

    #[test]
    fn rank_keeps_ties_and_stops_at_the_first_lower_or_missing_packet() {
        let node = NodeId(2);
        let queue = [0, 1, 2, 3, 4].map(PayloadId);
        let priorities = [u64::MAX, 7, 7, 0, 0];
        for split in 0..=queue.len() {
            let (left, right) = queue.split_at(split);
            let position = |flow, missing| {
                rank(node, &priorities, FlowId(flow), left, right, |id| {
                    (id.0 != missing).then_some(FlowId(id.0))
                })
            };
            assert_eq!(position(5, 2), Ok(1));
            assert_eq!(position(7, 4), Ok(3));
            assert_eq!(position(3, 5), Ok(5));
            assert_eq!(
                position(2, 2),
                Err(ExecutionError::UnknownPacket(PayloadId(2)))
            );
        }
    }
}
