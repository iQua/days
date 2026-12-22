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

/// The queue is sorted by nonincreasing priority, so bisect for the first strictly lower one.
#[inline(always)]
fn scan(
    node: NodeId,
    priorities: &[u64],
    incoming: u64,
    part: &[PayloadId],
    flow: &impl Fn(PayloadId) -> Option<FlowId>,
) -> Result<usize, ExecutionError> {
    let mut lo = 0;
    let mut hi = part.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let id = part[mid];
        let queued = flow(id).ok_or(ExecutionError::UnknownPacket(id))?;
        let class = scheduler_class(queued, priorities.len())
            .ok_or(ExecutionError::InvalidSchedulerState(node))?;
        if priorities[class] < incoming {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    Ok(lo)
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

    /// Every sorted queue of up to eight waiters over three priorities, at every wrap.
    #[test]
    fn rank_follows_ties_and_reads_logarithmically() {
        let priorities = [u64::MAX, 7, 0, 7];
        let level = |id: &PayloadId| priorities[id.0 as usize % 4];
        for n in 0..=8 {
            for a in 0..=n {
                for b in a..=n {
                    let flow = |i| match i {
                        i if i < a => 0,
                        i if i < b => 1 + 2 * (i % 2),
                        _ => 2,
                    };
                    let queue: Vec<_> = (0..n).map(|i| PayloadId(4 * i + flow(i))).collect();
                    for split in 0..=queue.len() {
                        let (left, right) = queue.split_at(split);
                        for flow in 0..4 {
                            let reads = std::cell::Cell::new(0);
                            let got =
                                rank(NodeId(2), &priorities, FlowId(flow), left, right, |id| {
                                    reads.set(reads.get() + 1);
                                    Some(FlowId(id.0))
                                });
                            let ahead = |id| level(id) >= priorities[flow as usize];
                            assert_eq!(got, Ok(queue.iter().take_while(|id| ahead(id)).count()));
                            let most = |part: &[_]| usize::BITS - part.len().leading_zeros();
                            assert!(reads.get() <= most(left) + most(right));
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn rank_refuses_a_missing_packet_it_reads() {
        let missing = [PayloadId(5)];
        for (left, right) in [(&missing[..], &[][..]), (&[][..], &missing[..])] {
            assert_eq!(
                rank(NodeId(2), &[7], FlowId(0), left, right, |_| None),
                Err(ExecutionError::UnknownPacket(PayloadId(5)))
            );
        }
    }
}
