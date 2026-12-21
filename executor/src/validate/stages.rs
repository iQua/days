//! Stage admission. The caller resolves flow ids through the image's indexes.
//! Both folds include progress already present at an imported cut.

use crate::{CollectiveStage, FlowId, NodeId, StageOperation, StageRole, StageStream};

pub(super) fn operation(role: StageRole) -> StageOperation {
    match role {
        StageRole::Collective(id) => StageOperation::Collective(id.collective_id),
        StageRole::Compute(c) => StageOperation::Compute(c.compute_id),
    }
}

fn before(left: StageOperation, right: StageOperation) -> bool {
    use StageOperation::{Collective, Compute};
    match (left, right) {
        (Collective(a), Collective(b)) | (Compute(a), Compute(b)) => a < b,
        (Collective(_), Compute(_)) => true,
        (Compute(_), Collective(_)) => false,
    }
}

pub(super) fn streams(mut next: impl FnMut() -> Option<(StageStream, bool)>) -> bool {
    let mut previous = None;
    while let Some((entry, known)) = next() {
        if entry.stream == 0 || !known {
            return false;
        }
        if let Some(prev) = previous {
            if !before(prev, entry.operation) {
                return false;
            }
        }
        previous = Some(entry.operation);
    }
    true
}

pub(super) fn join(count: u32, length: usize, ascending: bool) -> bool {
    count >= 2 && length == count as usize && ascending
}

pub(super) struct Local {
    pub flow: FlowId,
    pub source: Option<NodeId>,
    pub stage: bool,
    pub finished: bool,
}

pub(super) struct Inbound {
    pub target: Option<NodeId>,
    pub collective: bool,
    pub total: Option<u64>,
    pub frontier: Option<u64>,
}

pub(super) enum Fault {
    Local(FlowId),
    Completed(u32),
    Inbound(FlowId),
    Transport(FlowId),
    Receiver(FlowId),
    RequirementOverflow,
    FrontierOverflow,
    Requirement(u64),
    Frontier(u64),
    Release,
}

pub(super) fn locals(
    flow: FlowId,
    host: NodeId,
    completed: u32,
    mut next: impl FnMut() -> Option<(FlowId, Option<Local>)>,
) -> Result<(), Fault> {
    let mut finished = 0_u32;
    while let Some((id, candidate)) = next() {
        let p = candidate.ok_or(Fault::Local(id))?;
        if !p.stage || p.flow == flow || !matches!(p.source, Some(source) if source == host) {
            return Err(Fault::Local(id));
        }
        if p.finished {
            finished += 1;
        }
    }
    if finished != completed {
        return Err(Fault::Completed(finished));
    }
    Ok(())
}

pub(super) fn inbound(
    host: NodeId,
    stage: CollectiveStage,
    mut next: impl FnMut() -> Option<(FlowId, Option<Inbound>)>,
) -> Result<(), Fault> {
    let mut required = 0_u64;
    let mut frontiers = 0_u64;
    while let Some((id, candidate)) = next() {
        let p = candidate.ok_or(Fault::Inbound(id))?;
        if !p.collective || !matches!(p.target, Some(target) if target == host) {
            return Err(Fault::Inbound(id));
        }
        let total = p.total.ok_or(Fault::Transport(id))?;
        let frontier = p.frontier.ok_or(Fault::Receiver(id))?;
        required = required
            .checked_add(total)
            .ok_or(Fault::RequirementOverflow)?;
        frontiers = frontiers
            .checked_add(frontier)
            .ok_or(Fault::FrontierOverflow)?;
    }
    let d = stage.dependencies;
    if d.inbound_predecessor_bytes != required {
        return Err(Fault::Requirement(required));
    }
    if d.inbound_bytes_received != frontiers {
        return Err(Fault::Frontier(frontiers));
    }
    if stage.activated != d.prerequisites_complete() {
        return Err(Fault::Release);
    }
    Ok(())
}
