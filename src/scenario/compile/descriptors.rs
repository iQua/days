//! The flow descriptors' shared fields.
//!
//! Flow `i` of the canonical table is `FlowId(i)`. It runs between its hosts' image nodes at its
//! priority, and its receiver feedback (a DCQCN CNP, a RoCE ACK or NACK) rides the class its
//! traffic names when it crosses the fabric. The routing policy then sets each routed flow's
//! route and feedback route through [`set_route`], which changes nothing else.

use days_executor::{FlowDescriptor, FlowId, LinkId, NodeId};

use super::{FlowInput, RoceTrafficKey, TcpAlgorithm, TrafficKind};

/// The image node of each host.
pub(super) trait Nodes {
    fn host(&self, host: u64) -> NodeId;
}

/// One descriptor per canonical flow, in flow order, each without a route.
pub(super) fn descriptors<N: Nodes>(
    flows: &[FlowInput],
    nodes: &N,
    roce_keys: &[RoceTrafficKey],
) -> Vec<FlowDescriptor> {
    let mut descriptors = Vec::with_capacity(flows.len());
    let mut index = 0;
    while index < flows.len() {
        let flow = &flows[index];
        let routed = flow.routed();
        descriptors.push(FlowDescriptor {
            id: FlowId(index as u64),
            source: nodes.host(flow.source),
            target: nodes.host(flow.target),
            priority: flow.priority,
            feedback_priority: if routed {
                flow.traffic.feedback_priority(flow.priority, roce_keys)
            } else {
                flow.priority
            },
            dctcp: routed && matches!(flow.traffic.kind, TrafficKind::Tcp(TcpAlgorithm::Dctcp)),
            route: Vec::new(),
            reverse_route: Vec::new(),
        });
        index += 1;
    }
    descriptors
}

/// Sets flow `index`'s route and feedback route.
pub(super) fn set_route(
    descriptors: &mut [FlowDescriptor],
    index: usize,
    forward: Vec<LinkId>,
    feedback: Vec<LinkId>,
) {
    descriptors[index].route = forward;
    descriptors[index].reverse_route = feedback;
}
