//! The flow table: two priority classes, two hosts, and a path for each flow.
//!
//! The Dispatch proofs extract [`check`] (`proofs/Proof/Time/roots.d/D1j`): every flow has two
//! classes below 8, and every route is one that [`route::check`] accepted.

use crate::{FlowDescriptor, LinkDescriptor, NodeDescriptor, SimulationImage, SwitchState};

use super::{ValidationError, channel, route};

/// What takes the packets of a flow from its source to its target.
pub(super) enum Carrier {
    /// The links of its routes.
    Routes,
    /// Nothing: a compute stage is a timer on its own host. It sends nothing and has no route.
    Timer,
    /// The lane of a stage notify.
    Lane,
}

/// The first rule that a flow breaks, in the order the rules are checked.
enum Rule<E> {
    Class,
    ReplyClass,
    /// The caller's check of the sender.
    Sender(E),
    Ends(channel::EndRefusal),
    Timer,
    Lane,
    Empty,
    Route(route::Refusal),
    ReverseRoute(route::Refusal),
}

/// The flow, by index, that breaks `rule`.
pub(super) struct Refusal<E> {
    index: usize,
    rule: Rule<E>,
}

fn flow<E>(
    nodes: &[NodeDescriptor],
    links: &[LinkDescriptor],
    switches: &[SwitchState],
    flow: &FlowDescriptor,
    sender: &mut impl FnMut(&FlowDescriptor) -> Result<(), E>,
    carrier: &impl Fn(&FlowDescriptor) -> Carrier,
) -> Result<(), Rule<E>> {
    if flow.priority > 7 {
        return Err(Rule::Class);
    }
    if flow.feedback_priority > 7 {
        return Err(Rule::ReplyClass);
    }
    if let Err(error) = sender(flow) {
        return Err(Rule::Sender(error));
    }
    if let Err(refusal) = channel::ends(nodes, flow) {
        return Err(Rule::Ends(refusal));
    }
    match carrier(flow) {
        Carrier::Routes => {}
        Carrier::Timer => {
            if flow.source == flow.target && flow.route.is_empty() && flow.reverse_route.is_empty()
            {
                return Ok(());
            }
            return Err(Rule::Timer);
        }
        Carrier::Lane => {
            if channel::off_fabric(flow) {
                return Ok(());
            }
            return Err(Rule::Lane);
        }
    }
    if flow.route.is_empty() {
        return Err(Rule::Empty);
    }
    let (source, target) = (flow.source, flow.target);
    if let Err(refusal) = route::check(links, nodes, switches, &flow.route, source, target) {
        return Err(Rule::Route(refusal));
    }
    if flow.reverse_route.is_empty() {
        return Ok(());
    }
    match route::check(links, nodes, switches, &flow.reverse_route, target, source) {
        Ok(()) => Ok(()),
        Err(refusal) => Err(Rule::ReverseRoute(refusal)),
    }
}

/// Checks the flows in table order. `sender` is the caller's check of the flow's transport, which
/// comes after its classes.
pub(super) fn check<E>(
    nodes: &[NodeDescriptor],
    links: &[LinkDescriptor],
    switches: &[SwitchState],
    flows: &[FlowDescriptor],
    sender: &mut impl FnMut(&FlowDescriptor) -> Result<(), E>,
    carrier: &impl Fn(&FlowDescriptor) -> Carrier,
) -> Result<(), Refusal<E>> {
    let mut index = 0;
    while index < flows.len() {
        if let Err(rule) = flow(nodes, links, switches, &flows[index], sender, carrier) {
            return Err(Refusal { index, rule });
        }
        index += 1;
    }
    Ok(())
}

impl Refusal<ValidationError> {
    pub(super) fn report(self, image: &SimulationImage) -> ValidationError {
        let flow = &image.flows[self.index];
        let id = flow.id;
        ValidationError::new(match self.rule {
            Rule::Class => format!(
                "flow {id:?} priority {} is outside IEEE 802.1Q range 0..=7",
                flow.priority
            ),
            Rule::ReplyClass => format!(
                "flow {id:?} feedback priority {} is outside IEEE 802.1Q range 0..=7",
                flow.feedback_priority
            ),
            Rule::Sender(error) => return error,
            Rule::Ends(refusal) => return refusal.report(flow),
            Rule::Timer => {
                format!("compute flow {id:?} must stay on its host with empty routes")
            }
            Rule::Lane => {
                format!("stage notify flow {id:?} must join two hosts with empty routes")
            }
            Rule::Empty => format!("flow {id:?} has an empty route"),
            Rule::Route(refusal) => {
                let (from, to) = (flow.source, flow.target);
                return refusal.report(image, flow, &flow.route, from, to, "route");
            }
            Rule::ReverseRoute(refusal) => {
                let (from, to) = (flow.target, flow.source);
                return refusal.report(image, flow, &flow.reverse_route, from, to, "reverse route");
            }
        })
    }
}
