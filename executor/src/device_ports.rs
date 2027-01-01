//! The rows of the device tables that belong to a port: its queue, its scheduler, the packet in
//! service and some words of `node_state`.
//!
//! In most images each switch process sends on one link, and row `n` belongs to process `n`. Under
//! adaptive routing one process holds all ports of a physical switch. Then every switch port has a
//! row after those of the processes: switches in ascending order, and the queues of a switch in
//! their order.

use std::ops::Range;

use crate::{LinkId, NodeDescriptor, NodeId, NodeKind, SimulationImage};

const NONE: usize = usize::MAX;

pub(crate) struct PortRows {
    count: usize,
    /// The rows of each process. Empty if every process has its own row.
    rows: Vec<Range<usize>>,
    /// The row of the port that sends on each link, for the links of switches.
    by_link: Vec<usize>,
}

impl PortRows {
    pub(crate) fn new(image: &SimulationImage) -> Self {
        let mut rows = Self {
            count: image.nodes.len(),
            rows: Vec::new(),
            by_link: Vec::new(),
        };
        if !image.has_adaptive() {
            return rows;
        }
        rows.by_link = vec![NONE; image.links.len()];
        for node in &image.nodes {
            if node.kind == NodeKind::Host {
                let own = node.id.0 as usize;
                rows.rows.push(own..own + 1);
                continue;
            }
            let first = rows.count;
            for queue in &image.switch_states[node.state_slot as usize].queues {
                if let Some(link) = queue.egress_link {
                    rows.by_link[link.0 as usize] = rows.count;
                }
                rows.count += 1;
            }
            rows.rows.push(first..rows.count);
        }
        rows
    }

    pub(crate) fn count(&self) -> usize {
        self.count
    }

    /// Whether a switch process has a row for each port.
    pub(crate) fn split(&self) -> bool {
        !self.rows.is_empty()
    }

    pub(crate) fn of(&self, node: NodeId) -> Range<usize> {
        let own = node.0 as usize;
        self.rows.get(own).cloned().unwrap_or(own..own + 1)
    }

    /// Every port as (process, row, position of the queue at its switch). It reads no state of a
    /// switch, since the end of a run has moved those out of `image`.
    pub(crate) fn each<'a>(
        &'a self,
        image: &'a SimulationImage,
    ) -> impl Iterator<Item = (&'a NodeDescriptor, usize, usize)> + 'a {
        image.nodes.iter().flat_map(move |node| {
            let rows = self.of(node.id);
            let first = rows.start;
            rows.map(move |row| (node, row, row - first))
        })
    }

    /// The row whose queue a packet joins on its way over `link` to `target`: that of the switch
    /// `target`, which has one port, or that of the switch port that sends on `link`. Over a whole
    /// route both count each switch once.
    pub(crate) fn joined(
        &self,
        image: &SimulationImage,
        link: LinkId,
        target: NodeId,
    ) -> Option<usize> {
        if self.split() {
            Some(self.by_link[link.0 as usize]).filter(|row| *row != NONE)
        } else {
            let target = target.0 as usize;
            (image.nodes[target].kind == NodeKind::Switch).then_some(target)
        }
    }

    /// Whether the switch `target` marks at its ports, which bounds their queues in time.
    pub(crate) fn marks(&self, image: &SimulationImage, target: NodeId) -> bool {
        let node = &image.nodes[target.0 as usize];
        !self.split()
            && node.kind == NodeKind::Switch
            && image.switch_states[node.state_slot as usize]
                .queues
                .first()
                .is_some_and(|queue| {
                    matches!(
                        queue.drop_mark,
                        crate::DropMarkPolicy::EcnRamp(_)
                            | crate::DropMarkPolicy::EcnRampAtDeparture(_)
                    )
                })
    }

    /// The word of each link in the spray region.
    pub(crate) fn link_words(&self) -> impl Iterator<Item = u64> + '_ {
        self.by_link.iter().map(|row| *row as u64)
    }

    /// The row that a service event of a switch names: the port that serves its packet, or in whose
    /// queue the packet waits.
    #[allow(dead_code)] // Only a backend uploads events.
    pub(crate) fn of_event(&self, image: &SimulationImage, event: &crate::Event) -> usize {
        let target = event.target.0 as usize;
        let node = &image.nodes[target];
        let kind = event.kind;
        if !self.split()
            || node.kind == NodeKind::Host
            || !matches!(
                kind,
                crate::EventKind::TxReady | crate::EventKind::TxComplete
            )
        {
            return target;
        }
        let queues = &image.switch_states[node.state_slot as usize].queues;
        let slot = queues.iter().position(|queue| {
            if kind == crate::EventKind::TxComplete {
                queue.in_service == Some(event.payload)
            } else {
                queue.tx_ready_pending && queue.waiting().any(|waits| waits == event.payload)
            }
        });
        self.of(event.target).start
            + slot.expect("validation pairs each service event with its port")
    }
}
