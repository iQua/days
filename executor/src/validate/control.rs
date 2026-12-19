//! Keep a new PFC assignment behind the imported assignments on its lane.

use std::collections::{BTreeMap, HashMap};

use super::{FutureWork, PfcActions, PfcIngresses, ValidationError, packet, routed_arrival_link};
use crate::{EventKind, LinkDescriptor, SimulationImage};

/// A new edge strictly before this deadline could overtake the last
/// imported command. A tie is safe because new origin sequences are larger.
struct Window {
    before_ns: u64,
    /// None while asserted (waiting for a drain). Otherwise the bytes
    /// still needed to reach XOFF after crediting in-flight arrivals.
    missing: Option<u64>,
}

impl Window {
    fn new(
        first_ns: u64,
        last_ns: u64,
        delay_ns: u64,
        asserted: bool,
        xoff: u64,
        occupancy: u64,
    ) -> Option<Self> {
        let before_ns = last_ns.saturating_sub(delay_ns);
        if before_ns <= first_ns {
            return None;
        }
        let missing = if asserted {
            None
        } else {
            Some(xoff.saturating_sub(occupancy))
        };
        Some(Self { before_ns, missing })
    }

    fn arrival(&mut self, time_ns: u64, bytes: u64) {
        let Some(missing) = self.missing else {
            return;
        };
        if time_ns < self.before_ns {
            self.missing = Some(missing.saturating_sub(bytes));
        }
    }

    fn ordered(
        self,
        controlled: &LinkDescriptor,
        controller_free: u64,
        upstream_free: u64,
    ) -> bool {
        let Some(bytes) = self.missing else {
            // Only a service start at the controller can cross XON.
            return self.before_ns <= controller_free;
        };
        if bytes == 0 {
            return false;
        }
        // Allow every bit sent by the upstream port to belong to this
        // priority. Sending the missing bytes as one frame rounds only
        // once. On a validated positive-rate link, an overflow is later
        // than any representable deadline.
        match controlled.arrival_time_ns(upstream_free, bytes) {
            Ok(time_ns) => self.before_ns <= time_ns,
            Err(_) => true,
        }
    }
}

pub(super) fn validate_order(
    image: &SimulationImage,
    ingresses: &PfcIngresses<'_>,
    actions: &PfcActions,
    work: &FutureWork,
) -> Result<(), ValidationError> {
    if actions.is_empty() {
        return Ok(());
    }
    let first = image.initial_events[0].key.time_ns;
    let mut windows = BTreeMap::new();
    for (&(controller, _, link), ingress) in ingresses {
        let lane = ingress.control_channel_index;
        let delay = image.channels[lane as usize].min_delay_ns;
        for priority in 0..8 {
            let p = usize::from(priority);
            if !work.pfc_by_channel[lane as usize].active[p] {
                continue;
            }
            let Some(pending) = actions.get(&(lane, priority)) else {
                continue;
            };
            if let Some(window) = Window::new(
                first,
                pending.last_ns,
                delay,
                ingress.pause_asserted[p],
                ingress.xoff_threshold_bytes[p],
                ingress.occupancy_bytes[p],
            ) {
                windows.insert((controller, link, priority), window);
            }
        }
    }
    // At a cut of a running simulation, every imported control was
    // emitted by the cut time. Only external schedules need a second pass.
    if windows.is_empty() {
        return Ok(());
    }
    let mut busy = HashMap::new();
    for &event in &image.initial_events {
        if event.kind == EventKind::TxComplete {
            // One transmitter per LP, with exactly one completion if busy.
            busy.insert(event.target, event.key.time_ns);
        } else if event.kind == EventKind::RemoteArrival {
            let packet = packet(image, event.payload).expect("validated arrival");
            if packet.kind.is_control_frame() {
                continue;
            }
            if let Some(link) = routed_arrival_link(image, event, packet) {
                let priority = image.flows[packet.flow.0 as usize].packet_priority(packet.kind);
                if let Some(window) = windows.get_mut(&(event.target, link, priority)) {
                    window.arrival(event.key.time_ns, packet.size_bytes);
                }
            }
        }
    }
    let free = |node| busy.get(&node).copied().unwrap_or(first);
    for ((controller, link, priority), window) in windows {
        let controlled = &image.links[link.0 as usize];
        if !window.ordered(controlled, free(controller), free(controlled.source)) {
            return Err(ValidationError::new(format!(
                "PFC control can be overtaken on link {link:?} priority {priority} from controller {controller:?}"
            )));
        }
    }
    Ok(())
}
