# PFC checkpoint order and role assumptions

The statements cover every input meeting the indicated premises.
[The trust boundary](../../THREAT_MODEL.md) applies. The control,
threshold, ingress and host specifications give sources and differences
from IEEE 802.1Qbb. The [checkpoint convention](InFlight.lean) is a Days
rule for importing PAUSE and RESUME assignments.

## Checkpoint order

- For one active priority on one reverse lane the caller supplies the
  first event time, the last imported delivery, both port availability
  times, the controlled link at positive rate and the reverse lane delay.
  The class is below eight. The XOFF, depth and assertion come from
  the corresponding ingress fields. Every pending arrival for this
  monitor and priority is represented by its time and size, with
  multiplicity. No order of those arrivals is assumed.
- [The extracted window](InFlightRefinement.lean) accepts exactly when
  every possible first edge in the [specification](InFlight.lean)
  delivers at or after the imported prefix. The validation rule allows
  the entire line rate to serve this priority, so it can conservatively
  reject an external schedule.
- [The first edge](InFlightTrigger.lean) follows successful monitor
  updates from a valid monitor with no intervening request. Time cannot
  precede the first pending event. A drain requires a free controller.
  Each arrival must correspond to a distinct imported frame or to a
  transmission starting after the upstream port becomes free. Services
  on this link do not overlap. [The byte bound](InFlightOrder.lean)
  allows idle gaps and accounts for propagation and rounding.
- [The comparison](InFlightLink.lean) uses the same reverse link delay
  as the transmitter, a successful transmission, a prior command in
  that prefix, the same controller and event phase, and a fresh origin
  sequence. It covers equal-time deliveries. Subsequent commands use
  the [transmitter ordering theorem](ThresholdLink.lean).
- The [CI witness](InFlightWitness.lean) checks an admitted, unedited
  FIFO cut. It also checks two external schedules at and one nanosecond
  beyond the boundary. [Mutation tests](../../mutate-pfc.sh) cover
  capacity, frame size, pause gating and release ordering.

## Remaining connections

Ingress admission uses two ordered slices of the physical queue,
resolved descriptors and a supplied frame bound. The threshold step
uses the selected packet and the queue policy's actual reply. The
transmitter requires the resolved channel, packet-store contract and
room to append. Reception uses matching controller sets, masks, queue
and index views. Host restart uses the actual parked inventory, the
sender and controller bounds, positive intervals and the ordered
effects of prior transport decisions. Allocation and collection
operations use their stated library contracts.

The checks of reachable frames, class activity and cursor capacity
in the whole Rust validator still need proofs. In particular the
window theorem does not prove which classes enter it. Lookup, mutation
of physical containers, transfer of the unmodified frame, sender
preservation across other protocols and complete trace composition
remain open. There is no global losslessness or progress theorem.
