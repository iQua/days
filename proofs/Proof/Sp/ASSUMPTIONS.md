# Strict priority at a switch egress

[The specification](Spec.lean) and the [threat model](../../THREAT_MODEL.md)
apply. The unit is one switch egress with a fixed SP table. There are
zero known counterexamples in the domains below. The results quantify
over the input state, including unedited or independently supplied
checkpoints.

## Representation and startup

- `SpProof.scheduler_state` exposes the actual table in the extracted
  `StaticPriority` variant and its head-service classification. The
  unrelated type parameter for WFQ storage is arbitrary. No comparison
  or arithmetic on that storage enters SP. The table can contain equal
  values, gaps, zero and the full 64-bit maximum.
- Each entry pairs a packet descriptor with its flow descriptor. The
  caller supplies the matching immutable descriptors, in queue order,
  from a validated image and packet store. The lookup and iterator
  contracts give raw IDs, flows and descriptors. No callback supplies
  a priority, insertion position or winner.
- `startup_refines` characterizes the actual order check in both
  directions. Success requires a nonempty table and descending service
  levels. Imported ties begin in the supplied order. `Represents` then
  requires descending physical order and agreement with the canonical
  history in every priority band, including paused members. A history
  can interleave bands arbitrarily. These list theorems require no
  uniqueness assumption.

## Enqueue and service

The admission results below use the ordinary queue decision. With
trimming, the [queue proof](../Queue/High.lean) handles a precomputed
decision and the [trim proof](../Trim/Switch.lean) covers high service.
A high packet consumes no turn of the data discipline. The SP checker
describes one queue, so the runner omits its certificate under trimming.

- `rank_refines` accepts any split of the physical payload deque into
  two slices in order, with a combined length fitting usize. The
  read-only indexed or general store lookup must resolve the flow for
  each resident ID. A bisection of each slice returns the count of all
  waiting packets with equal or greater priority. It needs the
  descending physical order, which `Represents` supplies: startup
  establishes it and every enqueue and removal preserves it. The result
  agrees with LeanGuard's scheduler enqueue operation. Empty tables
  return an error. A missing descriptor violates the lookup contract.
- `arrive_plain` and `arrive_monitored` pass that rank to the shipped
  queue step. They inherit [Q1](../Queue/ASSUMPTIONS.md) policy admission,
  count bounds and the waiting-sequence trait. Append, put, head and
  remove have the ordinary sequence semantics, including preservation
  of all other positions. A refusal leaves the representation unchanged.
  A kept packet joins the end of its canonical band. `stored_packet`
  permits the ECN bit to change without changing that conclusion.
  `insert_ids` gives the credit handler's direct insertion when admitted.
- For monitored service the [PFC ledger](../Pfc/ASSUMPTIONS.md) applies.
  In particular the caller supplies the current controller sets, meters,
  incoming links, header class bounds, byte totals, counters and event
  phase. The PFC index is optional in the selection proof. SP uses the
  unindexed placement case, so `monitored_buffer` discharges the
  arbitrary-position accounting obligation using `sp_placement`.
- `claim_refines` covers a busy transmitter. `select_refines` runs
  the extracted physical search and descriptor resolution with the
  current mask. It covers empty and fully paused queues. On a hit,
  `Winner` gives the packet, class, physical index, first eligible member
  of the highest eligible band, and both LeanGuard choices. The ready
  payload never constrains this result. The ordinary SP discipline
  callback has no private state update and returns success on the
  specified removal. `start_refines` gives the actual debit and service
  slot through M10's `StartView` and preserves the other occurrences.
  `serve_plain` uses the unmonitored head operation on an attached
  idle queue with the correct waiting byte count. These successful
  starts require positive sizes and successful caller checks.
- `finish_monitored` and `finish_plain` use the extracted completion
  operation, including mismatch and overflow outcomes. For the matching
  busy payload the SP finish callback succeeds without changing the
  table. A wake reserves an opportunity. The next mask is unrestricted.

## Admission and typed observations

- The M4 rule applies to every split flow. The caller supplies the
  validated directed routes and a cleared array indexed by link, a
  complete resident enumeration for that flow, and first remaining
  selection positions from the image index. Reverse hop zero leaves the
  host. For every later hop the lookup distinguishes a monitored SP
  egress from other egresses and supplies its actual busy descriptor,
  if any. `check_m4` composes setting marks, the extracted M10 generic
  suffix scan, the reverse scan and clearing. Success is equivalent to
  reservation on every such hop. `skip_m4` covers equal priorities and
  routes of length below two.
- `TrafficAt` states the transport location facts used by
  `physical_refines`. Data, RoCE data and TCP data use forward links.
  RoCE ACK and NACK use reverse links. TCP ACK requires equal
  classes. Generic feedback must still have a selection at the reverse
  occurrence or already occupy the service slot there. A link sourced
  at a switch occurs beyond hop zero. The theorem derives the kind-aware
  class from the writer's kind-free lookup. M4 excludes shared data
  links, active generic suffixes and same-flow data-class service on
  these monitored reverse egresses.
- PFC frames and credit returns bypass normal queue selection. A
  checkpoint may nevertheless supply an in-service descriptor.
  [`busy_physical`](Import.lean) requires only the monitored busy slot,
  validated flow identity, M4 reservation and a switch egress on the
  extracted `packet_route`. It covers every packet kind. Pacing and
  notify events have empty routes. Even a PFC frame in a service slot
  cannot be misclassified. This result gives no permission to enqueue
  a control frame.
- `packet_refines` covers the common initial and live packet fields.
  `record_refines` covers the three transition kinds and preserves the
  key, node, slot, count and optional deadline. The scheduler ID fits
  128 bits and is injective at slot zero, the only slot on a validated
  one-egress switch LP. `departure_refines` finds the first matching
  completion in the supplied initial event order. The caller supplies
  the matching event for a busy import. `busy_record` connects that
  deadline and the live departure to two complete checker steps for
  a standalone service pair. It uses the phase-one completion event.
  The separate local step theorems allow intervening observations.
- [Waiting](Waiting.lean) checks both an initial waiter and a live
  enqueue. `Enqueued.record` links the successful queue write, the
  extracted enqueue record and a complete checker step. It appends
  the packet to checker order and preserves the pending service,
  paused classes and rate. The location facts above are needed only
  on a monitored port.
- [Mask](Mask.lean) starts from the eight controller sets in class
  order. The mask has no holders outside those classes. The checker
  prepends each initial pause. With ordered holders and an aligned
  prior checker state, `control_step` proves that the M10 controller
  edit either needs no SP row or produces a checked pause or resume.
  In both cases the new pause list agrees with actual eligibility.
  Like the enqueue result it requires the same rate and no missed
  service across timestamps, which depends on dispatch.
- The checker starts with no observations and learns the fixed table
  through `class_config`. The step results in [Certificate](Certificate.lean)
  need positive sizes, fresh keys on insertion, agreement on pending
  service and unique queued keys for key-based removal. `schedule_record`
  combines the extracted winner's fields, M4 class attribution, checked
  link time, emitted record and the checker's configuration and schedule
  steps. It needs a successful transmission at a positive link rate
  and agreement on the prior queue, idle slot and pause membership.
  `plain_schedule_record` establishes the corresponding result with
  no paused classes. Unmonitored rows omit the physical class and rate.
  The checker uses zero for the missing physical class. The same link
  computation fixes the reported deadline in either format.

## Boundaries and checks

The caller owns the outer image walk, validated links, slot resolution,
flow index, initial table and slice bindings, handler dispatch, event
ordering and child delivery. [Q1b](../Queue/ASSUMPTIONS.md) proves the
CE write under the record sink's finite-map contract. PS owns the
concrete lookup, write-back and packet residency. Credit grants,
withholding and conservation belong to Q5.
The theorems about [whole runs](../Dispatch/ASSUMPTIONS.md) of the Scalar
engine cover the handler dispatch, the order of the events, the delivery of
the children and the credits, for a run that returns without an error. They
leave out the trace rows of the schedulers.
There is no fairness or progress claim. The result does not authenticate
a CSV or prove parsing, formatting, canonical sorting, collection
internals, CPU scheduling or device code.

[The CI capture](../../../tests/sp_witness.rs) checks three unedited
Scalar checkpoints against [the witness](Witness.lean). At 4000 ns
[the unmonitored port](WitnessTie.lean) has two classes at priority 7.
Packet 24 follows all three waiters. After 37 departs, packet 12 starts,
leaving 2000 bytes waiting. Its deadline is 5000 ns. The checker
accepts the enqueue with 37 still in service. At 7000 ns
both live arrivals use the buffer resulting from the preceding step.
Packet 90 precedes five waiters and packet 91 follows all ties. The
completion of 72 issues a wake. Service bypasses the higher paused
packet and removes packet 1. The proof checks the resulting meters
and byte count, then uses the captured egress and selected packet to
derive the 8000 ns deadline and the checker's pending service. At
753 ns it exercises both residents of the split flow, for every route
position function. The busy ACK's class follows from M4. Its 758 ns
completion comes from the full pending event list. The checker sets
and clears its pending slot. The test also compares all the rows at
those egresses. Run [mutate-sp.sh](../../mutate-sp.sh) separately.
