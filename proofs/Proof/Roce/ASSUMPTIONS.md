# RoCE queue pairs

[RoceSpec](Spec.lean) gives the sources and the differences from
InfiniBand and RoCEv2. It uses the executable [LeanGuard transport
semantics](../../../lean/LeanGuard/Days/Roce/Semantics.lean) and
[DCQCN semantics](../../../lean/LeanGuard/Days/Dcqcn/Semantics.lean).
The unit is one host handling a linked event, with a separate
admission result for every generator and resident packet, including
imports. [Registration](group.toml) lists the checked results.

## What the caller supplies

- The compiler binds a byte-terminated RoCE key, MTU, positive total,
  start, stage bit, unique flow and token, and the first link's line
  rate. For DCQCN the validated traffic key supplies the controller
  parameters and positive interval. [Setup](Setup.lean),
  [Line](Line.lean) and [Opening](Opening.lean) check the controller,
  rounded line interval and extent, initial sender and receiver, predicted
  status, resident token and first event kind. The fixed-rate profile
  requires at least 3 bit/s. Gated pairs start with no tick and anchor
  zero. The table allocations, routing, first event key, stage ordering
  and insertion are caller responsibilities.
- [Validated](Validated.lean) uses the successful mode, configuration,
  controller-state and [sender](Admission.lean) calls. The enclosing
  rate-range check further restricts the inputs. The lookups must denote
  the same owner, generator, reverse route, receiver and token. Event
  counts are exact for the requested time or all times, including
  duplicates. The first admissible time, stop and link block come from
  the same image. [Peer](Peer.lean) checks each resident descriptor
  against that pair. Enumeration, indexing, priority and route checks
  and rendering diagnostics are reviewed wiring.
- At each handler the event target is the executing host. The flow,
  token, payload, sender or receiver slot, descriptor and class lookup
  refer to the same transfer. A feedback event supplies the actual
  ACK/NACK bit. The packet store retains descriptors and returns the
  last value written. The callback that emits children threads the
  same state through successive calls. The host supplies its node ID,
  node count, unique allocation cursor, counters, egress and current
  PFC or credit gate. The caller composes the calls in
  [host.rs](../../../executor/src/scalar/host.rs) in order and writes
  the stated slot. The separate [PFC](../Pfc/ASSUMPTIONS.md),
  [credit](../Credit/ASSUMPTIONS.md) and
  [packet-store](../PacketStore/ASSUMPTIONS.md) contracts apply.
- The event discipline supplies a chronological prefix at or before
  the inclusive stop, each live opportunity at most once, and phase
  zero before pacing at a timestamp. A consumed tick or timeout
  leaves the pending set. A replacement removes exactly its old
  deadline. Stage activation supplies a single release instant,
  with no feedback before release. S1 owns stage activation and
  progress. [Dispatch](../Dispatch/ASSUMPTIONS.md) proves the order of
  the events, the removal of a cancelled timer, the ownership of packets
  through queues and channels, and the composition into a whole Scalar
  run that returns without an error. `accepted_on_spec`
  ([Run](../Accept/Run.lean)) and its form for runs with Swift prove
  that every RoCE step of such a run from an accepted image is the step
  of its specification.

## State and effects

- The sender's byte positions satisfy `snd_una ≤ next_psn ≤ bytes_emitted
  ≤ total`. Each position is an MTU boundary or the final byte.
  Outstanding and unacknowledged bytes are both the emitted extent
  minus `snd_una`. At the final byte an imported count need only give
  the correct clipped extent. [Movement](Movement.lean) proves
  preservation through a first send, replay, rewind, ACK and resume.
  [Coupled](Coupled.lean) and [Transit](Transit.lean) bound the
  receiver between `snd_una` and the high-water mark, including when
  replay puts the cursor behind the receiver. The bounds for packets
  still in flight can only increase.
- [HostTick](HostTick.lean) links the phase-one snapshot and controller
  advance to pause or ordinary pacing. A paused or window-blocked tick
  earns no credit. A paid tick emits at most one packet. Replay spends
  credit and takes a fresh identity without increasing the first-send
  count. [Held](Held.lean) separates the restart floor from both the
  pending tick and the PFC index. A closing send can still leave a
  tick armed when a rate change or a simultaneous timeout matters.
- [Delivery](Delivery.lean) derives in-order progress, suppression of
  repeated gap reports, duplicate handling, cumulative ACK cadence,
  descriptor identity, CE and time echoes, the receiver observation
  and the optional wake. The stage observer consumes the byte delta
  before reply allocation. [ReceiverRow](ReceiverRow.lean) states
  the extra input checks for a row to pass LeanGuard, including the
  send-time condition. A descriptor from an arbitrary import need
  not certify the provenance of its recorded send time.
- [HostFeedback](HostFeedback.lean) counts each arrival, takes the
  exclusive phase-zero controller prefix, updates the frontier and
  deadline, applies a CE echo or freezes on completion, and rechecks
  the floor. An equal ACK is stale. An equal NACK rewinds. A stale
  reply can still carry CE. [HostTimeout](HostTimeout.lean) tests
  token, deadline and live outstanding data before advancing the
  controller. A stale timer cannot rewrite the pair. A live timer
  rewinds to `snd_una` and renews even if the pacer is already armed.
  [Continuity](Continuity.lean) carries local controller, size, floor
  and receiver premises to the next event.
- [Install](Install.lean) supplies the ordinary transport result to
  both forms of the PFC response. [Record](Record.lean) and
  [Observe](Observe.lean) relate typed Full records and packet
  placement to the sender transition. [Timers](Timers.lean) preserves
  callback order, state and errors. The requested pacing child precedes
  the timeout child. The handler hands the DATA descriptor to the
  egress after those calls. The history sink, stage effects, actual
  future-event list and serialization of records remain outside
  these equations. [Dispatch](../Dispatch/ASSUMPTIONS.md) covers the
  stage effects and the future-event list in a whole Scalar run. The
  transport records and their serialization are not proved there.
  [H2](../Dcqcn/Transitions.lean) checks the two DCQCN controller operations
  used in [Signal](Signal.lean) against LeanGuard. [Action](Action.lean)
  composes these with the exclusive prefix. The proofs use a valid
  configuration and the alpha bound from the admitted controller.
  H2 owns the separate DCQCN host and CNP handling.

## LeanGuard replay

[ReplayRecord](ReplayRecord.lean) maps typed Rust records to the rows
used by [RoceEventLog](../../../lean/LeanGuard/Days/RoceEventLog.lean).
The controller join supplies the rate and due time. The event stream
supplies continuity, the class pause and the previous window floor.
[ReplayStop](ReplayStop.lean) proves that the observed stop bit selects
the same result even on a path with no stop query. [Replay](Replay.lean)
covers normal, window-blocked and paused ticks, feedback, timeout and
RESUME. The local result includes all state fields and the emission.
[CheckedReplay](CheckedReplay.lean) follows an accepted
`checkSenderItem` to its updated flow entry. It proves the emission,
stop check and stored floor, with full state equality at a disclosed
rate. A paused first tick can omit the rate. While the rate remains unknown,
[HiddenRate](HiddenRate.lean) proves the credit and variable-window
threshold, then characterizes the interval after an armed status and
the later rate disclosure. This assumes a positive pacing interval,
a positive maximum for a variable window and room for one deposit.

[WitnessBinding](WitnessBinding.lean) characterizes the transport
checker’s input and packet comparisons, including feedback echoes.
[WitnessTimers](WitnessTimers.lean) relates the dispatch inventory to
the fresh-reply test, cancellation and replacement. The active pacer
must have a visible tick. [WitnessRequests](WitnessRequests.lean)
shows that feedback, timeout and RESUME add precisely the new tick
allowed by the inclusive stop. [WitnessPair](WitnessPair.lean) recovers the
parked departure and both snapshot tables, using the sender mirrors,
a zero deadline when inactive and the arrival counter. An idle sender
with no tick or floor retains its last departure. A retained window
floor presupposes remaining work. [WitnessReplay](WitnessReplay.lean)
checks all five sender rows of the Scalar capture.

The claim is local to the protocol replay. It excludes parsing, hash
table lookups, the chronological join across the logs, iteration of the
rate bounds across an entire history, timer consumption in the event
inventory and the final cut. These are separate from the value of a
replayed step with its resolved inputs.

## Resources and checked failures

The extracted arithmetic uses the pinned core models, including
`checked_add`, `checked_mul`, `saturating_add`, `div_ceil`, remainder,
word casts and conversions. The specification uses natural numbers
with explicit rounding and word limits. No additional arithmetic
primitive or external template is assumed. The shared-type check in
[share-types.py](../../share-types.py) compares the independently
extracted congestion-control, status and event enums. Sender and
receiver projections in the two crates use their respective types.

[Forecast](Forecast.lean) bounds ordinary credit opportunities,
additional restarts and deadline installations for every
[history](Ledger.lean) of the local clock projections.
[Timeline](Timeline.lean) includes cuts with no next event and stages
that wait or release. [Reservation](Reservation.lean) uses the actual
checked additions, grid, restart and installation results from
validation. It derives the reply allowance by partitioning resident
and issued payloads into delivered and leftover or dropped descriptors.
This requires one opportunity for each eligible tick, one optional
descriptor per opportunity, one optional response per delivered DATA
packet, and no duplication by the channel. The timer charge includes
the credit deducted by the host wake check.
[Wake](Wake.lean) derives the ordinary argument of
`PfcControl.HostWake.Tally.reserved`. Its route counts must include
each sender's resident DATA and remaining opportunities, each
receiver's resident replies and possible DATA arrivals, and the
other sources' traffic. Each DATA delivery is charged once. The
visible waiting list evolves by appending produced descriptors and
removing serviced entries, starting at the queue read in validation.

[Ceiling](Ceiling.lean) uses the maximum of the rate interval checked
by the caller for both current and target. Controller progress, CE
echoes and settlement preserve that ceiling. [CreditRoom](CreditRoom.lean)
charges at most one maximum-rate interval per ordinary opportunity.
The initial credit bound therefore covers the next deposit on that
schedule. The single-step results also cover a refused deposit.

Successful steps require space for any counters and allocated
payloads they actually use and the timestamps they compute.
[Allocation](Allocate.lean) requires the
next sequence and sourced count below `u64::MAX` and
`node + node_count * sequence ≤ u64::MAX`. This says nothing about
a global allocation succeeding. [Failure](Failure.lean),
[Refusal](Refusal.lean), [Expiry](Expiry.lean) and [Answer](Answer.lean)
cover checked transport errors. No step theorem promises eventual
progress or a successful simulation, in particular for a lost tail
with retransmission disabled.

## Checks and limits

[CI](../../check.sh) compares seven consecutive owner steps and
their exclusive cuts from a [Scalar run](../../../tests/roce_witness.rs)
with the [kernel witness](Witness.lean). The witness checks the
actual local admission calls, both sides of a deadline replacement
and the [charge](WitnessBudget.lean) for the resulting five sender
actions. The [mutation suite](../../mutate-roce.sh) targets eight independent
decisions. The [threat model](../../THREAT_MODEL.md) lists the
trusted base. The CPU channels and the Metal and CUDA implementations
have complete-state tests. The dispatch and trace boundaries above
preclude a claim about arbitrary logs or the whole executor.
