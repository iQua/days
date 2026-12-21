# Scalar dispatch and the scheduling model

**Partial.** No known counterexample to these conditional theorems. A
finite, successfully returned sequence of queue and handler calls has
the canonical execution, inventory, ordered emissions and observation
effects specified in [Spec.lean](Spec.lean). The quantifier over handler
bodies matters. The proof does not yet instantiate the relation with all
nine branches of the production dispatcher.

## What the proof constructs

- [Handler.lean](Handler.lean) builds the transition graph from the
  concrete target, role, result of the extracted `resolve_transition`,
  role state, returned result, timer request and checked M3 batch.
  The existing Time proofs give support, phase, strict key advance,
  owner and distinct child keys. The cursor bound on every allocated
  key separates new keys even from previously consumed keys.
- [Host.lean](Host.lean) composes unpaused, non-credit FIFO host
  completion with issue after successful departure. It uses the queue
  head contract, matching payloads, committed payload, phase one, a
  representable departure increment and room for one emission. The
  service theorem uses the selected link and target, an actual service
  channel, payload size, delivery lane and any preceding certified
  control emission. It gives the ordered batch, serialization,
  propagation and the channel supporting both coverage and delay.
  The completion and arrival have the same selected CE snapshot. M3
  supplies their times and raw events, including the unmarked local
  completion in the time certificate.
- [Inventory.lean](Inventory.lean) transfers the PS results for the
  shipped store to successful Scalar starts and finishes. These count
  physical transmitters. They do not count the proof's queue, wire and
  pending-event ownership tags. The host ready theorem uses the actual
  selected head and the byte count returned by the store. A wake may
  name a different packet. [Switch.lean](Switch.lean) treats the
  ordinary nonempty head-service branch. It relates the selected
  descriptor to the queue, byte debit, in-service slot, store start,
  publication without control and service decision test. Both require
  a successful lookup of the link and descriptor, word bounds, a
  nonzero link rate and size, and the supplied target. The switch
  also needs the scheduler's check to accept the selected packet.
- [Egress.lean](Egress.lean) checks the release of the pending event
  and queue hold at selection, acquisition of the in-service hold,
  release on completion and the local CE updates. Completion removes
  its mark locally while retaining it in the observed descriptor.
  These use a distinct remaining queue, a legal mark list, a local
  snapshot and, on completion, absence of the departing ID from the
  queue. [Plain.lean](Plain.lean) binds a projected host to the
  extracted FIFO ready, completion and emission calls for a contiguous
  view of the deque. It covers an empty wake, a newly selected head
  and completion with or without a wake. `invoke` constructs the
  dispatch, insertion and resulting representation from the checked
  queue calls, raw port operation, cursor, marks and space. For this
  projection `effects`, `laws` and `observations` establish the six
  effect obligations, descriptor and child-target correctness, and
  observation keys. The image still supplies unique node IDs and the
  payload oracle. The handler supplies the actual link, declared next
  LP and service channel. Valid timing, positive packet size, available
  sequence numbers and successful departure are required. Its private
  state is just the wake flag and departure count. The cursor and
  routing choices come from the caller. This partial relation alone
  does not give determinism or reachable progress for F1–F5.
- [Requests.lean](Requests.lean) uses the TCP, Stage and Credit
  results on actual emission paths. TCP issue on an empty vector
  emits an optional later timeout then an optional same-time wake
  (phase below two). A firing notification timer advances its generator
  and emits its token at the supplied lane delay before any further
  successor activation. Credit publication issues the return first,
  then the completion and arrival. These theorems need clock and buffer
  room. Notification needs a matching schedule and positive lane.
  Credit needs a valid plan index, positive delay, successful insertion,
  and the actual arrival calculation and departure subtraction. These
  results identify the vectors consumed by dispatch. The caller must
  still connect generator lookup, arbitration and any remaining requests.
- [State.lean](State.lean) proves that committing the returned cursor
  gives exactly `materializeScalarResult`. The model's owner/store
  preservation proof supplies held releases, coherent source and
  destination inventories and the next machine invariant.
- [Queue.lean](Queue.lean) uses the actual peek and hot pop, then zero
  or one extracted timer removal and one extracted insertion for each
  value in the drained vector. A requested retirement is strictly after
  the dispatched key. Lookup after the pop therefore agrees with
  `dispatchResidue`. The radix floor is unchanged by removal and can
  only decrease on insertion. The loop uses the scatter theorem when
  a bucket must move.
- [Run.lean](Run.lean) starts from a related machine and queue. The
  loader theorem constructs this relation for an initial machine.
  `dispatch` proves existence of successful queue updates after a
  valid handler return. `iteration` identifies the actual calls by
  determinism. `run` inducts over an arbitrary finite log and uses
  the last failed guard to prove absence of eligible events. It
  retains the pending suffix, callback edge order and the four
  accumulated observation fields. `through_stop` removes only the
  optional cut. `resume` joins two successful logs at increasing cuts,
  allowing the second queue to use a different representation.
  `reload` proves the extracted event loader restores the queue from
  any permutation of the saved marked events. The remaining machine
  must be the same at the boundary.
- [Records.lean](Records.lean) and [Trace.lean](Trace.lean) relate
  Full-mode `record::sourced`, `departure` and `arrival` to the twelve
  summary fields, payload lookup with CE merging, and ordered keyed
  traces. `observed` transports this relation through the loop,
  including multiple records within one activation. It requires the
  Q sink contract and initial agreement, a packet-kind projection,
  correspondence of raw calls to returned records, and unchanged
  observation fields between those calls. `provenance` derives the
  event-key premise from such calls on every branch. Sorting and
  normalized agreement are conclusions.
- [Agreement.lean](Agreement.lean) proves uniqueness for completed
  canonical executions on the declared nodes. This identifies the
  scheduler's existential serial witness with this very loop, even
  when functions differ on descriptors outside the image.
  [Scheduling.lean](Scheduling.lean) applies F1–F5 to the graph.

## Hypotheses and remaining boundaries

1. The [FEL contracts](../Fel/ASSUMPTIONS.md) apply, including the
   container, allocation, bit-scan, detached-buffer and final installation
   contracts. The pending slice and each resulting queue fit `usize`.
   The old input list and cursor satisfy `MachineWellFormed`. The
   event-keyed CE projection agrees with every emission. The actual
   vector starts empty and records each child in call order. Overflow,
   failed dispatch and invalid packet/timer input are outside the
   successful loop. There is no claim that a timestamp bound implies
   termination.
2. `Body` is the selected handler graph. A production binding must
   establish node/slot lookup, projection of the complete arena state,
   marks and sequence cursor, invocation of that branch on that input,
   the exact returned state, timer request, ordered children and records.
   `Effects` requires the structural release and acquisition lists,
   distinct next owners, legal timer and wire changes and a certificate
   for each remote child. `Laws` requires unique node IDs, the descriptor
   oracle, generated-event target support and coherent descriptor
   effects. No step, leastness, freshness, successor invariant or whole
   run is assumed. Route and hop selection, the full protocol graph,
   arbitrary mixed batches, stage wiring and the credit-return model
   remain open.
3. F1 needs an accepted model, a post-exchange start, valid bounds and
   a successful sequential drain. F2 needs a successful round at the
   same cut. F3 needs an initial post-exchange start, successful rounds
   and the inclusive stopping condition. F2 and F3 add deterministic
   role results and observation keys to the laws above. F4 uses the full
   actual-service discipline. F5 adds an accepted model, the matched
   round, commuting independent steps and the required candidate order.
   The result is `SameMachineResult` in DaysExecutor, including counted
   LP stores and the six projected fields.
4. The control skeleton matches `run_scalar_event_loop::<true>` by
   review. The Rust loop, callback, role arenas, ordered drain,
   checkpoint reconstruction, companion trace encodings and diagnostic
   planes are not extracted end to end. The pinned translator rejects
   the early return in `packet_hop_at`, nested borrows in
   `packet_incoming_link_at` and the lifetime of the lookup fallback's
   `Iterator::find`. CPU workers and device backends remain
   under complete-state comparisons. No extra axiom is introduced.

## Executable checks

[Witness.lean](Witness.lean) uses the executor's projected RoCE ACK
case. It instantiates a nonempty loop with list-backed container
contracts, the probe transition and a checked timeout emission. The
in-window deadline is removed and the replacement stays beyond stop.
The public result agrees with the actual model round. This projection
does not establish the general RoCE handler.

[Capture.lean](Capture.lean) and the ignored `dispatch_witness` test
compare Full Scalar at 117 and 118 ns on `tcp_loss_k4.toml`. They
check the complete pending keys and data, departures, host 0's FIFO,
counters, cursor and link. The previous completed payload is 0 and
the next selected payload is 96. [Projection.lean](Projection.lean)
keeps host 0, its service link and one receiving LP. It runs two
dispatches through the guard at 118 ns, retains the timer and both
remote holds, and checks the recorded departure, ownership transfer,
actual channel and the three parent-child edges. The projection
renumbers the peer's arena slot, starts the observation totals at zero
and abstracts away all other LPs. [RecordedCut.lean](RecordedCut.lean)
applies the Full log theorem to the same two frames. It uses Q's
contract model of the record sink for any TCP data header with the
captured identity, size and CE bit. The projection gives no independence
proof for the omitted same-time work. `./proofs/mutate-fel.sh scatter` checks the
response to a reversed scatter destination test.
