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
  optional cut.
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
   multi-request batches, stage wiring and the credit-return model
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
   checkpoint reconstruction, trace encodings and diagnostic planes
   are not extracted end to end. CPU workers and device backends remain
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
the next selected payload is 96. The response to a reversed scatter
destination test is checked by `./proofs/mutate-fel.sh scatter`.
