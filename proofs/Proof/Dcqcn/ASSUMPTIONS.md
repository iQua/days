# DCQCN at the hosts of an unreliable flow

The [host steps](HostSpec.lean) and [grid and trace contract](CoverageSpec.lean)
cover an unreliable DCQCN sender and its notification point. The
controller uses the Mellanox-form reaction point in `LeanGuard.Days.Dcqcn`
(`materialize`, `onFeedback`, `settle`). The pacer uses `SourceSpec.Rate`.
The [threat model](../../THREAT_MODEL.md) applies. The proofs quantify over
all inputs in the domains below, regardless of producer. There are zero
known counterexamples within those domains. Two links to the validator
remain open, in the resident inventory and the big-integer forecasts.

## Steps

- `notify_refines` runs the extracted notification point
  (`scalar::dcqcn::notify`, which calls `roce::notification_point_sends_cnp`)
  on any receiver and host counters, for a `Data` packet. A CE-marked
  arrival sends a CNP exactly when `DcqcnHostSpec.Np.sends` (no CNP yet, or
  the last one at least `cnp_interval_ns` earlier); the receiver becomes
  `Np.after`. The host receives the packet; a CNP takes the payload
  `node + node_count · sequence`, counts as sourced and claims an idle
  transmitter (`SourceSpec.claims`); at most one payload per arrival
  (`Counters.arrive`). `Err` is a counter or payload-sequence overflow.
- `feedback_refines` runs the extracted CNP step at the source
  (`scalar::dcqcn::feedback`) on an `Admitted` generator. Every CNP counts.
  A pending flow's controller is `onFeedback` at the event time, the rate
  mirror becomes the new current rate, and the pending tick's status is the
  specification's prediction at the new rate (`DcqcnHostSpec.feedback`,
  through `dcqcn_tick_status`: `tick_status_eq`, `predict_eq`); the record
  is the feedback row. The flow, counts, random state, payload and departure
  are unchanged. A finished or stopped flow is frozen. `Err` is a counter
  overflow.
- `tick_refines` runs the extracted pacing tick (`scalar::dcqcn::tick`) on an
  `Admitted` generator due at the event (`TickDue`) whose token is the next
  packet. It is `DcqcnHostSpec.tick`: the controller advance at `now + 1`
  (`materialize`), the rate-source tick at the advanced controller's rate
  (the H1a pieces `spend`, `count`, `successor`, then `pacer_refines` on the
  bucket of `credit / 10⁹` bits), the next emission `Rate.after`, the freeze
  (`settle` from the controller before, `settle_split`) when no tick follows,
  the rate mirror, the host count, the next token, and, for a full trace,
  the tick record with its bound, counts and freeze flag. `Err` is a time,
  payload-sequence or counter overflow.
- `tick_guarded` and `feedback_guarded` (in [Guard](Guard.lean)) show that
  every record of `DcqcnHostSpec.tick` and `DcqcnHostSpec.feedback` from a
  valid controller passes LeanGuard's row check
  (`LeanGuard.Days.DcqcnEventLog.checkRow`) at an event of the matching
  phase, a tick below the largest time. `tick_record_guarded` and
  `feedback_record_guarded` compose them with the step theorems: every
  record the shipped steps write passes the row check at its own key, node
  and flow. The event phase (1 for a pacing timer, 0 for an arrival) is the
  dispatcher's (`event_phase_refines`, Time group).
- `on_feedback_refines`, `settle_refines` and `first_decrease_refines` are
  the controller entries ported from the protocol campaign
  (`proof/protocols` at `97493f6f`); `successors_valid` keeps
  `validState` across `materialize`, `onFeedback` and `settle`.

## Admission and preservation

- [AdmissionChecks](AdmissionChecks.lean) and [Admission](Admission.lean)
  use the existing Time extraction. For any packet and timer queries,
  kind `Dcqcn d` and a pending deadline in range, successful
  `validate::dcqcn::sender` implies `Admitted g d stop` (`sender_admitted`).
  The deadline condition is vacuous for a frozen state. On a pending
  sender the validator also reports active, finds a plain unmarked
  descriptor of the right flow and length, and counts one matching
  timer at a grid time (`Token`). Correct lookup by payload ID and
  completeness of the queries are caller obligations.
- `Admitted g d stop` requires kind `Dcqcn d`, a valid configuration
  and controller (Q63 alpha in [0,1], bounded stage, both rates in
  [rateFloor, maximum], pristine until armed), denominator one, a positive
  pacing interval, a rate mirror equal to the current rate and at most
  the total bytes sent. A pending deadline must lie at or before the stop
  and its status must predict the next tick at the current rate.
- `Room` requires `credit + future · (maximum · interval) ≤ 2^128 − 1`.
  A pending timer in range has `future = (stop − deadline) / interval + 1`.
  This covers a deposit for feedback's prediction (`Admitted.deposit`)
  and the tick plus its next prediction if still in range
  (`Admitted.tick_room`). A finished or stopped sender has zero deposits.
  Its credit already fits by type. For example, at 18,000,000,000,000,000,000
  bps and a 10,000,000,000,000,000,000 ns interval, one deposit less one
  packet can fit even though a second deposit would overflow. No second
  deposit executes on the finished sender.
- **LOW, edited checkpoint.** The shipped validator counts zero future
  ticks for a pending deadline beyond the stop. An imported pending
  sender at maximum credit can then pass as blocked because checked
  addition overflows, while the unbounded prediction is scheduled. The
  admission and preservation domain excludes exactly this timing case
  via `InWindow` for pending timers. Fresh producers and the tick's
  successor rule do not issue such a timer. This adds no refusal.
- [Preserve](Preserve.lean) proves `feedback_preserves` for every
  successful CNP step and `tick_preserves` for every successful due
  tick returning a tick result with the correct head packet size.
  Both recover `Admitted` at the same stop. Feedback keeps the budget
  unchanged. A tick adds at most one maximum deposit and removes at
  least one remaining grid instant (`future_decreases`). No proof
  assumes that the caller revalidated the successor.
- Word arithmetic uses `u64` and `u128` with the Q63 alpha of
  `LeanGuard.Days.Dcqcn` (`wide_bound`, `try_from_saturates`).

## Controller log and transport witness

- [Replay](Replay.lean) relates the actual `DcqcnEventLog.stepRow` to
  key order, the pristine or continuous per-flow history, the fixed
  positive tick grid and `checkRow`. No row can follow a freeze.
  `step_checked` includes advance rows. On unreliable-flow rows
  (feedback or tick), `row_iff` identifies the controller step in
  both directions. `check_rows_iff` and `observed_rows_iff` cover arbitrary
  interleavings of those rows, including the nonempty and order checks.
- [Join](Join.lean) proves `join_iff` for arbitrary typed logs, even
  mixed logs. In addition to arrival order (`cnp_order_iff`),
  `checkCnpJoin` requires
  distinct payloads, including after freeze, and a tick for each
  arriving flow. Feedback and CNP counts at each time and flow agree
  through the inclusive freeze instant. Later CNPs need no feedback
  row. `logs_iff` combines this with the coverage-emitting checker for
  unreliable flows.
- [Transport](Transport.lean) relates `DcqcnWitness.receive` to the
  extracted notification decision and checks the exact CNP evidence.
  `prediction_eq`, `reference_tick` and `tick_witness` cover the pacer,
  the emitted payload, child timer checks, successor and freeze.
  [Dispatch](Dispatch.lean) combines the controller and transport
  checks. The converse for feedback uses a pending source. For ticks
  the clock must be below `u64::MAX`, the rate denominator must be one
  and the head packet must have positive length. The host's input
  controller, bucket and dispatch time must match the witnesses.
  `checked_tick` derives the record including the freeze bit. A
  controller row alone does not determine how much data remains.
  `tick_agrees`, `checked_feedback` and `late_feedback` preserve agreement
  on the bucket, time, status, rate and arrivals. The last case increments
  arrivals without producing a controller row. `timer_iff` checks the
  child descriptor, including the creation stamp when supplied.
- Dispatch and inventory wiring is reviewed. This includes the outer
  `DcqcnWitness.check` and replay loops, ownership, table cardinality,
  mapping packet IDs and pairing the two logs to the same dispatch.
  `guardRow` models the record fields written by `mechanism_trace.rs`.
  CSV serialization and parsing are tested by the LeanGuard shard.

## Reservation and remaining work

- [Reservation](Reservation.lean) proves `live_of_marked` for resident
  data already marked or subject to an extracted queue mark at a
  remaining switch egress. With this per-flow lookup,
  `resident_reply` gives the extracted frame size and reverse route
  even with zero new sends. `future_replies` covers the checked additions
  of resident and generated data to the possible feedback count.
- `Prefix.bounds` counts successful extracted notification calls,
  interleaved with arbitrary other allocations. Given a successful
  `reserve::payload`, the checked sum of data and other slots, and a
  valid node index, `reserved_payload` proves availability, ownership,
  freshness and safe increment of the next sequence. Each data
  arrival must have a distinct payload from the resident or generated
  inventory, each bounded by its forecast. Other allocations must
  fit their own slots. These are event-delivery and inventory premises.
- **Open resident link.** The concrete image scan, cursor and queue
  lookups feeding `dcqcn_data_can_still_emit_cnp` and
  `live_dcqcn_cnp_flows` must supply the modeled inventory. The route
  suffix uses the first eligible selection on a validated route
  without repeated links. The dense per-flow counts and host sum in
  `future_work` and the payload reservation must supply the checked
  additions above. The pinned translator fails on the iterator path
  at the associated-type constraint on `Iterator::copied`.
- [Bounds](Bounds.lean) and [Quanta](Quanta.lean) prove the natural-number
  formulas for the first finishing tick, packet count at every prefix
  and allocations through the penultimate executable tick. They allow
  arbitrary initial credit, zero work and a shorter last packet.
  `Bounds.generator` instantiates the rational specification at actual
  generator fields, with positive size, denominator, rate and interval.
  Counts fit `u64`. This is a constant-rate calculation.
- [Capacity](Capacity.lean) relates that forecast to a changing rate.
  Starting at the cut, `Paced.feedback` leaves the pacer alone and
  `Paced.tick` adds a tick at or below the configured maximum while
  data remains. For any such prefix within the forecast window,
  `Paced.generated` bounds the number of sends by the maximum-rate
  packet count. At equal packet counts both runs have sent the same
  bytes, so the faster run can afford any packet the slower one sends.
- **Open R2 link.** Relate successful
  `remaining_rate_pacing_ticks`, `rate_packets_within_ticks` and
  `rate_payload_allocations` to these formulas, including their early
  exits and checked conversions. Even with Time's library includes,
  extracting `divide_rounding_up` produces an external template for
  conversion from `u8`, addition, subtraction, division and equality
  on `BigUint`. No such templates or new arithmetic axioms enter the proof.

## Live witness

`tests/dcqcn_witness.rs` validates and runs
`configs/dcqcn/dcqcn_single_flow.toml`. `CheckDcqcn.lean` pins the 20
ticks and two live CNPs to `DcqcnWitness.captured` and the manifest
requires `PASS 22 DCQCN steps`. `DcqcnWitness.applies` checks the
premises on both sides of every live step as well as the bucket,
status, bound and freeze. [CutWitness](CutWitness.lean) proves that
the extracted `sender` accepts the initial generator as active with
its packet and timer queries (`initial_accepted`). `initial_admitted`
applies `sender_admitted` to that result and ties the generator and
token to the capture. All 22 rows and both arrivals pass `checkTrace`.
The origin sequences and CNP payload IDs come from the same run's
Full CSVs. They are fixed in Lean and absent from the sender capture.
`DcqcnWitness.forecast` checks 20 ticks, 20 sends and 19 new descriptors
at the maximum rate. `frozen_accepted` proves that the extracted validator
accepts the finished one-packet example as inactive for any packet
and timer queries. `frozen_cut` derives admission and checks the
overflow that a further deposit would cause.

## Reviewed wiring and documented limits

- The handlers in `scalar/host.rs` keep the lookups (the flow, the
  receiver by flow, the generator by `first_generator`), the packet store,
  enqueue (`source::position`, Source group), the arrival and sourced
  records (Queue group) and the child emission order.
- **LOW origin sequence.** `executable_dcqcn_pacing_ticks` bounds a DCQCN
  flow's remaining ticks at `minimum_rate_bps`, but the controller's rate
  can fall to `dcqcn_rate_floor_bps(minimum) < minimum` (the average
  `floor(R_C/2) + floor(R_T/2)`), so the bound can undercount ticks. It
  feeds only the origin-sequence reservation; exceeding it needs a sequence
  within the run's event count of `u64::MAX`, which no fresh configuration
  reaches.
- **Unreachable.** `emit_feedback_driven_packet` has no caller path
  (`apply_generator_feedback` returns `None` for every generator kind).
- Complete-state comparisons test the separate Metal and CUDA arithmetic.
