# DCQCN at the hosts of an unreliable flow

The [host steps](HostSpec.lean) and [grid and trace contract](CoverageSpec.lean)
cover an unreliable DCQCN sender and its notification point. The
controller uses the Mellanox-form reaction point in `LeanGuard.Days.Dcqcn`
(`materialize`, `onFeedback`, `settle`). The pacer uses `SourceSpec.Rate`.
The [threat model](../../THREAT_MODEL.md) applies. The proofs quantify over
all inputs in the domains below, regardless of producer. There are zero
known counterexamples within those domains.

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
  `Admitted` generator due at the event (`TickDue`). The tick refuses a token
  that is not the next packet. Otherwise it is `DcqcnHostSpec.tick`: the controller advance at `now + 1`
  (`materialize`), the rate-source tick at the advanced controller's rate
  (the H1a pieces `spend`, `count`, `successor`, then `pacer_refines` on the
  bucket of `credit / 10⁹` bits), the next emission `Rate.after`, the freeze
  (`settle` from the controller before, `settle_split`) when no tick follows,
  the rate mirror, the host count, the next token, and, for a full trace,
  the tick record with its bound, counts and freeze flag. `Err` is a time,
  payload-sequence or counter overflow, or that refusal.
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

## Three timers that fire one by one

- [TimerSpec](TimerSpec.lean) is the machine of the source: each firing
  of the alpha, the increase and the decrease timer is a step, in the
  order of time, and a feedback is a step of its own. The decrease timer
  fires at every interval, also without a report. `late_timers` proves
  that `onFeedback` and `materialize`, which apply the timers late, give
  its two rates after every sequence of calls with times that do not
  decrease, and at every later bound. After `settle` and directly after
  each cut every field is equal, alpha included. `materialize_twice`: an
  advance may stop at any earlier bound.
- `shipped_timers` states the same for the shipped `on_feedback`,
  `materialize` and `settle`. The start is any state that passes
  `controller_state_ok` or `sender_admitted`.
- The order at one time is the specification's: feedback, alpha, increase,
  decrease. HPCC's and SimAI's ns-3 run events of one time in the order in
  which they were scheduled (read in the source, not run). With their
  intervals in whole microseconds
  the alpha timer never shares a time with the other two (the decrease
  grid is 1 ns later). An increase and a decrease check at one time have
  the same order as here if `rp_timer_ns > rate_decrease_interval_ns`, as
  in the defaults (900,000 and 4000) and in HPCC's and SimAI's shipped
  files. With a shorter or equal increase interval ns-3 checks the
  decrease first. A feedback at the time of a timer is first here; in ns-3
  the order depends on when the arrival was scheduled.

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

## Resident inventory and payload reservation

- [InventorySpec](InventorySpec.lean) separates fresh replies from
  reverse traffic. A CNP already on the wire has a payload ID. It
  counts toward delivery capacity without using another ID.
- [ImageScan](ImageScan.lean) proves that the extracted
  `executable_resident_packets` visits each eligible occurrence once
  in descriptor order. A plain data packet counts exactly when
  its ID is absent from the pending set. `pending_payload` includes
  both scheduled and blocked DCQCN tokens and excludes frozen ones.
- [Marking](Marking.lean) proves the policy, egress and route scans.
  [LiveFlows](LiveFlows.lean) proves membership in the extracted
  `live_dcqcn_cnp_flows` at each matching DCQCN flow is exactly
  `Inventory.live`. Both frame sizing and delay validation use the
  same set. A resident can have CE already or acquire it from a
  queue decision on the remaining route. `reverse_frame` gives a
  full CNP and the reverse route even when no further sends are
  possible. The suffix starts at the first queue selection still
  available. Route validation excludes revisits before these scans.
- [Dense](Dense.lean) proves the effect of the mutable slice updates,
  including all unchanged cells. [HostBudget](HostBudget.lean) derives
  `Cut.replies` and `Cut.reverse` from the two checked additions in
  `inventory::replies`. Every outstanding data occurrence counts here,
  regardless of CE. `host_sum` reads the successful checked additions
  in execution order. `host_slot` isolates one receiver's charge in
  the final allocation total, allowing later RoCE charges.
- [ReserveCut](ReserveCut.lean) composes these counts and the actual
  maximum-rate packet forecast with [Reservation](Reservation.lean).
  At any prefix of extracted notification calls, each distinct data
  arrival from the cut or later sends has a fresh, correctly owned ID
  and a safe sequence increment. The prefix can include arbitrary
  unrelated sequence uses within their own budget. Drops are allowed.
  The execution must supply distinct delivery, payload provenance and
  one issued ID per send. These are premises on dispatch and ownership.

## Pacing forecasts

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
- [RateBounds](RateBounds.lean) and [PacketBounds](PacketBounds.lean)
  run the extracted functions on the arithmetic interface. They prove
  safety of the word division and remainder, the prerequisites of
  unbounded subtraction and division, fit on narrowing, the inclusive
  grid and the last-tick subtraction. Successful extracted
  `source::rate_remaining` supplies byte and packet bookkeeping.
- [R2](R2.lean) derives `RemainingTicks`, `Packets` and `Allocations`
  from successful Rust returns, including the zero-window allocation
  path that skips bookkeeping. These results apply to rate and DCQCN
  generators, which are never compute generators. The DCQCN caller
  uses `fastest` for packets and allocations. `sends` combines the
  extracted result and the caller's pending guard with `Paced.generated`.
  A frozen sender contributes zero new sends. A send that issues
  another descriptor leaves both time and data. `Paced.successors`
  and `descriptors` bound such prefixes by the successful allocation
  result, even if the maximum-rate sender would already have finished.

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

[InventoryWitness](InventoryWitness.lean) checks the extracted forecasts
on the same initial generator. The Rust test also requires two admitted
checkpoints (`PASS 2 DCQCN inventory cuts`). At 1 ns the sender has issued
payload 0 and reserved 6. At 19200 ns the sender has finished, but
marked payload 114 is still in flight. The receiver can still allocate
sequence 2. Its notification interval can suppress this reply.

## Reviewed wiring and documented limits

- The handlers in `scalar/host.rs` keep the lookups (the flow, the
  receiver by flow, the generator by `first_generator`), the packet store,
  enqueue (`source::position`, Source group), the arrival and sourced
  records (Queue group) and the child emission order.
- The `pacing::Natural` adapter uses ordinary `num-bigint` construction,
  comparison, minimum, maximum, arithmetic and conversion to `u64`.
  These primitives have the semantics of `RateBounds.arithmetic`.
  The adapter and library implementation are reviewed and trusted.
  The guards, formulas and checked word operations are extracted.
- The validator builds the pending and live sets, supplies faithful
  flow, generator, first-selection and queue lookups through
  `ResidentImage`, and stores the visited descriptor references and
  set insertions. The callback models use pointwise membership,
  indexed reads and append. This collection plumbing is reviewed.
  Dense keys fit `usize`. Vectors start at zero. Other generators
  leave this flow's cell unchanged, the host includes its receiver,
  and later successful checked additions cannot lower its sum.
  The outer loops, status dispatch and diagnostic mapping are reviewed.
- **LOW origin sequence.** `validate_origin_sequences` uses
  `executable_rate_pacing_ticks` at `minimum_rate_bps`, but the controller's rate
  can fall to `dcqcn_rate_floor_bps(minimum) < minimum` (the average
  `floor(R_C/2) + floor(R_T/2)`), so the bound can undercount ticks. It
  feeds only the origin-sequence reservation; exceeding it needs a sequence
  within the run's event count of `u64::MAX`, which no fresh configuration
  reaches.
- Complete-state comparisons test the separate Metal and CUDA arithmetic.
