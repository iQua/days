# DCQCN at the hosts of an unreliable flow

[The host steps](HostSpec.lean), [the remaining grid and trace contract](CoverageSpec.lean)
and the [threat model](../../THREAT_MODEL.md)
apply. The controller is the Mellanox-form reaction point of
`LeanGuard.Days.Dcqcn` (`materialize`, `onFeedback`, `settle`); the pacer is
the rate source of `SourceSpec.Rate` (Source group). The unit is one
unreliable DCQCN flow: its sender's generator at the source host and its
notification point at the target host. There are zero known counterexamples
in the domains below. The step results quantify over every generator state
that satisfies `Admitted`, whatever produced it; that the validator's
admission establishes `Admitted` is open (below).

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

## Premises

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
- Words: the arithmetic is on `u64`/`u128` values with the Q63 alpha of
  `LeanGuard.Days.Dcqcn` (`wide_bound`, `try_from_saturates`).

## Witness

`tests/dcqcn_witness.rs` runs `configs/dcqcn/dcqcn_single_flow.toml` and
captures every transition of the sender with its controller record
(22 steps: 20 ticks, two CNPs). `CheckDcqcn.lean` requires them to equal
`DcqcnWitness.captured`; `DcqcnWitness.applies` checks the premises above on both
sides of each live step, that its pacer is the specification's rate tick at the
record's rate with the next emission of `Rate.after`, that its bound is
`now + 1` and its freeze flag `¬ pending`, and that every live CNP meets the
premises and re-predicts at the new rate. The manifest pins
`PASS 22 DCQCN steps`. The controller's own equation for each row is the
step theorem's; its replay over all rows is LeanGuard's
(`DcqcnEventLog`).

## Reviewed wiring and open items

- The handlers in `scalar/host.rs` keep the lookups (the flow, the
  receiver by flow, the generator by `first_generator`), the packet store,
  enqueue (`source::position`, Source group), the arrival and sourced
  records (Queue group) and the child emission order.
- **Open (H2b):** the validator's sender admission
  (`validate::dcqcn::sender`, `controller_state`) implies `Admitted` and the
  tick's room; preservation of `Admitted` by the tick and the feedback
  (its parts: `successors_valid` for the controller, `Rate.tick_consistent`
  for the pacer); the validator's reservation for CNPs that resident data
  can still trigger (`live_dcqcn_cnp_flows`) and the run-level data count.
- **Open (bridge, trace level):** no theorem yet relates the
  specification to `DcqcnEventLog.stepRow` (the first row of a flow is
  `pristine`, each before-state is the previous after-state, no row after
  the freeze, one tick grid), to `checkCnpJoin` (each CNP up to the freeze
  matches exactly one feedback row at its time and flow), or to
  `LeanGuard.Days.DcqcnWitness`, whose private `receive` (the notification
  point) and `tick` (the pacer, `Semantics.Rate.tick`) replay the captured
  trace; bridging those needs public LeanGuard definitions first. The
  converse of the row bridge (an accepted row is the specification's step)
  is not proved. `guardRow` models the record, CSV and `Row` path
  (`mechanism_trace.rs` writes the before-controller's configuration); that
  path is tested (`leanguard_dcqcn_replay`), not proved.
- **Open (R2):** the num-bigint tick bounds `remaining_rate_pacing_ticks`,
  `rate_packets_within_ticks` and `rate_payload_allocations` against
  `SourceSpec.Rate.RemainingTicks`.
- **LOW, documented:** `executable_dcqcn_pacing_ticks` bounds a DCQCN
  flow's remaining ticks at `minimum_rate_bps`, but the controller's rate
  can fall to `dcqcn_rate_floor_bps(minimum) < minimum` (the average
  `floor(R_C/2) + floor(R_T/2)`), so the bound can undercount ticks. It
  feeds only the origin-sequence reservation; exceeding it needs a sequence
  within the run's event count of `u64::MAX`, which no fresh configuration
  reaches.
- **Not on any path:** `emit_feedback_driven_packet` has no caller path
  (`apply_generator_feedback` returns `None` for every generator kind).
- Metal and CUDA run their own DCQCN arithmetic; complete-state identity
  tests them.
