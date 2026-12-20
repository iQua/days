# Constant and rational rate sources at a host

[The specification](Spec.lean) and the [threat model](../../THREAT_MODEL.md)
apply. The unit is one open-loop source generator of one host and the host
queue it injects into. There are zero known counterexamples in the domains
below. The results quantify over the input state, including imported
checkpoints and image-API generators.

## Steps

- `constant_refines` runs the extracted constant arrival step
  (`scalar::source::constant`) on a generator whose kind is `Constant`,
  which is due at the event (status `Scheduled`, the event's time and
  payload) and consistent (`SourceSpec.Constant.Consistent` after its `k`
  emissions), with a token packet of the configured size. Every `Ok` result
  is `SourceSpec.Constant.emit`: `k + 1` packets, `(k + 1)` packets of bytes,
  and the next emission, scheduled within the stop time, stopped beyond it,
  or finished with the time of the last emission. A scheduled successor gets
  the payload `node + node_count · sequence` and the next sequence. Every
  `Err` is a counter, time or payload-sequence overflow.
- `inject_spec` counts the sourced packet and claims the transmitter
  (`SourceSpec.claims`) for the constant and preloaded arrivals.
- `rate_refines` runs the extracted rate tick (`scalar::source::rate`, which
  composes `spend`, `count` and `successor`: `rate_composes`) on a due rate
  generator whose token is the next packet (`min(size, total - sent)`
  bytes) and a positive denominator. Its `Ok` result is the specification's
  token-bucket tick (`SourceSpec.Rate.tick`) on the bucket the credit
  represents (`credit / (denominator · 10⁹)` bits, `gain_eq` and `fits_iff`),
  and the next emission `SourceSpec.Rate.after`; it records the typed
  `RateTransitionRecord` of the tick. A stale token returns `None` only when
  the premise fails. `Err` is an overflow.
- `rate_guarded` shows that, under the same premises, the shipped tick
  agrees with `LeanGuard.Days.Semantics.Rate.tick`, the quanta tick that
  LeanGuard replays over the rate transition records
  (`MechanismEventLog.checkRow`) and over the rate senders that
  `certificate_capture/transport.rs` captures (`Sources.lean`): the bytes
  sent, the bytes and credit after the tick, the next status and deadline,
  and the packet count. The capture's text format is tested
  (`leanguard_capture_transport`).
- `position_eq` runs the extracted injection position
  (`scalar::source::position`) on any queue given as two slices in order,
  with a store read `Reads` that returns each resident packet: a control
  packet goes after the leading run of control packets at or before its key,
  a data packet after the last packet at or before it (`place`).
  `place_sorted` shows that on a queue in injection order this is
  `SourceSpec.inject` and the queue stays in injection order.
- `SourceSpec.Constant.emit_consistent`, `Constant.remaining_step` and
  `Rate.tick_consistent` show that each emission keeps the generator
  consistent with one packet fewer to send, so the premises hold at the
  next step as well as at admission.

## Admission

- `constant_admitted` proves that `validate::source::{constant_shape,
  constant_remaining, constant_emission}` accept only consistent constant
  generators, with a scheduled token of its own flow, data kind and size,
  one matching `PacketArrival` at its departure, and a stopped departure
  beyond the stop time. `constant_remaining` returns
  `SourceSpec.Constant.Remaining`, the number of packets still to send.
- `rate_admitted` proves that `validate::source::{rate, rate_remaining}`
  accept only rate generators with a positive denominator whose sender is
  consistent (`SourceSpec.Rate.Consistent`), with a pending token as the
  tick theorem requires and `SourceSpec.Rate.RemainingPackets` remaining.
- These functions are called from `validate_generators` and
  `remaining_generator_packets` for every constant and rate generator; the
  call sites and the closures that look up image packets and initial events
  are reviewed wiring.

## Caller obligations and limits

- The handlers in `scalar/host.rs` resolve the generator by flow
  (`HostStageIndex`), pass `ProbedTable::index_mut` of that position, the
  host's sequence and counters, the event and the token's resident
  descriptor, and then enqueue, record, insert the successor and emit the
  children in the order the steps return them. This glue, `emit_from_host`
  (the shipped `ChildEmission::emit`, proved in Time as `emit_exact`) and
  `record::sourced` (Q1) are composed by review, as in the other rows.
- The token's resident descriptor is the image packet the validator read
  or the successor the previous step created (row PS proves the store).
- **LOW, documented.** A rate source whose credit lies within two ticks
  of `u128::MAX` (`credit + 2 · tick > u128::MAX`) is outside
  `rate_refines` and `rate_guarded`: only the `Scheduled`/`Blocked` label
  of its next tick can differ, and that tick then errors with
  `CounterOverflow`. Lowering never builds a rate source. Through the image
  API the credit starts at most `u128::MAX + 1 - tick` (validation) and
  grows by at most one tick per tick, so the limit needs an imported credit
  or a tick credit (`rate · interval`) within a factor of the remaining
  ticks of `u128::MAX`.
- **Open (H1 remainder).** Lowering (`src/scenario/compile.rs`) is not
  proved to build admitted constant sources (`SourceSpec.Constant.Consistent`
  with no emissions, the matching initial packet and first event).
  Validation runs before every execution, so a lowered source reaches the
  steps only through `constant_admitted`. Lowering never builds a `Rate`
  generator.
- **Open (H1 remainder).** The remaining pacing-tick and executable-packet
  bounds (`remaining_rate_pacing_ticks`, `rate_packets_within_ticks`,
  `rate_payload_allocations`, in `num-bigint`) are not proved against
  `SourceSpec.Rate.RemainingTicks`. They size device capacity and the
  payload sequence space; the proved steps return `Err` on a payload
  sequence or counter overflow instead of taking a wrong step.
- **Open (H1 remainder).** `Sources.lean` replays the captured constant
  senders with its private `Source.step`; no theorem relates it to
  `SourceSpec.Constant.emit`, so the constant capture is tested
  (`leanguard_capture_transport`), not proved.

## Checks

- `tests/source_witness.rs` runs the FIFO fixture with a byte bound and an
  exact duration end, and the standalone rational rate source, and
  `CheckSource.lean` requires their nine captured steps to equal
  `SourceWitness.captured`; `SourceWitness.applies` proves each is the
  specification's step from a state meeting the premises. The
  [manifest](group.toml) pins `PASS 9 source steps`.
- `proofs/mutate-source.sh` changes the exclusive duration end, the
  credit comparison, the data injection rule and the stopped-admission
  bound; each must fail in the named theorem (`constant_refines`,
  `spend_spec`, `data_before_eq`, `emission_ok`).
