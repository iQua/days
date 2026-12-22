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
  composes `next_packet`, `spend`, `count` and `successor`: `rate_composes`)
  on a due rate generator with a positive denominator. The tick refuses a
  token that is not the next packet (`min(size, total - sent)` bytes,
  `next_packet_spec`), so this is not a premise. Its `Ok` result is the specification's
  token-bucket tick (`SourceSpec.Rate.tick`) on the bucket the credit
  represents (`credit / (denominator · 10⁹)` bits, `gain_eq` and `fits_iff`),
  and the next emission `SourceSpec.Rate.after`; it records the typed
  `RateTransitionRecord` of the tick. A stale token returns `None` only when
  the premise fails. `Err` is an overflow or that refusal.
- `rate_guarded` shows that, under the same premises, the shipped tick
  agrees with `LeanGuard.Days.Semantics.Rate.tick`, the quanta tick that
  LeanGuard replays over the rate transition records
  (`MechanismEventLog.checkRow`) and over the rate senders that
  `certificate_capture/transport.rs` captures (`Sources.lean`): the bytes
  sent, the bytes and credit after the tick, the next status and deadline,
  and the packet count. The capture's text format is tested
  (`leanguard_capture_transport`).
- `replay_emit` (in [Replay](Replay.lean)) proves that LeanGuard's
  constant step (`LeanGuard.Days.Sources.Source.step`, which `Sources.lean`
  replays over the captured constant senders) is `SourceSpec.Constant.emit`
  from a sender after `k` emissions at packet `k`'s departure, for a
  positive packet size. `constant_replayed` composes it with
  `constant_refines`: every `Ok` result of the shipped constant step is
  LeanGuard's step from the captured source and sender rows (`replaySource`,
  `replaySender`), with the successor's payload as the next payload. The
  capture's columns and their parsing are tested, as for the rate senders.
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

## Lowering

- `lowering_admitted` (in [Lowering](Lowering.lean)) proves that a
  `TrafficKind::Constant` flow lowers to a generator the validator admits.
  `scenario::compile::packet_count` (the shipped function, extracted in
  the Endpoints group) equals the validator's `constant_total` of the
  lowered generator (`lowered_count_eq`), and the fresh state passes
  `constant_shape`, `constant_remaining` (returning that count) and
  `constant_emission`, is `SourceSpec.Constant.Consistent` before its first
  emission with `Remaining` equal to the count, and starts as
  `SourceSpec.Constant.start` (`fresh_admitted`).
- Premises, each established outside the theorem:
  - positive interval and packet size: refused while parsing the traffic
    (`compile.rs`, the zero-interval refusal of `PacketDistribution`
    traffic and `constant_packet_size_bytes`); configuration parsing is
    outside the claim;
  - a duration end and byte count within `u64`:
    `validate_input_bounds` refuses the flow before lowering (two checked
    operations, reviewed);
  - the lowered state itself (`lowered` and `Fresh`): the struct literal
    copying the traffic key into the `ConstantGenerator`, zero counters,
    and the first emission, `Finished` at time 0 when the count is zero and
    otherwise `Scheduled` at `initial_delay_ns` with a fresh `Data` packet
    of the packet size and one `PacketArrival` at that time, are reviewed
    wiring in the lowering loop, as are the payload identity's freshness
    and `validate_scheduled_payload_sequence`, which every scheduled
    generator kind shares.
- The first departure is scheduled even when it lies beyond the scenario
  stop; the specification's `start` and `Consistent` allow this, and the
  run never dispatches it.
- Stage notifies and compute intervals are also `FlowGeneratorKind::Constant`
  generators, but validation skips the constant checks for them
  (`validate_compute_stage` and `validate_notify_timer` own them); they
  belong to the stage row (S1).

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
  Its size needs no assumption: the tick checks it.
- **LOW, documented.** A rate source whose credit lies within two ticks
  of `u128::MAX` (`credit + 2 · tick > u128::MAX`) is outside
  `rate_refines` and `rate_guarded`: only the `Scheduled`/`Blocked` label
  of its next tick can differ, and that tick then errors with
  `CounterOverflow`. Lowering never builds a rate source. Through the image
  API the credit starts at most `u128::MAX + 1 - tick` (validation) and
  grows by at most one tick per tick, so the limit needs an imported credit
  or a tick credit (`rate · interval`) within a factor of the remaining
  ticks of `u128::MAX`.
- Lowering never builds a `Rate` generator.
- [DCQCN's rate forecasts](../Dcqcn/R2.lean) prove the extracted
  remaining ticks, packets within a prefix and successor allocations
  for positive size, rate, denominator and interval. See the
  [DCQCN ledger](../Dcqcn/ASSUMPTIONS.md) for the arithmetic boundary
  and the separate origin-sequence limitation. Lowered DCQCN flows
  are the only TOML-reachable callers of these rate forecasts.

## Checks

- `tests/source_witness.rs` runs the FIFO fixture with a byte bound and an
  exact duration end, and the standalone rational rate source, and
  `CheckSource.lean` requires their nine captured steps to equal
  `SourceWitness.captured`; `SourceWitness.applies` proves each is the
  specification's step from a state meeting the premises. The
  [manifest](group.toml) pins `PASS 9 source steps`.
- The same witness requires each lowered constant source of the FIFO run
  to meet the premises of `lowering_admitted` and to start as
  `SourceSpec.Constant.start` with no emissions.
- `proofs/mutate-source.sh` changes the exclusive duration end, the
  inclusive scenario stop of the step (`next <= stop_time_ns`), the credit
  comparison, the timer of a source that waits for credit, the data injection
  rule and the stopped-admission bound; each must fail in the named theorem
  (`constant_refines` for the first two, `spend_spec`, `successor_spec`,
  `data_before_eq`, `emission_ok`).
