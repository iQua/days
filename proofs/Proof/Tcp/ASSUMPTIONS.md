# TCP (H4a, H4b)

The claim covers the congestion controller of a Days TCP sender
(`executor/src/tcp.rs`), the receiver's range merge
(`executor/src/scalar.rs::tcp_receive_range`), the sender's segment ledger
(`executor/src/tcp_ledger.rs::{record, acknowledge}`) and validation's TCP
checks (`executor/src/validate/tcp.rs`), on every admitted state and every
input. The [controller specification](Spec.lean) is written from RFC 5681
§§3.1–3.2, RFC 6582 §3.2, RFC 9438 §4 and RFC 6298 §§2, 5; the
[byte-stream specification](Stream.lean) from RFC 9293 §§3.3.1, 3.10.7.4 and
RFC 1122 §4.2.2.15. Both list the documented Days differences. The functions
are part of the [Time extraction](../Time/roots). The
[threat model](../../THREAT_MODEL.md) applies.

## The results

- Controller (H4a): `new_ack_refines`, `dup_ack_refines`, `timeout_refines`
  (the shipped `TcpCongestionControl::{on_new_ack, on_duplicate_ack,
  on_timeout}`, with `set_recovery_high_sequence` as the handler applies it,
  are the specification's `Control.newAck`, `dupAck` and `timeout`);
  `reno_refines`, `cubic_refines`; `rto_refines`; `k_eq`, `window_eq`,
  `count_loop`, `count_closed` and the step lemmas.
- Domain preservation (H4b, [Domain](Domain.lean)): `Control.Valid mss nxt`
  is validation's whole controller domain (the admitted windows, the
  generator's MSS, and in fast recovery a recovery point within the sent
  bytes). `Control.newAck_valid`, `dupAck_valid` (recovery point at most
  `nxt`) and `timeout_valid` keep it, `initial_valid` gives it for both
  constructors, and `new_ack_valid`, `dup_ack_valid`, `timeout_valid` state
  it for the shipped controller, so the refinement theorems apply to every
  event of a run.
- Receiver (H4b, [Merge](Merge.lean), [Receive](Receive.lean)):
  `receive_eq` (the shipped merge is `Merge.merge` on every receiver),
  `receive_refines` (on a canonical receiver it is `TcpStream.Receive`: the
  result is canonical and holds exactly the old bytes and the segment's) and
  `receive_admitted` (a segment ending within the flow keeps
  `TcpStream.ReceiverAdmitted`).
- Segment ledger (H4b, [Ledger](Ledger.lean)): `acknowledge_refines` (on
  `Ledger.Admitted una nxt` and an ACK at most `nxt`, `acknowledge` succeeds
  and is `TcpStream.acknowledge`: entirely acknowledged segments are removed
  and a partly acknowledged one is trimmed to begin at the ACK);
  `acknowledge_admitted` (the result is admitted from the ACK);
  `segment_at_ack` (below `nxt` a segment starts at the ACK, the one a
  retransmission reads); `record_refines` (`record` stores the unmarked
  segment as `TcpStream.record` does and refuses exactly a recorded segment
  of another length); `record_retransmit` (recording a recorded segment again
  with its length keeps the domain) and `record_fresh` (a fresh segment at the
  next sequence extends the domain to its end); `acknowledge_keys` (any
  successful `acknowledge` of TCP data leaves nothing below the ACK, the
  normalization checkpoint seeding applies).
- Validation (H4b, [Admit](Admit.lean)): `receive_ranges_spec` accepts
  exactly `ReceiverAdmitted`; `ledger_cover_spec` accepts exactly a ledger
  whose segments from the cumulative ACK below the next sequence tile those
  bytes, and `ledger_cover_admitted` exactly `QueueAdmitted` on a normalized
  ledger; `trigger_bound_spec`, `install_bound_spec` and
  `attempt_bound_spec` compute `TcpStream.triggers`, `installBound` and
  `attemptBound` and refuse exactly the bounds above 64 bits.

## The domain

- Controller: `Control.Admitted` (a positive MSS; for CUBIC
  `seg ≤ cwnd ≤ maxWindow` and `ssthresh`, `W_est`, `W_max`, `cwnd_prior`
  at most `maxWindow`), and `Control.Valid` as above. Validation refuses
  every other controller. FastRecovery with recovery point 0 is covered.
- Receiver: `ReceiverAdmitted total frontier held` (frontier within the flow,
  canonical held ranges ending within it), which validation's
  `receive_ranges` accepts exactly. A representation premise: the held
  ranges are fewer than `usize::MAX` (any vector of 16-byte ranges in memory
  is).
- Ledger: `Ledger.Admitted una nxt` = `QueueAdmitted` (no segment below
  `una`, the segments below `nxt` tile `[una, nxt)`), every entry a TCP data
  descriptor recorded under its own sequence number, every length positive.
  Validation establishes `QueueAdmitted` (`ledger_cover_admitted` on the
  ledger normalized by `acknowledge` at `una`, `acknowledge_keys`); the data
  and length facts come from checkpoint seeding (`seed_segment` records only
  `TcpData` under its header sequence; validation refuses empty packets),
  which is reviewed glue.
- Inputs are arbitrary 64-bit words.

## Library contract

`MapContract` states what `BTreeMap<u64, PacketDescriptor>` provides through
the `Segments` trait: a sorted association list whose keys fit 64 bits;
`split_off k` splits at `k`; `pop_last` removes the last entry; `get` and
`insert` look up and replace by key, keeping sequence order
(`TcpStream.record`); `first_from k` returns the first entry at or after `k`.
This contract is in the trusted base for `BTreeMap`. It is satisfiable:
`MapModel.contract` proves that a sorted association list
([MapModel](MapModel.lean)) meets it, and `CheckStream.lean` replays the
witness through that model.

## Caller obligations (H4c)

The host handlers in `executor/src/scalar/host.rs` supply the inputs and the
order of calls; these are reviewed, not yet proved:

- `host_tcp_ack_arrival` calls `update_rto_ns` and `on_new_ack` with the RTT
  sample `max(now − echoed send time, 1)`, the flight before the ACK and the
  cumulative acknowledgment `min(ack, next_sequence)` when it advances
  `highest_ack`, then `acknowledge_segments` at that acknowledgment; for an
  ACK equal to `highest_ack` with data outstanding it calls
  `on_duplicate_ack(bytes_in_flight, now)` and, when it returns true,
  `set_recovery_high_sequence(next_sequence)`.
- `host_retransmission_timeout` calls `on_timeout(bytes_in_flight, now)` then
  `set_recovery_high_sequence(next_sequence)`, and backs off the RTO as
  `min(2 × timer RTO, 60 s)` (`TcpSpec.backoff`).
- `host_tcp_data_arrival` calls `tcp_receive_range` with the segment's
  sequence and its end, which the sender keeps within the flow's bytes.
- `prepare_tcp_attempts` records each sent segment with `seed_segment`: a
  fresh one at `next_sequence` (`record_fresh`), a retransmission at a
  recorded sequence with the recorded length (`record_retransmit`;
  `segment_at_ack` gives the segment at the cumulative ACK). The burst plan,
  the retry choice and timer arm, replacement and retirement are H4c's
  sender step.
- The validator's finite-run bounds are counts; that each trigger installs
  at most one timer and adds at most one window fragment and one
  retransmission is an H4c obligation on the handlers.
- The constructors receive the flow's MSS from the compiler.

## Vacuity

- `tests/tcp_witness.rs` (pinned `PASS 21 TCP transitions`): the first
  controller transition of each class from three real Scalar runs;
  `TcpWitness.applies` proves every state admitted, and `CheckTcp.lean`
  replays each row through the extracted controller.
- `tests/tcp_stream_witness.rs` (pinned `PASS 6 TCP receivers, 54 TCP
  ledgers`): cuts of the Reno loss fixture and a CUBIC variant at 1–400 µs.
  `TcpStreamWitness.receivers_apply` and `ledgers_apply` prove every row is
  in the receiver and ledger domains, and `CheckStream.lean` replays each
  through the extracted validation checks, receive merge, `record` and
  `acknowledge`. No real ACK in these runs falls strictly inside a segment,
  so the trim branch is covered by the proofs and mutations only.

## Premises the callers supply

- `trigger_bound_spec`: the earliest pending instant is at most the stop (the
  flow index takes it among events within the stop).
- `ledger_cover_spec`: `highest_ack ≤ next_sequence` (validation's generator
  check runs first). `acknowledge_refines`: the acknowledgment is at most
  `next_sequence` (the handler passes `min(ack, next_sequence)`).
- `receive_admitted`: the segment ends within the flow's bytes (the sender
  keeps its data within `total_bytes`; validation checks imported data).
- `Ledger.Admitted`'s data and positive-length facts come from checkpoint
  seeding and validation's packet checks, which are not extracted.

## Reviewed glue, not proved

- `acknowledge_segments`, `seed_segment`, `seed_image` and `normalize_image`
  (the per-flow map lookup and creation, removal of an emptied flow, and the
  seeding loop) around the proved per-flow `record` and `acknowledge`.
- In validation: the `checked_add` of `validate_tcp_timer_capacity`, the
  packet loop of `validate_tcp_sequences` (data within the flow, no segment
  beyond the next sequence except the scheduled send), the lookups feeding the
  bounds and `PreloadedTcpAcks::extra_triggers`, and the message formatting.

## Admission (decision 1111)

An unreleased TCP collective stage must have no pending imported ACK arrival
at its sender. Validation checks the index's total for that flow, including
arrivals beyond the stop. No producer can send data for the stage before
release, so no receiver could have generated such an ACK. An edited image
could otherwise use one instant for both release and a credited imported
ACK, installing two timers against a bound of one. The timer and attempt
formulas are unchanged. See `validator_rejects_an_ack_at_tcp_stage_release`.

## Reachability notes (LOW, recorded, not fixed)

- Trim: fresh sends partition the byte stream (each at `next_sequence`), a
  retransmission repeats a recorded segment, and the receiver's frontier is
  the end of received segments, so a cumulative ACK falls on a segment
  boundary in every fresh run (DERIVED; 0 of 54 witness ledgers trim). The
  trim branch is reachable only from an edited checkpoint; the proofs and the
  `trim-inside` and `trim-sequence` mutants cover it.
- Non-canonical receivers: the ordered merge differs from the former sorting
  merge only on held ranges that are not canonical. Validation refuses them,
  and every producer (lowering, checkpoints) emits canonical ranges; only a
  library caller running `run_scalar` on an unvalidated hand-built image sees
  the difference.

## Not covered (open in the TCP row)

- The host sender and receiver handlers (H4c): ACK classification, the
  retransmit and fill decision, the burst plan, timer arm and disarm and the
  backoff, initial send and data arrival.
- The outer ledger map (`acknowledge_segments` and `seed_segment`: the flow
  lookup, creating a flow's map and removing an emptied one) and checkpoint
  seeding (`seed_image`) are reviewed glue around the proved per-flow steps.
- LeanGuard: `TcpEventLog.consumeRenoCredit` is a `partial def`, so the
  agreement of the controller checker with the specification is not proved.
  `TcpWitness.insert` and `retire` are `private` and narrower than the Rust
  (`retire` refuses an ACK inside a segment, where the Rust trims), so a
  bridge needs a LeanGuard change.
