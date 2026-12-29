# TCP (H4a, H4b, H4c, R41)

The claim covers Days TCP v1 at the sender and receiver, including
checkpoint admission, seeding, congestion control, recovery, ordered send
plans, replies, timer decisions and finite-run demand. It applies to
admitted inputs regardless of their producer. The separate log claim
starts from the initial state expected by LeanGuard.

The [controller specification](Spec.lean) follows RFC 5681 §§3.1–3.2, 4.3,
RFC 6582 §3.2, RFC 9438 §4 and RFC 6298 §§2, 5. The
[byte-stream specification](Stream.lean) follows RFC 9293 §§3.3.1, 3.10.7.4
and RFC 1122 §4.2.2.15. The [host specification](Host.lean) combines them
with the Days TCP profile and executor semantics. Each lists the
differences from the standards. The shipped functions are part of the
[Time extraction](../Time/roots). The [threat model](../../THREAT_MODEL.md)
applies.

## Data Center TCP (R41)

[Dctcp](Dctcp.lean) states RFC 8257 §§3–4 with [RFC 3168](https://www.rfc-editor.org/rfc/rfc3168)
ECN semantics. It specifies the startup boundary, strict comparison, fixed
gain, every rounding point, loss precedence and the immediate ACK profile.
[DctcpStep](DctcpStep.lean) connects the existing Q1 ramp to the single
threshold and proves the shipped estimate, byte accounting, reduction and
the representation check. `dctcp_ece_window` states RFC 3168 §6.1.2 and
`dctcp_on_ack_ece` states it for the shipped `on_ack`: outside loss
recovery (phase not fast recovery, no recovery point pending) an ACK with
ECE leaves `cwnd` at most at the larger of `cwnd` and one SMSS. So only a
window below one SMSS can rise. Validation admits one in an imported
image, and an SMSS above the first threshold of 65,535 bytes can make one.
`data_arrival` proves the reply on an arbitrary arrival, including a duplicate or gap. `dctcp_immediate` shows why neither
the previous CE value nor a pending delayed ACK needs storage. The
descriptor bit is CE for data and ECE for a DCTCP ACK. `dctcp_ack_unmarked`
uses Q1 to show that a pure ACK cannot acquire a queue mark. The AQM record
retains the echo. A receiver learns the profile from its immutable flow.

[DctcpHost](DctcpHost.lean) composes the same ACK, ledger, send and timer
steps used for Reno. `observes_iff` relates the extracted validation decision
to an actual DCTCP sender with a bounded observation. At a cut,
`alpha ≤ 65536` and `marked ≤ acked ≤ SND.UNA ≤ WindowEnd ≤ SND.NXT`.
This permits edited observations without requiring a reachable history.
On an advance the byte additions fit and the denominator is positive.
The clipped ACK and old flight recover SND.NXT before the next fill. Loss
leaves the observation untouched. A send extends only its upper bound.
[Arrival](Arrival.lean) proves `arrival_profile` checks the full destination
identifier and returns the immutable flow bit or the original route error.
Data checks the target and feedback checks the source. Both arms use direct
calls to the selected specialization. [Control](Control.lean) proves that an admitted sender agrees with that bit
and that the selected advancing-ACK step gives the same result as the
public controller entry. [Feedback](Feedback.lean) proves
`feedback_selected` for both values of the wire bit. The controller keeps
its mode and the recorded input projects to the specified ACK. Only a
DCTCP advance uses `DctcpAck`, including when ECE is clear. The four
fields of `NewAck` suffice for Reno and CUBIC.

The host supplies the packet arm, the validated flow and its endpoint,
the header and the ordered event key. The proof covers the route check
and the selected TCP functions. Their wiring, text formatting and device
code are tested.
There is no SYN, delayed ACK queue or CWR flag. The existing host, map,
scheduler, capacity and device boundaries below still apply.

## The results

- Controller (H4a): `new_ack_refines`, `dup_ack_refines`, `timeout_refines`
  (the shipped `TcpCongestionControl::{on_ack, on_duplicate_ack,
  on_timeout}`, with `set_recovery_high_sequence` as the handler applies it,
  are the specification's `Control.newAck`, `dupAck` and `timeout`);
  `reno_refines`, `cubic_refines`, `dctcp_refines`, `rto_refines`, `k_eq`, `window_eq`,
  `count_loop`, `count_closed` and the step lemmas.
- Domain preservation (H4b, [Domain](Domain.lean)): `Control.Valid mss nxt`
  is validation's whole controller domain (the admitted windows, the
  generator's MSS, and in every phase a recovery point within the sent
  bytes). `Control.newAck_valid`, and `dupAck_valid` and `timeout_valid` with
  a new recovery point at most `nxt`, keep it. `initial_valid` and `dctcp_initial_valid`
  establish it. `new_ack_valid`, `dup_ack_valid` and `timeout_valid` state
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

## Host and import results (H4c)

- [Bank](Bank.lean) and [Image](Image.lean) prove the outer
  `acknowledge_segments`, `seed_segment`, `normalize_image` and the
  two passes of `seed_image`. The latter uses the extracted `seed` loop
  shared by whole-image and owner-local imports. The proofs cover absent
  flows, creation, removal, empty images, conflicting lengths and the
  suffix of a straddling predecessor. [ImportValid](ImportValid.lean)
  derives the tiled outstanding interval after admission. At or above
  the next offset only the scheduled reservation may remain.
- [Admission](Admission.lean), [Index](Index.lean), [Limits](Limits.lean)
  and [Status](Status.lean) connect the byte and flight comparisons, the
  entire per-flow packet pass, ledger lookup, earliest instant, sibling
  lookup, per-flow ACK counts, extra triggers and checked capacity to
  their specifications. The generation check includes the starting
  generation. A scheduled flow pays for every imported ACK through stop.
- [Initial](Initial.lean) and `Host.initial_record` consume the scheduled
  packet, or reject a mismatched reservation. [Arrival](Arrival.lean)
  proves the receiver delta and the reply, including an ACK for a duplicate
  or a gap. The reply echoes the attempt's byte count and timestamp.
  `end_of_import` and `batch_range` supply the end bound.
- [Dispatch](Dispatch.lean) proves the ACK step, including stale, clipped,
  duplicate and advancing ACKs, the update with the old flight and a
  positive sample, the recovery point, partial recovery, cancellation,
  ledger trim and append of the Full record. `TcpHost.again` ([Host](Host.lean))
  states which segment is sent again, and when. `Host.hole_asked`: below the
  recovery point an ACK of new data asks for the segment at its number, in
  every phase, so after a timeout too. `Host.effect` gives the
  exact stage-completion and plan decisions. [Expire](Expire.lean)
  selects the first matching active attempt and deadline in the table.
  A miss has no TCP effect. A hit clears the timer, uses the expired
  timer's RTO for backoff and requests the gap at the cumulative ACK, as
  `TcpHost.again` says (`Host.LossResult.again`).
- [Send](Send.lean) proves the ordered selection, preparation and ledger
  writes. The selected retry uses the stored length at the current gap.
  It precedes new data. The window rule permits one new segment in
  recovery, a short Reno segment or a complete CUBIC segment or flow tail.
  [Holding](Holding.lean) preserves the scheduled offset, size and
  timer exclusion through intervening ACKs and retries.
  [Clock](Clock.lean) preserves timer validity, including when later
  sends leave the old timer armed. [Deadline](Deadline.lean) gives
  the checked deadline error and exact partial writes.
- [Publish](Publish.lean) threads the ordered sink through all descriptors
  up to the first error. [Enqueue](Enqueue.lean) proves successful
  publication followed by the queue-head claim and the exact stamped
  children, timer first. `Host.commit` projects retirement to the old
  target, attempt and deadline before any replacement is installed.

## The domain

- `Control.Admitted` requires a positive MSS and, for DCTCP, bounded alpha. For CUBIC it requires
  `seg ≤ cwnd ≤ maxWindow` and `ssthresh`, `W_est`, `W_max`, `cwnd_prior`
  at most `maxWindow`. The `Control.Valid` conditions above also apply. Validation refuses
  every other controller. FastRecovery with recovery point 0 is covered.
- At expiry, `timeout_refines` uses the exclusive send end and the flight
  before the sender writes the new recovery point. `Valid.flight` relates
  their difference to SND.UNA. The proof covers the state test for a
  repeated expiry on all admitted inputs. Its interpretation as the same
  missing segment relies on the fresh sender's segment sizes. An imported
  short segment can advance the ACK by less than one CUBIC nanosegment
  (see [Examples](Examples.lean)).
- Receiver: `ReceiverAdmitted total frontier held` (frontier within the flow,
  canonical held ranges ending within it), which validation's
  `receive_ranges` accepts exactly. A representation premise: the held
  ranges are fewer than `usize::MAX` (any vector of 16-byte ranges in memory
  is).
- Ledger: `Ledger.Admitted una nxt` = `QueueAdmitted` (no segment below
  `una`, the segments below `nxt` tile `[una, nxt)`), every entry a TCP data
  descriptor recorded under its own sequence number, every length positive.
  `Host.source_of_checks` and `Host.import_valid` derive this domain
  from packet checks, seeding, normalization and coverage. The additional
  `Host.Tiled` condition tracks the reservation across trimming and recording.
- The sender checks require a positive total, MSS, ACK size and RTO,
  matching controller MSS, the admitted controller above, emitted bytes
  equal to the next sequence, ACK ≤ next sequence ≤ total and an
  outstanding count equal to their difference. An active timer has a
  positive RTO, the current generation and the current ACK as its sequence
  on a nonempty flight. Its attempt may precede the most recent send.
  `Valid`, `Timed` and `Holding` state the facts used at each call.
  ACK headers may contain arbitrary 64-bit words.

## Runtime bounds

[Prefix](Prefix.lean) and [Checked](Checked.lean) bound the attempts and
new timer generations in any inclusive prefix of a flow, including the
next batch's demand before checking its counters. [Projection](Projection.lean)
maps release, initial send, ACK and timeout decisions to `Move`.
`Runtime.batch_point` ties demand to actual batch length and generation.
No per-instant installation count or bound on duplicate ACKs is assumed.

- [Tick](Tick.lean) permits an arbitrary number of ordered arrivals and
  expiries at an instant. If an arrival leaves a due timer in place,
  the matching expiry can use the retry and installation it left unused.
  The new timer is strictly later. [Span](Span.lean) charges a single
  opening, even if it occurs after the first pending instant.
- [Observations](Observations.lean) computes the imported classification.
  [Channel](Channel.lean) uses positive nonoverlapping final reverse-link
  services and the exclusion interval of an in-service sibling to prove
  that a newly serialized ACK cannot share a credited slot.
  [Bound](Bound.lean) also covers an empty horizon, a scheduled event
  past stop and a finished stream.
- [Resources](Resources.lean) connects the checked payload and origin
  reservations to space for a batch, given the current cursor and the
  host's aggregate usage. Attempts include the scheduled first packet.
  Its preallocated ID consumes no new cursor slot.

## Library and caller contracts

- `Ledger.MapContract` treats each `BTreeMap<u64, PacketDescriptor>` as a
  sorted association list with word keys, split, last removal, lookup,
  insertion, emptiness and first-at-or-after. `Bank.Contract` treats
  the outer `BTreeMap` as a map of these queues with empty construction,
  emptiness, lookup, mutable writeback, entry-or-default and removal.
  [MapModel](MapModel.lean) and [BankModel](BankModel.lean) exhibit
  implementations and prove both contracts. The Rust library and its
  adapters are trusted at these interfaces.
- The host and validator bind indexed tables, per-flow subsequences,
  packet IDs, owners, routes and generator kinds consistently. Generators
  are unique by flow and packet IDs are unique. The iterators in
  `Bank.Reads` enumerate the supplied image in order. The ACK index
  selects remote ACK arrivals at the flow's sender, binary search
  returns the matching key, and the count callback reads the folded
  entry or the empty default. Scheduled data has the validated ID, time,
  sequence and length. Data sizes are positive.
- The surrounding executor supplies representable vector lengths and
  allocation, node-strided IDs, remaining node and observation counters,
  queue views, packet storage and record sinks. The payload and origin
  budgets include other flows' use. The header and descriptor refer to
  the same packet. The caller binds stage callbacks and observation mode
  and invokes the extracted steps in the order in `scalar/host.rs`.
  The theorems about [whole runs](../Dispatch/ASSUMPTIONS.md) of the
  Scalar engine cover the handlers that make these calls. The outer
  table adapters are [trusted](../../THREAT_MODEL.md), and diagnostic
  formatting is reviewed.
- Dispatch supplies the event order and phase, delivery and physical
  removal of cancellations. The theorems about whole runs prove these for
  a Scalar run that returns without an error, and `accepted_on_spec`
  ([Run](../Accept/Run.lean)) and its form for runs with Swift prove
  that every TCP step of a run from an accepted image is the step of
  its specification. The per-flow history counts only
  delivered arrivals, each at most once. Source opening respects the
  scheduled time or one stage activation (S1). Services on the last
  reverse link start no earlier than the first pending instant and
  serialize in order with the same propagation delay. A validated
  pending completion blocks new service until that completion (Q1).
  The bounds quantify over every such history. Worker channels and
  device kernels remain separate.

## LeanGuard agreement

The LeanGuard TCP v1 wire format has no ECE, alpha, window boundary or
observation counters. Its parser accepts only Reno and CUBIC.
`Log.dctcp_excluded` proves this rejection and excludes DCTCP controllers
from fresh typed replay histories. A mixed trace has the extended header
and lies outside the entire v1 replay claim. In particular a loss-only
projection cannot check a marked response. The independent
[DCTCP witness](DctcpWitness.lean) binds all 18 advancing ACKs of two
real transfers to the checked controller inputs and outputs. The check
corrupts ECE and requires a different result.

`TcpEventLog.consumeRenoCredit` terminates by decreasing credit.
[Log](Log.lean) proves `Guard.guard_refines` for the actual `stepRow`
including row domain, byte intervals, snapshots and the next replay
state. [Replay](Replay.lean) applies it to the typed feedback and expiry
records of Reno and CUBIC. An ignored ACK or a stale expiry supplies
no controller row. [Trace](Trace.lean) proves `Log.fresh_replay` for
`replayCanonicalRowsWithCoverage` with arbitrary interleaving of flows.
The final map agrees at every flow. The starting snapshot and recovery
threshold floor follow from fresh initialization and preservation.

The log contract requires positive event times, strict canonical key
order, ACK phase 0, local expiry phase 1, fixed ownership and a continuous
per-flow controller history from the standard initial state. An edited
checkpoint need not be a fresh log. The claim excludes serialization and
the separate `TcpWitness` packet checker, whose private retirement rule
rejects a trim inside a segment.

## Vacuity

- `tests/tcp_witness.rs` (pinned `PASS 30 TCP transitions`) takes the first
  occurrence of each of 20 phase transitions from three Scalar runs. Six
  incasts add ten rows covering both controllers at a lost retransmission,
  a timeout below the recovery point, a repeated expiry and a flight above
  the window at fast retransmit or ordinary expiry.
  `TcpWitness.applies` proves every state admitted, and `CheckTcp.lean`
  replays each row through the extracted controller.
- `tests/tcp_stream_witness.rs` (pinned `PASS 6 TCP receivers, 54 TCP
  ledgers`): cuts of the Reno loss fixture and a CUBIC variant at 1–400 µs.
  `TcpStreamWitness.receivers_apply` and `ledgers_apply` prove every row is
  in the receiver and ledger domains, and `CheckStream.lean` replays each
  through the extracted validation checks, receive merge, `record` and
  `acknowledge`. No real ACK in these runs falls strictly inside a segment,
  so the trim branch is covered by the proofs and mutations only.
- [Host cuts](../../../tests/tcp_witness/host.rs) (pinned
  `PASS 2 TCP host launches and ACKs`) capture Reno and CUBIC before and
  after an initial send and an advancing ACK. The `TcpHostWitness`
  results instantiate the sender, ledger, plan, bound and replay premises.
  [CheckHost](../../CheckHost.lean) checks the actual packets in queue
  order, state, timer, event and record effects, and replay.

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

There are zero known counterexamples within the stated TCP domains.
The two-timer input above is the H4c refusal. R41 additionally rejects
DCTCP descriptors without a matching TCP sender, a separate ACK class,
inconsistent receiver echo profiles and invalid observations. An imported
ECE bit requires a DCTCP flow. Existing Reno and CUBIC cuts do not carry it.
