# TCP congestion control and retransmission timeout (H4a)

The claim covers the congestion controller of a Days TCP sender
(`executor/src/tcp.rs`) on every admitted controller state and every
input: the constructors, a new cumulative ACK, a duplicate ACK followed by
the sender's write of the recovery point, a timeout followed by that write,
and the RFC 6298 estimator `update_rto_ns`. The
[specification](Spec.lean) is written from RFC 5681 §§3.1–3.2, RFC 6582
§3.2, RFC 9438 §4 and RFC 6298 §§2, 5, with a list of the documented Days
differences. The functions are part of the [Time extraction](../Time/roots).
The [threat model](../../THREAT_MODEL.md) applies.

## The results

- `new_ack_refines`, `dup_ack_refines`, `timeout_refines`: the shipped
  `TcpCongestionControl::{on_new_ack, on_duplicate_ack, on_timeout}`, with
  `set_recovery_high_sequence` applied as the handler applies it, return
  exactly the specification's `Control.newAck`, `dupAck` and `timeout`.
  The view `controlOf` maps every Rust field, so the equations determine
  the whole Rust state.
- `reno_refines`, `cubic_refines`: the constructors are `Reno.initial` and
  `Cubic.initial` for every positive MSS.
- `rto_refines`: `update_rto_ns` writes the specification's SRTT and RTTVAR
  and returns its RTO for every input word.
- Supporting steps: `k_eq` (the binary search is the floor cube root of the
  exact radicand for every gap within the window limit), `window_eq`
  (W_cubic with the saturating cube), `count_loop` (RFC 5681 byte counting),
  `grow_eq`, `cubic_new_ack`, `reduce_eq`, `fast_retransmit_eq` and the Reno
  steps.

## The domain

- `Control.Admitted`: a positive MSS; for CUBIC, `seg ≤ cwnd ≤ maxWindow`
  and `ssthresh`, `W_est`, `W_max` and `cwnd_prior` at most `maxWindow`
  (2 × 10⁶ segments). Validation refuses every other controller
  (`validate.rs`: positive `mss_bytes` equal to the controller's, and the
  CUBIC fixed-point window check). Reno needs no other premise.
- Validation admits `FastRecovery` with a recovery point of 0. The proofs
  cover it: with no recovery point, every new ACK is partial
  (`TcpSpec.full`), exactly as the code does.
- Inputs are arbitrary 64-bit words: acknowledged bytes, time, RTT sample,
  flight, acknowledgment and recovery point.

## Caller obligations (H4c)

The host handlers in `executor/src/scalar/host.rs` supply the inputs and
the order of calls; these are reviewed, not yet proved:

- `host_tcp_ack_arrival` calls `update_rto_ns` and `on_new_ack` with the
  RTT sample `max(now − echoed send time, 1)`, the flight before the ACK
  and the cumulative acknowledgment `min(ack, next_sequence)` when it
  advances `highest_ack`; for an ACK equal to `highest_ack` with data
  outstanding it calls `on_duplicate_ack(bytes_in_flight, now)` and, when it
  returns true, `set_recovery_high_sequence(next_sequence)`.
- `host_retransmission_timeout` calls `on_timeout(bytes_in_flight, now)`
  then `set_recovery_high_sequence(next_sequence)`, and backs off the RTO
  as `min(2 × timer RTO, 60 s)` (`TcpSpec.backoff`).
- The constructors receive the flow's MSS from the compiler.

## Vacuity

`tests/tcp_witness.rs` (run by `check.sh`, pinned at `PASS 21 TCP
transitions`) takes the first transition of each (algorithm, event, phase
before, phase after) class from three real Scalar runs. `TcpWitness.applies`
proves every recorded state, before and after, is admitted and every word
fits 64 bits, and `CheckTcp.lean` replays each row through the extracted
controller and compares the whole state.

## Not covered by H4a (open in the TCP row)

- Preservation of `Control.Admitted` by every event (the H4a draft is in the
  H4 evidence). The witness shows admitted states after many events.
- A closed characterization of RFC 5681 byte counting independent of the
  iteration (`TcpSpec.count` restates the counting process).
- The receiver (`scalar.rs::tcp_receive_range`), the segment ledger
  (`tcp_ledger.rs`), the validation of the ledger and timer bounds, and the
  host sender and receiver handlers (H4b, H4c).
- LeanGuard's `TcpEventLog` checker: its `consumeRenoCredit` is a `partial
  def`, so the agreement of the checker with the specification is not
  proved.
