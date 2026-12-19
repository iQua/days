# FIFO, TailDrop, ECN, AQM and accounting

The row is **Open**. This ledger covers the admission decisions, which are
proved on the live extraction against the independent
[specification](Spec.lean). The [threat model](../../THREAT_MODEL.md)
applies. The remaining obligations are listed last.

## Proved on all inputs in the stated domain

- **Tail drop.** `QueueProof.taildrop_spec` gives the shipped
  `scalar::taildrop_action` on every five-word input: the count error when
  the waiting count has no 64-bit successor, then a drop when the byte total
  exceeds a word or the packet capacity would be exceeded (zero is
  unlimited), else an enqueue. There is no premise.
- **ECN policy.** `QueueProof.policy_spec` shows that
  `ecn_ramp::ecn_ramp_policy_check` accepts exactly the admissible ramps of
  `Ramp.admissible`, for every five-word policy.
- **ECN decision.** `QueueProof.ecn_action_spec` gives the shipped
  `scalar::ecn_ramp_action`, including its actual draw closure,
  `ecn_queue_key`, `ecn_draw` and SplitMix64's `mix`, for every waiting
  byte count, packet descriptor, seed, switch, queue slot and payload. Its
  one premise is that the validator accepts the policy. The result is the
  specification's rational comparison of `u / 2^64` with the marking
  probability. `capable_iff` identifies ECN-capable kinds.
- **The checker.** `QueueProof.checker_spec` shows that LeanGuard's AQM
  decision (`Aqm.rampDecision`, used by `days_aqm_check`) is the
  specification's on any row with an admissible policy. The ported replay
  results (`EcnProof.check_csv_iff` and its parts) characterize acceptance
  of a whole certificate: canonical order, one seed, a constant policy per
  queue, per-payload continuity, and an extracted Scalar decision that
  matches every row. The writer's labels round-trip
  (`action_round_trip`, `bit_round_trip`, `packet_kind_refines`).

## Inputs and models

- Words have 64 bits. The specification counts in ℕ and ℚ. The marking
  test uses 128-bit products, which fit for every admitted policy
  (`draw_product_fits`). No arithmetic model beyond Aeneas' machine words
  is used.
- The variate is Days' documented function of the image seed, the switch
  egress, its queue slot and the arrival's payload identity. The
  specification reads it as `u / 2^64`; it does not claim uniformity.
- `ecn_ramp_policy_check` is the premise. The validator calls it for every
  queue in `validate_drop_mark_policy` and lowering calls it for every
  compiled ramp. That every queue reaches this check is a reviewed caller
  obligation, not a theorem.

## Vacuity and sensitivity

- `tests/queue_witness.rs`, run by `check.sh`, runs
  `configs/leanguard/aqm_roce_acks_ramp.toml` on Scalar with full
  observation and takes the first decision of each branch: a drop past the
  byte capacity, an acknowledgment, data below `Kmin`, data at or above
  `Kmax`, and an unmarked and a marked arrival inside the ramp.
  `QueueWitness.applies` proves that the shipped policy meets the premise
  and that each recorded action and CE bit is the specification's.
  `check.sh` pins `PASS 6 ECN decisions`.
- `proofs/mutate-queue.sh` changes the shipped decisions and requires the
  fresh check to fail.

## Open in this row

These parts of the row are not proved. Each needs extraction of the
shipped step, not a new assumption.

1. **The queue-policy callback.** `scalar/switch.rs::switch_remote_arrival`
   passes a closure to `pfc::egress::arrive` that selects TailDrop or the
   ramp, then inserts the packet by discipline. Aeneas models a generic
   `FnOnce` without the captured queue, so the FIFO insertion and the
   binding of the waiting count, bytes, seed, switch, slot and payload to
   the decision are unproved. The credit arrival path repeats them inline.
2. **Unmonitored ports.** The M10 switch and host theorems are stated for
   PFC ports (`some sets`). The plain FIFO egress and the plain host queue
   need their own statements.
3. **Head service.** `switch_tx_ready` serves a queue without PFC monitor
   inline (`SwitchServicePlan::Head`): the pop, WFQ tag check, busy write
   and byte debit are not extracted.
4. **Marking, records and totals.** The CE write (`set_packet_marked`),
   the AQM row, `record_arrival`, `record_departure`, the FIFO rows and
   the summary counters live on `TransitionState`.
5. **Residency.** `mark_terminal`, `start_transmission` and
   `finish_transmission` use `packet_store.rs`, whose open-addressing slab
   does not extract (`Iter::find`, `mem::take`, `swap_remove`).
6. **Host injection order.** `enqueue_source_packet` (shared with row H1).
7. **Trace completeness** across events depends on dispatch (D1).
