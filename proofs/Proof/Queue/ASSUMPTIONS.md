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

## Proved at the switch and host steps

- **The shipped decision step.** `QueueRole.decide_spec` gives
  `scalar::queue::decide`, which both switch arrival paths call, as the
  specification's policy on the waiting count and bytes, the arrival and
  the variate of the event's switch, queue slot and payload.
- **Arrival at an egress.** `scalar::queue::arrive` reads the waiting
  count and the counter the buffer charges, passes a decision-only closure
  to the M10 egress step and places an admitted packet through the
  `Waiting` trait. Without a PFC monitor, `QueueRole.arrive_plain` gives
  the decision, the request, the charge, the drop count, placement at the
  tail or the static-priority rank and every failure prefix, and
  `QueueRole.arrived_agrees` identifies the result with `Port.accept` and
  `Port.wake`. `kept_fits` shows that an admitted packet never overflows
  the counter. With a monitor, `QueueRole.arrive_monitored` instantiates
  the M10 admission result (`Switch.AdmissionView`) with this decision as
  its answer and adds the placement. WFQ (`Place::Ranked`) inserts the
  packet itself after the step; that insertion belongs to its row.
- **Head service.** `QueueRole.head_refines` gives `scalar::queue::head`:
  remove the head, run the discipline's check, commit it to service and
  debit its bytes, with each failure prefix. `head_is_first` is the
  specification's first eligible waiter when all are eligible.
- **The AQM row.** `QueueRole.aqm_record_spec` shows that
  `scalar::queue::aqm_record` writes the specification's observation: the
  waiting bytes before, the size, the CE bit before and after a mark, the
  policy and the action.
- **Agreement with the specification's port.** `arrival_decision` ties
  the step's decision to `QueueSpec.arrival` without a veto,
  `arrived_agrees` the resulting queue, bytes, drops and request to
  `Port.accept` and `Port.wake`, `served_agrees` head service to
  `Port.serve`, `ready_agrees` and `completed_agrees` the plain host to
  `Port.serve` and `Port.complete`, and `service_times` the
  specification's `serviceTimes` to the Days link formula that
  `TimeProof.link_arrival_time_ns_refines` proves for the shipped code.
- **Host service without PFC or credit.** `QueueRole.ready_plain` and
  `QueueRole.complete_plain` cover `pfc::host::{ready,complete}` with no
  control: the head is served, and a completion reserves a request when a
  packet waits and none is pending.

## Inputs and models

- Words have 64 bits. The specification counts in ℕ and ℚ. The marking
  test uses 128-bit products, which fit for every admitted policy
  (`draw_product_fits`). No arithmetic model beyond Aeneas' machine words
  is used.
- The variate is Days' documented function of the image seed, the switch
  egress, its queue slot and the arrival's payload identity. The
  specification reads it as `u / 2^64`; it does not claim uniformity.
- `ecn_ramp_policy_check` is the premise of the ramp results. The validator
  calls it for every queue in `validate_drop_mark_policy` and lowering
  calls it for every compiled ramp. That every queue reaches this check is
  a reviewed caller obligation, not a theorem.
- The `Waiting` trait (`count`, `append`, `put`) and the host queue's
  `pop` are contracts of `VecDeque<PayloadId>`: the count is the length,
  below `isize::MAX`, and the writes edit the sequence in place (`Line`,
  `Pops`). M10's `Deque` gives the others.
- `Waiting::count` converts the `VecDeque` length with
  `u64::try_from(len).unwrap_or(u64::MAX)` in the unextracted trait
  implementation; the contract states that the count is the length.
- `arrive_monitored` is stated for queue slot 0, as M10's
  `Switch.AdmissionView` is. Lowering gives each switch-egress LP one queue
  (`components/schedulers.mdx`), so slot 0 is the only slot.
- `QueueRole.Witness.monitored` takes the waiting packets, bytes, monitor
  and capacity 100 from the PFC switch capture and its fixture
  (`configs/leanguard/fifo_pfc.toml`); the TailDrop policy kind and the
  seed are entered from the fixture, not captured.
- The caller supplies the byte counter of the same queue (the M10
  `BufferView` invariant that it equals the waiting bytes), the queue's
  capacity and policy, the image seed, `Place::Tail` for FIFO, DRR and WRR
  and the computed rank for static priority. The discipline's check at
  head service does nothing for FIFO and static priority; for WFQ it
  requires the finish tag (WFQ row). Switch completion at an
  unmonitored egress is `QueueRole.complete_unmonitored`, the M10
  `complete_refines` with nothing paused, where the offered waiter is the
  head (`first_head`).

## Vacuity and sensitivity

- `tests/queue_witness.rs`, run by `check.sh`, runs
  `configs/leanguard/aqm_roce_acks_ramp.toml` on Scalar with full
  observation and takes the first decision of each branch: a drop past the
  byte capacity, an acknowledgment, data below `Kmin`, data at or above
  `Kmax`, and an unmarked and a marked arrival inside the ramp.
  `QueueWitness.applies` proves that the shipped policy meets the premise
  and that each recorded action and CE bit is the specification's.
  The [manifest](group.toml) pins `PASS 6 ECN decisions`.
- `QueueRole.Witness.monitored` applies the arrival step to the FIFO
  arrival that the PFC switch capture (`tests/pfc_switch_role.rs`) records
  on a TailDrop queue of capacity 100 holding four packets, with the
  shipped decision. `fifo_decision` shows that its answer is the enqueue
  the run produced. The unmonitored and host statements have only
  structural premises (the trait contracts and an admitted policy).
- `proofs/mutate-queue.sh` changes the shipped decisions and the queue
  step and requires the fresh check to fail in the named theorem.

## Open in this row

The specification's `arrival` with a PFC veto is not bridged: the
monitored step's veto is M10's `Threshold.arrive` result inside
`AdmissionView`. `Resident` and `Totals` are the specification of items 1
and 2 below. The campaign's two link-replay agreements, which named
LeanGuard's private `LinkReplay.admit`, were dropped because the source
scan rejects the word; restoring them needs a public LeanGuard alias or a
scan exemption.

These parts of the row are not proved. Each needs extraction of the
shipped step, not a new assumption.

1. **Marking in the store and the run's records.** The CE write
   (`set_packet_marked`), `record_arrival`, `record_departure`,
   `record_sourced`, the FIFO rows and the summary counters live on
   `TransitionState`.
2. **Residency.** `mark_terminal`, `start_transmission` and
   `finish_transmission` use `packet_store.rs`, whose open-addressing slab
   does not extract (`Iter::find`, `mem::take`, `swap_remove`).
3. **The glue in the handlers.** Resolving the hop, queue slot, state slot,
   rank and incoming link, and passing the results to the extracted steps
   in `scalar/switch.rs` and `scalar/host.rs`, is reviewed wiring.
4. **Host injection order.** `enqueue_source_packet` (shared with row H1).
5. **Trace completeness** across events depends on dispatch (D1).
