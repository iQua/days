# FIFO, TailDrop, ECN, AQM and accounting

The row is **Proved**, with packet residency in row PS
([ledger](../PacketStore/ASSUMPTIONS.md)). This ledger covers the admission decisions, the queue step and the run's records and
totals, which are proved on the live extraction against the independent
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
  queue, per-payload continuity and an extracted Scalar decision for
  every row. [Row](Row.lean) checks a cut as a refusal on arriving RoCE
  data. A header has no further decision. A phase-two service row gives
  the actual size but adds zero bytes to the remaining depth. It must be
  local, fit before removal and cannot drop or trim. [Step](Step.lean)
  keeps the previous sampling phase of each queue through drops and cuts.
  The writer's labels round-trip
  (`action_round_trip`, `bit_round_trip`, `packet_kind_refines`).

## Proved at the switch and host steps

- **The shipped decision step.** `QueueRole.decide_spec` gives
  `scalar::queue::decide`, which both switch arrival paths call, as the
  specification's policy on the waiting count and bytes, the arrival and
  the variate of the event's switch, queue slot and payload. For a
  departure ramp, arriving data can only be accepted or dropped.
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
- **Trimming.** [High](High.lean) shows that a precomputed ordinary
  decision has exactly the effects of the unmonitored closure. A
  `High` or `Trim` answer on a port with no monitor or ordering index
  can reserve an idle wake. It leaves the waiting data, their charge and
  the drop counter unchanged. A high refusal increments just the drop
  counter or returns the overflow error. [Trim](../Trim/ASSUMPTIONS.md) covers
  placement in the high FIFO and its separate charge.
- **Head service.** `QueueRole.head_refines` gives `scalar::queue::head`:
  remove the head, run the discipline's check, commit it to service and
  debit its bytes, with each failure prefix. `head_is_first` is the
  specification's first eligible waiter when all are eligible.
- **The AQM row.** `QueueRole.aqm_record_spec` shows that
  `scalar::queue::aqm_record` writes the specification's observation: the
  waiting bytes before, the size, the CE bit before and after a mark, the
  policy and the action.
- **Agreement with the specification's port.** `arrival_decision` ties
  the step's decision to `MarkPoint.onArrival` without a veto,
  `arrived_agrees` the resulting queue, bytes, drops and request to
  `Port.accept` and `Port.wake`, `served_agrees` head service to
  `Port.serve`, and `service_times` the
  specification's `serviceTimes` to the Days link formula that
  `TimeProof.link_arrival_time_ns_refines` proves for the shipped code.

## Records and totals (row Q1b)

`scalar::record` holds the run's records of one packet event, generic
over a `Sink` with raw operations only. [The specification](Spec.lean)
gained the totals, the retained descriptor, the arrival and departure rows
and the FIFO row kinds in its own commit. [Record.lean](Record.lean) proves:

- **Totals.** `add_spec` and `count_spec`: one more packet is the
  specification's `count` in 128-bit counters, packets before bytes, and
  either overflow is the node's `CounterOverflow`. `sourced_refines`,
  `departure_refines` and `arrival_refines` give every result of
  `record::{sourced,departure,arrival}` for the four ordinary dispositions
  under `Totals.source`, `Totals.depart` and `Totals.receive`. Full
  observation requires compatible copies of a given payload. Summary
  observation needs no such premise.
- **Full rows.** The sink retains the descriptor before the arrival or
  departure row, then calls the scheduler on admission or completion.
  Summary writes no descriptor and no row. A drop, delivery or feedback
  arrival produces no scheduler row (`fifo_moment`).
- **Copies.** [Observation](Observation.lean) checks the extracted
  equality of all packet kinds. `Copies` permits CE differences or a
  matching data/header pair with the same identity, flow, PSN, send time
  and retransmission bit, and a header no larger than the data.
  `merge_observed` and `merge_both` retain the whole copy when present
  and OR both marks in either order. `merge_spec` gives `QueueSpec.retain`
  on that original descriptor. A lone header stays a header.
  `merge_conflict` and `observe_conflict` reject every other pair with
  `DuplicatePayload` and leave the sink unchanged at observation.
- **The fifth disposition.** [TrimRecord](TrimRecord.lean) proves the
  receiver's `Trimmed` row changes no totals. On a switch cut,
  `record_cut` reads the shortened resident length. `trimmed_refines`
  charges one admission of that length, keeps the original descriptor
  for observation and gives the enqueue status under Full.
- **The CE write.** `decided_marked`: a marked switch arrival first sets
  the CE bit of the resident packet, then records the arrival with the
  marked descriptor. `decided_missing` is the unknown-packet error with
  nothing recorded, and `decided_unmarked` records the descriptor as it
  is. Both marked cases need only the resident lookup at the current
  state (`ResidentAt`; `decided_marked_at`, `decided_missing_at`), and
  row PS instantiates them on the shipped packet store
  (`StoreProof.shipped_decided_marked`, `StoreProof.shipped_decided_missing`). `decided_spec` ties the egress step's `kept` and `mark`
  (`QueueRole.arrived_agrees`) to the specification: the recorded
  descriptor is `Packet.after`, the disposition is `Disposition.ofAction`
  and the totals are `Totals.arrive`.
- **FIFO rows.** `fifo_spec`: `record::fifo`, which `fifo_record` calls
  for the enqueue, schedule and depart rows, is the specification's
  `fifoRow` for every kind, slot, monitor and packet: the queue slot, the
  packet's payload, flow and size, and under a monitor its priority and the
  paused priorities in ascending order (from M10's `reception::mask`);
  without one, priority zero and none paused. Which kind each call site
  passes, and the priority and mask it reads, are in the unextracted
  `observe_scheduler_{enqueue,completion}` and `observe_service_start`.

The `Sink` contract (`SinkOps`) and the callers:

- `full` is the observation mode; `totals` returns the run summary and
  writes it back. `resident` is the packet store's lookup with write-back,
  a finite map (`ResidentAt`). Its write-back is constrained only for a
  present payload and a packet that keeps it, which is all
  `record::marked` writes. Row PS proves the shipped store meets it
  (`StoreProof.shipped_resident`). `retained` and
  `retain` are `BTreeMap::{get_mut,insert}` on the retained descriptors;
  `arrived` and `departed` are `Vec::push` (memory exhaustion aborts the
  process, outside the claim).
- `enqueued` and `completed` locate the switch queue and, at a FIFO queue,
  push `record::fifo` with the enqueue or depart kind and the M10 mask
  (`observe_scheduler_{enqueue,completion}`, reviewed). Their status is the
  queue's. The SP and WFQ rows they write belong to Q2 and Q4. The
  schedule row is written at service start (`observe_service_start`) with
  the same constructor.
- The caller selects `decided` for an ordinary admission or refusal,
  `trimmed` for a cut and `arrival` with `Trimmed` at the receiver.
  It must present compatible observations. [Trim](../Trim/Adapter.lean)
  proves this for the cut itself. Switch and host completions call
  `departure` and host injection calls `sourced`. Handler sequencing
  and the full trace across events belong to Dispatch.

## Inputs and models

- Words have 64 bits. The specification counts in ℕ and ℚ. The marking
  test uses 128-bit products, which fit for every admitted policy
  (`draw_product_fits`). No arithmetic model beyond Aeneas' machine words
  is used.
- The variate is Days' documented function of the image seed, the switch
  egress, its queue slot and the packet's payload identity. At service
  the selected packet supplies that identity. The
  specification reads it as `u / 2^64` without a uniformity assumption.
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
- `tests/record_witness.rs`, run by `check.sh`, cuts the same ramp run
  just before and just after five steps and lists every arrival,
  departure and newly sourced packet at each step's time: the first
  enqueue, mark and drop at a switch, the marked packet's next departure,
  and the mark again with summary observation. `QueueRecord.Witness.applies`
  proves that the totals after each step are the specification's totals of
  all those records, that the step's row has the specification's
  disposition, and that the retained CE bit is `QueueSpec.retain` of the
  recorded descriptor (`Packet.after`): the mark sets it, the departure
  keeps it. These cuts run the shipped record functions through
  `TransitionState`'s sink with no overflow and a resident marked packet,
  the premises of `decided_marked` and `arrival_refines`.
  `QueueRecord.Witness.model_ops` gives a sink that meets `SinkOps`, and
  `QueueRecord.Witness.marked_step` applies both theorems on it to the
  captured mark (`mark_captured`: the run's totals before the step and the
  unmarked 1,000-byte packet 169): `decided` succeeds, sets the resident CE
  bit, counts `Totals.arrive`, retains `Packet.after`, and writes the
  admitted row and the enqueue moment. The [manifest](group.toml) pins
  `PASS 5 record steps`.
- [The trim witness](../Trim/Witness.lean) and
  [the departure witness](../Departure/Witness.lean) exercise the two
  new decision paths.
- See the planted errors for [queue decisions](../../mutate-queue.sh)
  and [records and totals](../../mutate-record.sh).

## Outside the row's proofs

The specification's `arrival` with a PFC veto is not bridged: the
monitored step's veto is M10's `Threshold.arrive` result inside
`AdmissionView`. Row PS lifts `Resident` to the store (`StoreSpec`);
`Totals` is proved in [Record.lean](Record.lean). The campaign's two link-replay agreements, which named
LeanGuard's private `LinkReplay.admit`, were dropped because the source
scan rejects the word; restoring them needs a public LeanGuard alias or a
scan exemption.

These parts are outside the row's proofs. The theorems about
[whole runs](../Dispatch/ASSUMPTIONS.md) of the Scalar engine cover the
ordinary handlers for a successful run. The new handler branches for
trimming and marking at departure require separate integration. Residency (`mark_terminal`,
`start_transmission`, `finish_transmission` and the record sink's
`resident` lookup) is proved in row PS.

1. **The glue in the handlers.** Resolving the hop, queue slot, state slot,
   rank and incoming link, and passing the results to the extracted steps
   in `scalar/switch.rs` and `scalar/host.rs`, is proved there and not here.
2. **Host injection order.** `enqueue_source_packet` (shared with row H1).
3. **Trace completeness** across events. For the packets, departures and
   arrivals it is proved there. For the AQM rows it is not proved.
