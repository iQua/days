# DRR and WRR at one switch egress

The [specification](Spec.lean) cites the algorithms, the PFC rule and
the Days conventions. The [threat model](../../THREAT_MODEL.md) applies.
The refinement quantifies over every admitted local input, including a
checkpoint supplied by a different producer. No prior service history,
particular workload, or equality between wake and selected payload is
required.

## Results

| Step | Result in `RoundProof` | Observable consequence |
| --- | --- | --- |
| Initialize | `startup_refines`, `drr_starts_ready`, `wrr_starts_ready` | Positive nonempty weights give floor(1500 × weight / minimum) for DRR if every product fits. Overflow gives no state. Both constructors zero the counters and establish the service guard. DRR starts on the last class and WRR on class 0. Successful scaling gives each class a quantum of at least 1500 bytes. |
| Arrive | `plain_tail`, `monitored_tail`, `offered_after` | Q1's placement appends only a kept packet. The mask at service decides if that packet enters the eligible list. |
| Project | `scheduler_class_refines`, `head_refines`, `scheduler_packets_refines` | Flow modulo the number of classes, first eligible packet of that class and the exact ordered packet list. Zero classes have no class projection. |
| Scan | `scheduler_select_position_refines`, `select_idle`, `select_reject` | The live scan agrees with `RoundSpec.choose` after applying its drain rule. Empty input returns no selection before the guard. Invalid shape on nonempty input rejects the state. |
| Schedule | `Drr.drr_refines`, `Drr.scan_bound`, `Wrr.wrr_refines`, `Wrr.two_cycles` | The first payable move determines the DRR winner. Every arrival through that move determines the grants. The move count fits 128 bits. WRR resets a quota on leaving the class and spends one on success within two cycles. |
| Commit | `switch_tx_ready_refines`, `serve_refines` | The optional controller table, claim, chosen rank, physical slot, removed descriptor, updated byte total, PFC pressure, busy token and scheduler post-state describe one operation. A busy port rejects the claim. A queue with no eligible packet has no service or row. |
| Drain | `drain_refines`, `physical_nonempty`, `retained_if_waiting` | The two slices after erasure contain all remaining waiters. A different packet of the same class retains a DRR balance even if it is paused. An empty class loses its residual. WRR leaves its counts unchanged at this step. |
| Observe | `snapshot_refines`, `record_refines`, `ordered_records` | Full emits the correct variant, event key, egress, class count, shares, both vectors and cursors, eligible packets, selected payload and DRR moves. Summary emits neither row. The optional threshold row precedes the scheduler row. |
| Other uses | `credit_candidate_refines`, `service_times` | Selection on a credit queue's proposed scheduler uses the whole queue. A grant commits the corresponding removal, drain and record. Q1's serialization formula uses the size of the physical winner. |

The proof compares the Rust loops to the LeanGuard reference schedules.
DRR first tests the saved credit at the cursor. A continuation takes
zero moves. Otherwise the distance to each eligible class and the ceiling
of its shortfall divided by its quantum give its first payable move.
Only the class reached can gain credit. An arrival gives no quantum
if the head already fits or the class has no eligible packet.
A 64-bit bound on the winning size and a positive share
bound the scan even for one-byte quanta. No iteration limit is placed
on the Rust loop. The WRR proof derives the bound on visits from the
cursor, the eligible class and quota resets. The debit, grant, index
casts and counter updates use the extracted finite-word operations.

## Premises at the boundary

- `Shape` requires an in-range cursor, equal share and counter lengths,
  and positive shares. This implies nonempty vectors. The live proof
  needs no historical bound on counters beyond their machine types.
  The validator also checks WRR counts against weights and DRR imported
  grants against waiting backlog. `Frames` is the per-packet consequence
  of the DRR maximum-frame guard in `executor/src/validate.rs`. For each
  physical waiter of size b in class i, quantum[i] + (b − 1) fits in a
  64-bit word. `frames_of_maxima` derives this fact given the per-class
  maximum check and a bound on each resident size. `Offers.capacity`
  transfers it to the filtered heads.
  `Drr.drr_refines` also covers a checked-add rejection when the grant
  would overflow. It leaves the post-error counter prefix unspecified.
- The caller supplies the switch's single egress, a phase-two event,
  its target and link, the actual observation mode and packet routing.
  Validation limits a switch LP to at most one egress, so its index is
  zero. The queue has distinct payload IDs, immutable descriptors with
  positive byte sizes, and data and feedback priorities below eight.
  `Reads` binds a payload lookup to the flow field of that same descriptor.
  The incoming-link lookup uses that descriptor's flow and packet kind.
- The [PFC contracts](../Pfc/ASSUMPTIONS.md) supply `Descriptors`,
  `Deque`, `Rings`, `BufferView` and `Active`. The deque has a head and
  two slices in logical order, a representable length and indexed erasure
  preserving all other elements. These operations are available on the
  resulting queue as well. `Gates` requires the actual controller counts
  or, when the table is absent, an empty mask. Round-robin queues have
  no active FIFO class index. The PFC buffer total and each enabled meter
  describe the same physical queue, with valid thresholds and cursor.
  The separate log-prefix theorem uses `SinkOps`, space for the emitted
  rows and the usual semantics of extending a vector by an option.
- `SchedulerKind<Fair>` abstracts only the unused WFQ payload. The theorem
  is polymorphic in that type. Neither branch reads it. The other types
  are the live Time extraction's scheduler states, events and keys,
  descriptors, selections, PFC buffers, records, options and results.
  The Aeneas models of Rust words, checked arithmetic, slices, vectors,
  indexing, mutation, copying and allocation apply. The scan through
  classes and the physical scan are proved from the generated definitions.
  There are no extra scheduler externals or axioms.

## Scope and evidence

There are zero known counterexamples to the local results under these
premises. Four boundaries remain outside this claim. The theorems about
[whole runs](../Dispatch/ASSUMPTIONS.md) of the Scalar engine cover the
handler and the packet store of the second, the credits of the third and
the dispatch of the fourth, for a run that returns without an error. They
leave out the trace rows of the schedulers.

1. The configuration parser and image validator establish the admission
   conditions. The correspondence of a given raw image with those
   conditions is a caller obligation.
2. The outer handler locates the switch slot and routes the event into
   this branch. Its packet-store, trait and observation bindings and
   the actual vector extension are tested. The proofs concern the
   extracted operations with those bindings. Q1 owns admission,
   placement and general queue accounting.
3. Q5 owns credit availability, parking, reservation and returns.
   The credit result specifies the tentative selection and the effect
   of a successful commit independently of that decision.
4. Dispatch and complete event histories. Timing here is a
   formula for the selected size. The trace rows of the schedulers,
   execution throughput and device kernels are not proved.

The [CI capture](../../../tests/round_robin_witness.rs) takes two
exclusive cuts of `configs/leanguard/fifo_pfc.toml`, sets only the
scheduler, validates the imported images and runs Scalar in Full mode.
[WitnessInputs](WitnessInputs.lean) supplies the primitive models and
proves the actual service theorem applies to both. [Witness](Witness.lean)
checks the independent schedules at the captured states. [The adapter](../../../tests/CheckRoundRobin.lean)
compares both complete records, physical queues, parent events, child
order, holders and meter changes. The DRR example bypasses a paused
packet and crosses two wraps. The WRR example leaves a class with a
spent quota. [Semantic mutations](../../mutate-round-robin.sh) target
the DRR start, grant timing and recipients, continuation, saved credit,
physical drain and the WRR increment.
