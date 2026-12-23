# Hop-by-hop credit flow control

The [specification](Spec.lean) was committed alone first. It cites NVLink's
link-layer credit rule, Dally and Towles §13.3.1 and the Days fabric designs,
and lists the differences from the standard. The [threat model](../../THREAT_MODEL.md)
applies. Every result quantifies over all admitted local inputs, including
imported checkpoints, independent of their producer.

## Results

| Step | Result in `CreditProof` | Observable consequence |
| --- | --- | --- |
| Lower | `settings_refines`, `topology_refines`, `monitors_refines`, `pairs_spec` | A grant is lowered exactly when `Grant.valid` holds (default batch one unit). Tiered fabrics and custom forests are accepted, torus and dragonfly refused. Each route, and the reverse route of a flow with feedback, declares exactly `CreditSpec.monitors` in order. |
| Initialize | `initial_grant`, `initial_tracker` | A link starts with its whole grant free and an empty pool, so `Ledger.conserved` holds. |
| Admit | `fits_iff`, `lossless`, `capacity_perm`, `reserved_limits`, `largest_frame`, `valid_egress`, `lane_accepted`, `uncovered_refines`, `exclusive_refines`, `scope_credit_refines` | The capacity check is `CreditSpec.capacity` (including decision 1055's byte bound for TailDrop), so a granted arrival is never dropped. The largest frame fits the grant. Each tracker has its own lane on the physical reverse link with the frame delay. Every credited or monitored consecutive pair is declared. Credit and pause control are exclusive. Both routes add their edges to the dependency graph at one priority (`CreditSpec.dependency`); the acyclicity decision over the stored graph is M10's `Scope` check. |
| Import | `conservation_iff`, `checkpoint_iff`, `downstream_sum`, `forward_sum`, `return_sum`, `occupancy_iff`, `valid_import`, `imported`, `ready_refines`, `blocked_refines`, `host_events_refines`, `work_exact` | A checkpoint is accepted only when every link's free, forward, waiting, batched and returning units sum to its grant, each tracker holds exactly its waiters' units, every in-flight return has one arrival and a declared lane, an imported ready token is justified and a parked sender is short in bytes. The host event budget and the return budget are `extraHostEvents` and `returnBound`. |
| Arrive | `accepted`, `arrival_conserves` | The queue decision is never a drop. The tracker of the input link gains the packet's units, rounded up per packet. The ledger moves the units from forward to waiting. The wake decision is the specified direct, select or none. |
| Preview | `next_empty`, `next_open`, `next_head`, `next_trial`, `claim_refines` | The grant is tested on the discipline's winner only (`CreditSpec.next`). A shortage gives no token and no bypass. At most one ready token is outstanding. |
| Serve | `start_refines`, `shortage`, `authorize`, `send_refines`, `head_service`, `round_robin_service`, `serves_head` | A shortage spends the token and changes nothing else. A grant debits the winner's units, removes exactly that physical packet, releases the input reservation and lowers the byte depth (`Port.start`). For DRR and WRR the winner and removal are Q3's (`credit_candidate_refines`), and the drain that the caller runs on the remaining queue leaves Q3's scheduler. For FIFO, SP and WFQ the winner is the physical head (`serves_head`, Q2's `scheduler_state`); the head order itself is the queue invariant of Q1, Q2 and Q4. |
| Release | `release_refines`, `release_conserves`, `unmonitored_release` | The input pool releases the packet's units and flushes the whole debt on a full batch or a drain (`Pool.release`). The ledger is conserved with the issued amount in flight. |
| Publish | `publish_none`, `publish_unknown`, `publish_refines` | The return is the specified `message` (node-strided identity at the parent's cursor, the lane's target and delay) and precedes the ordinary completion and forward arrival. |
| Return | `refund_refines`, `receive_refines` | Host and switch apply the same gate: the right link, a positive amount and no more than the grant. The ledger moves the amount from returning to free. |
| Host | `credit_head_refines`, `credit_head_empty`, `credit_ready_refines`, `credit_ready_busy`, `credit_ready_empty`, `wakeups_refines`, `fits_wakes`, `take_refines` | A host serves its head only if it fits and debits its units. A return selects exactly the parked pairs whose next payload fits the post-return balance (the `wakes` filter of `CreditSpec.restarts`), each removed from its own class set. The sort by generator position is the handler's; the resume of each pair is M10's `restart_all_refines`. |
| Conserve | `Ledger` laws, `inventory_*`, `tracker_bound`, `refund_of_conserved`, `flush_rule` | Each local transition preserves `Ledger.conserved` for the link it touches. |

`CreditWitness.witnessed` connects CI to these premises. [The test](../../../tests/credit_witness.rs)
runs [a four-flow fat-tree incast](../../../tests/credit_witness.toml) on Scalar,
validates three unedited cuts and projects every credited link. The kernel
checks `Ledger.conserved` and `Pool.valid` for all 48 link rows, with
rounding slack, batched debt, waiting packets and returns in flight present.
It then runs the shipped steps on the captured values: `return_applies`
applies `credit::refund` to each of the six returns in flight, and
`release_applies` applies `credit::release` to each of the 43 waiting
packets, each with its conservation result.

Specified but not refined here: `fatTier`, `upDown` and `simple` describe
the compile-time route test, which is outside the claim; `acyclic` is
decided by M10's scope check over the stored graph; of `member` only the
byte comparison is refined (`blocked_refines`).

## Premises at the boundary

- **Caller bindings in `executor/src/scalar/{switch,host}.rs`.** The
  switch handlers are extracted, but no theorem here covers them. They must
  call the steps as stated: before `arrive`, the packet is at the
  discipline's place (Q1, Q2, Q4) and `single` says whether it is alone;
  `next`'s packet read returns the resident descriptor and its trial runs
  `scheduler_select_position` on a copy of the scheduler; after `start`, the
  handler installs that trial, runs `round_robin::drain` on the remaining
  queue and checks the WFQ selection; `publish` gets the packet store. `switch_credit_return_arrival` finds the queue whose egress
  is the header's link. `receive_credit` lists the parked pairs in
  class order (`credit::parked`), and `restart_parked` sorts the selected
  positions before `restart_all`. The theorems cover hosts without a
  selective record (`pairs = none`).
  These bindings, and the order of the calls in each handler, are reviewed.
- **Descriptors.** Positive packet sizes and units, distinct payloads, a
  packet's incoming link from its route and kind, and RoCE senders at
  every parked position (`Senders`). Lane admission supplies a positive
  return delay.
- **Words.** `publish_refines` assumes the cursor, payload identity and
  arrival time fit in 64 bits. `host_events_refines` assumes the 128-bit
  sum fits. The step theorems assume a representable tracker sum, which
  `tracker_bound` derives from a conserved grant below 2⁶⁴. These are the
  near-`u64::MAX` class: recorded, not refused separately.
- **Decision 1055.** A credited TailDrop queue whose total grantable bytes
  exceed `u64::MAX` is refused once at admission (`capacity`). This
  includes unlimited packet capacity. Inputs at that scale are LOW; the
  identity corpus is unchanged.
- **Lowering.** The compile-time up/down route test is a producer-side
  restriction outside the claim. Admission relies on the validator's
  dependency graph instead.
- **Out of scope.** The composition of these local transitions into a run and
  the delivery of events are proved in [Dispatch](../Dispatch/ASSUMPTIONS.md),
  for a Scalar run that returns without an error. Progress is not proved.
  Device kernels are tested by the five-backend identity gate only.

## Known gaps

- `work_exact` describes every successful budget run. The per-flow
  `remaining -= 1` in `validate/credit.rs::direction` assumes the flow's
  packet count covers its resident packets that can no longer cross (the
  same counts drive the PFC forecast). A hand-edited checkpoint violating
  that would underflow; no producer reaches it (LOW, recorded, not fixed).
