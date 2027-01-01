# Adaptive routing (R27)

[Spec](Spec.lean) defines the routing rule and [Examples](Examples.lean)
gives the worked cases. [BRANCHES](BRANCHES.md) records the audit.
[The extraction roots](../Time/roots.d/R27) include the Rust switch rule,
its callers and its validator in the Time extraction.

## Claims and inputs

- [Decision](Decision.lean) uses the extracted [two-word hash](../Spray/Hash.lean).
  Every seed, switch number and decision counter is covered. Fewer than two
  candidates produce no samples. Otherwise the two positions equal
  `AdaptiveSpec.samples`. The comparison reads current byte counts and commits
  the selected port and incremented counter. It fails at `u64::MAX`.
  With empty memory the third load is arbitrary.
- [Candidates](Candidates.lean) checks `switch_valid` on all dimension words.
  `Shape` requires positive leaf count `a` and width `b`, `a = 2*b*b` on a
  FatTree, and at most `2^32` switch numbers in all (`2*a+b*b` on a FatTree,
  `a+b` on Rail). Under these conditions the interval expands to exactly
  `AdaptiveSpec.nextHops`, even for an out-of-range switch or leaf. Its
  exclusive end may equal `2^32`.
- [Route](Route.lean) combines the extracted `route` and `choose`.
  `route_refines` gives the full result of `AdaptiveSpec.Switch.route`,
  including the next switch state, direct hops and failures. The host number
  is a full 64-bit word. The premise on loads concerns the candidate ports
  and any remembered port. Their waiting bytes plus the entire in-service
  packet must fit and agree with `Switch.load`. There is no hypothesis about
  ties, a particular hash outcome, a nonempty memory or remaining counter room.
- [Invariant](Invariant.lean) shows that every successful prefix preserves
  `Consistent` starting at `Switch.init`. Decisions cannot outnumber arrivals.
  The memory is empty exactly before the first decision. A remembered port is
  a candidate of a multi-way choice for some destination. This implies
  `Switch.valid`. Checking the extreme leaves suffices because every branch at
  the switch has the same candidates. [Cut](Cut.lean) relates the extracted
  `state_valid` to this invariant and a valid switch number under `Shape`.
  With the FatTree leaf-count equation from canonical wiring, `accepted_cut`
  obtains `Shape`, including the port-word bound, from a successful Rust check.
  A cut can have a full counter. A later direct hop still succeeds.
- [Walk](Walk.lean) proves that any completed walk of candidate next hops
  between leaves is a canonical Spray path. [Channels](Channels.lean) uses
  the existing proofs of the extracted decoder and collector to show that
  every adjacent link pair, including the terminal hop, occurs in the
  collector output for the ordered host slots. This applies independently in
  each direction. In addition to `Shape` it assumes `SprayProof.FabricWired`
  (links name the indexed endpoints, host slots are dense and attached to
  leaves), two in-range slots, and room in `usize` for the initial vector
  length plus `3*b*b + 2*b + 3` entries. The endpoint map here uses host
  slots. External host identities can differ. This does not check channel
  byte minima, lookahead or per-flow allocation sizes.

## Switch arrival

- [Refine](Refine.lean) connects the chosen uplink to the decoded path on
  Rail and FatTree. `Wiring` gives the shape, endpoint tables and unique
  directed cable into each switch from a given node. The oriented host slots
  give the two attachments. For a candidate at a branching hop, the new
  rank preserves all earlier link IDs and cannot decrease.
  `Pending` comes from rank zero at injection or reply and `Refined.next`
  after a cross-pod leaf choice, and remains a premise on resume because a
  hand-edited in-range rank can pass validation and then decrease.
- [Load](Load.lean) and [Service](Service.lean) use a valid resident store
  and one queue for the candidate link. `Accounted` relates the cache to
  all waiting classes and the separate Trim or Sack high queue to its own
  byte count. Their sum plus the entire busy packet must fit in `u64`.
  `Launched` records the size when service started. If a downstream trim
  has saved the original size, `Overlap` describes the active senders and
  the link from each sender. The search for a busy queue covers all ports.
- [Ports](Ports.lean) reads the validator's check of an adaptive switch.
  `check_switches_queues` says that the queues of a switch are exactly the
  links that start there, in their order. With distinct link IDs this gives
  one queue for each candidate link, whatever the caller's own checks are.
- [Completions](Completions.lean) reads `switch_service_events`.
  `completions_ports` says that the completions at a switch are those of the
  packets in service there, one for each, and that no wakeup is pending.
  So a busy port has exactly one completion and an idle port has none
  (`port_completions`). Premises: dense node IDs and declared targets, from
  `validate/structure.rs`, and no packet in service at two ports of the
  switch, from `ownership::unique_payloads`.
- [Choice](Choice.lean) uses `Located` to identify the live switch row
  and packet. Scalar uses the physical slot, a worker uses row zero, and
  both hash the physical number. Data and retries travel toward the receiver
  and replies toward the sender. `Comparing` adds wiring, multiple next
  hops, valid memory, room for one decision, the pending hop, a live rank
  and accounting for each candidate port. The step implements
  `AdaptiveSpec.Switch.select` and changes only this switch row and this
  payload's rank in the map. [Locate](Locate.lean) proves the unchanged
  state for a direct hop, even at a full counter, and for other policies.
- [Dispatch](../Dispatch/OnSpec/AdaptiveSteps.lean) calls the handler on
  the chosen state before admission, including a trim or drop. Fresh routed
  injections need a free rank entry and a valid non-PLB flow. They and new
  replies start at rank zero. A successful [drop](../Dispatch/OnSpec/AdaptiveDrop.lean)
  with spraying on and HPCC off preserves every switch decision.
- [Initial rows](../Accept/AdaptiveInitial.lean) use the successful plan
  and adaptive checks from image validation. Every row is consistent with
  its arrival count and starts with empty memory and count zero at zero
  arrivals. The checks cannot reconstruct the history of a saved memory.
  [Runtime construction](../Accept/AdaptiveRuntime.lean) copies all rows
  for Scalar or just the owned switch row for a worker.

## Boundary

[Served](Served.lean) derives `accepted_port_completions` from the service and
ownership checks. In an accepted serial run, [SavedCopies](../Dispatch/LinkCopy.lean)
keeps the old length of a packet shortened downstream until the outstanding
transmission completes. Its completion is unique and due at the earliest
pending time. The [service proof](../Dispatch/AdaptiveService.lean) counts
the transmitted bytes in the load, including during this overlap.

[RunAdaptive](../Accept/RunAdaptive.lean) relates each choice and updated
memory to `AdaptiveSpec.Switch.step`, including the choices of packets already
in the image. A packet sent during the run starts at rank zero. Only the
rank refinement for a packet already under way takes a history at the cut.
[Local](../Local/ASSUMPTIONS.md) and [Round](../Round/ASSUMPTIONS.md)
carry the choices and switch memories through the multicore execution and
the final result in `Summary` mode. The validator excludes PFC and link credits
in Adaptive.

The translation and arithmetic use the [shared trust model](../../THREAT_MODEL.md).
No external model was added. Rust tests cover the parser, topology and rate
checks, traffic classification, use-site refusals and compiler callback.
The [public capture](../../../tests/adaptive_witness.rs) and
[Lean replay](Witness.lean) check concrete runs and checkpoints against the
rule. Host C++ comparisons cover `kernels/adaptive.inc` with both device
hashes. Device execution remains outside these claims. The batch integrator runs [the planted errors](../../mutate-adaptive.sh).
