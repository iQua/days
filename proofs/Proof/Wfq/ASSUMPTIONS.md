# Weighted fair queueing on a Days switch egress

The claim is about individual operations on all admitted inputs, including
imported queues. It is independent of the scenario compiler. The
[specification](Spec.lean) cites Parekh and Gallager and lists the Days
conventions. In particular, a fluid class does not disappear when its
last *physical* packet leaves. Conversely, a paused packet can be waiting
after its fluid finish.

The Rust sources are [the scheduler](../../../executor/src/scalar/wfq.rs)
and [the checkpoint check](../../../executor/src/validate/wfq.rs).
They are part of the [Time extraction](../Time/roots). The
[threat model](../../THREAT_MODEL.md), [Q1](../Queue/ASSUMPTIONS.md)
and [M10](../Pfc/ASSUMPTIONS.md) apply.

## The domain

- A port has a nonempty vector of positive word weights. Its finish and
  physical-count vectors have that length. Virtual time, class finishes
  and stored tags have positive denominators. No lowest-terms premise
  is needed. Each transition receives a nondecreasing time in ns, the
  actual egress bit rate, packet descriptor and event key.
- Each resident has a unique payload ID and one binding. The table names
  exactly the waiters and the optional packet in service. Waiters are
  ordered by nondecreasing rational finish, with physical position breaking
  ties. Prior service may have bypassed an earlier tag. A new ID is fresh.
  The descriptor inventory supplies the class of each payload, including
  the arrival or completion being processed. Its flow ID modulo the weight
  count must agree with that class.
- The active count in a class is the number of residents of that class.
  The insertion needs a free count word. [Counts](Counts.lean) derives
  this from a resident count below the word maximum, derives positivity
  from the busy slot, and preserves class counts through an insertion,
  selection and departure. The lower-level steps need only the local
  successor or positive count. Queue and listing lengths fit usize,
  including the selected element when present.
- The image and store readers return the descriptors of their keys.
  The control callback is membership for this egress and priority. Both
  priorities of a flow are below eight. The same pause mask, ingress
  view, byte depth, order index, counters and resolved hops satisfy the
  [M10 switch contracts](../Pfc/SwitchRole.lean). A credit head requires
  an actual grant. A completion is for the packet in service. The ordinary
  release also describes an unexpected completion and counter overflow.
- Checkpoint structure is an input to bypass validation. The outer
  validator checks membership, lengths, rational denominators, order,
  per-class count and tag bounds before calling the extracted history
  check. In particular a resident at its class maximum has a tag equal
  to the class finish. Observations use the actual descriptors, rates,
  queue indices, class and pause inputs at the stated event.

## Results

1. [Classes](Classes.lean), [frontier](Frontier.lean) and
   [advance](Advance.lean) cover initialization, class indexing, the
   physical idle test, exact stamping and advancement. The reference
   [fluid process](Fluid.lean) sorts departures. The Rust scan recomputes
   the weight sum and minimum over the remaining classes. A tie removes
   all classes at that finish before further work. The proof covers
   zero elapsed time, exact exhaustion, no backlog and unused work.
2. [Rank](Rank.lean) and [enqueue](Enqueue.lean) insert after every
   earlier or equal finish across both deque slices. The search bisects
   each slice, so `rank_refines`, `place_refines` and `enqueue_refines`
   take the waiters' finish order as a premise. `admitted` discharges it
   from the inventory that every step preserves. The idle arrival
   resets all finishes. [Complete](Complete.lean) advances the clock,
   erases just the completing key, decrements its class and, at final
   departure, resets virtual time and that class finish. It leaves the
   other finishes alone until the next idle arrival.
3. [Inventory](Inventory.lean) and [service](Service.lean) preserve
   exact tag ownership and ordered waiters. The first eligible payload
   equals LeanGuard's minimum in the eligible subsequence. Q1 plain head
   service removes that payload and debits its bytes. The credit branch
   removes slot zero after the grant. [Monitored selection](Switch.lean)
   uses M10's extracted first and selected operations, including the
   all-paused case. Starting service removes the actual winner's slot
   and checks its tag. The ready request need not name the winner.
   A subsequent admission preserves the busy tag. [Release](Release.lean)
   ties retirement to completion and the next reservation.
4. [Lookup](Lookup.lean) proves the first descriptor match, missing
   packet and missing monitored flow outcomes. The unmonitored path
   needs no flow match. [Listing](Listing.lean) instantiates the startup
   reader with those searches. [Observation](Observation.lean) covers
   the typed headers, post-state, optional stamps, rows, classes and
   paused priorities of the three record kinds. [Steps](Steps.lean)
   connects Q1's ranked placement to insertion, including an intervening
   CE mark, and combines selection listing and retirement with their
   records. The selection list begins with the transmitting packet,
   followed by both remaining deque slices in order.
5. [History](History.lean) proves the computed masks, both typed refusals
   and the no-debt result. [Resident](Resident.lean) derives the order
   condition used by [the two scans](Waiting.lean). A waiting maximum
   explains older tags. A maximum in service excuses a departure only
   after the skipped priorities pass the control test. [Check](Check.lean)
   checks classes in order and counts one required departure per remaining
   nonzero mask. [Mask](Mask.lean) proves the eight-bit test and the
   update for each route. The check is necessary evidence of a possible
   bypass. It does not construct a past schedule.

## Library boundary and ranges

[Model](Model.lean) quantifies over the operations of the concrete Rust
adapters. [Exact](Exact.lean) constructs instances with naturals, pairs
of naturals and pointwise lookup. This exhibits the premises independently
of the heap representation. [Rational](../Dispatch/Rational.lean) proves the
arithmetic laws for the shipped adapter, over the extracted source of
`num-rational`. [Library](../Dispatch/Library.lean) proves the laws of the tag
map over the model of `BTreeMap`. The kernel checks the uses of the contracts,
including the following range conditions.

| Operation | Required behavior | Obligations at the call |
|---|---|---|
| BigUint conversion and addition | A word denotes its natural value. Increasing a natural by a weight adds that value exactly. | The active sum starts at zero. Every contributing weight is positive. No truncation to a word. |
| Ratio construction, zero and copy | A numerator over a positive denominator represents its mathematical quotient. Copy preserves both words or big integers. | Multiply in ℕ before division. The divisors are 10⁹ for time and a positive weight for packet bits. |
| Less and equal | Compare rational values, including equivalent unreduced pairs. | Both arguments have positive denominators. |
| Ratio addition, multiplication by a natural, division by a natural | Return exact nonnegative values with positive denominators. | Division needs a nonzero active sum, proved from a remaining class. |
| Ratio subtraction | Exact difference when the second operand is at most the first. | The next finish is after virtual time. Subtract the service cost only on sufficient work. For the record the installed tag is start plus cost with nonnegative start. |
| Clone, repeat, fill, copy a slice | Value-preserving copies with the requested length, including for non-Copy entries. | Lengths fit the model and allocation succeeds. |
| BTreeMap and deque | Empty, read, replace and erase obey key lookup, including the previous value. Deque operations expose one sequence and edit exactly the specified slot. | The queue, both slices and every reader describe the same inventory. Index arithmetic and word operations use the extracted checked operations. |

Trusted are `num-bigint` as exact natural arithmetic, the
[models](../../THREAT_MODEL.md) of the collections, and successful allocation.
`num-rational` is not trusted. The model does not postulate that an unbounded natural fits a fixed
limb buffer. Neither the clock, the comparison arguments, the lookup key,
the rank, the choice of payload nor the history decision is a library law.

## Evidence and limits

The ignored [Rust witness](../../../tests/wfq_witness.rs) runs the actual
WFQ/PFC scenario, resumes an unedited 17,000 ns cut and sends its state
and four ordered records to [the checker](../../../tests/CheckWfq.lean).
[Capture](Capture.lean) checks both class arrays, tag pairs and packet
lists. [Witness](Witness.lean) instantiates the extracted arrival and
record on this state. [ServiceWitness](ServiceWitness.lean) uses its
returned queue and state in both departures, the tag check and the
selection listing. Packet 217 passes paused packet 54 and completes
at 18,000 ns. [HistoryWitness](HistoryWitness.lean) applies the extracted
checkpoint validation at the same cut. The waiting maxima at 90 and
253 explain both classes independently of the previous departure count.
The [mutation suite](../../mutate-wfq.sh) targets elapsed
work, packet bits, stable ties, the count debit, the recorded start and
the controlled-priority mask.

There are zero known counterexamples in this domain. This group is about single
operations. The surrounding handlers, the coherence of the stores across events
and the credit grant and return are in the theorems about
[whole runs](../Dispatch/ASSUMPTIONS.md) of the Scalar engine. Construction of
the image and route enumeration, complete log production, CSV serialization,
replay of an arbitrary submitted trace and global progress are not proved.
Allocation failure and resource exhaustion
are excluded. Scalar and CPU dispatch are tested. Metal and CUDA must
refuse WFQ explicitly. Neither device runs this arithmetic.
