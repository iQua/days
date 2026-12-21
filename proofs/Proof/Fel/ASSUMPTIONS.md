# Scalar future-event list

D1a is an increment toward D1. The live extraction covers the primitives
below. The queue proofs establish the algorithm over container observations.
**The connection from the Rust container methods to those observations is open.**

## Specification

[Spec.lean](Spec.lean) uses `DaysExecutor.CanonicalPending` directly. There
is no secondary notion of equality for heap entries. A full key is
(time, phase, origin node, origin sequence). A carrier can share a timer
identity with a second event whose key differs. Only the least carrier is
retired. `FelSpec.Next` uses `IsLeastEligible` and `NoEligibleEvent` with
the inclusive stop and optional exclusive cut.

## Checked against the live Time extraction

- [Primitives.lean](Primitives.lean) reuses M3's `EventProof` for the
  full key order. The three `Pending` comparisons reverse the order for
  the max heap and test equality by key. The threshold is 512.
  `bucket_index` checks the successful assertion, leading-zero count,
  subtraction, cast and index bound on arbitrary 64-bit words with the
  event strictly after the floor.
- `timer_match` and `timer_carrier` use `SupersededTimer::matches` and
  `key_bounds`. Comparing against the inclusive endpoints and testing
  kind, target and payload together are equivalent to `ArmedTimer.carries`.
  The caller supplies the source, attempt or pacing token, and deadline
  of the request. This works at both sequence endpoints.
- [Boundary.lean](Boundary.lean) connects extracted comparisons and
  indices to the model choices. The M3 batch in
  [Sequence.lean](Sequence.lean) uses `batch_result`, `keys_member` and
  `keys_unique`. Marks are arbitrary and transported intact. Neither
  the mark nor the hop participates in key comparison.

## Checked on the container model

- [Layout.lean](Layout.lean) describes the heap and timer map in removal
  order and the vectors as unordered, index-tagged occurrences. `Rep`
  requires their concatenation to be a permutation of the entire
  canonical pending list. It enforces the split by kind, monotone floor,
  timestamp bounds, bucket equations and small-heap limit.
  [Observations.lean](Observations.lean) transports the invariant across
  arbitrary representations with the same ordered removals and indexed
  occurrences. `Shape` allows
  duplicate keys for studying failures.
- [Insert.lean](Insert.lean) covers both initial capacity choices and the
  transition from 512 non-timeouts on a non-timeout insert. The map is
  transferred unchanged. Any order of the drained heap is allowed.
  The loader's separate seen-key set rejects the first repeated key
  regardless of payload or kind. Raw insert refuses a matching timeout
  key already in the map. Other repeated keys can enter the heap or
  vectors. [Duplicates.lean](Duplicates.lean) proves that pop reports
  exactly a repeated minimum key and the sorted drain detects every
  repeated key by adjacent comparisons.
- [RadixBits.lean](RadixBits.lean) and [Buckets.lean](Buckets.lean)
  show that the lowest nonempty vector contains a minimum timestamp.
  Advancing the floor to that timestamp puts equal times in the current
  heap, sends later members strictly down and preserves every higher
  bucket index. [Buffer.lean](Buffer.lean) proves that indexed copy and
  truncate select exactly the retained destination and preserve all
  occurrences together with the other destinations. No hypothesis
  about which destination is largest is required.
- [Cache.lean](Cache.lean) and [CacheSteps.lean](CacheSteps.lean) couple
  a 64-bit occupancy mask and the minimum per bin to the occurrence
  list. A set bit distinguishes a legitimate maximum timestamp from an
  empty bin. Trailing zeros on a nonzero word identify the least index.
- [Prepare.lean](Prepare.lean), [Choose.lean](Choose.lean) and
  [Pop.lean](Pop.lean) show that only a strictly earlier timer suppresses
  a needed pull. The full keys then determine the minimum, including at
  equal timestamps. `pop_refines` relates peek, head, tail and new floor.
  `step_refines` proves the expectation following a successful peek
  cannot fail and that a stopped caller preserves its queue.
- [Cancel.lean](Cancel.lean) proves that the map view equals the timeout
  projection. The ordered scan using the extracted predicate and bounds
  selects `cancelledTimer`. A missing carrier gives the missing result.
  Removing a present one preserves `Rep` and excludes its key.
  `never_popped` excludes the key through arbitrary further deletions
  and insertions that do not reallocate it.
- `enqueue_batch` inserts all children in M3 call order. The parent must
  be at or above the floor and earlier pending sequences of the same
  owner must be below the cursor. The theorem derives freshness and the
  timestamp bound for the whole batch. The caller still has to maintain
  the owner cursor premise.

## Unchecked boundary

No new axioms or external templates are used. Three connections remain
outside the claim about shipped Rust.

1. `BinaryHeap` supplies a maximum under the proved reversed order,
   `BTreeMap` supplies ordered distinct keys associated with the events'
   actual keys, and `BTreeSet` reports fresh insertion. Pushing, removing,
   heapifying, range traversal, draining and sorting have their usual
   contracts. Vectors hold all occurrences, indexing and buffer movement
   follow the modeled traversal, and capacity operations preserve contents.
   Allocation succeeds and lengths and counts fit `usize`. The proofs do
   not verify the library, allocator, capacity selection or these adapters.
2. The pinned Aeneas translation of the entire Scalar FEL fails on a
   higher-ranked iterator constraint. A small-heap probe also fails on
   `pop_hot` and requires external collection templates. The branches,
   loops, mask updates, moves and container calls of `fel.rs` are reviewed
   against the model. They are not extracted method bodies. In particular
   a vector mutation that loses an occurrence would violate the premises.
3. The loader, cancellation range iteration, timer request construction,
   cursor reservation, caller guard and ordering of effects in
   `scalar.rs` are reviewed wiring. Dispatch, trace and checkpoint
   construction and whole-run composition remain open. CPU scheduling and
   the device queues are covered by identity tests.

There are zero known counterexamples to the stated refinements. Immediate
rejection of *every* duplicate by raw `insert` would be false. The model
separates that boundary from the loader, pop and drain.

## Evidence against vacuity and insensitivity

`tests/fel_witness.rs` runs the TCP loss case at an exclusive cut of 1 ns.
`tests/CheckFel.lean` compares the seven fields of all 48 events, the
cut, stop and first sender's active timer to [Witness.lean](Witness.lean).
`live_primitives` applies the extracted comparator and radix index to two
same-time completions from this capture.
`live_cut` checks loading, the stopped cut and the next minimum at 117 ns.
`live_carrier` checks a lookup and removal against that real state. It
does not assume the next handler cancels the timer. The ordinary Rust
test also loads both the small and direct-radix fixtures and repeats a key
with a changed payload. The executor FEL unit tests exercise promotion,
churn, duplicate diagnoses, extreme timestamps and large-bucket reuse.

`proofs/mutate-fel.sh` changes the Rust heap comparison, timer kind or
radix subtraction in private snapshots. Each change must fail in the
named theorem of `Primitives.lean` after fresh extraction.
