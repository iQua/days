# Scalar future-event list

D1a supplies the independent specification and queue model. D1a2 checks
the bodies of the generic Scalar queue operations against that model.
D1b verifies the loop that moves the records during both radix pulls.
D1 remains open. The surrounding allocation and heap adapters are reviewed.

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

### Queue methods

The following results are in `FelProof.Live`. The operations in the
statements come from the Time extraction. Each Rust caller uses the same
generic body with static dispatch.

- [Storage.lean](Storage.lean) defines the heap and map contract `Store`.
  The observations are sequences of raw records in removal order. A push
  succeeds with room and retains every occurrence in key order. Equal
  keys can be removed in any order. A map hit must return an old entry.
  A failed run never observes the replacement. `Placed` compares each
  actual array element to its modeled bucket by permutation and ties the
  actual word and array of minima to those same entries.
  `Store.view` handles both enum variants.
- [Write.lean](Write.lean) checks both array accesses, vector push, the
  minimum comparison and update, the shift and bitwise OR in `push_bucket`.
  [Enqueue.lean](Enqueue.lean) and [Promote.lean](Promote.lean) check the
  promotion test, transfer of the original timers, iteration over an
  arbitrary heap permutation and the final insert. Given `Rep`, room for
  one more event and a time at or above the floor, `insert_duplicate_iff`
  characterizes **immediate** refusal by `insert_with` exactly. Only a
  timeout with an existing timeout key is refused. `insert_with` proves
  success otherwise. `insert_refines` proves preservation for fresh keys.
  `ordinary_insertion` keeps both occurrences even for a repeated key.
- [Loader.lean](Loader.lean) checks the loop in `load_events` on arbitrary
  input order, starting with the empty layout selected by capacity. The
  three callbacks supply the iterator, fresh-key set and queue binding.
  The last must call the extracted insertion on its captured queue.
  `load_events` identifies the first repeated key or the canonical result.
  `loader_duplicate_iff` includes collisions across kinds and payloads.
- [Heads.lean](Heads.lean) checks the two-head merge and the comparisons
  against both remaining heads. A full-key tie chooses the heap.
  `check_duplicate` identifies a repeated minimum under `Choice`, including
  when the two heads have equal keys. [Read.lean](Read.lean) checks the
  current length, occupancy, cast, cached minimum read, strict earlier
  timer guard and both paths through the radix peek and pop.
  [Select.lean](Select.lean) proves the enum's peek, minimum pop and
  preservation, including on empty input. `eligible` applies the caller's
  stop and horizon to the live peek and returns `FelSpec.Next`.
- [Diagnose.lean](Diagnose.lean) uses `Shape` in `pop_error_iff` so the
  input can contain repeated keys. Pop reports exactly a repeated minimum
  key. `insert_then_pop` shows when the first pop after an
  ordinary insertion reports the inserted key, including after promotion.
- [Redistribute.lean](Redistribute.lean) derives the pull premise `Move`
  from a physical partition contract `Buffers`. The requested time becomes
  the floor and the map stays fixed. Heapifying keeps just the equal-time
  members of the actual drained vector. Every other occurrence goes to its
  indexed destination, modulo permutation. The word and minima describe
  the resulting vectors. `scatter_bins` and `Buffers.refines` derive the
  agreement with the model layout up to tie order. With distinct keys
  `Observes.determined` forces the exact removal order. Only a pull
  requested by the live guard needs this contract.
- [Scatter.lean](Scatter.lean) and [ScatterLoop.lean](ScatterLoop.lean)
  verify the extracted common loop in `pull_next_bucket`. The write
  cursor counts the retained prefix. At each read it may equal the read
  cursor but cannot reach an unread slot. For every input occurrence the
  current-time vector or exactly one future vector gains that occurrence.
  Both destination paths update the minimum and occupancy bit. Index 64
  means that no bin reuses the input. The induction covers repeated keys.
- [Pull.lean](Pull.lean) proves `Buffers` from that loop and the storage
  operations around it. The placement and lowest-bin premises imply any
  chosen lower bin is empty. The proof uses the actual detached vector in
  its own order, proves the final truncate bound, and derives both cache
  equations even at the largest timestamp. The aggregate number of events
  in the vectors must fit `usize`. The result `move_of_adapter` supplies the
  `Move` used in the minimum-pop proof.
- [Retire.lean](Retire.lean) checks the inclusive range endpoints, actual
  predicate closure, remove call, missing-error fields and all three
  queue delegates. The proof establishes ordered endpoints before
  invoking the range contract. Given the request identity,
  `cancel_refines` returns the least carrier selected by `cancelledTimer`
  and preserves the remaining queue, or reports the missing timer
  without changing it.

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

No new axioms or external templates are used. The following boundaries
are explicit.

1. The concrete `BinaryHeap`, `BTreeMap`, `BTreeSet`, iterator and allocation
   adapters are reviewed. The heap uses the proved reversed order. Map
   keys equal the stored records' keys. Ordered range traversal returns
   the first satisfying key. The allocation callback gives a zero-floor
   radix queue with empty heap and bins and reset caches. The old map
   overwrites the new one. The nonzero trailing-zero operation has its
   standard bit-vector meaning. Allocation succeeds, and the total number
   of pending events, including a proposed insertion, fits `usize`.
2. `PullAdapter` describes the unextracted storage wrapper
   `RadixStorage::pull_next_bucket` (`executor/src/fel.rs` 640–691). It is
   a concrete `impl` on `BinaryHeap` and `Vec`, so the generic Time
   extraction does not reach it. Each field maps to a span:
   - `Detached.cleared` and `floor`: lines 642–644 reset the bit and
     minimum of bin `b` and set `last_time_ns`.
   - `Detached.empty` and `src`: line 646 takes the heap's buffer, which
     is empty by the `debug_assert` and the caller's guard. Line 647
     detaches bin `b` intact.
   - `Detached.bins` and `timers`: no other bin or the map is touched
     before the call.
   - `Detached.reuse`: either 64 (the small branch, lines 648–651, and the
     large branch without a candidate) or a `keep_dst` drawn from
     `counts[..b]` (lines 663–670).
   - Contents unchanged: the counting loop and both `reserve_exact` calls
     (lines 653–679) change capacity only.
   - `Installed.bins`: `drained.clear()` (small) or `truncate(write)` and
     an optional `shrink_to_fit` then a move to `keep_dst` (lines 682–687)
     install exactly the loop's retained prefix. A large bin with no
     candidate is dropped.
   - `Installed.order` and `heap`: `BinaryHeap::from` at line 690 heapifies
     the current-time vector.
   - `Installed.cache_eq`, `floor` and `timers`: nothing after the call
     writes them.
   The capacity policy and these bindings remain reviewed.
   `into_sorted_vec` (lines 245–259 small, 706–747 radix, 407–412
   dispatch) is reduced to `DispatchProof.SortContract`. Its premise is
   that the collected vector is a permutation of the heap's
   `into_vec`, the map's `into_values` and the bins whose occupancy bit
   is set, all moved by `mem::take`, `extend` and `reserve_exact`, which
   preserve contents. It also requires `sort_unstable_by_key` to leave
   keys nondecreasing. Strict order, membership and the absence of an
   adjacent duplicate are proved (`DispatchProof.export_of_sort`).
   The constructor capacity choice remains modeled only.
3. The constructor calls, binding of the loader closures, caller's timer
   request, cursor reservation, stop and horizon check and ordering of
   effects in `scalar.rs` remain reviewed wiring. The conditional
   [dispatch proof](../Dispatch/ASSUMPTIONS.md) covers successful call
   sequences, including traces and cuts. Its binding to all the real
   handler branches and checkpoint construction remain open. CPU
   scheduling and the device queues are covered by identity tests.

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

[Instances.lean](Instances.lean) supplies list implementations of the heap,
map, search and loader contracts and an empty radix allocation.
[LiveWitness.lean](LiveWitness.lean) instantiates the extracted loader on
all 48 records and the extracted pop and cancellation on that cut. It
also checks a radix insertion and pop of its first completion, running
the extracted scatter and discharging `PullAdapter` for this one-bin state.
The Rust unit test `scatter_updates_the_reused_prefix_and_all_three_destinations`
covers both buffer policies with a nonempty reused prefix. Changing the first
completion's payload and reinserting its key triggers the duplicate
diagnostic at the following pop.

`proofs/mutate-fel.sh` changes the Rust heap comparison, timer kind,
radix subtraction or reuse comparison in private snapshots. Each change must fail in the
named theorem of `Primitives.lean` or `Scatter.lean` after fresh extraction.
