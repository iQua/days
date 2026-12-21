# Recursive halving and doubling

## Results and schedule

[Spec](Spec.lean) cites MPI 4.1 §§6.7, 6.9.6 and 6.10.1 for the results
and Rabenseifner §2.5, footnote 1 and Fig. 1 for the exchanges. Each of
`n = 2^k` distinct ranks supplies an equal, nonempty block to a standalone
gather. Each supplies a complete vector for scatter or all-reduce. Results
name original contributors to logical blocks. They assume associative,
commutative reduction and make no claim about numeric values, tensor
arithmetic, GPU startup or the cost of moving local blocks into slot order.

- [Laws](Laws.lean) and [Data](Data.lean) prove pairing and bit reversal,
  exact disjoint halves, retained owners and contributor sets. Rank `r`
  finishes scatter with block `r` from all participants. Gather reverses
  the exchange order. Every rank receives all blocks, with exactly the
  original owner in standalone gather or every source after reduction.
- [Volume](Volume.lean) proves the internal waits decrease the round, the
  final pair at each host, and `n log₂ n` transfers and `(n − 1) S` bytes
  per phase. A singleton has no transfers. Its result is local and it
  cannot supply a predecessor identity.
- Each group sorts by phase, channel zero, rank and one-based step. The
  compiler and checker use the same logical order for the physical
  buffer. A rank's first transfer uses its host's entry. Every later
  transfer waits for its previous send and for complete delivery of its
  previous peer's message, including the scatter-to-gather boundary.

## From a declaration to the image

The [common ledger](../Collective/ASSUMPTIONS.md) specifies the host,
name, sort, lookup, vector and identity interfaces. The extraction uses
the `Endpoints` compiler roots and this group's executor roots.

1. [Declaration](Declaration.lean) and [Sources](../Collective/Sources.lean)
   characterize explicit and default sources through the extracted
   endpoint and participant calls. Parsing supplies the operation,
   byte-terminated key, default chunk policy and absence of incompatible
   options. The host inventory and distinctness results must describe
   the configured topology. [Admission](Admission.lean) proves the
   rank, byte and stage-count refusals on all input words.
2. [Slots](Slots.lean) proves each indexed read and append in the
   linear-time permutation builder. [Placement](Placement.lean) derives
   the depth and permutation invariant from the two successful calls
   and proves the converse. The declaration wrapper must assign their
   results to the key without changing the operation, rank count or
   declared size. This assignment, parsing and the diagnostic strings
   are outside extraction. The common compiler assumes adequate memory
   and `n² ≤ usize::MAX`.
3. [Conformance](Conformance.lean) composes the builder results,
   actual stage count, rank lookup and `identities::collective`.
   [Rooted](Rooted.lean) obtains the entries from the named plan,
   including for an anonymous dependent. [Completion](Completion.lean)
   supplies `CollOk.recursive` for a group used as a dependency. The
   proof covers rank permutations, arbitrary ordinals and prefixes,
   numeric loop bounds, exact channel, position, endpoint, traffic,
   byte interval and waits of every send, and the first unrepresentable
   inbound byte sum. Its successful branch preserves the prefix, appends
   the exact edge order and proves unique keys.
4. `GroupsOk` requires a consistent name, group and ordinal table.
   `PlanOk` requires unique names and decreasing dependency depth. The
   host and after lists must match the declaration. The common walk
   assumes room for temporary predecessor vectors as stated in
   `conformance`. Expanded stages must fit the output vector. The
   ordinal checks, issue stream, global counts and reservation up to
   this call use the existing compiler contracts. There is no additional
   stream or per-packet state.
5. [Records](Records.lean) uses `identities::record` and both calls of
   `resolve` on the actual flow. `IdsOk` supplies the sort, append and ID
   lookup. `Covers` includes every current and inherited key and bounds
   entry lengths. `Sizes` relates referenced flows to their byte totals.
   IDs are injective on known keys. Host memory must cover the join
   prefix and the larger of two and the entry bound. If that sum fits
   `u32`, `Resolved.fits` gives a successful record. For larger prefixes
   `record_outcome` identifies the failing run, either its start or its
   distinct count, and preserves any earlier local append. Inline
   predecessors consume no join space.
6. [Recheck](Recheck.lean) connects each stored identity to the extracted
   policy, slot, row, entry and peer checks. Both join cursors advance
   over exactly their stored words. Each successful record supports
   every later extension of the table. The compiler's host assignment,
   carrier and peer lookups must describe the same rows when the
   executor imports the image.

## Image validation and release

[Import](Import.lean) and [Cover](Cover.lean) establish
`judge_coverage` in both directions. Under `Table`, the extracted
checks succeed exactly for a complete permutation of the requested
schedule with consistent rank placement. The common index must supply
the exact group, cardinality, shape, algorithm, distinct physical keys,
bounded ranks, positive steps and matching payloads. The host scan
uses the extracted binder at both endpoints, including conflicts.
`Resolved` links singleton lookups to actual rows. The exit decision
identifies the final phase and step. The generic pass checks external
entries and direct dependencies under the [shared import
contract](../Trees/ASSUMPTIONS.md). A checkpoint omits the original
`after` lists. Removing every trace of an entire dependency may produce
the valid image of another declaration.

The map and set enumeration, assignment to the host array, generator
lookup, singleton lookup, carrier classification, common-fabric test
and outer validation loop are Rust interfaces to these decisions.
Construction of the indexes and serialization remain test boundaries.

[Keys](Keys.lean) proves that the distinct inbound IDs account for the
specified bytes. [Activation](Activation.lean) establishes the initial
counters and the release predicate for every `Counted` cut. A predecessor
signals completion once. A receiver's in-order byte frontier is bounded
by its own total. The earlier [release proof](../Trees/Release.lean)
preserves this contract and takes the first ready prefix, including
ordinal order within a timestamp. [Bounds](Bounds.lean) proves the
packed word arithmetic for a fresh local completion under the device
limit of 65,535 local IDs, and the credit update for a bounded receiver
advance including zero. `internal_cut` specializes this to the exact
two inline IDs of an internal exchange. The previous credit must be
the receiver's previous frontier.

The existing transport, lookahead and [notification](../Nvlink/ASSUMPTIONS.md)
checks apply. [Notify](Notify.lean) proves the new import condition
for all pairs of clock words. A positive lead and a representable sum
with the lane delay are necessary and sufficient for this test.
Even a blocked notification needs that sum in the progress log.
Every accepted call of the extracted NVLink timer with lane below
delay passes this check and reconstructs the delay exactly. The outer
validator supplies a matching lane and reserves time for future events.
No ring fold applies to recursive profiles.

## Checker and real-run witness

[Guard](Guard.lean) relates decoded LeanGuard operations to the same
profile, edge order, ordinals, peers, intervals, predecessor keys,
byte demand and completion. [GuardWitness](GuardWitness.lean) proves
the active declaration expander appends the specification's ordered
messages and propagates the first failed entry lookup. [GuardReplay](GuardReplay.lean)
characterizes the mixed progress checker after canonicalization. It
retains the executable order, continuity, causality, exchange coverage,
delivery, notification and credit checks and the existing predicates
for other schedules. An ungated root has no progress row. An absent
group or intended parent names cannot be inferred from progress alone.
A standalone empty log fails the shared nonempty-input test.

[Witness](Witness.lean) applies all three operations to eight ranks
with two named groups and an anonymous gather, three compute timers
per host and mixed TCP and RoCE carriers. `RecursiveWitness.applies`
includes the 120-key table, 96 transfers, the full ordered 32-word
join vector, 24 timer stages from three compute calls and the symbolic
result at each rank. [Chain](Chain.lean) threads the actual join table through
every transfer. [ReadBack](ReadBack.lean) resolves the two predecessors
of each non-entry in the observation. [Timers](Timers.lean) shows the
three compute expansions preserve the preceding flows and that both
resolvers return each timer's exact lists inline without changing the
32-word table.

[The test](../../../tests/recursive_witness.rs) runs the real image
to completion. [CheckRecursive](../../CheckRecursive.lean) compares
the captured declarations, ordered rows and raw join words with the
proved instance. It also derives and binds the messages and checks 552
progress records against the image. Negative controls change the first
reverse peer, one stored ID, one progress interval, a physical delivery
target and an anonymous dependency. `proofs/mutate-recursive.sh` changes
the first reverse stride in the Rust compiler and requires the freshly
extracted proof of `exchange_refines` to fail.

The CSV and JSON readers, physical route assignment, host and LP
correspondence on the fixture, runtime signal generation and transport
execution, index refresh, worker scheduling and GPU programs remain
outside these theorems. Test comparisons cover the recorded inputs.
