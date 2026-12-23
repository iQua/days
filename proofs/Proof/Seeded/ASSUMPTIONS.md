# Seeded all-to-all assumptions

[The specification](Spec.lean) quantifies over **all parameter values and
rank counts**, however produced. It defines the SplitMix64 streams, the
expert permutation, the popularity weights, each token's draws without
replacement, the dispatch counts, both projections, admission and the
nonempty all-to-all stages.

## What the proof covers

- [Matrix](Matrix.lean): `bytes_refines` and `received_refines` cover the
  shipped `bytes_in` and `received_copies_in` for every `SeededAllToAll`
  and every rank count. A returned matrix always equals the specified one
  (`Agrees`). When every reservation succeeds, the result equals the
  specification exactly, including each refusal (`Exact`). The refusals
  are the admission conditions, Zipf(1) support, 64-bit copies, total
  weight, receipts and bytes, and the platform's index range.
- [Draws](Select.lean): one draw lifts a remainder draw past the removed
  intervals and [searches](Search.lean) the cumulative weights. `select_refines`
  shows that this selects the specified inversion over the remaining
  experts. [Tokens](Token.lean), [sources](Source.lean) and
  [rows](Rows.lean) compose the draws into the count matrix. The stream
  positions follow the closed form in [Mix](Mix.lean).
- [Admission](Admit.lean): `admission_refines` covers the compiler's checks
  in order, `routed_refines` the declared size and `samples_refines` the
  matrix's own guard.
- [Lowering](Lowering.lean): whenever `bytes` returns a matrix,
  `lowered_stages` gives each rank's consumer exactly the specified
  nonempty pairs by step, through the compiler's
  [pair walker](../../../src/scenario/compile/all_to_all.rs). It also gives
  the specified stage count. [Walk](../AllToAll/Walk.lean) proves the walker
  for every consumer, including the inbound side completion reads.
- [Facts](Facts.lean): the shuffle is a permutation, a token's experts are
  distinct and each source routes `tokens x topk` copies. Under admission
  the remaining weight is positive before every draw.

## Boundary contracts and modelled types

- `Reserve` is the only memory boundary. Each call returns an empty vector
  or a refusal (`Reserves`). Aeneas translates its `&self` methods as pure
  functions of the length. The two identical `words(experts)` calls
  therefore share one result in the model, while the native allocator
  makes two reservations. Every refusal stays allowed by `Agrees`.
- The public `bytes` and `received_copies` apply `Result::ok` to the
  proved entries with the process allocator. These one-line wrappers and
  the `Allocator` impl are outside the extraction.
- Rust `u64`, `usize`, slices, vectors, indexing, casts and checked and
  wrapping arithmetic use the Aeneas models. `usize` has 32 or 64 bits.
  The refusals are parametric in `Usize.max`. The proof uses the
  [common trusted base](../../THREAT_MODEL.md) without bignum arithmetic
  and assumes the calls return.
- The walker theorem needs `n ≤ 2^31` and `n x n` entries. Every matrix
  from `bytes` has `n x n` entries. A materialized `u64` matrix needs
  `8 n^2` bytes below `isize::MAX`, so `n < 2^30`. This is a documented
  limit, not a checked one.

## Outside the theorem

`CollectiveLayout::of` passes the matrix to the walker as `pair_bytes` and
refuses `None`; the [Collectives row](../Collective/ASSUMPTIONS.md) proves
it behind its `Matrices` boundary, and the construction of each stage from
its `(rank, step, target, bytes)`. `shape_collective` maps admission
refusals to diagnostics and is tested only. Zero-send rank releases
(`follow_groups`), collective IDs for all-local groups, flow IDs and
`validate_collective_partitions` remain with the Collectives row. The walker
is extracted with the Endpoints roots.

Workload generation is outside the claim. That includes
`ExpertDelays::charge` (which reads `received_copies`), serving `ep_step`
(which derives the declared total from `routed_bytes_per_source`) and
AICB lowering. Their parameters enter through admission, and the theorems
hold for any parameters.

## LeanGuard checker bridge

[Guard.lean](Guard.lean) bridges
[SeededMatrix.lean](../../../lean/LeanGuard/Days/Collective/SeededMatrix.lean),
which the collective checkers use to derive the pair bytes of a seeded
all-to-all.

- **Domain of agreement.** Fewer than `2^24` experts, and an `index` that holds
  the experts and the `n x n` entries. There, `bytes_eq` states that
  `SeededMatrix.bytes` returns `SeededSpec.bytes`: the same row-major matrix, or
  no matrix in the same cases. The checker keeps cumulative weights and shifts
  each draw past the intervals already chosen. The specification sums the
  weights that remain. `restore_eq` and `partition_eq` show that both reach the
  same expert.
- **Recorded remainder.** The `2^24` limit comes from the proof. It bounds every
  weight by `2^40`, so that the total fits in 64 bits. Beyond the limit the two
  are not compared. One difference there is known: the specification refuses a
  Zipf matrix with more than `2^40` choices per token, and the checker has no
  such check. The CSV parser of the parameters is not bridged, and neither is
  the comparison of rows with the matrix.
- **Evidence.** [GuardWitness.lean](GuardWitness.lean) derives the matrix of the
  CI collective below and both matrices of the committed certificate
  `collective_operations_a2a_seeded_roce_executor_accept`.
  `./proofs/mutate-bridges.sh seeded` drops the shift past a chosen interval.

## Checks

[CI](../../check.sh) lowers [a fresh Zipf(1) all-to-all](../../../tests/fixtures/seeded_witness.toml)
with three choices among eight experts on four ranks and runs Scalar to
completion. [The Rust test](../../../tests/seeded_witness.rs) sends the
image's matrix, receipts and all nine stages to
[CheckSeeded](../../CheckSeeded.lean). That check requires them to equal
the [instance](Witness.lean) for which `SeededWitness.applies` runs the
shipped admission, both projections and the walker. It uses a concrete
reservation model in which every reservation succeeds. Run
`./proofs/mutate-seeded.sh` separately for the mutation tests. See
the [manifest](group.toml) for the named results. The [audit](../../Audit.lean.in)
prints each result's axioms.
