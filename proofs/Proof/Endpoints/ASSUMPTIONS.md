# Endpoint proof assumptions

These claims quantify over all admitted inputs, however produced. They
use the Lean kernel with `propext`, `Classical.choice` and `Quot.sound`,
Charon and Aeneas with their Rust library models, rustc, and the cited
specifications. These results do not use the bignum arithmetic models. The
[audit](../../Audit.lean.in) prints the axioms of each theorem in the
[manifest](group.toml).

## Distinct-source shuffle

[The sampler theorem](Sample.lean) covers both modes and their two
refusals. [Uniform grid admission](Grid.lean) checks the product and
requires space for a switch link in the u32 port domain.

- **Inputs.** A slice of unique topology host IDs, sampling mode, count
  and generator state. Host identities and indices are unsigned Rust
  `usize` values. The caller supplies the mode. The theorem covers both
  values. The grid theorem has no bound hypothesis on either factor.
- **Library contracts.** A successful shuffle returns a permutation.
  A pair draw returns two distinct indices below the population size.
  The hypotheses of `sample_refines` require each operation only on its
  reachable branch. The proof checks the actual succession of states.
  It assumes successful storage for the slice copy and output vector.
  Allocation failure and process resource exhaustion are outside this model.
- **Outside the claim.** Parsing, workload generation, the rand 0.10.5
  implementation of `Draws`, seed expansion and distributional properties.
  Neither host uniqueness nor the topology's mode choice follows from rand.
  The compiler refuses duplicate IDs before assembly. The public sampler
  alone accepts a host list with repeated IDs.
- **Evidence.** [CI](../../../tests/endpoint_witness.rs) runs Scalar on
  [the CUBIC case](../../../configs/benchmarks/tcp/fattree_k4_tcp_cubic_f16_smoke.toml).
  Its complete member list reveals the whole permutation. The
  [checker](../../CheckEndpoints.lean) compares all 16 source, target,
  host and switch entries with [the kernel witness](Witness.lean).
  `EndpointWitness.applies` instantiates the sampler with that draw.
  Run `./proofs/mutate-endpoints.sh sampler` for the upper bound and stride
  mutations. The script regenerates the Rust translation before checking
  that the corresponding proof fails.

## Flow sets

[FlowProof.flow_sets_refine](Canonical.lean) composes the extracted rank
rewrite and assembly. Its success case relates every emitted `FlowInput`
to a [specified row](AssemblySpec.lean), including its endpoints, key,
traffic, priority and empty stage fields. `published_id` preserves each
position under any appended stage suffix.

- **Admission.** [Admitted](FlowInput.lean) requires unique host IDs and
  an ID column equal to the projection of the attachment list. The
  [constructor](../../../src/topos/build.rs) copies that column and
  [prepare](../../../src/scenario/compile.rs) checks uniqueness.
  [Decoding](Key.lean) requires every RoCE reference in the explicit,
  set and collective declarations to address the recorded table.
  A fixed-route manifest can represent neither TCP SACK, Swift PLB, NSCC
  nor Falcon. Decoding into that manifest therefore requires all four off for
  each referenced declaration. The table may have duplicates and the declarations may be unordered.
  The separate [intern theorem](RankTable.lean) needs room for one more
  element only when adding a new key.
- **Types.** Rust slices, vectors, enum tags, booleans and unsigned
  machine words use Aeneas models. Positions and host IDs use `usize`,
  declaration counts and published ordinals use `u64`, priorities use
  `u8`. The [order](OrderSpec.lean) compares exact unsigned field values
  using LeanGuard’s traffic words on its domain. TCP modes sort in Reno,
  CUBIC, DCTCP order, with SACK off before on for each algorithm.
  Transport dynamics are outside this comparison.
- **Keys beyond the manifest.** [Table sorting](TableModel.lean) covers
  every TCP flag. [RoCE order and equality](KeyRoce.lean) compare all 15
  Swift fields, then PLB presence, then the three values inside a present
  box in declaration order. The optional value uses the logical
  discriminant in [Types](Types.lean) and Aeneas's box erasure.
  [Table construction](RankTable.lean) clones these values. Rank order
  compares the full keys. [Rewriting](RankRewrite.lean) requires only
  in-bounds slots, including in declarations with SACK or PLB enabled.
- **Library contracts.** [Tables](FlowTables.lean) sorts permutations
  using the extracted comparators and sorts host IDs numerically. Its
  membership search is exact on strictly increasing IDs. A reservation
  preserves contents and either fails or provides room within `usize`.
  [Rank operations](RankTable.lean) sort by the native comparison, retain
  a subsequence covering all sorted keys without adjacent equals, and
  find an equal key on present-key lookup. [Grid sorting](StructuralTypes.lean)
  ranks attachments by switch then host and permutes their positions into
  increasing host order. [DrawContract](Policy.lean) requires the sampler
  contracts above for every state, every shuffle input and every pair
  population of at least two. The proof follows each returned state.
- **Errors and limits.** The [verdict](Assembly.lean) covers the first
  missing explicit endpoint pair, the host-count guard and the completed
  [stream prefix](FlowStream.lean) before a count or policy refusal.
  Resource errors require a failed reservation of the indicated kind.
  The theorem does not identify its exact size or model allocator
  exhaustion in infallible operations. The caller chooses the topology
  mode and constructs the initial generator. Configuration parsing, the
  concrete library implementations, stage construction, routing and
  final descriptor emission are outside this row.
- **Evidence.** The same Scalar run supplies one full-population set.
  The Rust test checks the declaration count, complete traffic key, IDs,
  ordinals and descriptor endpoints. [FlowWitness.applies](FlowWitness.lean)
  instantiates the composed result with those attachments and that set,
  the observed permutation and proved models of [tables](TableModel.lean),
  [ranks](RankModel.lean) and [grid sorting](GridModel.lean). It proves
  successful assembly of exactly the 16 captured members.
  `./proofs/mutate-endpoints.sh assembly` changes the structural offset,
  duplicate counter and member direction one at a time.

## LeanGuard checker bridge

[GuardSample.lean](GuardSample.lean) and [Guard.lean](Guard.lean) bridge
LeanGuard's flow-set checker in `lean/LeanGuard/Days/EcmpEventLog.lean`
(`sampleCanonicalFlowPairs`, `structuralFlowPairs`, `checkFlowSetRuns`,
`checkFlowSets`) against `EndpointSpec`, `GridSpec`, and `FlowSpec`.

- **Domain of agreement.** Manifests whose configured host IDs are unique
  (`(m.hosts.map (·.hostId)).Nodup`, enforced by `verifyFabric`) and fit in
  `u32` (`m.hosts.length < 2^32`). Within this domain:
  - `sample_distinct_iff`, `sample_independent_iff`, and `sample_refusal_iff`
    prove bidirectional agreement between `sampleCanonicalFlowPairs` and
    `EndpointSpec.{Distinct,Samples,Batch,refusal}` under LeanGuard's concrete
    `Xoshiro256` shuffle (`guardShuffleRel`) and Floyd pair draw (`guardDraw`).
  - `structural_iff` and `structural_refused_iff` prove bidirectional agreement
    between `structuralFlowPairs` and `GridSpec.{Structural,Refused}` on every
    nonempty unique host attachment list.
  - `checkFlowSets_iff` proves bidirectional agreement between
    `checkFlowSets m = .ok ()` and canonical section ordering, empty random set
    replay, sorted positive-count `SetKey` runs, `FlowSpec.Stream`, and
    `RepresentsFlowDecl`. `checkFlowSets_implies_assembly` and
    `assembly_passes_checkFlowSets` lift this directly to `FlowSpec.Assembly`.
- **Recorded remainder.** `checkFlowSets` verifies canonical section placement
  (`explicit ≤ set_member ≤ stage`) but does not check explicit flow key order
  or explicit duplicate ordinals; manifests also omit count-0 structural flow
  sets, so empty structural grid refusals are outside `checkFlowSets`.
- **Evidence.** [GuardWitness.lean](GuardWitness.lean) proves both real CI
  traces inside the kernel: the live `fattree_k4_tcp_cubic_f16_smoke.toml`
  random shuffle (`seed = 2404`, `cubic_sample_matches`, `cubic_guard_pass`,
  `cubic_replayed`, `cubic_perturbed_rejected`) and the committed CI fixture
  `lean/fixtures/days/protocols/ecmp_fattree_tcp_loss_k4_compiled_executor_accept.manifest.csv`
  (`seed = 51001`, `SwitchOffsetHalf`, `structural_spec_holds`,
  `structural_pairs_ok`, `structural_guard_pass`, `structural_replayed`,
  `structural_perturbed_rejected`). Run `./proofs/mutate-bridges.sh endpoints`
  to verify that mutating LeanGuard's random stride or structural shift breaks
  the bridge theorems.

## Known limits

There are zero known counterexamples within these two theorem domains.
One excluded input class is repeated host IDs at the public sampler API.
It can return equal identities at different indices. Neither theorem
derives a topology's mode choice or a particular seed's permutation.
The live comparison checks one run. Dispatch, CPU worker communication
and device execution are separate from both proofs.
