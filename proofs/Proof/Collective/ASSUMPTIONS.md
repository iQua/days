# Collective stage assumptions

The five original schedules satisfy `Algorithm.standard`.
[Double-tree](../Trees/ASSUMPTIONS.md), [recursive
exchanges](../Recursive/ASSUMPTIONS.md), [hierarchical
AllReduce](../Hierarchy/ASSUMPTIONS.md), [ring
broadcast](../Broadcast/ASSUMPTIONS.md) and [single-domain
NVLS](../Nvls/ASSUMPTIONS.md) have separate schedule proofs.
They share the [source-only checks](Sources.lean), `GroupsOk`, the entry
walk, key ordering and join storage. `CollOk.tree`, `CollOk.recursive`,
`CollOk.hierarchy`, `CollOk.broadcast` and `CollOk.nvls` supply completion
theorems to the mixed entry walk. A broadcast starts only at its root.
`Group.entryHosts` restricts its external waits to that host. The full
rank list remains available to a successor, including a rank with
only a final inbound delivery.
The common square bound remains a platform constraint.

[The specification](Spec.lean) defines, from MPI's collective operations, the
ring algorithms of Thakur et al. and Patarasuk and Yuan, and SimAI's
`MockNcclGroup`, which point-to-point stages one collective has: ring blocks
forwarded step by step on every channel, an all-to-all's nonempty ordered
pairs, a send/recv's one message, each stage's offset and size under
`EqualRemainderLast` or `UniformFloor`, and what each stage waits for inside
its collective. It lists Days' differences from those sources. [The admission
specification](AdmissionSpec.lean) states the documented rules a declaration must meet and
the collective an admitted declaration denotes, and [the descriptor
specification](DescriptorSpec.lean) the identity, nodes, priority and feedback class of every
flow's descriptor. [The dependency specification](DependencySpec.lean) states, after Chakra's
data dependencies and ASTRA-sim's dependency-free issue, the rules a group's `after` list must
meet, that the `after` edges form no cycle, and what a stage at a host waits for from the
groups it follows (`Waits`: each listed group's work at its rank there, a collective's final
sends and last messages to the rank with their bytes, and an all-to-all rank that sends
nothing taking its own entry waits). `EntryWaits` states these waits for a
host and parent list, independently of the dependent's name.

## What the proof covers

The shipped code is [`compile/stages.rs`](../../../src/scenario/compile/stages.rs),
[`compile/admission.rs`](../../../src/scenario/compile/admission.rs),
[`compile/descriptors.rs`](../../../src/scenario/compile/descriptors.rs),
[`compile/groups.rs`](../../../src/scenario/compile/groups.rs) and
[`compile/entries.rs`](../../../src/scenario/compile/entries.rs), extracted with the
Endpoints roots.

- [Rings](Ring.lean): `owner_closed` shows that the spec's forwarding
  recursion is the owner offset lowering computes, two in an all-reduce's
  all-gather and one otherwise, on any ring that orders the ranks.
- [Data](Data.lean): what the ring's messages carry, with symbolic inputs
  (which ranks' inputs each byte has been reduced from). `all_reduce`: every
  rank ends with the reduction of all inputs. `reduce_scatter`: every rank
  ends with the next rank's block, reduced over all inputs, and no part of
  another block. `all_gather`: every rank ends with every rank's block.
  `reduced_once`: a reduce-scatter step never adds an input twice. The
  results hold for every channel order and both block rules.
  `equal_covers`: under `EqualRemainderLast` they hold for every byte.
  `uniform_covers`, `unsent` and `never_sent`: SimAI's `UniformFloor` sends
  only the first `n·c·⌊⌊S/n⌋/c⌋` bytes, so up to `n·c − 1` bytes at the end
  of the total keep each rank's own input. `forwards`: a stage sends the
  slice that the message it waits for delivered. The steps of the data
  model run in order on one channel. This is the order that `forwards` and
  the stage waits give. `ring_lowers` shows that the compiler makes these
  stages. The reduction operator is taken to be associative and
  commutative, as MPI requires. The data themselves are not simulated.
- [Chunks](Chunk.lean) and [stages](Stage.lean): `previous_spec`,
  `next_spec`, `owner_spec`, `chunk_bounds_spec` and `ring_chunk_spec` cover
  the ring neighbours, the owner and both chunk policies, including the
  last block's remainder and the channel slices.
- [Expansion](Expand.lean): `expand_refines` covers `expand` for every key
  whose layout agrees with the spec. One rank or zero bytes appends nothing.
  A ring appends every stage by phase, channel, rank and step; an
  all-to-all reads each rank's entry and appends its nonempty pairs through
  the C1 walker; a send/recv appends its one message. Each appended flow
  encodes its spec stage (`Encodes`): key, source and target hosts,
  priority, traffic with the chunk as its byte count, collective ID,
  algorithm, group size, declared total, position, chunk and channel
  policies, offset, bytes and predecessors. A later ring step waits for its
  own previous step and the previous rank's, whose message carries the same
  block; the first step of an all-reduce's all-gather waits for the last
  reduce-scatter step. Roots wait for the entry of their rank. The first
  refused entry stops the expansion with its error (`Runs`, `PairRuns`).
- [Layout](Layout.lean): `of_ring`, `of_uniform`, `of_seeded` and
  `of_send_recv` cover `CollectiveLayout::of`: explicit channels become their
  rings and each rank's position on them, a uniform all-to-all gets `⌊S/n⌋`
  off the diagonal, a seeded one the boundary's matrix or the seeded
  refusal. Each layout agrees with the spec (`Agrees`).
- [Lowering](Lowering.lean): `ring_lowers`, `uniform_lowers`, `seeded_lowers`
  and `send_recv_lowers` compose the three for every key that admission
  accepts (`Admitted`): `of` returns an agreeing layout, the count is the
  spec's stage count and `expand` appends exactly the spec's stages.
- [Admission](Admission.lean): `admission_refines` composes `endpoints`,
  `key`, `shape` and `participants`, as `collective_key`, `shape_collective`
  and `canonical_flows` call them, for every declaration they accept: it is
  admissible by the documented rules (`Declaration.Admissible`: byte
  termination, rank counts, nonempty lists, distinct configured hosts,
  ring-next sinks, both lists or neither, channels that order the declared
  sources, several channels only under `UniformFloor`, the chunk names each
  algorithm takes, seeded sizes only on an all-to-all and admitted by the
  Seeded row's rules, a byte per rank and per message). The final key's
  ranks are the declared sources or every configured host, its sinks the
  ring-next hosts of a ring without channels, and its spec collective, for
  any pair sizes, the one the declaration denotes: its channels are the
  declared host orders as rank orders and its chunk policy the declared or
  default one. Within the documented limits the key is `Admitted`, which
  discharges the lowering theorems' admission premise. The per-step
  lemmas (`endpoints_inv`, `key_inv`, `shape_inv`, `participants_inv` and
  the loops below them) state what each step establishes.
- [The converse](AdmissionComplete.lean): `admission_complete` shows that
  `endpoints`, `key`, `shape` and `participants` accept every declaration
  that meets the documented rules, so together with `admission_refines`
  admission accepts exactly the admissible declarations. Which refusal a
  refused declaration gets, and in which order the checks run, is tested,
  not proved.
- [Descriptors](Descriptor.lean): `descriptors_refines` shows that
  `descriptors` gives flow `i` of the canonical table identity `i`, its two
  hosts' nodes, its priority and the spec's feedback class
  (a queue pair's ACK and NACK class, otherwise its priority; the
  priority for a flow that does not cross the fabric), and no route.
  It also proves that `descriptors` sets the receiver's CE echo flag
  exactly for routed flows whose traffic selects [DCTCP](../Tcp/Dctcp.lean).
  `set_route_spec` shows that `set_route`, through which ShortestPath and
  both ECMP policies write every route (`routes::Routed::set`), changes only
  one flow's route and feedback route.
- [Count](Count.lean): `count_refines` shows that `collective_stage_count`,
  which reserves the stage table, is the number of stages `expand` appends
  whenever it fits in `u64`. `steps_refines` and `uniform_floor_refines`
  cover the AICB producer's ring step count and SimAI message size.
- [The after rules](Groups.lean) and [their resolution](Resolution.lean):
  `dependent_spec` shows that `dependent` accepts an `after` list exactly
  when it meets the rules (`Rules`): each name known and listed once, a
  listed collective with stages, each listed group on a host where the
  dependent starts, each such host running a listed group, and a collective
  with dependencies after a compute group. `check_spec` adds where a
  dependent starts (a send/recv at its first host, every other group at all
  of its hosts), and `rules_iff_follows` equates the rules with the
  specification's `Follows` for ordinary groups.
  With CTS, `GroupRules true` checks the supplied start list. Each
  predecessor must meet a start, but some starts may have no parent.
  [Receiver entry](Rendezvous.lean) proves that a single compute group is
  accepted exactly when it meets a start and proves the waits for each
  rank. A rail broadcast supplies the root and all ranks that receive
  a routed stripe. Computing that list from the channel permutations
  and rail locality is a caller contract. Other groups use every host.
  [Positions](Position.lean) proves the four seed fields encode both
  message and physical keys injectively. `same_spec` uses this for
  duplicate removal. [Task identity](TaskIdentity.lean) proves that the
  ordinal lookup returns no tag for a plain collective, zeros for the
  connection and chunk of a local message, and the key's indices for
  grants and data. The slot count survives narrowing for all admitted
  widths. `record_spec` carries the tag through record construction.
- [The cycle check](Acyclic.lean): `acyclic_spec` shows that `acyclic`'s
  depth-first walk returns `Ok` exactly when the `after` graph has no cycle,
  and otherwise names a group on one; `acyclic_names` restates it over names.
- [Rank tables](Ranks.lean): `after_ranks_spec` and `rank_at_spec` show that
  `ranks` and `rank_at` give, for each listed group that runs at a host, the
  group's rank there, and none where it does not run.
- [The walk](Follow.lean) computes the list model `mFollow`, or refuses
  when the inbound sum overflows `u64`. It collects a compute group's stage
  at the rank, a ring's final sends and previous ranks' final chunks on each
  channel, a send/recv's message, and an all-to-all's sends and receipts.
  A rank that sends nothing in an all-to-all inherits its own entry waits.
  `follow_spec` starts from the dependent's parent list. Only recursive
  calls (`follow_all`) need the current group in the named plan.
  [`model_waits`](Waits.lean) proves `EntryWaits`, including uniqueness
  of each key (`top_nodup`) and the exact byte sum.
- [`entry_spec`](Entry.lean) combines the walk and model proofs for every
  dependent with distinct hosts and unique, known parents with stages.
  The depth bound
  comes from the listed parents. `roots_entries` discharges the lowering
  theorems' entry premise (`hE`) for named and unnamed collectives, and
  `ring_lowers_rooted` instantiates `ring_lowers` with it.
  `set_member_entries` shows directly that a key with no `after`, as
  supplied for every set member, gives two empty predecessor lists and
  zero bytes for every rank. `compute_spec` covers one timer stage per
  rank in rank order, each after its entry, or refusal at the first
  overflowing entry.

- [Group resolution](Plan.lean): `index_spec` shows that `plan::index`
  accepts exactly when the named groups' names are distinct, `check_all_spec`
  that `plan::check_all` accepts exactly when every group's `after` list meets
  its own rules (including the per-group CTS flag) and reports whether a
  named group lists another. For plans without CTS, `resolution_admissible`
  shows that the shipped resolution (`index`, `check_all`,
  then `acyclic` when a named group lists another) accepts exactly when the
  named groups form an admissible plan (`DependencySpec.Admissible`) and every
  unnamed group's list meets the rules against it. An unnamed collective
  can list parents but cannot be listed, so the cycle check has no node
  for it. `entry_admissible` uses these same `Follows` facts directly,
  with `GroupsOk` for just the named plan. Both calls of
  `resolve_stage_groups`, before and after the single-server fold, use
  this resolution.
- [The fold](Fold.lean): `fold_spec` shows that `plan::fold` keeps the
  collectives without a fold delay in order and turns each folded ring, in
  order, into a compute group with its name (or the internal one), its hosts
  in rank order, its delay and its `after` list (`FlowSpec.fold`).
- [Identities and tables](Identities.lean): `expand_spec` shows that
  `identities::expand` expands collective `j` of the key-ordered
  declarations with identity `j` (stage-free ones included) and the next
  duplicate ordinal of its key, then compute group `j` with identity `j`, and
  that the image's seeded and stream tables are `FlowSpec.seededTable` and
  `FlowSpec.streamTable` over the groups whose expansion appended stages.
  The expansions themselves are `expand_refines`, `roots_entries` and
  `compute_spec` above.
- [The flow order and joins](Joins.lean): `unordered_spec` shows that
  `identities::unordered` finds no flow out of order exactly when the keys
  strictly increase (`FlowSpec.Canonical`, so flow `i` has identity `i`);
  `resolve_spec` that `identities::resolve` stores a stage's predecessors of
  one kind as `FlowSpec.Stored` (nothing, the one distinct flow, or the
  distinct flows ascending as one run of the join table), refusing only a
  table or join past `u32::MAX`; and `record_spec` that `identities::record`
  copies the stage's identity fields into the image record and resolves its
  local, then its inbound predecessors.

- [The partition check](Partition.lean), against [its specification](PartitionSpec.lean):
  `observe_spec` shows that `validate::partitions::observe` accepts a validated stage exactly
  when its metadata is its collective's and, on one ring under `EqualRemainderLast`, its
  owner's chunk has no other bounds yet, and then records it as the aggregate gathers it
  (`record`); `kept_record` shows that recording keeps every owner below `n`, each owner's
  bounds the same and owners only on one ring. `owner_spec` gives the owner's closed form, and
  `ownerOf_eq_owner` equates it with the specification's forwarding recursion
  (`CollectiveSpec.owner`, through C5a's `owner_closed`). `judge_spec` shows that
  `validate::partitions::judge` accepts a collective's aggregate exactly when it is
  `PartitionSpec.Partition`: an all-to-all's one channel and pair count (all `n (n − 1)` pairs
  at `⌊S/n⌋` when uniform), a send/recv's one message of `S`, a `UniformFloor` ring's channels
  `0 … c − 1` with `phases · n (n − 1)` messages of `⌊⌊S/n⌋/c⌋` each, and one ring's owners
  `0 … n − 1`, each forwarded `phases (n − 1)` times with its `EqualRemainderLast` bounds.

## Boundary contracts, premises and limits

- `Entries` is the lowering theorems' boundary to the entry waits (`hE`);
  `roots_entries` proves it for the shipped `Entries` impl.
- `Groups` is the entry waits' boundary to the resolved plan (`GroupsOk`):
  `names` returns a group's `after` names, `group` its kind and ordinal,
  `hosts` its hosts, `lists` membership, `sorted` and `search` sort a rank
  table and find a host in it (`slice::sort_unstable`,
  `binary_search_by_key`), and `collective` an ordinal's admitted key and
  agreeing layout. `Lookup` and `Graph` are the after rules' and cycle
  check's boundaries (`LookupOk`, `GraphOk`), answered from the same table.
- `PlanOk` lists the plan facts the walk uses: unique group names, every
  listed name known, every listed collective with at least two ranks, distinct hosts
  per group, at most `2^31` hosts per group, and a depth that decreases
  along `after`. `planOk_of_admissible` derives it from the specification's
  `Admissible` plans and the two host facts (admission refuses repeated
  hosts in a collective, and `validate_compute` in a compute group), and
  `entry_admissible` states `entry_spec` for them. Per group,
  `check_spec` with `rules_iff_follows` shows that the shipped check
  accepts exactly the lists that meet the rules, and `acyclic_spec` with
  `acyclic_names` that the walk accepts exactly the plans with a
  decreasing depth. That `resolve_stage_groups` runs them on every group of
  a table with unique names is the glue below.
- The local and inbound list lengths each satisfy
  `length + 2^31 < usize::MAX`. Each step needs room for at most one
  key per rank or channel in each list, and the intermediate lists are
  prefixes of the final ones. The fixture proves the bound for both
  word sizes. The direct no-`after` result needs no list space.
- `Matrices` is the boundary to the seeded matrix. The compiler's glue calls
  the executor's `SeededAllToAll::bytes`, whose `bytes_in` the Seeded row
  proves, once for each routing, and transposes and scales the copies for the
  collectives that share it. This glue is outside both extractions; a test
  compares it with `bytes` for each collective. `seeded_lowers`
  also assumes the returned matrix has `n²` entries, as every matrix from
  `bytes` does.
- `Admitted` lists what admission establishes for a key, and `Ready` the
  premises of `expand_refines` that follow from it (`ready_of`).
  `admission_refines` proves `Admitted` for every key admission accepts
  (byte termination, one source per rank, channels that order the ranks,
  channels only on rings, a byte per message, two ranks for a send/recv),
  given the documented limits below.
- The table has room for every appended flow (`hcap`): `canonical_flows`
  reserves the exact count first and refuses a table that does not fit.
- Rust `u32`, `u64`, `usize`, vectors, slices, casts and checked arithmetic
  use the Aeneas models, with the [common trusted base](../../THREAT_MODEL.md).
- `Tools` is admission's library boundary. Its contracts (`ToolsOk`) hold
  whenever a call returns: `sorted` returns a permutation of its input
  (`slice::sort_unstable`); `seeded` accepts only what the Seeded row's
  `SeededSpec.admission` accepts (the wrapper calls
  `SeededAllToAll::admission`, which `admission_refines` in the Seeded row
  proves equal to the spec, and renames its three refusals); `host_count`,
  `hosts`, `is_host` and `distinct` answer for the configured hosts `H`,
  ascending and distinct (a `BTreeSet`). Shaping uses an instance without
  hosts; it reads only `sorted` and `seeded`. The converse uses the
  answering form (`ToolsAnswer`): every call returns, `sorted` returns the
  ascending permutation, and `seeded` accepts every table the Seeded row's
  admission accepts.
- `Nodes` is the descriptors' boundary: `host` returns the host's image
  node (`StableIds::node`) for each flow's source and target, the only
  hosts it is asked for; the shipped map is defined at every attached host. Every RoCE ordinal a flow names indexes the
  interned keys (`Indexed`), as `roce_keys::intern` establishes.
- Admission's documented limits are the lowering's: at most `2^31` ranks
  (also to read `flow_count as usize`), at most `2^31` channels and `n²`
  within `usize`. They are not checked.

- `Plan` (`PlanAnswers`), `Names` (`NamesOk`, `BTreeMap::insert` answers
  whether a name is new) and the `Lookup` and `Graph` contracts above are
  group resolution's boundaries; `Describes` relates the table to its groups,
  named or not, and `namedOf` gives the specification plan of the named ones.
- `Keys` (`KeysOk`, `vec::IntoIter::next`) and `Fresh` (the internal name,
  `format!`) are the fold's boundaries; its delays are C4's `notify::fold`.
- `Collectives` (`CollectivesOk`: the key-ordered declarations, each key's
  position in the distinct table by binary search, and the stream map) is the
  identities' boundary; `expand_spec` also takes `collectives + computes`
  within `usize`.
- `Order` (`Ord` on `FlowKey`) and `Ids` (`IdsOk`: `binary_search_by` on the
  sorted flow table, `sort_unstable` with `dedup`, `Vec::extend`) are the
  canonical order's and joins' boundaries. `resolve_spec` takes the keys a
  stage names to be lowered flows' keys (`binary_search_by` expects them)
  and a `Many` list to be nonempty, as `entries::insert` builds it.
  The `IdsOk` append law applies when both lengths together fit `usize`.
  `record_spec` passes that bound to each list, using `stored_length` to
  account for deduplication and inline storage of the first one.

- `Tally` (`TallyOk`) and `Summary` (`SumOk`) are the partition check's boundaries over the
  validator's `BTreeMap`s and `BTreeSet`: the record stands for the aggregate of the stages
  recorded so far (`BTreeMap::len` is a distinct count, key order is `0 … c − 1`). `Validated`
  lists what `validate_collective_stage` checks first (`2 ≤ n`, rank below `n`,
  `1 ≤ step < n`); `judge_spec` also takes `n ≤ 2^31`, the documented limit, and
  `observe_spec` a propagation count below `u64`.

## Outside the theorem

- The glue in `compile.rs`: `identities::collective` (the former
  `expand_collective`: the `Stamp` and the skipped rank table), the
  exact reservation and the sort of the stage flows, which
  `identities::unordered` then checks; `emit` copies the records into the
  image. The trait impls (`GroupPlan`, `GroupNames`, `GroupLookup`,
  `GroupGraph`, `Declared`, `CanonicalFlowIds`, `FoldNames`) are one-line
  library calls, checked by reading.
- Around admission: `collective_key`'s first checks (no `first_flow_id`,
  routing, nonempty `graph` or `paths`, a priority in `0..=7`), which only
  refuse; `validate_traffic`, the traffic rows' validation, which runs
  between `endpoints` and `key`; each refusal's wording; refusal order is
  tested, not proved.
- The pre-fold capture (`folded`, witness builds only).
- The traversal in `validate_collective_partitions` reads the canonical
  host stage tables in generator order. The validator has already
  checked their lengths, ownership and the unique position of every
  collective stage. It can skip this traversal only when both the
  position map and the seeded table are empty. Stream checks still
  run. The traversal takes metadata from the first stage of each
  collective. It checks the seeded table and individual messages.
  The identity corpus tests that `CollectiveSpec.stages` satisfies
  `Partition` for lowered images. The executor's per-stage validators
  belong to the role proofs (decision 1013).
- `simai_ring_channels` builds the AICB producer's rings. Admission checks
  every channel independently, so the theorems hold for any producer
  (decision 1044); it stays with workload generation.

## Checks

[CI](../../check.sh) lowers [a fresh six-host star](../../../tests/fixtures/collective_witness.toml)
with a two-channel `UniformFloor` all-reduce after a compute group, an
`EqualRemainderLast` reduce-scatter in sinks order, a uniform all-to-all, a
send/recv, a one-rank single-channel all-gather and a set of two all-gathers,
and runs Scalar to completion. [The Rust test](../../../tests/collective_witness.rs)
sends every collective's declaration and all 85 lowered stages, with their
positions, targets, chunks and in-collective predecessors, to
[CheckCollective](../../CheckCollective.lean). The kernel instance
[`applies`](Witness.lean) proves that each declaration satisfies the spec's
admission within the limits and that its stages are the spec's
(`stages_match`), and that the compiler key each declaration describes is
`Admitted`, so the lowering theorems apply to it (`lowers`;
`ring_instance`, `uniform_instance` and `send_recv_instance` invoke them).
The keys are rebuilt from `groups.csv` with the ranks as sources and a
placeholder traffic key; host identities and traffic fields enter neither
admission nor the stage structure. The capture also holds the fixture's
seven declarations as written (five `[[collective]]` tables and two set
members) and all 89 descriptors: `declarations_match` proves that each
declaration is admissible over the six hosts and denotes a captured
group's collective, and `descriptors_match` that every descriptor is the
spec's for its flow. No seeded or RoCE collective is in the
witness; the identity corpus covers them.

CI also lowers [the dependency fixture](../../../tests/fixtures/dependency_witness.toml)
and runs Scalar to completion. Two seeded all-to-alls follow a ring and a
compute group. Rank 1 sends nothing in `d1` and sends twice in `d2`.
The compute join `expert` names both and the ring directly. The fixture
also has a reordered all-gather and a send/recv followed by a compute group.
[The Rust test](../../../tests/dependency_witness.rs) sends the 12 groups
(names, hosts, `after` lists, algorithms, sizes, channels and the seeded pair
sizes) and the entry waits of all 39 root and compute stages, resolved through
the join table, to [CheckDependency](../../CheckDependency.lean). It checks
the ordered capture for equality with [the kernel instance](DependencyWitness.lean).

- `applies` proves admission and supplies [a concrete table](DependencyTable.lean)
  meeting `GroupsOk`. Ordinals are positions within each kind. The table
  sorts by host and searches for the first match. `tables_ok` proves the
  permutation and lookup properties on arbitrary rank tables. The Rust
  library calls remain boundary assumptions.
- Each collective key and layout meets `CollOk`, including the actual
  host order, parent list and pair bytes. `seeded_matrices` checks the
  two fixture matrix parameters against Seeded admission and regenerates
  both captured matrices from the specification.
- `waits_of` proves each captured list's local and inbound membership,
  uniqueness and byte sum. `entry_applies` instantiates `entry_admissible`.
  `compiled_entry` discharges the remaining rank, list-space and byte
  bounds for every row. The extracted rank builder and entry call succeed
  with the captured keys up to join ordering and exactly the captured byte
  total. None of these fixture results assumes `GroupsOk`.

CI does not evaluate `FlowSpec`, `WorkloadSpec` or `PartitionSpec` on
captured data. Lean checks their theorems, and the identity corpus exercises
the compiler and validator. Run `./proofs/mutate-collective.sh` and
`./proofs/mutate-partition.sh` separately to test proof sensitivity.

## LeanGuard checker bridge

[Guard.lean](Guard.lean) and [GuardReplay.lean](GuardReplay.lean) bridge
LeanGuard's two collective checkers against `CollectiveSpec` for the standard
algorithms: AllGather, ReduceScatter, all-reduce, all-to-all and send/recv.

- **Declaration reader** (`CollectiveWitness.lean`). For a declaration that
  `Reads` as an admitted collective, `ring_stage` states that the target, block
  and predecessors which the reader computes for a ring stage are the fields of
  `ringStage`. It covers implicit and explicit rings and both chunk policies.
  `ring_derive` in [GuardDerive.lean](GuardDerive.lean) covers the loops around
  it: `ringStages` returns exactly `CollectiveSpec.ringStages`, in that order,
  or the first failure of the predecessor lookup.
- **Log checker** (`CollectiveEventLog.lean`). A `Standard` row is on one ring
  in rank order, a uniform all-to-all or a send/recv. `transport_matches` states
  that such a row passes `checkTransportRow` exactly when its position is legal,
  it `Matches` the specification's stage there and the shared transport checks
  pass. `stage_mem` places that stage in `stages`. `replay_matches` lifts this
  to every accepted trace, and `activation_count` equates the release count of a
  gated ring with the number of stages.
- **Recorded remainder.** `policy_iff` lists the two other row shapes that the
  log checker admits. On explicit channels `checkCoverage` derives the block
  size from the log and `checkChannelRings` reads the ring order off it. On
  seeded pairs the bytes come from the reconstructed matrix. Neither comparison
  is restated. The [Seeded row](../Seeded/ASSUMPTIONS.md) proves that this matrix
  is the specification's.
  `Reads` takes each channel's inverse as given, because `parseGroups` builds it
  in its permutation check. The reader's all-to-all and send/recv arms, its
  external dependency lookup and its NVLink delays are not restated. A row names its external predecessors,
  and only their shape and byte count are related to `Waits.entry` here.
- **Other algorithms.** The recursive, hierarchical, broadcast and double-tree
  rows have their own bridges, including `derive` and `replay_iff`.
- **Evidence.** [GuardWitness.lean](GuardWitness.lean) runs the reader's ring
  geometry on every captured ring of the [kernel instance](Witness.lean) and
  obtains the lowered stages. It also takes one released row of each shape from
  the committed CI certificates, shows that the checker accepts and matches it,
  and refuses the row after moving its block by one byte.
  `./proofs/mutate-bridges.sh collectives` changes the all-reduce owner offset,
  the reader's predecessor and the log checker's `UniformFloor` block offset.
