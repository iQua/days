# Double-tree AllReduce

[The executable specification](Spec.lean) gives sources, versions, units,
ordering, admission and the differences from MPI and NCCL. A contribution
is a rank. The result describes the traffic needed for a commutative
reduction and the data available at each rank. It says nothing about
floating-point arithmetic or the time a GPU spends computing.

## What the theorems establish

- [Laws](Laws.lean) proves the binary parent law, complementary numbering,
  a unique root, strictly decreasing depth toward it, coverage by disjoint
  child subtrees and at most three children. The reduction incorporates
  every rank once. Each broadcast carries the full result, and every rank
  sees that result. The order on edges excludes cycles. The last stripe
  carries the remainder. The stripes partition the input and the two phases
  transfer exactly `2 (n − 1) S` bytes in `2 (n − 1) c` messages.
- [Declaration](Declaration.lean), [Admission](Admission.lean),
  [Heads](Heads.lean) and [Pair](Pair.lean) prove the endpoint rules, exact
  dimension guard, canonical node boundaries and indexed construction.
  In particular, a split server, an absent host and an invalid head slice
  are rejected. The dimension bound protects both half-array indices, the
  cyclic step and the total count. The two physical slots at each rank
  have the specified parents and ordered, sentinel-padded children.
- [The bridge](Bridge.lean) relates the executor's vector to the compiler
  borrow field by field. [Expansion](Expand.lean) and [gates](Gates.lean)
  prove reservation, ordered stage emission, offsets, lengths, endpoints,
  release predecessors and checked additions. [Completion](Completion.lean)
  supplies the cross-group exit to the shared entry walk. A following group
  takes every local send and every incoming result at its host. A relay
  waits for its own parent's broadcast. Entry waits are applied to upward
  sends and root fan-out.
- [Conformance](Conformance.lean) composes the dependency plan, the actual
  rank lookup and the call to `identities::collective`. The dependent may
  be named or anonymous. Group ordinal, duplicate ordinal and collective ID
  are parameters. The proof distinguishes the first wait whose byte total
  exceeds a word from a successful append in schedule order. Canonical
  identity order is a separate step. The cyclic step distinguishes siblings.
  [Records](Records.lean) uses `identities::record` and the shared join
  resolver to give the stage fields, zero progress and the two ordered
  predecessor sets for each flow, including an arbitrary preceding table.
- [Import](Import.lean) and [validation](Validation.lean) use the channel
  summary, rank table and channel-zero local mask. The accepted positions
  are a permutation of the required edges. Each indexed decision checks
  the direction, destination, locality, stripe, exact internal receipts and
  external completion class. The exit test uses distinct validated IDs
  and exact cardinality. [Storage](Storage.lean) proves the cursor check
  for both runs and recovers the same edge and join condition from the
  stored fields. These checks depend on the immutable part of a restart,
  so they apply at a cut as well as at time zero.
- [Release](Release.lean) proves the executor's
  `StageDependencies::prerequisites_complete` for every consistent cut
  and bounded progress update. [Activation](Activation.lean) uses the
  same stored words and keys after any later append. Readiness holds
  exactly when all the named sends have completed and every individual
  inbound frontier covers its flow. The last required event fixes the
  earliest ready prefix. A missing event keeps the gate closed.
- [Accounting](Accounting.lean) derives the byte total from individual
  flow sizes. The `recheck` theorem combines a successful record with
  the cursor advances, imported edge, join, initial counters and the
  executor's release condition on the original specification keys. It
  applies to every admitted profile, rank map and valid table prefix.
- [Guard](Guard.lean) relates the LeanGuard declaration scan, builder and
  channel decisions to the same independent specification. It proves the
  exact observer order, sorted wait IDs and checked byte demand, including
  entry waits and the remainder in the final stripe. The inputs are decoded
  server labels and the byte total. [Progress](Progress.lean) recovers the
  same node boundaries and group offset from the broadcasts alone. It
  assumes logged edges come from this schedule, every broadcast is present
  with its assigned ID, and the carrier marks the actual local links. The
  declarations imply this last property for the prescribed carrier.
- [GuardWitness](GuardWitness.lean) covers the declaration reader's tree arm.
  `derive` states that `treeStages` returns one stage per edge, rank by rank and
  channel by channel, with the specification's endpoints, stripe, waits and byte
  demand. The first failed lookup or the first join above 64 bits ends it.
- [GuardReplay](GuardReplay.lean) covers each logged row. `partition_iff` and
  `event_iff` say when `checkPartition` and `checkRow` accept a tree row.
  `replay_iff` puts this into the check of a whole log.
- [GuardGroup](GuardGroup.lean) covers the group check inside `checkExchanges`.
  `group_iff` states that `checkTreeGroup` accepts a group exactly when its rows
  are a run (`Runs`) of some double tree of the specification and no earlier
  group used its flows. Its premises are that the declared stage count and sizes
  fit a double tree, that ranks are in range, and that the members are the
  group's distinct indexed rows. `group_sound`, the forward direction, needs
  fewer of them, and `log_trees` derives those from the accepted log.
- [GuardLog](GuardLog.lean) puts the pieces together. `log_trees`: in a log that
  `checkRows` accepts, every tree row belongs to such a run. `log_exits`: if the
  log's rebuilt collectives are all double trees, a stage that waits for any flow
  of a run waits for every send of its rank and every result delivered to it.
- [GuardCapture](GuardCapture.lean) instantiates them on the CI scenario
  `tests/fixtures/tree_witness.toml`. `./proofs/mutate-bridges.sh trees` changes
  the entry waits, the channel bound, the byte demand and the host of a delivery.

LeanGuard remainder: the log carries no server labels, so a run's node heads come
from its notifications and only the declaration reader binds them to servers.
Entry waits are those that `checkEntryPredecessors` accepts, which is not
restated. `log_exits` excludes logs that also contain a recursive, hierarchical,
broadcast or NVLS collective, because the exits recorded for those are not
restated. The CSV parsers, the reader's external dependency lookup and its NVLink
delays, and the event, causality and transport checks in `Global` keep the
checker's own definition.

## Interfaces and bounds

The [common compiler ledger](../Collective/ASSUMPTIONS.md) describes
host and name lookup, comparison, sorting, binary search, set and vector
operations. The following conditions apply to this row.

- Parsing supplies the selected algorithm, byte termination, ordered
  endpoints, transport and channel count. `ToolsOk` and its converse
  describe the configured host inventory. `NodesContract` requires the
  immutable server lookup and a first-occurrence test. The list model
  proves this contract for a set tracking inserts. On a non-rail topology
  distinct participants give the stateless singleton implementation.
  The server map and the standard library set implementation are boundaries.
- `GroupsOk`, `PlanOk` and `Follows` require the named plan, ranks and
  precedence relation to describe the same declarations. Tree metadata
  in the abstract plan consists of the channel count and node heads.
  The common table contracts cover predecessor groups of other kinds.
  Group construction, interning, assignment of streams and selection of
  the algorithm in the TOML adapter remain outside the extracted walk.
- The normalized key, layout, stamp and capacities refer to the same
  operation. The shared interface requires the rank square to fit a
  platform index. The tree never allocates a square. The two adjacency
  arrays, emitted vector, entry scratch and join runs must fit their
  declared bounds. Allocation success is assumed. A prefix plus the
  two unresolved list lengths bounds vector growth even before deduplication.
  `record_fits` gives a sufficient bound of `u32::MAX`. For larger
  prefixes `record_outcome` treats the inline cases separately and
  checks the offset before the sorted, distinct length of each run.
  A local append survives an inbound refusal.
- `IdsOk` describes the sorted table and unique ID lookup. `Covers` binds
  internal and external keys to this domain and bounds the external lists.
  Each non-inline list has members. The proof allows three further internal
  predecessors. Copying the resulting stage to the host and assigning
  transport descriptors are outside this call.
- [Leaves](Leaves.lean) proves the shortcut for two distinct degree-one
  endpoints with a common neighbor. If the graph iterator reports the
  actual neighbors, the proposal is the unique minimum-hop answer and
  the extracted [shortest-path checker](../Shortest/ASSUMPTIONS.md)
  accepts it. The graph library and its iterator remain external.
- The validator's map and set traversal must visit each indexed position
  and its distinct, host-correct predecessors exactly once. `SummaryOk`
  binds the sorted channel counts. `ImportIndex` binds the host and
  notification slices and the checked pair. The generic validation pass
  supplies rank and step bounds, metadata agreement, progress counters,
  directed endpoints and valid, nonoverlapping runs. The tree-specific
  enumeration loops, graph walk over groups and construction of those
  maps are checked in Rust tests. The theorems cover their extracted
  decisions and the mathematical completeness conditions on those inputs.
- A restart contains resolved IDs. It omits the original `after` strings.
  If every trace of an entire dependency is removed consistently, the
  table alone cannot distinguish a different workload. A visible direct
  edge must cover shared hosts, including a passive send/receive endpoint.
  A seeded rank without a send can pass its waits to a successor at
  just that host. [Inheritance](Inheritance.lean) proves the count test
  for possible intermediates. The inputs are the sparse group count,
  the number sending here, and whether the source itself is a passive
  seeded rank. A visible wait at even one host with no possible
  intermediate forces a direct dependency across all shared hosts.
  A fully populated matrix cannot hide such a dependency. When every
  observation admits an intermediate the original intent is ambiguous.
  An all-local matrix can pass waits without creating any stage.
  The compiler keeps its parameters in the image's sorted matrix table.
  Entries that have no stage are declaration evidence, with no group size
  in the image from which to replay their sampled choices. The declaration
  witness binds this information. As in the common validator, the importer
  trusts the matrix draw. It checks complete exits where visible and the
  same waits on each entry at a host. It counts both ends of every active
  pair, even at a rank with no local send.
- The live counter contract is `Counted`. A completion is signalled
  once, a partial receiver advances by the reported amount without
  exceeding its flow length, and the table records the total size of
  the distinct inbound IDs. For this last equality, `accounted` needs
  more than successful lookup. IDs must be injective on the covered
  keys. A parent has a different group or duplicate ordinal. The flow
  size table must agree with the parent messages and the stripes.
  The witness checks the sizes and distinct IDs directly against its
  canonical keys. Connecting arbitrary receiver and timer implementations
  to these signals remains a host
  and transport obligation.
- The ordinary event ordering, link lookahead, transport timers, delay-only
  notifications, packet frontiers and device limits still apply. The
  compiler adds no timer. No theorem here assumes eventual delivery,
  termination before the stop time or absence of loss. Rust tests cover
  replay and device state. The GPU programs, scheduling implementation,
  allocator and serialization are outside the translated compiler proof.

## Witness and sensitivity

[The CI test](../../../tests/tree_witness.rs) lowers
[the fixture](../../../tests/fixtures/tree_witness.toml), checks all 50
stages finish on Scalar and exports the ordered declarations, records and
joins. [The checker](../../CheckTrees.lean) compares them with an independent
schedule and rejects a changed predecessor. [The witness](Witness.lean)
instantiates the admission tools, exact group and ID tables, two rank orders,
the growing vector and the compute stages. [Read-back](ReadBack.lean)
reconstructs the summary, rank slices, node masks and both pair arrays and
checks each of the 40 stored messages. The five-rank TCP tree uses two
stripes. The four-rank RoCE tree uses four, with a different source order
and a combined compute and tree gate. Both have remainders.

Run `./proofs/mutate-trees.sh` separately. It interchanges the even mirror
and odd shift in Rust and requires the fresh extraction to break
`Pair.node_parent_refines`.
