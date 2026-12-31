# Fat-tree ECMP assumptions

[The specification](Spec.lean) defines the k-ary fat tree from Al-Fares,
Loukissas and Vahdat (SIGCOMM 2008, §2.2), its equal-cost paths with RFC
2991's modulo-N next-hop choice and RFC 2992's one path per flow, the
FatTree builder's admission and host numbering, and the flow hash:
SplitMix64's output function folded over the flow's semantic identity. It
lists Days' differences from these sources. The theorems quantify over
**every FatTree configuration**, **every switch graph** that the graph
reads describe, **every flow sequence** and **every flow key**, however
produced.

## What the proof covers

- [The builder](Builder.lean). For every `k` and `hosts_per_edge`,
  `fat_tree::admission` returns the refusal of the first failing check in
  the documented order (`admission_refines`). An admitted tree's cable
  list is the tree's cables in build order, which is the k-ary fat tree on
  its own switches (`cables_refines`, `build_refines`, `cables_qualify`).
  The host list attaches host `o · k²/2 + e` to edge switch `e`
  (`attachments_refines`). The host-count check never fails after the
  cable-count check (inside `admission_refines`).
- [The classifier](Shape.lean). For every graph reader, `fat_tree::shape`
  returns `(k²/2, k/2, k)` exactly when the graph is the k-ary fat tree, in
  any cable order and orientation, and `None` exactly when it is no fat
  tree (`shape_spec`). An exact integer root replaces the floating square
  root. At most one tree fits a graph (`is_unique`).
- [The selection](Select.lean). `fat_tree::select` returns the
  specification's path for every pair of switches and every hash, and
  `None` when an endpoint is not an edge switch (`select_spec`).
- [The router](Route.lean). `routes::fat_tree` is the specification's
  `routes` (`fat_tree_refines`). A graph that is no fat tree refuses the
  workload before any flow. On the fat tree each routed flow, in flow
  order, hands the route sink the links of its selected path and of the
  reversed path, built by the shared [`image_route`](../Rail/Route.lean).
  The first routed flow with an endpoint off the edge layer refuses.
  Every link is a host attachment or a cable of the tree (`links_wired`).
- [The hash](Hash.lean). For every flow key that crosses the fabric,
  `generator_seed` under the ECMP-tagged seed returns the specification's
  hash of the key with its collective and RoCE ordinals resolved
  (`hash_val`, `seed_val`). It panics exactly when an ordinal is outside
  its table (`seed_fail`). This covers all five traffic variants, the
  conditional priority, pairing, channel and window words, and the
  duplicate, member, endpoint, phase, rank and step numbers.
  The TCP SACK tag, the optional PLB tag and settings of Swift and Falcon, the
  NSCC tag with its four settings, and the Falcon tag with its 31 settings are
  included for enabled flows. Without them
  the original sequence of words is unchanged. These hash results apply
  independently of the fixed-route manifest, which excludes the four.
  [Position](../Collective/Position.lean) supplies the phase and three
  coordinate words. Grants and data use phase 6 or 7, channel zero, the
  connection number and the chunk index. Copies use phase 8 and stay local.
  A compute stage's generator seed absorbs its name's bytes, duration and rank
  (`compute_seed_val`).

## Boundary contracts

- **`Graph`** (`UnGraph<usize, ()>`). The reads describe one immutable
  graph with `n` switches and a cable list (`Reads`): `node_count` is `n`,
  `edge_count` is the list's length, and `linked a b` for two switches
  tells whether a cable joins them in either orientation (petgraph's
  undirected `contains_edge`).
- **`Flows`** (`[FlowInput]`) and **`Routed`** (`[FlowDescriptor]`), as in
  the [SimAI ECMP row](../Rail/ASSUMPTIONS.md): the reader returns the
  count, routed flag and endpoints (`View`); the sink accepts every index
  below the count (`Accepts`).
- **`Hashes`** (`EcmpHashes` in `compile.rs`). For each routed flow,
  `switch` returns its hosts' attachment switches and `hash` returns a
  word (`Hashed`). The shipped `hash` is one call to `generator_seed` with
  the scenario seed XOR the `ECMP_HAS` tag, the flow's key and the
  lowered collective, compute and RoCE tables, so `hash_val` gives its
  value. The shipped `switch` reads the attachment map built by `prepare`.
  Its premises, that every routed flow's key ordinals index the lowered
  tables and that its hosts are attached, are invariants of canonical flow
  construction (the Flow sets and Collectives rows). If either fails,
  `generator_seed` panics (`seed_fail`) or the attachment map index panics,
  so every input that yields an image satisfies them.
- **`Links`** (`StableIds::link`). For every key naming a routed flow's
  host attachment or a cable of the tree, in either direction, the lookup
  returns an ID that is a function of the key (`Lookup` with domain
  `TreeWired`). `prepare` puts both orientations of every switch-graph
  edge and attachment into the map.
- **`ComputeNames`** (`[ComputeKey]`). Only the compute-stage seed reads
  it; the router never does. The shipped impl returns the name's UTF-8
  bytes and the duration of the entry the ordinal names.
- **petgraph.** `FatTreeConfig::build` hands the cable list to
  `UnGraph::from_edges`, whose node count is one more than the largest
  switch index. For an admitted tree that is the tree's switch count.

## Caller obligations and glue

- `emit` creates every FatTreeEcmp descriptor with empty routes, then
  calls `routes::fat_tree` once and maps its two refusals to the same
  messages as before. The policy-independent descriptor fields (`FlowId`,
  node IDs, data and feedback priorities and the DCTCP echo flag) are
  covered by the [descriptor proof](../Collective/Descriptor.lean).
- `FatTreeConfig::build` maps each refusal to its message, reserves the
  host list and wraps it in `HostAttachments`. `create_uniform_host_list`
  checks the host count with `uniform_host_count` (the Flow sets row)
  before `attachments`. Parsing the scenario and dispatching on its
  category are outside the claim.
- `compute_fat_tree_ecmp_route_table`, the public table that legacy Days
  and tests read, uses the same `shape` and `select`. Its key collection,
  duplicate check and sorted map are glue outside the proof; the compiler
  no longer calls it. `ShortestPath::fat_tree_params` also calls `shape`;
  the ShortestPath proof treats it as an unchecked hint.

## Modelled types

Rust `u8`, `u32`, `u64` and `usize` with checked and wrapping operations,
shifts, casts, arrays, slices, vectors, options and results use the Aeneas
models. `usize` may have 32 or 64 bits. No bignum operations are used. The
proofs assume the calls return and memory is available.

## Checks

[CI](../../check.sh) lowers [a fresh k = 4 workload](../../../tests/fixtures/fat_tree_witness.toml)
through the [witness test](../../../tests/fat_tree_witness.rs): explicit
flows on one edge switch, within a pod and across pods,
three flow sets with each pairing, a two-channel ring AllGather and a RoCE
SendRecv, 72 flows in all. The test reads the builder's cables and hosts,
every flow's key fields from the routing manifest and every descriptor's
links. The [kernel instance](Witness.lean) applies the builder's
admission, cables and hosts, the classifier, the shipped seed of every
routed flow's key rebuilt from those fields, and the router, and requires
all 72 flows to match. [Mutation tests](../../mutate-fattree.sh) and
[hash mutation tests](../../mutate-fattree-hash.sh) rerun extraction and
require the affected theorem to fail.
The [manifest](group.toml) registers the witness check and the named
results; the [audit](../../Audit.lean.in) prints each result's axioms.

## LeanGuard checker bridge

[Guard.lean](Guard.lean) bridges the fat-tree branch of
`lean/LeanGuard/Days/EcmpEventLog.lean` against `FatTreeSpec`: the semantic flow
hash, `verifyFabric` and `computeFlowRoutes`.

- **Domain of agreement.** Fat-tree manifests that pass `verifyFabric`, with
  `checkFlowSets m = .ok ()`, flow IDs `0, 1, ...`, declared endpoints and, on
  every routed flow, traffic fields whose flags are 0 or 1
  (`AdmittedFatTreeFlows`). There, `computeFlowRoutes_fatTree_agrees` states
  that `computeFlowRoutes` and `Tree.routesFrom` both succeed and that every
  stored flow has the hops of the specification's forward and reversed links.
  `fatTreeFlowHash_iff` states the hash agreement for every transport and key.
- **Logged rows.** [GuardRows.lean](GuardRows.lean) covers the verdict on a run
  whose routed flows join different hosts, as in every scenario that Days
  compiles. `checker_fatTree_iff`: `checkRows` accepts a log exactly when start
  row `k` of each payload carries link `k` of its flow's route, the start rows are
  well formed, and `settle` accepts. `checkRoutes` accepts the flow and link
  tables exactly when every flow row lists the link IDs of the specification's
  routes and `joinLinks` accepts. `settle` and `joinLinks` are described in the
  [Shortest assumptions](../Shortest/ASSUMPTIONS.md).
- **Recorded remainder.** `verifyFabric` refuses a manifest with a host on an
  aggregation or core switch even when no routed flow uses it, and the
  specification accepts it (`offEdge_unrouted_remainder`). `verifyFabric` does
  not check the builder's 32-bit limits. `settle` and `joinLinks` are not
  restated.
- **Evidence.** [GuardWitness.lean](GuardWitness.lean) holds the manifest of the
  committed CI certificate `ecmp_fattree_short_compiled_executor_accept` and
  derives all seven flows' hops in both directions through the bridge. A changed
  core switch is refused. `short_rows_follow` shows that the five start rows of
  the committed prefix log of the same manifest meet the route condition, and
  `short_other_uplink_rejected` refuses every log that sends one of them to the
  other uplink. `./proofs/mutate-bridges.sh ecmp` changes the hash bits
  that choose the core.
