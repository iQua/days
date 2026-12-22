# ShortestPath assumptions

[The specification](Spec.lean) quantifies over **all admitted switch
graphs and requests**, however produced. Edge cost is one. Every published
route must attain the minimum over all walks. A missing route in a
certified result means there is no walk.

## What the proof covers

- [The shipped roots](roots) take the original graph, switch endpoints,
  proposed results and a layout hint. [The publication theorems](Publish.lean)
  cover one-off lookup and the joined table in submission order. Their
  hypotheses put **no accuracy condition** on search results or distance
  labels. The compiler supplies valid switch IDs. The Rust guard also
  rejects out-of-range IDs, for which absence of a walk alone would be
  vacuous. Checks cover unequal lengths and every hop and row.
  [Reuse](Repeated.lean) requires a prior
  answer with equal endpoints and the same entire sequence of vertex IDs
  or two absent paths.
- A [walk](Walk.lean) supplies an upper bound. The lower bound comes
  from [at most three hops](Near.lean), [checked pod links](Pod.lean)
  or [supplied labels](General.lean). Only the original links establish
  the pod inequalities. An absent path needs labels 0 and 1 at the
  endpoints with zero allowed change across an edge. [Reversal](Reverse.lean)
  preserves every answer for the feedback direction.
- [The acceptance theorem](Decision.lean) separately guarantees publication
  when the endpoints are in range and the caller supplies
  `Ready` evidence for each request. For a walk of at most three hops,
  this means minimum length and genuine neighbors. A longer walk needs
  a correctly sized potential with source zero, target equal to its hop
  count and absolute differences at most one. A cut suffices for a
  disconnected request. These conditions are sufficient even with no
  pod hint. [Such labels exist](Existence.lean) for every true answer
  and can be bounded by the goal.

## Boundary contracts

[Library and Index](Network.lean) model the reads of one immutable
`petgraph` graph. The [adapters](../../../src/topos/route/shortest.rs)
use `UnGraph<usize, ()>` and `NodeIndex`.

- Every vertex read returns its switch index. Counts give the vertex
  count and raw link list length. An in-bounds link read gives the
  corresponding two valid vertices. Adjacency on valid indices is exact
  in either orientation. For each valid source, the neighbor vector
  contains every adjacent vertex and all its entries are in range.
  Extra in-range entries can cause refusal. They cannot justify a route.
- A proposal call on a valid source, any goal and step zero or one
  returns a vector. Its length and contents are checked. The proof does
  not assume the success of A*, the fat-tree classifier, the arithmetic
  search or any worker. The same check consumes early-stopped,
  exhaustive, copied and fallback answers.
- Rust `usize`, booleans, options, tuples, slices, vectors, indexing and
  checked arithmetic use the Aeneas models. Switch IDs, distances and
  hop counts are natural numbers in the relation. The proof uses the
  [common trusted base](../../THREAT_MODEL.md), without bignum operations.
  It assumes the calls return and memory is available. No allocator or
  process resource failure is modeled.

## Limits and checks

The caller supplies the routed prefix before the first duplicate key.
Key ordering, joining workers, converting host IDs to attachment IDs,
collecting the accepted rows into the keyed map and encoding physical
links in the image remain outside the switch-path relation. No theorem
requires a particular tie choice or claims the searches always produce
a certifiable answer. The table distinguishes a failed certificate from
an unreachable pair. The public one-off API flattens both absences to
`None`. Only certified absences establish disconnection.

[CI](../../check.sh) runs [Scalar and both route APIs](../../../src/topos/route/shortest/tests.rs)
on the [chain fixture](../../../tests/fixtures/shortest_chain.toml).
The [live comparison](../../CheckShortest.lean) binds all six links,
seven ordered pairs, their published paths and the replayed label
vectors to the [kernel instance](Witness.lean). The Rust test also
checks the reverse image paths, all 49 adjacency reads and all seven
neighbor lists. [Mutation tests](../../mutate-shortest.sh)
rerun extraction and require the affected theorem to fail. See
the [manifest](group.toml) for the named results. The [audit](../../Audit.lean.in)
prints each result's axioms.

## LeanGuard checker bridge

[Guard.lean](Guard.lean) and [GuardRoute.lean](GuardRoute.lean) bridge the
routing part of `lean/LeanGuard/Days/EcmpEventLog.lean` against `ShortestSpec`.
The fabric check, reverse search and hop lookup in Guard.lean also serve the
SimAI and fat-tree bridges.

- **Domain of agreement.** `shortest_path` manifests on a declared graph whose
  switch links carry no tagged torus ports (`UntaggedSwitchLinks`), with
  `checkFlowSets m = .ok ()` and flow IDs `0, 1, ...`. There,
  `computeFlowRoutes_shortestPath_iff` states that `computeFlowRoutes` succeeds
  exactly when every routed flow joins attached hosts on connected switches.
  It then stores a path that is `Shortest` in both directions, with the hops of
  that path's links, and nothing for the other flows.
- **Logged rows.** `checkRows_split` in [GuardRows.lean](GuardRows.lean)
  separates `checkRows` into the comparison of start rows with the stored routes
  and `settle`, for all three policies.
  [GuardColumns.lean](GuardColumns.lean) does the same for the flow table of
  `checkRoutes`. `checker_shortestPath_iff` in
  [GuardFollow.lean](GuardFollow.lean) states the result for runs whose routed
  flows join different hosts, as in every scenario that Days compiles. There is
  one path per flow, `Shortest` in both directions. `checkRows` accepts a log
  exactly when start row `k` of each payload carries link `k` of that path, the
  start rows are well formed (keys ascend, a payload is one packet, times and
  sequence numbers agree, no two rows emit the same event), and `settle` accepts.
  `checkRoutes` accepts the flow and link tables exactly when every flow row
  lists the path's link IDs and `joinLinks` accepts. If some routed flow crosses
  a cut, both refuse everything.
- **Recorded remainder.** The specification accepts any shortest path. The
  checker fixes one by its search order, so it can refuse a different shortest
  path. Tagged torus ports are outside the domain. Two parts of the checker keep
  their own definition. `settle` joins completions, arrivals and pending events
  with the start rows and checks the summary count. Its type shows that it sees
  only the log and the route lengths. `joinLinks` compares the link table with the
  fabric and the endpoints of flows that have no route. The CSV readers are not
  bridged.
- **Evidence.** No committed certificate uses this policy, so
  [GuardWitness.lean](GuardWitness.lean) uses the captured CI chain of the
  [kernel instance](Witness.lean): `chain_routes` derives the stored hops of
  both flows, and `disconnected_witness` shows the refusal across a cut.
  `chain_rows_follow` and `chain_backwards_row_rejected` judge a hand-written
  packet that follows the chain and one that turns back.
  `./proofs/mutate-bridges.sh ecmp` stores the forward path backwards, compares
  data rows with the reverse route, and compares the reverse column with the
  forward route.
