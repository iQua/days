# SimAI ECMP assumptions

[The specification](Spec.lean) defines SimAI's rail-optimized fabric and
its equal-cost routes from SimAI's topology generator, address and port
functions and ns-3's `EcmpHash`, `GetOutDev` and ACK construction, all
pinned. It lists Days' differences from SimAI. The theorems quantify over
**every `SpectrumXConfig`** and **every flow sequence**, however produced.

## What the proof covers

- [Admission](Admit.lean). For every configuration and `gpu_type` token
  flag, `RailProfile::admission` returns the refusal of the first failing
  check in the documented order. Otherwise it returns the specified
  fabric with the configured rates, delays and NVLink model
  (`admission_refines`). This includes the one new refusal: more than
  `2^32 - 1` ASW–PSW cables.
- [The fabric](Cables.lean). `cables` lists every ASW–PSW cable in
  SimAI's file order. `attachments` attaches each GPU to the ASW that the
  generator's running counters select ([`counters_eq`](Fabric.lean)).
- [The router](Flows.lean). `routes::simai` refuses any topology other than
  the rail fabric and takes no port (`simai_not_rail`). On an admitted
  fabric (`simai_rail`), it hands each routed flow's index and links to the
  route sink, in flow order, and nothing else.
  - A flow that does not cross the fabric is skipped and takes no port.
  - The `k`-th routed message of an ordered pair, counted after the
    table's initial count, uses source port `(10000 + k) mod 2^16` and
    destination port 100.
  - The source ASW hashes `(ip(src), ip(dst), sport | 100 << 16)` with its
    SimAI node ID. The data route crosses entry `h mod psws` of the
    descending next-hop list.
  - The target ASW hashes the swapped tuple with its own ID for the ACK or
    NACK, so the feedback route is an independent choice.
  - Two GPUs on one ASW cross no PSW.
  - A routed endpoint outside the GPUs refuses the workload.
  - The table ends with each pair's count modulo `2^64`.
- [Link conversion](Route.lean). For any switch reader and any nonempty
  switch path, `image_route` links the source host to the first switch,
  each switch hop, and the last switch to the target host
  (`image_route_refines`). Every routing policy uses this function.
- [Validity](Valid.lean). Every link of every route is a GPU attachment or
  an ASW–PSW cable, in either direction (`routes_valid`).

## Boundary contracts

The theorems take each boundary as a contract on a small trait in
[routes.rs](../../../src/scenario/compile/routes.rs).

- **`Links`** (`StableIds::link`). For every key that names a GPU
  attachment or an ASW–PSW cable of the fabric, in either direction, the
  lookup returns an ID that is a function of the key (`Lookup` with domain
  `Wired`). Other keys may fail; the shipped map panics on them. The router
  asks only for such keys (`data_valid`, `feedback_valid`). `prepare` puts
  both orientations of every switch-graph edge and attachment into the map
  (single calls, not extracted). The proof does not cover dense ID
  assignment.
- **`Ordinals`** (`BTreeMap<(u64, u64), u64>`). A read returns the last
  value written, or zero for an unwritten pair (`Table`).
- **`Flows`** (`[FlowInput]`). The reader returns the count, a routed flag
  and the endpoints (`View`). A flow is routed unless it is a compute
  stage or a stage notification. Those are decided by canonical flow
  construction and NVLink notify planning (the Flow sets and NVLink rows).
- **`Routed`** (`[FlowDescriptor]`). The sink accepts every call whose
  index is below the flow count (`Accepts`); the shipped slice holds one
  descriptor per flow. The shipped `set` stores the two routes in
  descriptor `index`, whose routes `emit` created empty.
- **`gpu_type`.** `RailTopology::new` passes whether the string is one
  SimAI header token as `token`. The string test and the rendering of
  refusal messages are outside the extraction.
- **petgraph.** `RailTopology::graph` hands `cables` to
  `UnGraph::from_edges`, and `prepare` reads the edges back from it.

## Caller obligations and glue

- The router theorems assume `Admitted p f`. `admission_refines` proves it
  for every profile that `RailProfile::admission` returns. Outside tests,
  `RailTopology::topology_profile` is the only producer of
  `TopologyProfile::Rail`, and its profile comes from `RailTopology::new`.
- `emit` creates each descriptor with empty routes under SimAI and fills in
  the policy-independent fields: `FlowId(i)`, node IDs, priorities and the
  feedback priority. Those fields are outside this row.
- Serving (`compile/serving.rs`, feature `serving`, not extracted) copies
  the committed counts of a fragment's pairs into a private table. It
  routes the fragment and, on `accept`, extends the committed table with
  the returned counts. The table contract, applied to each fragment, gives
  continued ports. The `serving_graft` tests check this.
- `RailTopology::{new, graph, host_attachments}`, `SpectrumXConfig::build`
  and the off-rail match in `emit` are single calls around the proved
  functions.
- The credit up/down validators and the ECMP manifest export read the
  image and are outside this row.

## Modelled types

Rust `u16`, `u32`, `u64` and `usize` with checked and wrapping operations,
rotations, shifts, arrays, slices, vectors, options and results use the
Aeneas models. `usize` may have 32 or 64 bits. The proofs hold for both,
because the cable limit keeps every vector index below `2^32`. No bignum
operations are used. The proofs assume the calls return and memory is
available.

## Checks

[CI](../../check.sh) lowers [a fresh eight-GPU workload](../../../tests/fixtures/rail_witness.toml)
through the [witness test](../../../tests/rail_witness.rs). The workload
has a four-rank AllGather, with two same-server notification pairs and
two cross-ASW pairs three times each, and two flows within one ASW. The
test reads every flow's links through the routing manifest. The
[kernel instance](Witness.lean) applies admission, the cable and
attachment generators and the router to these inputs and requires all 14
flows to match. [Mutation tests](../../mutate-rail.sh) rerun extraction and
require the affected theorem to fail. There are eleven, covering the hash,
the address, both port words, the seed, the descending order, the rail
index, the cable limit, the port ordinal, the routed flag and the hop
links.

## LeanGuard checker bridge

[Guard.lean](Guard.lean) bridges the SimAI branch of
`lean/LeanGuard/Days/EcmpEventLog.lean` against `RailSpec`: the Murmur3 hash,
addresses and ports, `verifyFabric` and `computeFlowRoutes`.

- **Domain of agreement.** Spectrum-X manifests that pass `verifyFabric`, whose
  GPU, NVSwitch and ASW identities fit in 32 bits, with
  `checkFlowSets m = .ok ()` and flow IDs `0, 1, ...`. There,
  `computeFlowRoutes_spectrumX_iff` states that `computeFlowRoutes` succeeds
  exactly when `Fabric.routes` does. Every stored flow then has the hops of the
  specification's data and feedback links.
- **Logged rows.** [GuardRows.lean](GuardRows.lean) covers the verdict on a run
  whose routed flows join different hosts, as in every scenario that Days
  compiles. `checkRows_spectrumX_iff`: `checkRows` accepts a log exactly when
  `Fabric.routes` succeeds, start row `k` of each payload carries link `k` of its
  flow's route, the start rows are well formed, and `settle` accepts.
  `checkRoutes_spectrumX_iff`: `checkRoutes` accepts the flow and link tables
  exactly when every flow row lists the link IDs of the specification's routes
  and `joinLinks` accepts. `settle` and `joinLinks` are described in the
  [Shortest assumptions](../Shortest/ASSUMPTIONS.md).
- **Recorded remainder.** `verifyFabric` does not check the 32-bit bound, which
  `Config.accept` does. `settle` and `joinLinks` are not restated.
- **Evidence.** [GuardWitness.lean](GuardWitness.lean) holds the manifest of the
  committed CI certificate `ecmp_rail_multi_compiled_executor_accept` and
  derives all five flows' hops in both directions through the bridge. A changed
  PSW and a non-GPU endpoint are refused. `rail_multi_rows_follow` shows that all
  72 start rows of that log meet the route condition. Sending one packet over the
  other PSW makes every log with those start rows refused. `./proofs/mutate-bridges.sh ecmp`
  reverses the checker's PSW order.
