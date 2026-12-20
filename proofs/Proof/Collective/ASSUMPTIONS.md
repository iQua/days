# Collective stage assumptions

[The specification](Spec.lean) defines, from MPI's collective operations, the
ring algorithms of Thakur et al. and Patarasuk and Yuan, and SimAI's
`MockNcclGroup`, which point-to-point stages one collective has: ring blocks
forwarded step by step on every channel, an all-to-all's nonempty ordered
pairs, a send/recv's one message, each stage's offset and size under
`EqualRemainderLast` or `UniformFloor`, and what each stage waits for inside
its collective. It lists Days' differences from those sources.

## What the proof covers

The shipped code is [`compile/stages.rs`](../../../src/scenario/compile/stages.rs),
extracted with the Endpoints roots.

- [Rings](Ring.lean): `owner_closed` shows that the spec's forwarding
  recursion is the owner offset lowering computes, two in an all-reduce's
  all-gather and one otherwise, on any ring that orders the ranks.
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
- [Count](Count.lean): `count_refines` shows that `collective_stage_count`,
  which reserves the stage table, is the number of stages `expand` appends
  whenever it fits in `u64`. `steps_refines` and `uniform_floor_refines`
  cover the AICB producer's ring step count and SimAI message size.

## Boundary contracts, premises and limits

- `Entries` is the boundary to the dependency rules: `entry` must return
  without failing for every rank of the collective (`hE`); the shipped glue
  indexes the collective's hosts by rank, so it is defined exactly there.
  Whatever waits it returns are what the roots carry.
  The entry predecessors themselves (`entry_predecessors`, `follow_groups`,
  `collective_completion`, `AfterRanks`) belong to the dependency increment.
- `Matrices` is the boundary to the seeded matrix. The compiler's glue calls
  the executor's `SeededAllToAll::bytes`, whose `bytes_in` the Seeded row
  proves; the one-line wrapper is outside both extractions. `seeded_lowers`
  also assumes the returned matrix has `n²` entries, as every matrix from
  `bytes` does.
- `Admitted` lists what admission establishes for a key, and `Ready` the
  premises of `expand_refines` that follow from it (`ready_of`). Admission establishes byte
  termination, one source per rank, the stamped group size, at least one
  byte per message (`shape_collective`) and, for an all-to-all, the pair
  table of `of`. Channels are permutations of the ranks (`shape_collective`
  checks each against the sources, `canonical_flows` that the sources are
  unique). The documented limits are at most `2^31` ranks and `2^31`
  channels, and `n²` pair entries within `usize`, as in the Seeded row's
  walker. They are not checked.
- The table has room for every appended flow (`hcap`): `canonical_flows`
  reserves the exact count first and refuses a table that does not fit.
- Rust `u32`, `u64`, `usize`, vectors, slices, casts and checked arithmetic
  use the Aeneas models, with the [common trusted base](../../THREAT_MODEL.md).

## Outside the theorem

- The glue in `compile.rs`: `expand_collective` builds `Stamp` from the
  collective's ordinal, duplicate ordinal and ID, checks the group size fits
  `u32` and skips the rank table for a collective without stages;
  `canonical_flows` assigns collective IDs, sorts the flows and resolves
  predecessors to `FlowId`s; `emit` copies the stage records into the image.
- Admission (`collective_key`, `shape_collective`, `workload_keys`,
  `expand_collective_set`), stage-group resolution and the cycle check, the
  single-server ring fold's names and DAG, and the executor's
  `validate_collective_partitions` and stage validators.
- `simai_ring_channels` builds the AICB producer's rings. Admission checks
  every channel independently, so the theorems hold for any producer.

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
admission nor the stage structure. No seeded or RoCE collective is in the
witness. Run
`./proofs/mutate-collective.sh` separately for the mutation tests.
