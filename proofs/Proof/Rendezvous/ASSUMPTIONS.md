# Clear-to-send assumptions

[The specification](Spec.lean) defines how Days divides collective messages
into chunks, what each clear-to-send (CTS), data chunk and consumption waits
for, and how a later stage waits for a message. It lists the differences from
NCCL. The compiler proofs use the predecessor lists. The equivalence of NCCL's
counter machines (`Receiver.step`, `Sender.step`) with those lists remains
unproved, though [examples](Examples.lean) test it.

## What the proof covers

- [Admission](Options.lean). `options_refines` proves that a missing table
  leaves CTS disabled. With a table, `settings_refines` checks the
  [settings and defaults](Plan.lean) and identifies the first invalid
  field. Once they are valid, `options` rejects `NvlsAllReduce`, then
  groups with fewer than two ranks. The CTS class defaults to the data
  class (`cts_priority_refines`).
- [The lowered collective](Lowering.lean). `Exchange.outs` puts the
  definitions of the specification together for a whole collective.
  Messages inside a server come first. Each connection contributes its
  grants, chunks and consumptions in that order. Each stage has its hosts,
  bytes, entry and predecessors. The length is the specified stage count
  (`outs_length`).
- [Lowering](Lower.lean). For every valid configuration and linked exchange
  under the contracts below, `lower_refines` proves that `lower` returns
  these stages in order with the waits described below, or reports a
  local-only collective, at least `2^32` stages or a stage whose specified
  inbound demand is at least `2^64` bytes. It returns no other refusal
  and does not panic.
- [Later stages](Gates.lean). `delivery` and `completion` name what a
  stage waits for in place of a message (`delivery_refines`,
  `completion_refines`), and `add` merges waits (`add_refines`).
  [Bytes](Bytes.lean) proves that `inbound_bytes` sums the byte weights
  of the waits it receives or reports overflow (`inbound_bytes_refines`).

## The join to the compiler

[Endpoints](../Endpoints/roots.d/R38) extracts the
[lowering](../../../src/scenario/compile/rendezvous.rs) and the following
[steps of the join](../../../src/scenario/compile/rendezvous_join.rs).
The outer functions `messages`, `expand` and `rewrite` remain outside.

- [Messages](Messages.lean). Given the successful index lookups,
  `message_refines` proves the fields of one row. A root takes the entry
  waits, as does a row with a predecessor outside this collective.
  `messages_describe` maps a `StageTable` to `Describes`. `lower_stages`
  applies the extracted lowering to that list and relates each returned
  stage to its specification by `Same`.
- [Waits](Append.lean). `append_spec` expands one message or chunk range.
  `append_waits` covers the loop in `Stamp::append_all`. `stage_waits`
  proves that `Stamp::waits` takes the result of `entries::entry` only
  for entry stages, at the source rank and host (the receiver for a CTS).
  Other stages start with empty lists and zero entry bytes.
  It appends both lists in order to the entry keys and checks the sum
  of the entry bytes and the retained inbound bytes. An entry overflow
  gives `Join`. Overflow of the combined sum gives `Bytes`.
- [Flow emission](Flow.lean). `flow_spec` proves the fields returned by
  `Stamp::flow` for a local message, grant or data chunk. It checks the
  stage key, original position, hosts, size, waits and traffic including
  the initial delay. A CTS reverses the data path, uses the CTS class
  and offset zero, and leaves the cursor alone. The other transfers use
  the data class and advance the cursor by their size.
- [Consumption](Flow.lean). `is_copy_spec` and `copy_flags` identify the
  copy stages. `consumption_spec` proves that the copy branch of the same
  Rust function emits a zero-wire-byte timer at the receiver. Its ID is
  `ComputeStage::CONSUMPTION + collective_id`, with the extracted constant
  equal to `2^61`. It uses `config.consume_ns`, the supplied count and
  rank, and both wait lists and their byte total. The rank advances by
  one and the cursor stays put.
- [Exits](Rewrite.lean). For one routed message, `exit_spec` proves
  `Stamp::exit` records its acknowledgement, delivery, old and new bytes
  or reports overflow. `rewrite_spec` covers both hits. Without a timer a
  receipt waits for the inbound data window. With consumption it waits
  locally for the last copy and contributes zero inbound bytes.
- [Successors](Successors.lean). `Successor.replace_all` folds the extracted
  `send` and `receive` over the two original lists, keeping misses in
  order. It carries the first output into the second fold. Each receipt
  hit removes its old bytes and adds its replacement bytes. The starting
  value plus all additions fits in `u128`. `narrow_spec` proves the Rust
  `narrow` call returns the exact total below `2^64` and `Bytes` otherwise.

## Fewer waits than the specification names

Two messages can make a stage wait for chunks `0..4` and `1..5` of one
connection. `add` keeps only the wait with the later end, where the
specification names chunks `0..5`.

- `Stands` in [Waits.lean](Waits.lean) shows that the kept waits name only
  stages that the specification names, none of them twice. A missing stage
  is covered by a full run of later chunks of the same task and connection.
  [Windows](Windows.lean) identifies the retained keys up to permutation
  for merged waits and for lists that already fit (`retained_perm`).
- `lower_keeps` in [Timing.lean](Timing.lean) equates the runs that keep
  the lowered and specified waits under `Forward`. A `Run` gives each
  stage three instants with start ≤ delivery ≤ acknowledgement. This
  models waits on named stages. The engines count inbound bytes.

## Boundary contracts

- **Connections.** `Numbers` starts empty. A read returns the last value
  written under its key, or nothing (`Table`). No iteration order is used.
  The collective has fewer than `2^32` messages. `Linked` bounds the
  predecessor counts and requires known message indices. `Forward` requires
  acknowledgements on the same connection to refer to earlier messages.
- **Original rows.** `StageTable` requires the stage order, positions, ranks,
  bytes, locality, entry flags and successful index lookups to describe
  the exchange. Message waits need the corresponding row and position.
  Rank indices must fit the source list. Wire traffic has a byte limit.
  The selected message cursor plus the next data size must fit in `u64`.
  A copy needs a collective ID below `2^61` and a rank below the copy count.
- **Entry.** `stage_waits` takes the result of the entry call at the
  specified host. [Receiver entry](../Collective/Rendezvous.lean) proves
  its meaning given the group and rank tables, `PlanOk`, the per-group
  rules and space for the waits. The rail start list is supplied.
  Preserving the initial delay in the flow does not prove its scheduling.
- **Successors.** The lookup must give the right exit or miss for each
  key. `Successor.Valid` says that each hit satisfies `ExitIs` for some
  message. The map binds that message to the key. The original total must
  include every replaced receipt. List expansions must fit in `usize`.
  The sums count occurrences before flow-ID resolution. The folds do
  not prove that distinct replacement windows have disjoint flow IDs.

## Checked by reading and tests

- `messages` builds the host map, computes locality, searches the sorted
  rows and collects the successful lookups. `expand` selects the original
  slices, sorts them, supplies the stamp and ranks and calls the lowering.
  It inserts exits only for routed messages of named collectives, counts
  copies, initializes the rank, selects each mutable cursor and passes
  the waits to the flow step. Reservation, pushing, `retain`, `extend`
  and invoking `rewrite` after all exits are known remain here.
- `rewrite` checks for a hit, uses `mem::take`, visits the original keys
  in order, looks them up in the `BTreeMap`, threads the lists and total
  through both passes and stores the result of `narrow`. The TOML parser,
  display of refusals, derived ordering and final assignment of flow IDs
  are outside this proof.
- [Task identity](../Stage/TaskIdentity.lean) and
  [slot checks](../Stage/Slots.lean) cover the recorded position and the
  validator's window on bounded slices. Assembling physical connections
  and folding the flows back into algorithm messages remain outside.

## Modelled types

Rust integers, slices, vectors, options and results use the Aeneas models.
`usize` may have 32 or 64 bits. The [Endpoints wrapper](../Endpoints/Types.lean)
names the single field of the pinned `TryFromIntError` returned by Aeneas.
The proofs assume the calls return and memory is available.

## Checks

[The live witness](ScenarioWitness.lean) uses the three-rank ring in
[the shipped scenario](../../../configs/collective_rendezvous.toml).
[A Rust test](../../../tests/rendezvous_witness.rs) compiles and validates
the 111-flow image. It compares the first and last grant, data chunk and
copy, plus rank zero of `finish` after `ring`, with the proof.
[The ring](Scenario.lean) has 12 original messages and 108 lowered stages.
[The entry](ScenarioEntries.lean) for `finish` supplies both a send and a
3,000-byte receipt. After replacement the row waits locally for four data
acknowledgements and the last copy, with zero inbound bytes.
[The slot witness](ScenarioSlots.lean) reuses the last grant and data
row, rebasing their sorted join slices. Flow numbering here uses the
observed key order of this scenario.

[The four-message unit fixture](Witness.lean) and
[its join](JoinWitness.lean) are synthetic. They exercise a local message,
a window crossing a message boundary and a mixed replacement whose
intermediate total reaches `2^64` before fitting again. The hand-built
[window example](../Stage/SlotWitness.lean) fails full validation.
[Integration tests](../../../tests/rendezvous.rs) exercise the compiler
glue. [Mutation checks](../../mutate-rendezvous.sh) require the affected
theorem to fail after a change to the Rust source.
