# Hierarchical AllReduce

## Result, dimensions and carriers

[Spec](Spec.lean) gives the MPI 4.1 intracommunicator results in §§6.7,
6.9.6 and 6.10.1. [BlueConnect](https://proceedings.mlsys.org/paper_files/paper/2019/file/0c8abcf158ed12d0dd94480681186fda-Paper.pdf#page=6)
§§3.2.2–3.2.3, Algorithm 1, supplies the dimension order. The gather
undoes the scatter offset using the child length before restoring the
parent length. The specification records why the opposite order in the
printed pseudocode can give a negative offset.

Choose `g` ranks per server on `s` servers and write `n = g s`. Each rank
contributes a vector of `S` bytes, split into `n` equal nonempty blocks.
There is one forward ring per selected server and one per selected rail.
[Ring](Ring.lean) relates their block ownership to the common relay rule.
[Data](Data.lean) follows original contributions through both scatters
and both gathers. It proves disjointness, the required input block at
each send and the final contribution of every rank to every byte.
Reduction is associative and commutative. Tensor values, floating-point
ordering and local arithmetic costs are outside this traffic model.

[Volume](Volume.lean) counts `2 n ((g − 1) + (s − 1))` transfers.
The middle AllReduce operates on `S / g` bytes per participant. Across
the whole group the local messages carry `2 s (g − 1) S` bytes and the
fabric carries `2 (s − 1) S` bytes, before headers or retries.
A dimension of one is an identity. A 1×1 group has no transfers and
cannot supply an exit. A one-server hierarchy retains its local events.

## Admission and expansion

- The [shared compiler ledger](../Collective/ASSUMPTIONS.md) defines the
  source inventory, names, dependencies, sorting and identity interfaces.
  The parser and set expander supply the two dimensions, positive byte
  declaration, source list and absence of incompatible options. The
  topology must provide the configured GPUs per server. Those interfaces,
  storage allocation, the assignments to the key and error text are Rust
  boundaries. The `Endpoints` roots cover the actual compiler calls. This
  group extracts the shared arithmetic and executor decisions.
- [Declaration](Declaration.lean) relates `endpoints`, `participants`,
  `steps` and `placed` to the rectangular profile, including their
  refusals and default host order. [Placement](Placement.lean) and
  [Scan](Scan.lean) prove the linear scan selects increasing servers
  with the same increasing rails. Both may be sparse. [Admission](Admission.lean)
  proves the checked products, equal-block requirement, channel word and
  stage count bound. `Shape.of_calls` derives the invariant from the actual
  return values. The wrapper installs `g` and `s` without changing them.
- [Conformance](Conformance.lean) starts with these calls, the resolved
  name and ordinal table (`GroupsOk`), a well-founded plan (`PlanOk`), a
  valid follower, its matching sources and `after` list, and empty ring
  descriptors. The common square bound `n² ≤ usize::MAX` applies. Each
  temporary wait vector length plus `2^31` must be below `usize::MAX`,
  and the stage prefix and reservation must fit together. The global
  issue order, stream, ordinal sizes and total reservation are supplied
  by the common compiler.
- [Geometry](Geometry.lean), [Waits](Waits.lean), [Ranks](Ranks.lean) and
  [Expand](Expand.lean) prove the indexed loops. For every source the first
  send uses its host entry. Later sends require the last local completion
  and the preceding incoming message at that rank. Both come from the
  preceding ring, including at the local/fabric boundary and phase turn.
  [Rooted](Rooted.lean) supplies the entry callback, count, preserved prefix,
  exact ordered output or first overflowing join. [Completion](Completion.lean)
  supplies the two final events to a subsequent group through the common
  dependency walk, with deduplication before adding inbound bytes.
- [Carrier](Carrier.lean) applies the extracted `same_server` to the actual
  emitted endpoints under an admitted rail profile and in-range source
  inventory. It derives the whole-server check from the extracted
  Spectrum-X admission and the common physical width. The local and
  routed flows have the proved payload totals.
  The usual [NVLink delay](../Nvlink/ASSUMPTIONS.md) and
  [duration](../Recursive/Notify.lean) contracts apply, including the
  lane, lead and lookahead bounds. Physical routes and packet timing
  follow the existing fabric, TCP and RoCE contracts.

## Storage, checkpoints and import

[Keys](Keys.lean), [Storage](Storage.lean), [Records](Records.lean) and
[Recheck](Recheck.lean) use the emitted `FlowInput` in the actual
`identities::record` call. The sorted ID table must implement `IdsOk`,
be injective on the keys in `Covers` and satisfy `Sizes` for every
inbound reference. The join prefix plus the larger of two and the
entry-length bound must fit host memory. If it also fits `u32`, both
resolvers succeed. Otherwise the proof also covers the rejected run
and preserves an earlier local append. Both cursors address the same
words after any suffix of later records.

The initial counters and the release decision follow from the resolved
IDs. At any `Counted` cut, local completion counts finished predecessors
and inbound progress sums bounded in-order receiver frontiers.
[Cut](Cut.lean) specializes the actual gate and counters to the two
inline IDs of every internal edge. The [shared release](../Trees/Release.lean)
and [counter bounds](../Recursive/Bounds.lean) use one fresh local
completion per predecessor and one matching frontier per receiver,
including a zero advance. The device limit is 65,535 local predecessor
IDs. Selection of the next ready event uses the existing order within
a timestamp.

[Layout](Layout.lean), [Validate](Validate.lean) and [Cover](Cover.lean)
prove the indexed checks in both directions. The common index supplies
the actual collective identity, phase keys, group size, total, payload,
measured row count, unique positions, bounded ranks, positive steps
and dense host IDs distinct from the binder sentinel. The transport
discriminant, generator and singleton lookups must describe the same
rows. `Resolved` links each returned in-group predecessor to this index.
The proof checks the single channel, shape decision, both endpoints,
host binding, carrier, chunk interval and join. It derives complete
coverage up to permutation and the transport totals of the imported
rows. The completion arithmetic is total even before group admission.

The high half of the channel is the declared physical width. The low
half is `g`. [Fabric](Fabric.lean) proves the width divides the
physical host count, every subsequent group uses that same width and
the final ID bounds the whole rectangle. The importer supplies the
number of host states, the last element of the reconstructed array and
the previous successful width (zero initially). Only the compiler has
the source topology. A different, internally consistent geometry may
represent a different valid image. Map construction,
enumeration of the partition, addressing of the rank array and outer
validation are interfaces to the checked decisions. The [shared exit
checks](../Trees/ASSUMPTIONS.md) cover external entries. An image alone
cannot distinguish a completely removed parent from a different valid
declaration with no such parent.

## Checker and observed runs

[Guard](Guard.lean) relates LeanGuard's admission, ordering, peers,
intervals, predecessor IDs and byte demand to the profile. [GuardWitness](GuardWitness.lean)
proves the declaration expander and its failed entry lookup, local
carrier choice and delay. [GuardReplay](GuardReplay.lean) characterizes
the progress decisions after canonicalization. It retains the shared
continuity, ordinal, transport, credit and causality checks for mixed
traces. Progress can omit ungated roots. Producer witnesses supply the
declarations, actual messages, rail and channel data. A progress log
alone does not identify an omitted group.

[Witness](Witness.lean) applies the compiler, import and release results
to a 2×4 group and a 3×1 group. The first has a named successor. The
second is anonymous. Both have initial compute stages. [Chain](Chain.lean)
threads the empty join pool through all 76 actual records. [Timers](Timers.lean)
checks the 19 compute stages. [ReadBack](ReadBack.lean) and
[TimerRoles](TimerRoles.lean) recover typed roles from the observed IDs,
including first sends and the final pair. [Capture](Capture.lean) checks
the whole local lane plan for each fixture.

[The test](../../../tests/hierarchy_witness.rs) supplies ordered
declarations, image rows, joins and channel, message and progress data
to [CheckHierarchy](../../CheckHierarchy.lean). It checks 184 and 21
progress records and corrupts a wait, the join pool, a target, a lane
delay, a block offset, a release time and the initial compute duration.
`proofs/mutate-hierarchy.sh` changes the next server in the shipped rail
ring and requires a failure of `ring_refines` after fresh extraction.

The CSV and JSON framing, assignment of physical IDs, actual signal
generation, unloaded RTTs, packet-level execution, worker scheduling,
GPU programs and device interfaces remain test boundaries.
