# Single-domain NVLS AllReduce

## Result and event order

[Spec](Spec.lean) cites MPI 4.1 §6.9.6 and the single-node path of
NCCL 2.30.7-1 at `73cf1122`. MPI specifies the result. The phase order,
head slots and tail alignment come from the pinned NCCL sources. The
model counts bytes and tracks contributor identities. It assumes a
commutative associative reduction. It excludes numerical tensor
values, registered buffers, multi-node paths, NVLS_TREE and the
behavior of a physical switch under load.

[Laws](Laws.lean), [Data](Data.lean) and [Volume](Volume.lean) start
with a positive payload, at least two ranks and an ordered, nonempty
list of distinct head ranks. The intervals tile the payload exactly,
including a short final round whose aligned stride may exceed the
nominal chunk size. Each active interval has one head. The head uses
its own contribution locally and receives one from every other rank.
Every rank's symbolic result is a permutation of all inputs for each
byte. Dependencies run from contributions through the reduction to
delivery, so each stripe is acyclic. Storage order is by rank within
each gather block. A head timer can therefore refer to later IDs.
With `k` active stripes and `n` ranks there are `k` timers, `2k(n − 1)` notifications
and `2(n − 1)` times the payload in transmitted bytes.

[Layout](Layout.lean) proves the sharing factor counts all active
stripes at the same head. One singleton timer starts at the latest
head entry or contribution. It charges the configured reduction time
and one serialization at the shared sender rate, independent of the
receiver count. All recipients start from the same timer. Each gets
the full [C4](../Nvlink/ASSUMPTIONS.md) service for its size. Sender
lead plus directed lane delay equals that service, so all nonheads
receive the result at one time. The head waits for its own outgoing
sends to finish before a successor starts. Simultaneous completions
use the executor's event order. Times are integer ns, sizes are bytes
and rates are bits per second. Serialization rounds upward.

## Admission and expansion

[Admission](Admission.lean) and [Scan](Scan.lean) cover the extracted
sizing, head uniqueness, placement, channel, peer and timer arithmetic.
The count and stripe functions use positive dimensions and active
indices. The gate checks that `k(2n − 1)` fits in 32 bits, which also
bounds `k` below 2³¹. Products use 128 bits before narrowing. The
channel is the rail width plus the stripe index. A timer uses ID
`2^62 + group * 2^32 + stripe` with group below 2³⁰. Each wire uses
the one-based position of the nonhead among the peers. The head's
unused contribution slot gives its private timer a unique logical key.

[Build](Build.lean) ties these checks and the output of the extracted
slot loop to the declaration. The wrapper supplies the parsed options,
the casts of checked counts, the ordered hosts and head ranks, the
shape tag, rail parameters and the channel and ID bounds. The common
pass checks host existence and uniqueness, byte termination and the
absence of incompatible options. The memory contract is a 64-bit
target, successful allocation and room in `usize` for the output,
temporary lists and checked indexing. [Placement](Placement.lean)
covers the computed table and refusal if a timer cannot fit.
[Carrier](Carrier.lean) maps the emitted transfers to the extracted
rail delay call at the supplied physical hosts. It counts no payload
for a reduction timer. The common lowering must populate the matching
compute and constant generators, route and notification lanes.

[Conformance](Conformance.lean) calls the extracted collective identity
entry with an arbitrary output prefix. Its contract uses the common
[plan and group tables](../Collective/ASSUMPTIONS.md), including
normalized names, host matches, earlier groups, acyclic dependencies
and consistent ordinal lookups. It covers named groups and arbitrary
duplicate ordinals. The compiler appends exactly the ordered gather
and reduction slots followed by the multicast slots, with distinct
keys. A join whose inbound bytes overflow returns the first failing
action. [Completion](Completion.lean) supplies the NVLS branch of
the shared completion walk. A successor sees final sends at its head
and received results elsewhere, including ranks that never own a stripe.

[Records](Records.lean) and [Recheck](Recheck.lean) use the actual
collective record call or both typed resolver calls for a timer.
The shared identity table covers the required keys, maps them
injectively to bounded IDs and returns their byte sizes. The result
gives the ordered runs or identifies an overfull append, including
a successful local append before inbound overflow. Space in `u32`
for the prefix plus the entry bound and rank count suffices. Every
subsequent suffix preserves the stored IDs. [Imported](Imported.lean)
reads those records as typed role, host, waits and byte demand. It
takes the physical hosts and positive C4 split separately.

## Image validation and restart

[Index](Index.lean), [Bindings](Bindings.lean) and [Cover](Cover.lean)
model the indexed observations of the image validator. The importer
provides the actual rank and host table, group and channel counts,
sampled broadcasts, compute slots, stage and flow lookups and sorted
dependency runs. Common validation checks bounded unique IDs, carrier
and route consistency, destinations, predecessor ordering, counts and
byte totals. The group pass excludes orphan private timers and edges
to them from other groups. The proofs use the extracted position and
role checks. Injectivity and cardinality give complete coverage and
recover every channel's wire count. Entry checks recover the same
external waits at each rank across all stripes and exactly the required
internal dependencies. A wire always stays within its server and has
distinct physical endpoints.

[Permutation](Permutation.lean) and [Source](Source.lean) show why
the active head prefix and first stripe size suffice. The original
list can include unused heads and the nominal width can disappear in
a tail. The recovered profile preserves the actions, byte ranges,
sender sharing and waits. The structural checks use a placeholder
for the reduction time. [Physical](Physical.lean) separately checks
the actual timer and wire charges against one direct rail. The
importer supplies one positive link rate and a common two-hop
propagation cost via the switch, an even count of ns. The duration observation at
a size and sharing factor represents the charge computed from this
rate and the inferred reduction time.

[Clock](Clock.lean) recovers a unique positive reduction latency from
the first timer and checks every singleton duration. [Service](Service.lean)
checks that a positive packet size explains all observed transfers.
The least effective value inferred from the largest transfer also
works for smaller transfers whenever any common packet size does.
Rounding can hide the configured value. The map operations, selection
of its largest key, link traversal and binding the observations to
one image remain wrapper obligations.

[Cut](Cut.lean) uses the shared counted-progress invariant. At a
consistent cut the prerequisite check is equivalent to completion of
all required local ACKs and inbound byte frontiers. Event ordinals
determine the last prerequisite. Activated constant generators retain
their deadlines. A local completion uses that time directly and an
inbound notification adds its lane delay. The wrapper visits the
activated rows, takes the maximum over timed waits and records whether
a transport frontier lacks a timestamp. With every timestamp known
the release is exact. Ungated roots must agree on their offset.

[Frontier](Frontier.lean) proves that the interval updates over a
rank's entries accept exactly when one possible time of the last
untimestamped external wait explains every observed deadline. Each
reduction also includes its own timed contributions. Two gathers
with identical waits must start together. The image can lack enough
history to reconstruct the original external time. The claim is
consistency with the retained observations. It does not establish the
reachability of an arbitrary imported history. Absolute-time overflow
is a scheduling error. Common pending-event validation, runtime counter
updates, device sizing and event execution retain their own contracts.

## Checker and observed run

[Guard](Guard.lean), [GuardWitness](GuardWitness.lean) and
[GuardReplay](GuardReplay.lean) relate the checker to the independent
profile, including inferred layouts, private IDs, entry and exit waits,
counter updates and release cause. The manifest builder preserves its
incoming prefix and first lookup, count, size or duration failure.
The standalone progress log lacks the physical links and cannot
separate reduction from sender serialization. The replay equivalence
retains canonicalization, order, continuity, transport and global
checks. Index construction, mixed-group traversal and matching causes
across the whole stream are executable checks.

[Witness](Witness.lean) applies the results to the
[live fixture](../../../tests/fixtures/nvls_witness.toml). The host list is
`[3, 1, 0, 2]`, the heads are ranks 2 and 0, and the stripe lengths
are 65536, 65536, 16384 and 3617. The 24 notifications carry 906438
bytes in all. The 12 compute stages include four private timers and
two four-host groups. At 2400 Gbit/s the inferred packet size of 1201
and configured 1500 both round to 5 ns. All four successor timers
activate at 3022 ns.

[The CI check](../../CheckNvls.lean) compares the Scalar run with the
expected rows, physical delay splits, 36 raw join words, 64 progress
records and 32 release IDs and times. The fixture supplies the actual
plan, groups, ID table, capacity and rail facts. Rust capture, TOML
and JSON decoding, comparison code, GPU token recognition, backend
scheduling and GPU implementations are outside the refinement.
