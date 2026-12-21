# Ring broadcast

## Result and order

[Spec](Spec.lean) models the intracommunicator result of MPI 4.1 §6.4.
The root owns the input. Each other rank receives the same byte string.
MPI leaves the algorithm open. NCCL
[`runRing` at 73cf1122](https://github.com/NVIDIA/nccl/blob/73cf112295c33aee2b895f329f592f2a9b4b0f97/src/device/broadcast.h#L14-L64)
fixes the three roles on each channel. A root sends to its successor.
A relay receives and then sends. The last receiver stops at the edge
before the root.

[Data](Data.lean) follows the symbolic source through each channel.
After hop `d`, precisely the first `d+1` positions from the root
have the stripe. Every byte belongs to one stripe. [Volume](Volume.lean)
proves `c(n−1)` sends, `(n−1)S` payload bytes, at most `S` sent
by any rank and exactly `S` received by every nonroot. The channels
can overlap. Flow IDs follow channel and sender rank, independent of
delivery order. Step counts hops starting at one. With one rank there
is no transfer and no successor can list the group.

Days models traffic and timing. The proof uses source labels for bytes.
There are no tensor values, local copy times or GPU primitives. Each
channel carries one transfer per hop. The last stripe receives the
remainder. [Carrier](Carrier.lean) reads the emitted source, target,
transport and byte count and applies the extracted server-locality
decision. The existing [local delay](../Nvlink/ASSUMPTIONS.md),
[duration](../Recursive/Notify.lean), transport and scheduling contracts
still apply. Headers, ACKs and retransmissions are outside these payload
counts.

## Declarations and expansion

The TOML wrapper decodes `root_rank` as a zero-based rank. It stores
rank plus one in a nonzero word so omission stays distinct from zero.
The largest `u32` cannot be a valid rank. A broadcast set uses the
same root in every member. Even an empty set checks that the declared
rank is smaller than `flow_count`. Only a broadcast canonicalizes
`after = []` to omission and singleton lists to their one name before
key comparison. The captured declaration carries the ordered names.
Conflicting algorithms, sinks and sizing options are refused.

[Declaration](Declaration.lean) applies the common endpoint and
participant decisions, including configured host order on omission.
The wrapper checks that explicit channels use explicit sources and
maps each supplied host through the dictionary of distinct sources.
The dictionary returns its position or reports absence, and the
wrapper preserves the output order. `order_iff` and `inverse_accepted`
relate that correspondence to host permutations. [Inverse](Inverse.lean)
checks the extracted array scan, including the new slot, the first bad
rank and the final inverse. `Calls` ties each stored table to that call,
or the empty vector to a single implicit identity order. Source
parsing, the host dictionary, storing the fields and selecting the
algorithm remain interfaces. [Admission](Admission.lean) checks the
actual fit decision. [Parameters](Parameters.lean) proves that decoding
the root and consecutive rank lists in the shared dependency model
recovers the admitted profile.

[Geometry](Geometry.lean) and [Path](Path.lean) prove every lookup,
widened calculation and terminal decision in the producer. The root
entry slice comes from `plan::entry_hosts`. Group lookup retains every
host for successors. [Expand](Expand.lean), [Rooted](Rooted.lean) and
[Conformance](Conformance.lean) compose stage count, rank lookup, the
call of `identities::collective` and append to an arbitrary prefix.
An overflowing external byte sum refuses at the first affected send.
[Completion](Completion.lean) proves the corresponding channel loop
for an arbitrary predecessor list, including repeated names reached
through different paths, zero local sends and checked inbound addition.

The schedule and admission decision allow `n,c < 2^32`, `c(n−1) < 2^32`
and `c ≤ S < 2^64`. The composition through the common compiler also
uses its [resource and table contracts](../Collective/ASSUMPTIONS.md).
It assumes `n ≤ 2^31`, `n² ≤ usize::MAX`, enough room for the initial
flow vector plus the exact count, and both entry list lengths plus
`2^31` below `usize::MAX`. The rank and square premises belong to that
proof interface. The broadcast fit test alone does not imply them.
Allocation must succeed. The named plan answers for all descriptors,
tables, ranks, group names, heights and typed ordinals must agree.
Named and anonymous dependents share the same entry model.

## Resolved IDs, import and restart

[Keys](Keys.lean) assumes an injective assignment of the keys in scope
to IDs, consistent ID lookups and the correct byte totals for current
and external inbound flows. Let `L` bound the combined number of local and
inbound entry keys at each rank. Before recording a stage, the join prefix
length plus `max(1,L)` must fit `usize`. The one accounts for a relay's
single receipt. If that sum fits `u32`, `Resolved.fits` proves success.
Above this sufficient bound `Resolved` also covers refusal at the first
overfull run. Metal and CUDA separately reject stages with more than
65,535 local predecessors.

[Records](Records.lean) and [Recheck](Recheck.lean) apply the actual
`record` call to each emitted input. The common resolver checks the
IDs, appends local then inbound words and reports a refused join with
the prefix already written. The successful runs remain readable
after any later suffix. `Activated` gives the initial counts and the
gate at every consistent cut. The byte total of a key agrees with the
corresponding flow. For each recorded identity `Imports.indexed_passes`
also reconstructs the relay lookup from the same schedule and discharges
the row checks with a fresh channel tag. The ID table, final ordering
and group lookup functions are inputs to these theorems.

[Cut](Cut.lean) takes local completion and delivery ordinals consistent
with the cut. Each first hop passes its prerequisite check exactly when
the root has reached the last required completion or delivery in host
event order. Empty waits already pass at the initial cut. The transport
determines when a packet issues. A relay has zero local credits, one
inbound ID and precisely that receiver frontier. A direct successor
listing the broadcast and starting at the terminal host has the final
incoming key for that channel exactly once, including when it lists
other parents. The shared
[release invariant](../Trees/Release.lean) counts completed local IDs
and sums bounded, in-order receiver frontiers. Its update rules assume
one fresh completion per local ID and each positive advance within
the remaining bytes. Tied events use their executor order.

[Cover](Cover.lean) proves the indexed import decisions accept exactly
schedules over the supplied table. The recovered root and order from
the root are unique for the indexed group. Rotating the written order
preserves its path. The original order remains visible in `groups.csv`
and can affect the canonical ordering of groups.
The position index supplies contiguous columns, totals, stage bounds
and metadata. Host, generator, role and single-inbound lookup refer to
the same image. [Scan](Scan.lean) and [Layout](Layout.lean) check the
gap, step and host-slot decisions. The host sort returns a sorted
permutation. [Index](Index.lean) constructs this interface from the
schedule. [ReadBack](ReadBack.lean) checks each observed row and
predecessor at its actual flow ID. The outer map traversal, construction
of the indexes, transport uniformity scan and common structural checks
remain interfaces to the extracted decisions. The same-server outcome
and route must match the physical topology.

An image alone supplies no source declaration. It can express a
different valid order or a structurally complete external gate that
does not satisfy the source requirement for a listed compute group.
The compiler and group manifest separately check those rules. The
import theorem concerns the internal schedule, with external exits
and progress subject to the common image checks.

## Checker and observed run

[Guard](Guard.lean), [GuardWitness](GuardWitness.lean) and
[GuardReplay](GuardReplay.lean) relate the LeanGuard permutation,
expansion, exit, gate and progress decisions to the independent model.
The caller supplies valid rank tables, the preceding gate lookup,
carrier and canonicalized log. Whole-file parsing, ordering, global
causality, coverage, notification and delivery checks run as executable
predicates. A ring or all-to-all entry with only incoming waits needs
evidence of a broadcast delivery to its own host. A standalone progress
trace omits ungated sends. An ungated two-rank broadcast can therefore
leave no record of that delivery. The witness checker recovers it from
the manifests. At an entry with an unlogged RoCE sender, standalone
replay uses the sender's segment size when it identifies the silent
predecessor and observes sequence zero. `entry_mtu` assumes that
lookup succeeded. The standalone exporter stores one inbound fabric
`(MTU, pacing interval)` per compute stage. It ignores local notifications
and uses `(0, 0)` for TCP. It refuses a mix of TCP and RoCE on one join
or two RoCE transfers with different pairs. The witness checker accepts
the mixed TCP and RoCE case.

[Witness](Witness.lean) discharges the compiler and table premises for
[the captured scenario](../../../tests/fixtures/broadcast_witness.toml).
Rank 2 on host 1 sends 5,003 bytes on two channels. The terminal rank
on host 3 contributes the two inbound IDs 0 and 6 to the final timer.
The test compares all eight transfers, both timer rows, both join
words and 40 progress records. Two transfers use local notifications
and six use TCP. [CheckBroadcast](../../CheckBroadcast.lean) consumes
the live capture. Trace emission and serialization, the simulated
transport and GPU execution remain outside the Lean proof.
