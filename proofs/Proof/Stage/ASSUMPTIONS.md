# Stage release and timers

[Spec](Spec.lean), [OrderSpec](OrderSpec.lean) and [HostSpec](HostSpec.lean)
define the admission conditions, observations and requests of one host.
The statements quantify over the arguments of the extracted functions,
including nonzero progress at an imported cut. The source roots
are in [Time](../Time/roots). [The manifest](group.toml) lists the checked
results and the real execution used in CI.

## Admission

[Feed](Feed.lean) describes a finite iterator by its ordered reads and its
end marker. A missing lookup is a read of an absent value. The caller
supplies the complete host and predecessor lists, including the same
slice for checking a join and visiting it. The surrounding Rust code
resolves the following inputs in [validate.rs](../../../executor/src/validate.rs).

- For `validate_stage_tables`, the library's `find` scans for the first
  failed predicate. The inputs to `canonical_stages` are the two lengths
  and an occupancy scan over the optional stages. [Admission](Admission.lean)
  proves that an accepted host either omits the table or has at least one
  stage and one slot per generator. A populated slot is in generator range.
- For `validate_stage_streams`, each membership bit is the ordered set's
  answer for the operation keys of the populated slots. The proof covers
  the key projection and the stream loop. The accepted bindings are
  strictly ordered by operation, refer to existing groups and use nonzero
  streams. Empty bindings satisfy the specification directly.
- For `validate_stage_dependencies`, the inline cases enumerate zero or
  one ID. A join uses the slice length and the result of
  `is_sorted_by(<)`. A failed slice yields the empty run. Successful
  checks give the declared length and strictly increasing IDs on both
  sides, with at least two IDs in each join. The flow index supplies the
  generator for each ID, its actual endpoints, role, completion status,
  total and inbound frontier as applicable. [Dependencies](Dependencies.lean)
  proves that every local parent is another stage at this source and
  every inbound parent is a collective directed here with both byte
  counts present. The two folds give exactly the local completion count,
  required and received byte sums, and the activation bit.
  `admitted_entry` uses C5's logical parent lists, the correspondence
  between those keys and the physical reads, and each receiver frontier
  bounded by its transfer size. The sums alone give no such individual bound.

## CTS slot validation

[Position](Position.lean) relates the executor position to the compiler's
four routing words. [Task identity](TaskIdentity.lean) follows the lookup
in the collective table and the record construction through to the
executor's `flow_position`. The two extractions share the task enum.
`readRecord` copies the other fields by name. The caller supplies the
index in the table and the stage's original message position or a grant
or data key of an enabled collective. Local notifications retain the
algorithm position. A consumption uses a compute record.
[Window](Window.lean) treats an inline key and a bounded stored run as
ordered lists. The extracted scan recognizes exactly an ordered
subsequence, including when keys from other connections intervene.

[Slots](Slots.lean) expresses the suffix as the specification's `through`
on consecutive indices. `window_spec` gives both directions of
`validate::rendezvous::window`. Each data flow needs its grant window.
On reuse, the sender must also wait for the prior send in that slot.
Without consumption the receiver's grant has exactly the previous
delivery window. With consumption the grant waits locally on the last
copy. `required_edges` picks out the old occupant at index `i - slots`.
For IDs in connection order, `validated_slots` takes a successful call
to `window` and gives the grant window and exact receiver release lists
from `RendezvousSpec.needs`. On the sender side it requires the old
occupant. It does not establish the entire acknowledgement list.
[The witness](SlotWitness.lean) checks both modes and five refusals.

The caller supplies a positive slot count, bounded join slices, a nonempty
grant prefix ending at this chunk, a data vector covering that prefix
and either zero or one copy per data chunk. The map walk that groups
these IDs, compares headers, checks first grants and copy chains and
folds the physical flows back to messages is tested in Rust.

## Progress and timers

- [Progress](Progress.lean) uses the local list length and the total inbound
  bytes. For an entry wait, C5's [EntryWaits](../Collective/DependencySpec.lean)
  identifies the parents. The counters must sum their completion bits and
  bounded byte frontiers. Under those conditions the extracted test succeeds
  exactly when every parent has finished its obligation at this host. This
  includes the empty lists. The caller supplies consistent tables, unique
  edges and the update for the correct successor. No counter has to start at
  zero. For a single update the affected counter must be within its target.
  A full counter suppresses the row. A waiting counter observes even a zero
  byte advance. A delta above the remaining bytes gives the checked error
  and leaves that counter intact.
- [Index](Index.lean) takes a terminating iterator over the current set of
  positions, strictly increasing and in range. Its read result must be the
  next entry, or the end of the set. For the table-level minimum, out-of-range
  slots have no stage and the view must contain exactly the releasable slots.
  The scan rereads the generator status and counts visits. The refresh
  theorem uses the ordinary set contract that an insert or removal changes
  just the designated slot. [Order](Order.lean) covers any finite sequence
  of these scans ending with no selection. Between scans the selected slot
  must be marked active, with the stage and blocked predicate preserved at
  every other slot. Then every initially eligible slot appears exactly once
  in strictly increasing order. Building the map, the no-view shortcut and
  the library implementations of iteration and mutation are outside it.
- [Transport](Transport.lean) uses H3's received-byte delta, the crossing of
  the final send frontier with a bounded ACK, and H4c's blocked generator,
  valid timing and reservation at start. The caller binds the selected
  generator, flow and descriptor, and supplies a waiting counter with room
  for the observed delta. The TCP result gives the H4c installation count.
  For RoCE, a gated H3 admission with a valid configuration gives a sender
  that has sent nothing. With the release anchor, armed flag and tick
  written, H3's status function supplies the new status, and the first tick
  is at the release. [Pacing](Pacing.lean) proves the extracted host writes for
  any RoCE generator without a controller of NSCC (`NsccProof.release_refines`
  is about one with it). It preserves every other field and requests the
  reserved pacing token at the release time. With space for a child, the
  emitter theorem covers origin sequence overflow, a non-increasing key
  and a successful append, including the cursor on each branch.
- [Start](Start.lean) covers the opening decision and timer start for every
  word input, including checked failures. The stop time is inclusive.
  An unrepresentable deadline fails first. A later representable deadline
  needs no payload. A live timer consumes one cursor step and emits one
  descriptor and one request. The proof reuses the executor's checked
  payload allocation. Disjoint IDs across hosts require the usual distinct
  host indices below the common width and a fresh cursor.
- [Expiry](Expiry.lean) checks status, payload and time. The caller dispatches
  the matching timer to the right generator and role. A valid origin satisfies
  event time = origin + source delay, even for an imported timer. Compute
  also has a checked early-time result. A notification emits the whole chunk
  once and keeps its payload for delivery. The request uses the target
  supplied by the caller. Arrival time must fit for a successful request,
  and the delivery function also has a checked overflow result. The arrival
  contributes one chunk. [Chain](Chain.lean) derives the expiry guard and
  origin for a timer returned by a successful start when the delivered event
  preserves the requested time and payload. The notification generator must
  retain the installed emission. Dispatch, physical delivery and event
  ordering belong to the executor.
- [Record](Record.lean) takes the actual stage, matching generator kind,
  pending cause and caller's context. It relates the key, ordinal, identity,
  progress, sender and timing fields of the Full record. An HPCC stage gives
  the record of a RoCE stage, with the MTU and the interval of its own pacer
  (`hpcc_record`): the record names the carrier and not its congestion
  control. The caller binds
  the cause to the prior snapshot. The release loop supplies the ordinal.
  A notification's lead plus lane must fit in a word. C4's [timer](../Nvlink/ASSUMPTIONS.md)
  supplies this bound when the lane is smaller than the planned delay and
  lowering copied the returned lead and lane. The original delay is then the
  exact Full duration. On import, the validator checks the sum even
  before activation. `admitted_notify_record` uses the existing
  [duration check](../Recursive/Notify.lean) to discharge this bound.
  Copying the fields and retaining them across cuts were checked at
  the call sites.

## One activation batch

[Calls](Calls.lean) specifies the four local callbacks of
[`Activation`](../../../executor/src/scalar/host.rs). The host projection
contains generators, stages, pending causes, mechanism records, children
and the next origin sequence. The wrapper must use the supplied host and
parent, store each returned value and leave the other buffers alone.
The successful calls have these obligations.

- `ready` uses the current S1 scan, looks up that position, runs
  `mark_active` and searches the cause index. The sorted suffix starts
  at the lower bound of the requested flow. Its entries point to valid
  positions for the same flow or to holes. One plus the suffix length
  fits in `usize`. [Frame](Frame.lean) proves the selected stage update
  and removal of just the first live match, preserving all other causes
  in push order. The caller supplies the sort and lower-bound contracts.
- `prepare` finds the unique generator for the flow and writes through
  its extracted mutable borrow. The frame theorem handles any replacement
  in that slot. The opening, TCP installation, RoCE and timer results
  above describe the individual operations.
- `record` uses the matching observation from [Record](Record.lean) and
  passes the loop's cause, activation flag and ordinal. In Full mode
  [Recording](Recording.lean) recovers the complete pending cause from
  the record and proves the append with room for one vector entry.
  Summary mode leaves the buffer intact.
- `publish` submits the prepared plan. [Publication](Publication.lean)
  uses H4c's TCP issue theorem with its timer, queue head, phase and
  capacity premises. A timer or pacer uses the shared child emitter.
  A stopped timer submits no child. Packet storage and the TCP wakeup
  decision are inputs to these calls.

[Loop](Loop.lean) inverts successful runs of both extracted Rust loops.
Each activation decreases the number of live causes. Moving unused causes
to the final iterator changes only cause storage. The iterator visits
the remaining nonempty slots in push order. [Batch](Batch.lean) derives
the increasing, exhaustive release order, the frame at every unselected
slot, and one spent cause per release. Full rows start at ordinal zero,
with unused causes after the releases. The ordered child lists concatenate
after the existing queue and advance the origin sequence by their total
length. These are success properties. They give no rollback or liveness
guarantee on an error or a missing callback result.

## LeanGuard and concrete evidence

[Replay](Replay.lean) proves implications of success for typed collective
progress, activated compute and notification rows, local timer causes and
logged delivery. A row with no inbound parents must have zero required and
post-event inbound bytes. A lookup linking a cause to an earlier activation
is a premise for the corresponding cross-row equalities. [Children](Children.lean)
covers the joined transport counter step, decoded timer sender views and the
timer and remote child comparisons. A timer child uses the supplied packet
lookup, dispatch stamp, host and allocated token. These results do not
authenticate a log, establish global joins or verify CSV handling.

[The integration test](../../../tests/stage_timers.rs) runs the compiler and
Scalar on [one workload](../../../tests/fixtures/stage_timers.toml). Its cuts
show a release at 10 ns, local completion at 11 and delivery at 120. The
remote child is emitted before the two local timers, which fire earlier.
One join retains an already completed parent. The last timers are due at the
stop and one nanosecond later. [CheckStage](../../../tests/CheckStage.lean)
matches six captured releases against [the typed witness](Witness.lean),
evaluates the extracted starts and checks seven real progress rows in order.
[HostWitness](HostWitness.lean) uses the two-parent join of flow 2. Only
flow 3 has finished at 91 ns. Flow 5 finishes at 92 ns. The witness checks
admission of the first cut and instantiates the batch theorem with the
sole ready slot projected to position zero at the second cut. It checks
the actual start, one Full row and the timer child due at 112 ns. The
finite callback playback rejects other arguments and orders.

## Trust and remaining scope

The extraction, machine words and kernel assumptions are in the
[threat model](../../THREAT_MODEL.md). This group adds no external model
for the stage functions. It uses the existing Aeneas slice and vector
models. The iterator, set, lookup and callback contracts above are caller
premises. There are zero known counterexamples within these premises.
An edited lead and lane of 2^63 ns each would overflow the Full duration.
The [blocked notification test](../../../tests/recursive_collectives.rs)
checks rejection of this pair and acceptance of a sum of exactly u64::MAX.

The concrete collection implementations, index construction, resolution
of a host view from the image, and wiring of the callback arguments and
write-backs are checked at the call sites and by integration tests.
Dispatch, future-event ordering and physical delivery belong to the
executor. The results concern requests and ordered host output.
