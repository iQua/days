# Stage release and timers

[Spec](Spec.lean) and [OrderSpec](OrderSpec.lean) define one host's
observations. This increment covers individual decisions, updates and
requests. Its statements quantify over the arguments of the extracted
functions, including nonzero progress at an imported cut. The source roots
are in [Time](../Time/roots). [The manifest](group.toml) lists the checked
results and the real execution used in CI.

## What the caller supplies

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
  For RoCE, a gated H3 admission with a valid configuration and a first
  possible dispatch no later than release gives the unused clock and
  opportunity count. With the release anchor, armed flag and tick written,
  H3's status function supplies the new status and the clock lies on the
  release grid. The host writes and the outer activation loop remain open.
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
  progress, sender and timing fields of the Full record. The caller binds
  the cause to the prior snapshot and assigns ordinals. A notification's
  lead plus lane must fit in a word. C4's [timer](../Nvlink/ASSUMPTIONS.md)
  supplies this bound when the lane is smaller than the planned delay and
  lowering copied the returned lead and lane. The original delay is then the
  exact Full duration. Copying those fields and retaining them across cuts
  were checked at the call sites.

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

## Trust and remaining scope

The extraction, machine words and kernel assumptions are in the
[threat model](../../THREAT_MODEL.md). This group adds no external model
for the stage functions. The only collection contracts used by the search
are the iterator and set laws above. There are zero known counterexamples
within the stated premises and one known edited input outside the Full
duration premise. Two fields equal to 2^63 overflow their sum. A compiler
delay is a single u64 split into a lead and a lane. Ordinary execution and
unedited cuts keep those two fields unchanged.

The three runtime table, stream and dependency validators remain tested.
The proofs do not yet establish that validation implies every premise.
The host wrappers' table lookups and writes, pending-cause selection, ordinal
increments, preservation of the activation frame and concatenation of children
remain tested as well. The CI fixture observes those effects. No liveness
claim follows from a successful local check.
