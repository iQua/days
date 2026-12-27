# The index and the horizon of the multicore engine

This group is about two parts of [cpu.rs](../../../executor/src/cpu.rs). `OwnerFrontierIndex` finds the least pending time of the processes
of one worker. `next_horizon` is the rule by which the coordinator (`command_rounds` in [rounds.rs](../../../executor/src/cpu/rounds.rs)) chooses
the horizon of each round. Both are extracted
with the engine (`Time`, [roots.d/MC1](../Time/roots.d/MC1)). The [threat model](../../THREAT_MODEL.md) applies.

- **The index** ([Index.lean](Index.lean)). A state stands for a finite map from slots to pending least times (`entries`). `new` is the empty
  map, `update` sets or removes one entry, and `peek_min` returns the least entry in the order (time, node, slot). No call panics on a valid
  state, and each call leaves a valid state. `update` refuses a slot that does not exist, and changes nothing. `lower` sets the entry
  of a process to the time of a new event if it is earlier ([Seats.lean](../Round/Code/Seats.lean) of the group `Round`). Nothing is shown about
  `first_ns`. A worker passes its result to a hook, and no decision reads it.
- **The rule** ([Rule.lean](Rule.lean)). For the least pending time S, the least channel delay L and the end G, `next_horizon` returns S and
  `min G (S + L)`, with the sum capped at 2^64. It returns `None` exactly when nothing is pending before G.
- **The rounds** ([Rounds.lean](Rounds.lean), [Accepted.lean](Accepted.lean)). If the replies are right (`Reports`), this value is the
  horizon of the model (`globalHorizon`), which `Execution.horizon` and `accepted_rounds_exist` use
  ([Dispatch](../Dispatch/ASSUMPTIONS.md), [Accept](../Accept/ASSUMPTIONS.md)). `Coordinated` is the loop of the coordinator with right
  replies. For an accepted image, each such loop ends in the result of the serial run, and there is one (`accepted_coordinated`).

## What is not shown

- **The replies of the workers.** `Reports` is a premise of each round: each time in `minima` is the time of a pending event, and no event is
  pending before all of them. This group does not show that the replies of the threads meet it. [Round](../Round/ASSUMPTIONS.md)
  does (`ThreadCode.threads`). A worker reports the least of its own pending times and of
  the times of the events that it has just sent, so the premise is about the replies together and not about one worker. It includes the
  replies `Ready` before the first round, and that `minima` has the replies of the last round and no older ones.
- **The rounds of the threads.** That the workers perform the round of `Coordinated`: that each executes its processes up to the horizon in the
  command, sends the events for other processes, and merges what it receives before the next round. `RoundTo` is the round of the model.
  `ThreadCode.threads` of [Round](../Round/ASSUMPTIONS.md) proves that the threads perform rounds, in its own form (`Rounds`).
- **The use of the index.** That the slots of `entries` are the processes of a worker, each with its least pending time, is part of `Holds` in the
  group [Round](../Round/ASSUMPTIONS.md). `run_round` and `merge_batch` keep it.
- **The arguments of the rule.** `run_tapped` and `run_end` in `cpu.rs` compute L and G. They are read and not extracted. `least` and `ends` in `accepted_coordinated` say what they compute.
- **The other coordinators.** `cpu/partitioned.rs` and `safe_horizon.rs` have the same rule in their own text. Nothing here is about them.
- **The horizon of the caller.** `accepted_coordinated` needs a run that goes to the stop of its image (`full`), as `accepted_rounds_exist` does.
- **The counters.** Nothing is said about `heap_pops` and `physical_lp_probes`. They are metrics.
- **Memory.** That the allocations of `new` and `update` succeed.

## Library models

The extraction of these functions added five models to [FunsExternal.lean](../Time/FunsExternal.lean), which are trusted: `slice::first`,
`Vec::pop`, `usize::saturating_mul`, `>=` of pairs, and `from_residual` of `Option`, which is `?` on `None`.
[library_models.rs](../../../tests/library_models.rs) samples the first four.

## Witnesses

`index_case` ([Witness.lean](Witness.lean)) is a sequence of calls on an index with three slots, with two processes due at the same time, one that
has nothing left to do, and a slot that does not exist. `rule_case` has the four cases of the rule: a horizon from the least delay, one at the end
of the run, a run that is over, and a sum that meets the cap. `reno_coordinated` ([RoundsWitness.lean](RoundsWitness.lean)) meets all premises of
`accepted_coordinated` with the run of [RenoWhole.lean](../Accept/RenoWhole.lean). Both steps of that run are at one process, so its rounds do not
exchange an event.

[mutate-horizon.sh](../../mutate-horizon.sh) changes one line of the Rust for each theorem about the code, and the proof fails.
