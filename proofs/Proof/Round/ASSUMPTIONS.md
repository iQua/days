# The loop of a worker of the multicore engine

This group is about the loop in [rounds.rs](../../../executor/src/cpu/rounds.rs) that each worker of the multicore engine runs. [Code](Code)
proves what this loop does. `RunRound` and `MergeBatch` ([Shipped.lean](Shipped.lean)) are the statements. The [threat model](../../THREAT_MODEL.md) applies.

`run_round` ([Run.lean](Code/Run.lean)) and `merge_batch` ([Merges.lean](Code/Merges.lean)) prove them for the translated code. Both speak of a
call that returns `Ok`. That a call returns is not shown. HPCC is not covered.

## Premises about the code around the loop

- **`Pushes`**: a push on the binary heap of the standard library that returns has added its element. The contract of the heap that all proofs
  use says this only for a heap that still has room. A push without room panics or aborts in Rust and does not return, so this premise adds
  nothing about a run that goes on. It is a premise about a library, and no proof shows it. It is needed because the event list of a worker has
  no bound here, while the proofs about the serial engine have a bound of 512 events.
- **`Links`**: what the proofs need of the channels, the clock and the hooks for a viewer and for counters (`WorkerLinks` in the Rust). A send or a
  reply that reports success adds its message to what the worker has sent. The other calls send nothing. `emptied` removes the envelopes of a batch
  and leaves its other part. The implementation for threads is in [pool.rs](../../../executor/src/cpu/pool.rs). It is not translated, so this is read from its text and not proved.

## Witness

[Case.lean](Code/Case.lean) has a worker with two switches that meets all premises of `run_round`. Lean evaluates the call (`round_runs`): it returns
`Ok`, and the worker handles two events and sends one message to the other worker. `round_case` applies the theorem to this call.
