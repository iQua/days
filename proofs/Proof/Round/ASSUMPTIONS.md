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

## The threads

[Threads](Threads) states what a run of all threads does (`Threads`). The statement is not proved yet. `Shipped.threads`
([Serial.lean](Threads/Serial.lean)) has it as a premise: the threads then end in the last state of the serial engine. The functions of the loop are translated,
and the code around them in [pool.rs](../../../executor/src/cpu/pool.rs) and [cpu.rs](../../../executor/src/cpu.rs) is not. These parts of it are
read and assumed, for the default run (no partition, no viewer):

- **The channels** (`Pool::start`, `Delivered`). Each worker has one channel for commands, to which only the coordinator sends, and one for batches, to which
  the workers send, itself included. The coordinator has one channel for replies. The messages of a sender arrive in the order in which it sent them, and a
  message arrives at most once (`Arrived`). Nothing is assumed about time or about the order between senders.
- **The calls of a worker on its channels** (`WorkerChannels`, `Hears`), and those of the coordinator (`CoordinatorChannels`, `Leads`).
- **The thread of a worker** (`worker_thread`, `Worker.Thread`). It calls `open_worker` and `least_pending`, sets one counter to zero, sends `Ready`, calls
  `work`, and sends `Finished` with its processes.
- **The start of the coordinator** (`pool::coordinator`, `Coordinator.Thread`).
- **The start of a run** (`Placed`, and the premises about `nodes` and `stop` in `Threads`). `place_static_ownership` gives each process to one worker, and the
  placement names it. `run_end` refuses an end after the largest 64-bit time.

Only runs in which each thread returns `Ok` are covered. That a run ends is not shown. The assembly of the result from the processes (`assemble_result`) is not covered.

## Witness

[Case.lean](Code/Case.lean) has a worker with two switches that meets all premises of `run_round`. Lean evaluates the call (`round_runs`): it returns
`Ok`, and the worker handles two events and sends one message to the other worker. `round_case` applies the theorem to this call.
