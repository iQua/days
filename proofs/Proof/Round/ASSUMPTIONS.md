# The loop of a worker of the multicore engine

This group is about the loop in [rounds.rs](../../../executor/src/cpu/rounds.rs) that each worker of the multicore engine runs. [Code](Code)
proves what this loop does. `RunRound` and `MergeBatch` ([Shipped.lean](Shipped.lean)) are the statements. The [threat model](../../THREAT_MODEL.md) applies.

## Premises about the code around the loop

- **`Pushes`**: a push on the binary heap of the standard library that returns has added its element. The contract of the heap that all proofs
  use says this only for a heap that still has room. A push without room panics or aborts in Rust and does not return, so this premise adds
  nothing about a run that goes on. It is a premise about a library, and no proof shows it. It is needed because the event list of a worker has
  no bound here, while the proofs about the serial engine have a bound of 512 events.
