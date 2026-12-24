# A round of the multicore engine

The multicore engine cuts a run into rounds. In a round, each worker handles the events of its LPs (hosts and switches) that are before a common
horizon, and puts events for other LPs into messages. After the round, the messages are merged, and the next horizon is chosen. This group
proves that such a run ends in the state of the serial engine. The [threat model](../../THREAT_MODEL.md) applies.

## What is proved

`Shipped.multicore` ([Rounds.lean](Rounds.lean)) is the main theorem. It takes the run of the shipped serial driver on an accepted image, at any
point where all workers together have its state and no message is on the way. Then it takes the rounds of the workers. When `next_horizon`, the
shipped function, returns no further horizon, the serial run is at its end too, and all workers together have its last state: the packets, the
queues, the ports, the path choices, the pending events and the records.

"All workers together have the state" is `Whole` ([Whole.lean](Whole.lean)). It says, for each LP and its worker:

- The worker's state is the part of the serial state that belongs to the LP (`Part`, [Local](../Local/ASSUMPTIONS.md)).
- The worker of a host has the state of the host, and no replaced timer is left over from an earlier event.
- Its pending events are those of the serial engine for this LP, in the same order, without those that are still in a message.
- It counts exactly the transmissions of its own LP.
- It has a copy of a packet only for a reason: the LP transmits it, the packet waits there, an event of the LP brings it, or the worker pinned it at the
  start of the run.
- Each pinned packet is there, equals the packet of the serial engine, and has no path choice.
- Each message carries a pending arrival and an exact copy of its packet with its path choice. No event is in two messages.
- The records of all workers together are those of the serial engine: the totals, the observed packets, the departures and the arrivals. Each
  worker made the entries of its LPs, in the same order.

The theorem joins these parts:

| Part | Theorem |
|---|---|
| Between any two events, the serial state is in order: each packet has one place, and its entry counts its transmissions | `Shipped.settled` |
| The serial driver takes the steps before the horizon, and no step sends an event to another LP that is due before the horizon | `Shipped.steps`, `Shipped.course` |
| Each of the nine event handlers does on the worker's state what it does on the serial state | `Shipped.agree` |
| One event, one round and one merge keep `Whole` | `Once.turn`, `Whole.round`, `Whole.merge`, `Merged.whole` |

`RoundCase.whole` ([Case.lean](Case.lean)) is a state that satisfies `Whole`: two hosts and two switches with a queue pair, packets that wait,
packets in transmission, and an arrival in a message. `reno_serial` ([Accepted.lean](Accepted.lean)) is a run of the serial driver on an accepted image, one flow over one
switch: its steps before the first horizon meet all that a round needs of the serial engine.

## Premises of the main theorem

**For every run:**

1. **The serial run is one of the shipped driver on an accepted image** (`Shipped`, `Point`). `accepted_shipped` ([Accepted.lean](Accepted.lean)) proves both from the premises of
   `accepted_run`, the theorem about the serial engine ([Accept](../Accept/ASSUMPTIONS.md)). They include that the serial run returns without an error.
2. **The run has no Swift and no HPCC.** The theorem is stated for `SWIFT = false`, and `off` says that `HPCC` is false.
3. **The run goes to the stop time of the image** (`full`). A caller that stops it earlier is not covered.
4. **The workers start with the state of the image** (`P`, `W` and `form` at the first point). Each worker has the states, packets and events of its LPs and
   nothing else. No theorem shows this yet for the code that builds the workers.
5. **A worker keeps the timer packets of its hosts** (`pinned`). A queue pair has one packet that only its timers use. The worker of the host pins it for the whole
   run, and in a run with spraying only workers of hosts pin packets. No theorem shows this yet for the code that builds the workers.
6. **The coordinator gets the right two numbers** (`least`, `ends`): the least delay of all channels between LPs, and the stop time plus one. The code computes each of
   them in one statement, which is read here and not extracted.
7. **The workers do what a round says** (`Rounds`). In each round, `next_horizon` gets the least pending times of the workers. Each worker handles all events of its LPs
   before the horizon, in the order of their keys, and returns without an error (`Turns`). Then each message is merged once, by the worker of its LP
   (`Merged`). For the calls of one worker, `run_round` and `merge_batch`, the folder [Code](Code) proves this. The step from the calls of one
   worker to `Rounds` is about threads, channels and the loop of the coordinator. It is not proved yet.

**Only for a run with per-packet spraying.** In a run without it, nothing has to be shown for these. They speak of the serial engine alone:

8. **A data packet of a sprayed flow has its path choice in the table** while it waits at a host and when it arrives at an LP (`Spread`: `waits`, `comes`). A pause frame, a credit
   return or a stage message that arrives has none.
9. **Nothing of go-back-N arrives at a host** (`Spread`: `hears`). The validator refuses go-back-N together with spraying.
10. **Data starts at the source of its flow** (`Spread`: `starts`).
11. **A packet that goes to another LP without a transmission has no path choice** (`Unrouted`). Such a packet is a pause frame, a credit return or a stage message.

We read premises 8 to 11 against the Rust and found no exception, but no theorem shows them. Until then the theorem covers runs with spraying only under these premises.

## Premises about the handlers

`Shipped.agree` derives the premises of the theorems in [Local](../Local/ASSUMPTIONS.md) from the state of the round and from the serial run. This table says where each one comes from.

| Handler | Premise of the theorem in `Local` | Where it comes from |
|---|---|---|
| all nine | the worker's state is a part of the serial state | `Whole.part` |
| all nine | both engines run the same variant for spraying | `Shipped.sprayer` |
| start of a transmission, at a host and at a switch | no packet waits twice | `Shipped.settled` |
| | each waiting packet of a sprayed flow has its path choice | at a switch `Formed.routed`, at a host premise 8 |
| end of a transmission, at a host and at a switch | none besides the first two | |
| first packet of a source | nobody transmits the packet | `Whole.reason`, `Settled.quiet` |
| | the flow belongs to the host | premise 10, only with spraying |
| arrival at a host and at a switch | the worker does not transmit the packet, and the packet does not wait there | `Whole.counts`, `Settled.quiet`, `Shipped.settled` |
| | a control packet has no path choice | premise 8, only with spraying |
| arrival at a host | what the serial engine knows of selective repeat | `Backed.chosen` |
| | nothing of go-back-N | premise 9, only with spraying |
| arrival at a switch | the packet of a sprayed flow has its path choice | `Formed.routed` |
| pacing timer | nobody transmits the packet, and it does not wait | `Whole.reason`, `Shipped.settled` |
| | the packet has no path choice yet | `Shipped.unsent` |
| timeout | the worker has the packet of the queue pair's timers | premise 5 and `Whole.pins` |

## Runs with Swift

The statements `Agree`, `Whole.round` and `Whole.merge` cover Swift, and the main theorem does not. Two facts are missing. The first is that nobody transmits a
packet of Swift when it leaves its host (`Resting`): then a time stamp that the host writes into the packet changes no other copy. The second is that the handlers of Swift do the
same on the worker's state, which `Local` proves under premises that are not derived here.

## What is not shown

- **That the multicore engine returns.** The theorem says: if the serial run and all workers return without an error, then the results are equal. It does not say that a worker
  returns when the serial engine does.
- **The result of the run.** The theorem ends with the states of the workers. How the engine joins them to one `RunResult` is not covered.
- **Some tables of a run in `Full` mode.** `Part` leaves the tables of TCP, AQM and mechanism transitions free, and the list of path choices of packets that left. So the theorem says
  nothing about these rows. [Local](../Local/ASSUMPTIONS.md) says what else `Part` leaves free.
- **The hooks for a viewer and for planner tests**, which the default build does not have.

## Premises about the code around the loop

- **`Pushes`**: a push on the binary heap of the standard library that returns has added its element. The contract of the heap that all proofs
  use says this only for a heap that still has room. A push without room panics or aborts in Rust and does not return, so this premise adds
  nothing about a run that goes on. It is a premise about a library, and no proof shows it. It is needed because the event list of a worker has
  no bound here, while the proofs about the serial engine have a bound of 512 events.
