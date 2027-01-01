# A round of the multicore engine

The multicore engine cuts a run into rounds. In a round, each worker handles the events of its LPs (hosts and switches) that are before a common
horizon, and puts events for other LPs into messages. After the round, the messages are merged, and the next horizon is chosen. This group
proves that such a run ends in the state of the serial engine. The [threat model](../../THREAT_MODEL.md) applies.

## What is proved

`Shipped.multicore` ([Rounds.lean](Rounds.lean)) is the main theorem. It takes the run of the shipped serial driver on an accepted image, at any
point where all workers together have its state and no message is on the way. Then it takes the rounds of the workers. When `next_horizon`, the
shipped function, returns no further horizon, the serial run is at its end too, and all workers together have its last state: the packets, the
queues, the ports, the path choices, the switch memories, the pending events and the records. The theorem covers the
combinations the validator allows, including Adaptive, per-packet spraying, PLB, Swift and HPCC. It also covers TCP with
SACK, ports that trim and ports that mark at departure.

`accepted_multicore` ([Multicore.lean](Multicore.lean)) begins at the start of a run. `scalar::TransitionState::new` returns the state of the serial engine, and
`new_local` returns the state of the worker of each LP. If the loader gave each LP the right packets, then the workers together have the state of the serial engine
(`Opening.opens`, `Opening.whole_start`), and the main theorem applies. It covers the same runs as the main theorem.

`loaded_multicore` ([Setup/Workers.lean](Setup/Workers.lean)) begins at the calls of the loader ([start.rs](../../../executor/src/cpu/start.rs)). The coordinator calls `share_all`, which collects a share for each LP, and
deals the LPs to the workers. Each worker calls `build_owned_lps`, which makes the processes of its own LPs. If these calls return `Ok`, then the states, packets and events of all processes are the ones that
`accepted_multicore` asks for. The section on the loader below says what it proves.

`accepted_threads` ([Engine.lean](Engine.lean)) joins all parts of this folder, from the accepted image to the last state of the threads. The coordinator collects the shares, `deal`
gives the LPs to the workers, and each worker makes the processes of its LPs and runs a thread. If the serial run, the loader, the placement and all threads return without an error, then the processes of all workers together have the last state of the serial engine, and
the coordinator has these processes. Its premises about the code between the loader and the threads are in the section on the threads, and those about the serial engine in the section on the serial engine.

`EndCode.same_result` ([End/Same.lean](End/Same.lean)) goes on to the results. The serial engine sorts the events that are left and calls `finish`, and the multicore engine calls `assemble_result`
([end.rs](../../../executor/src/cpu/end.rs)) on the processes of the coordinator. If both return, then their two `RunResult`s are equal, in each field and in the order of each list. The section on the result says how.

"All workers together have the state" is `Whole` ([Whole.lean](Whole.lean)). It says, for each LP and its worker:

- The worker's state is the part of the serial state that belongs to the LP (`Part`, [Local](../Local/ASSUMPTIONS.md)).
- The worker of a host has the state of the host, and no replaced timer is left over from an earlier event.
- Its pending events are those of the serial engine for this LP, in the same order, without those that are still in a message.
- It counts exactly the transmissions of its own LP.
- It has a copy of a packet only for a reason: the LP transmits it, the packet waits there, an event of the LP brings it, or the worker pinned it at the
  start of the run.
- It has each packet that one of its pending events brings.
- Each pinned packet is there, equals the packet of the serial engine, and has no path choice.
- Each message carries a pending arrival and an exact copy of its packet with its path choice. No event is in two messages.
- A switch holds its own memory at local slot zero. The serial memory at any index that belongs to no switch
  still equals the image entry, including absent entries (`Whole.unowned`).
- A transmitting worker can retain an older adaptive choice if the next switch has already processed the arrival.
  Its completion is pending at the earliest time, within the inclusive stop (`Whole.earlier`). The new choice
  is the one used by the worker that processed the arrival.
- "The serial state" in this list is the serial state without what is still in a message: the SACK blocks or Falcon bitmap of a reply, and in a run with HPCC the telemetry records
  (`Behind`, [Behind.lean](Behind.lean)). When no message is on the way, it is the serial state itself.
- The records of all workers together are those of the serial engine: the totals, the observed packets, the departures and the arrivals. Each
  worker made the entries of its LPs, in the same order.

The main theorem joins these parts:

| Part | Theorem |
|---|---|
| Between any two events, the serial state is in order: each packet has one place, and its entry counts its transmissions | `Shipped.settled` |
| The serial driver takes the steps before the horizon, and no step sends an event to another LP that is due before the horizon | `Shipped.steps`, `Shipped.course` |
| With spraying, each packet that waits or arrives has the path choice that it needs, and no other kind of packet has one ([Sprayed.lean](Sprayed.lean)) | `Shipped.lined`, `Shipped.comes`, `Shipped.plainly`, `Shipped.unrouted` |
| For Swift and NSCC, no other LP transmits a packet that waits at a host and starts service there. The departure stamp changes no other copy ([Leaving.lean](Leaving.lean)) | `Shipped.alone`, `Shipped.plain`, `Shipped.selective` |
| Each of the nine event handlers does on the worker's state what it does on the serial state | `Shipped.agree` |
| With HPCC, the messages of a round carry exactly the telemetry records that the serial engine has already installed at another LP, and no call of the round reads one of them | `Behind`, `Ferried.mails`, `Settled.unsent` |
| The messages of a round carry exactly the SACK blocks and Falcon bitmaps that the serial engine has already moved to another LP, and no call of the round reads one of them | `Behind`, `Behind.takes`, `Behind.notes`, `Settled.undue` |
| One event, one round and one merge keep `Whole` | `Once.turn`, `Whole.round`, `Whole.merge`, `Merged.whole` |

## Cases

- `RoundCase.whole` ([Case.lean](Case.lean)): a state that satisfies `Whole`, with two hosts and two switches, a queue pair, packets that wait, packets in transmission, and
  an arrival in a message.
- `reno_serial` ([Accepted.lean](Accepted.lean)): a run of the serial driver on an accepted image, one TCP flow over one switch. Its steps before the first horizon meet all
  that a round needs of the serial engine.
- `reno_multicore` ([RenoRounds.lean](RenoRounds.lean)): the whole of `accepted_multicore` for that image. Lean evaluates the shipped code of its six workers: the states that they
  start with, and one round, in which the source handles two events and the worker of a switch port merges a message. All premises hold, and the theorem gives the last state
  of the serial engine.
- [`sack_multicore`](SackShort/Rounds.lean) applies `accepted_multicore` to
  [SackShort.toml](../../../tests/accept/SackShort.toml). The lookup of flow 0 returns its SACK
  scoreboard. The source receives the resident segment and the ordinary ledger starts empty.
  The two serial calls and the source worker start one transmission. The other workers are idle
  until the merge delivers the message to port 3. The next event is at 1000 ns, past the stop at 499 ns.
- `reno_loaded` ([Setup/RenoCase.lean](Setup/RenoCase.lean)): the whole of `loaded_multicore` for the same image and the same round. One worker has all six LPs. Lean evaluates the shipped loader (`shares_eq`,
  `lps_eq`): it returns six processes with the states of `reno_multicore`, and it pins no packet.
- `spare_case` ([Setup/SpareCase.lean](Setup/SpareCase.lean)): the shipped loader on the image of `tests/accept/GoBackN.toml`. Its one packet is the timer packet of a queue pair. Nobody
  sends it, and an LP pins it.
- `three_placed` ([Setup/DealingCase.lean](Setup/DealingCase.lean)): the premises of `dealt_run` for the slots of three processes with the loads 1, 5 and 3, and two workers. Lean evaluates the shipped `deal` and
  `locate`, with the sort by load in each order that it could start from. The first worker gets the process with the load 5, and the second gets the other two.
- `spray_multicore` ([SprayTcp/Rounds.lean](SprayTcp/Rounds.lean)): the whole of `accepted_multicore` with `SPRAY = true`, for the image of `tests/accept/SprayTcp.toml` with its
  stop at 499 ns ([SprayShort.lean](../Accept/Images/SprayShort.lean)). It has one TCP flow over two paths, and twelve LPs. Lean evaluates the shipped code of the two serial
  steps and of the workers. In the round, the host draws the path choices of its first two packets and sends the first one to a switch port, and the worker of this port enters
  the packet with its path choice.
- `swift_multicore` ([SwiftRun/Rounds.lean](SwiftRun/Rounds.lean)): the whole of `accepted_multicore` with `SWIFT = true`, for the image of `tests/swift_image_witness.toml` with its stop
  at 499 ns ([SwiftShort.lean](../Accept/Images/SwiftShort.lean)). It has one Swift flow and six LPs. Lean evaluates the shipped code of the two serial steps and of the workers. In the round,
  the worker of the host handles the pacing timer with the handlers for Swift, puts the sender into the line at the card, and puts the pinned timer packet back. Then the start builds the first
  Swift packet, marks it as departed and sends it to a switch port, whose worker enters it. The run has only this one round: no receiver of Swift and no switch port handles an event in it.
- `hpcc_multicore` ([Hpcc/Case.lean](Hpcc/Case.lean)): the whole of `accepted_multicore` with `HPCC = true`, for the image of `tests/accept/Hpcc.toml` with its stop at 1499 ns
  ([HpccShort.lean](../Accept/Images/HpccShort.lean)). It has one queue pair and six LPs. Lean evaluates the six steps of the serial driver, and the shipped loops of two workers and of the
  coordinator, so the case is one for `ThreadCode.threads` too. In the second round, a switch port of worker 0 starts to send a packet and makes a telemetry record for the next port, which is
  at worker 1. `record_travels` says that the record goes through a batch, and that worker 1 installs it: the table of the port is empty at the start and has this record at the end, as in the serial
  engine.

## Premises of the main theorem

1. **The serial run is one of the shipped driver on an accepted image** (`Shipped`, `Point`). `accepted_shipped` ([Accepted.lean](Accepted.lean)) proves both from the
   premises of `accepted_run`, the theorem about the serial engine ([Accept](../Accept/ASSUMPTIONS.md)). They include that the serial run returns without an error.
   `Shipped.proves` says what each handler does from the model states that this run reaches from its start (`Prior`), and this is so for every image. Before Falcon
   was added, it said so for every model state that agrees with the Rust state (`Synced`). It changed because the proofs of Falcon's steps need the earlier calls of the run.
2. **Each table that messages add to is in the order of the packets, with one record for a packet** (`clear`, `Clear` in [Behind.lean](Behind.lean)). The searches of the code need this. The
   tables are those of SACK blocks or Falcon bitmaps and, in a run with HPCC, those of telemetry records. `accepted_ahead` ([Ahead.lean](Ahead.lean)) proves it for the telemetry records at the start of a run
   on an accepted image. For the SACK blocks it is a fact about the Rust map. For Falcon host tables it follows from `Accepted.bitmap_order`. Each round keeps it.
3. **The run goes to the stop time of the image** (`full`). A caller that stops it earlier is not covered.
4. **The workers start with the state of the image** (`P`, `W`, `form`). Each worker has the states, packets and events of its LPs and nothing else.
   `Opening.opens` proves this from what the loader gives to each LP, see the next section.
5. **A worker keeps the timer packets of its hosts** (`pinned`). A queue pair has one packet that only its timers use. The worker of the host pins it for the whole
   run, and in a run with spraying only workers of hosts pin packets. `Opening.opens` proves this too.
6. **The coordinator gets the right two numbers** (`least`, `ends`): the least delay of all channels between LPs, and the stop time plus one. The code computes each of
   them in one statement, which is read here and not extracted. The Rust tests fail for each of four planted changes there: the largest delay, a channel left out, and a
   stop time that is one too early or one too late.
7. **The workers do what a round says** (`Rounds`). In each round, `next_horizon` gets the least pending times of the workers.
   The LPs share the port flag of their image. Each worker handles all events of its LPs
   before the horizon, in the order of their keys, and returns without an error (`Turns`). Then each message is merged once, by the worker of its LP
   (`Merged`). `ThreadCode.threads`
   proves `Rounds` for a run of the threads, see [The loop of a worker, and the threads](#the-loop-of-a-worker-and-the-threads).
8. **For the Swift dispatcher** (`pairs`, `SwiftPairs` in [Swifts.lean](Swifts.lean)) each Swift flow has Swift state
   at both ends. Each Falcon flow reaches a Falcon receiver. Each pacing token belongs to a generator of the
   corresponding kind. [`swift_pairs`](Multicore.lean) derives these facts and the startup conditions for the
   Falcon handlers from the accepted image and loader.

## Premises at the start of a run

`accepted_multicore` replaces premises 4, 5 and 8 by premises about the loader and the image:

1. **The loader gives each LP its packets** (`Handed`, [Start.lean](Start.lean)):
   - each packet that waits at the LP (`waits`), and no packet without a reason (`reason`): it waits there, the LP transmits it, an event of the image brings it, or the worker
     pins it;
   - each packet that an event of the image brings to the LP (`brings`);
   - only packets that the serial engine keeps too (`known`);
   - for a host, the timer packets of its queue pairs and of its senders with BBR, pinned (`tokens`), and the TCP segments of its flows (`segments`);
   - a pinned packet is there, and nothing sends it anywhere (`pins`). With spraying, only hosts pin packets (`hosts`).

   `loaded_multicore` has the calls of the loader in the place of this premise and of the next one.
2. **`new_local` returned the states of the workers**, for an iterator that returns the packets of the LP one after the other (`locals`).

Each table of SACK blocks lists its replies in ascending order of the packet. This is not a premise: `sack::take` in the validator compares neighbouring keys, and
`Accepted.option_order` ([AcceptedOptions.lean](../Accept/AcceptedOptions.lean)) reads the order from it. The image of `configs/tcp_sack.toml` has such tables
(`sack_covered`, [SackImage.lean](SackImage.lean)).

There is no premise on the number of packets. A packet store takes at most 2^30 packets, and one more insertion panics. So if `new` or `new_local` returned, each insertion had room
(`StoreProof.store_insert_room`).

In a run with spraying, the proof also needs that a packet in transmission has its arrival among the events of the image (`Arriving`). This is not a premise: the validator refuses a completion
without the arrival of its packet, and `arrives` ([Opens.lean](Opens.lean)) proves it for each accepted image.

### Falcon at a cut

The source pins the pacing token. The second pass of the loader reads the flow targets and pins each
ACK token at the receiver ([Setup/Ack.lean](Setup/Ack.lean) and [Setup/Timers.lean](Setup/Timers.lean)).
These tokens stay at their owners even when no such timer is armed. The handler choice for the
destination follows from the receiver table. `falcon_targets` obtains the row both for a generator
and for a saved packet.

`Accepted.option_order` covers the TCP host tables and the shared switch tables. At a host
the Falcon bitmap table is separate, and `Accepted.bitmap_order` proves its order.
`accepted_clear` uses the two facts to start the filters on the mail.

`Shipped.initial_prior` derives an empty prefix at startup. `Shipped.steps` and `Shipped.course` carry
the prefix up to the next horizon. The induction in `Shipped.multicore` uses it to justify the next
serial calls, even if the run began from a saved image. `accepted_multicore` and `accepted_threads`
supply the base case. The caller supplies no earlier protocol history for these results.


## The serial engine

`accepted_threads`, `EndCode.accepted_last` and `EndCode.same_result` speak of the three calls that `run_scalar_event_loop_inner` ([scalar.rs](../../../executor/src/scalar.rs)) makes: `TransitionState::new` returned a
state (`new`), `ScalarFutureEvents::load` returned a queue with the events of the image (`load`), and `drive` returned `Ok` (`loop`). The other theorems of this folder have the list of the calls of `drive` as a
premise (`calls`). `looped` ([Loop.lean](Loop.lean)) proves that a `drive` that returned has such a list. The model reads the marks of the packets from the list. No table of the validator and no part of
the event queue depends on them ([Loop.lean](Loop.lean), [Marks.lean](../Dispatch/Marks.lean)), so these premises do not name the list.

Beside the three calls, two premises about the serial engine are left:

1. **The tables of links and channels** (`t`, `tables`, `tabled`) are those that the validator checked. [Accept](../Accept/ASSUMPTIONS.md) says what is read there.
2. **Memory** (`LiveStorage`): at each step, the events in the queue and the new ones together are at most `usize::MAX`.

These lines of `scalar.rs` are read and not proved: `run_scalar` and `run_scalar_with_observations` pass their arguments on and call `finish`. `run_scalar_event_loop` calls the variant for the result of
`handlers`, and this result is one of the conditions of `Accepted`. `run_scalar_event_loop_inner` passes the result of each call to the next one, and at the end it calls `into_sorted_vec`.

## The loader

The loader has two parts. The coordinator calls `share_all`. It goes through the events, the ports and the packets of the image and collects a share for each LP: its events, its packets, the packets that it
pins, and the TCP segments of its host. Then the coordinator deals the slots of the LPs, and each worker gets the shares of its own slots. The worker calls `build_owned_lps`, which calls `new_local` for each of
these shares and so makes the processes. All functions of both parts are translated, and [Setup](Setup) proves what they return:

| What | Theorem |
|---|---|
| The workers together have one process for each node, each with the state that `new_local` returned for its share | `SetupProof.built` (`Complete`), `SetupProof.node_order` |
| An LP has the packets that an event brings it, that wait there or that it transmits, and those that it pins | `SetupProof.Share` (`has`, `pins`) |
| Its event list got each event of the image for this LP by one call of `insert`, and no other event | `SetupProof.Share` (`futures`) |
| Each timer packet is named by exactly one host, and it is pinned there. For the packet of BBR's departure events, this is the host with the row of BBR (`departs_at`, from `Accepted.ticking`) | `SetupProof.named`, `SetupProof.named_once` |
| Some LP pins each packet that the serial engine keeps and that goes nowhere, so no packet of the serial engine is lost | `SetupProof.spare_pinned` |
| The shares of an accepted image are what the workers need | `SetupProof.handed_of`, `SetupProof.started` |

Between the two parts, `deal` gives the LPs to the workers, and `locate` writes the table that names the worker of each LP and its place there (`StaticPlacement`). They work on pairs of a slot and the number of
its node, not on processes. `SetupProof.dealt_run` ([Setup/Dealing.lean](Setup/Dealing.lean)) proves both: the lists of the workers together have each slot once, and `owner_of` finds each slot where it is. A worker opens
its processes in the order of its list, so `owner_of` finds the processes too (`RoundProof.begun`, [Engine.lean](Engine.lean)). This holds for all loads, for any number
of workers, and for a run over several partitions. The sort by load may leave processes of equal load in any order. That the load is shared well is not a part of the theorem, because no result depends on it.

These premises are left. They are read from `place_static_ownership` ([cpu.rs](../../../executor/src/cpu.rs)) and `worker_thread` ([pool.rs](../../../executor/src/cpu/pool.rs)):

1. **The run has all LPs** (`every`). `owned` accepts each slot, as in `run_tapped` (`cpu.rs`). A run over several partitions is not covered.
2. **The list that is dealt has each slot with the number of its node**, in the order of the image (`all`, `Numbered`).
3. **`deal` gets this list, `locate` gets the result of `deal`, and worker `w` gets list `w`** (`deals`, `locates`, `starts`).
4. **A worker gets the shares of its slots, in the order of its list** (`gives`, `Given`). The code takes each share out of the list with `mem::take`, which leaves an empty one. `deal_run` proves that each slot
   is in one list only, so each share is taken once and is the one that `share_all` collected.
5. **Each worker calls `build_owned_lps` with these shares**, and the call returns `Ok` (`opens`).

## Premises about the handlers

`Shipped.agree` derives the premises of the theorems in [Local](../Local/ASSUMPTIONS.md) from the state of the round and from the serial run. This table says where each one comes from.

| Handler | Premise of the theorem in `Local` | Where it comes from |
|---|---|---|
| all nine | the worker's state is a part of the serial state | `Whole.part` |
| all nine | both engines run the same variant for spraying | `Shipped.sprayer` |
| start of a transmission, at a host and at a switch | no packet waits twice | `Shipped.settled` |
| | each waiting data packet or reply of a sprayed flow has its choice | at a switch `Formed.routed`, at a host `Shipped.lined` |
| start of a transmission, at a host | the flow of each sender of the host starts there | `Shipped.roots` |
| | a departing NSCC ACK enables the selective flag on both engines | `Shipped.flags`, `Shipped.selective`, `ack_ends` |
| | the sprayer knows the flows of the image, only with spraying | `Still.choosing` ([Dispatch](../Dispatch/Choices.lean)), a fact about the serial state |
| start of a transmission, at a host and at a switch | no packet has a saved length (a switch that cuts a packet saves the length while the switch before it still sends) | `Backed.dry` |
| | a packet with SACK blocks goes to another LP | `Shipped.away` |
| end of a transmission, at a host and at a switch | a packet with a saved length has one sender | `Settled.single` |
| first packet of a source | nobody transmits the packet | `Whole.reason`, `Settled.quiet` |
| | the flow belongs to the host, only with spraying | `Shipped.sources` |
| arrival at a host and at a switch | the worker does not transmit the packet, and the packet does not wait there | `Whole.counts`, `Settled.quiet`, `Shipped.settled` |
| | a pause frame, a credit return or a stage message has no path choice | `Shipped.plainly` |
| arrival at a host | what the serial engine knows of selective repeat | `Backed.chosen` |
| | a packet of a pair with go-back-N has no path choice, only with spraying | `Shipped.unchosen` |
| arrival at a switch | the packet of a sprayed flow has its path choice | `Formed.routed` |
| adaptive arrival | the switch slot and fabric are those of the image | `Shipped.fabric` from `Prepared.point` and `Woven.joined` |
| | the load includes the packet in service, with the right length if it was trimmed | `Backed.service` from `Whole.counts`, `Part.switches` and `SavedCopies.single` |
| | a simultaneous upstream transmission has a due completion | `Shipped.overlap` from `InFlight.due`, the serial service table and the least eligible event |
| service start | every choice read here is current, including on a message for another LP | `Backed.clear` from completion phase one and ready phase two, `Shipped.sends_choice` and `Whole.earlier` |
| | no port that trims has pause frames or telemetry as well, at a port with SACK | `Shipped.sole` |
| | the size of a packet that a switch cuts fits in 32 bits | `Shipped.small` |
| pacing timer | nobody transmits the packet, and it does not wait | `Whole.reason`, `Shipped.settled` |
| | the packet has no path choice yet | `Shipped.unsent` |
| timeout | the worker has the packet of the queue pair's timers | premise 5 and `Whole.pins` |

`k`, the serial state in these premises, is the state of all workers together. During a round it has no SACK blocks of a reply that is in a message (`During`). The serial call gives the same from `k` as from the serial
state, because it reads none of these blocks (`Settled.undue`, `Shipped.agree_off`). After a start, `Passed` says which event takes the blocks of a reply along.
With the port flag off, no host hands over a row and no switch has a table for one (`Lacks`). With the flag on, the packet kind determines whether to take a row.

The serial engine sets the selective flag when any host has a table. Each worker tests only its host. The flags agree on an NSCC ACK
leaving a host. `AckEnds` in [Shipping.lean](Shipping.lean) uses the receiver of that flow, either from the packet check on a saved
image or from the receiver row that produced the ACK. The validator checks the row's location with `senders::hears` (`ack_ends`).
The first LP on the return route is that host. HPCC excludes selective tables at every host.

The pool reads `scalar::port_options` from the shared image. Trimming, marking at departure, SACK and Falcon reply tables set that flag.
If it is off, spraying with Swift also selects the enabled variant. [Whole.lean](Whole.lean) gives the pool's test (`workerPorts`).
For every accepted image, [Accepted.lean](Accepted.lean) proves that the result is the serial flag `TRIM` (`worker_ports`, `Shipped.ports`).
Each LP keeps the image across turns and merges, so its calls use that same flag (`workerPorts_eq`).

A worker calls the Swift dispatcher only when its LP has a Swift table. The serial engine uses it throughout a run with Swift or Falcon. These are the additional premises of
[Local/SwiftCall.lean](../Local/SwiftCall.lean), for the four handlers of a host that Swift changes:

| Handler | Premise of the theorem in `Local` | Where it comes from |
|---|---|---|
| all four | a host whose worker has no table of Swift has no Swift or Falcon endpoint | `Formed.idle` and `Backed.without` |
| start of a transmission | such a host sends no Swift or Falcon packet | `Shipped.plain`, premise 8 |
| | nobody transmits a packet that waits at a host | `Shipped.alone` |
| pacing timer | the packet has no path choice yet, with PLB | `Shipped.unsent_swift` |
| pacing timer | such a host has no queue pair with a Swift or Falcon pacing token | `Shipped.typed`, premise 8 |
| timeout | the host has the sender of the packet's flow | `swift_timeout_sends` or `falcon_timeout_sends` from the serial call |

In a run with HPCC, `Shipped.agree_hpcc` ([Hpccs.lean](Hpccs.lean)) uses the one theorem `call_hpcc` for all handlers. It has the premises of the first table, and these:

| Handler | Premise of the theorem in `Local` | Where it comes from |
|---|---|---|
| all nine | the worker's state is a part of the serial state without the records in the messages | `During`, from `Behind` |
| all nine | the run has no spraying, no Swift or Falcon and no selective repeat | `Shipped.single`, from the validator |
| all nine | the call reads no record that is still in a message | `Settled.unsent` |
| pacing timer, timeout | the host has the sender of the packet's flow | `paced_sends`, `hpcc_timeout_sends`, from the serial call |

## What is not shown

- **That the multicore engine returns.** The theorem says: if the serial run and all workers return without an error, then the results are equal. It does not say that a worker
  returns when the serial engine does.
- **Some tables of a run in `Full` mode.** `Part` leaves the tables of TCP, AQM and mechanism transitions free, and the list of path choices of packets that left. So the theorem says
  nothing about these rows. [Local](../Local/ASSUMPTIONS.md) says what else `Part` leaves free. For the same reason `same_result` is about the `Summary` mode only.
- **The result of a run over several partitions.** The other parts of `RunResult` that such a run joins are not covered.
- **The hooks for a viewer and for planner tests**, which the default build does not have.

## The loop of a worker, and the threads

This part is about the loop in [rounds.rs](../../../executor/src/cpu/rounds.rs) that each worker of the multicore engine runs. [Code](Code)
proves what this loop does. `RunRound` and `MergeBatch` ([Shipped.lean](Shipped.lean)) are the statements.

`run_round` ([Run.lean](Code/Run.lean)) and `merge_batch` ([Merges.lean](Code/Merges.lean)) prove them for the translated code. Both speak of a
call that returns `Ok`. That a call returns is not shown. In a run with HPCC, `run_round` needs that no route comes back to an LP and that each pending event is for its LP (`Suited`): a worker puts
a telemetry record into the batch for the next LP, and it sends a batch only if it has an envelope. `Straight.of` ([Straight.lean](Straight.lean)) proves the first from the validator, and `Whole` contains the
second. So `Shipped.threads` and `accepted_threads` do not have this premise.

With port options off, `merge_batch` skips reply rows. For a worker with LPs, `MergeBatch` requires the batch's list of rows to be empty in this case.
Every message from a plain turn has `option = none` (`Turns.no_options`). The batch contains precisely the rows of its messages
(`Carries`), so `sent_one` and delivery give the empty list. For a worker with no LP, a successful merge has no envelopes, hence no rows either.
This rules out a lost row without constraining a raw call on an arbitrary batch.

### Premises about the code around the loop

- **`Pushes`**: a push on the binary heap of the standard library that returns has added its element. The contract of the heap that all proofs
  use says this only for a heap that still has room. A push without room panics or aborts in Rust and does not return, so this premise adds
  nothing about a run that goes on. It is a premise about a library, and no proof shows it. It is needed because the event list of a worker has
  no bound here, while the proofs about the serial engine have a bound of 512 events.
- **`Links`**: what the proofs need of the channels, the clock and the hooks for a viewer and for counters (`WorkerLinks` in the Rust). A send or a
  reply that reports success adds its message to what the worker has sent. The other calls send nothing. `emptied` removes the envelopes of a batch
  and leaves its other part. The implementation for threads is in [pool.rs](../../../executor/src/cpu/pool.rs). It is not translated, so this is read from its text and not proved.

### The threads

[Threads](Threads) goes from the threads to the rounds. `ThreadCode.threads` ([Open.lean](Threads/Open.lean)) proves the statement `Threads`: if each thread returns `Ok`
and the channels deliver, then what the workers did are the `Rounds` of the main theorem. `Shipped.threads` ([Serial.lean](Threads/Serial.lean)) puts both together: the
threads end in the last state of the serial engine. The functions of the loop are translated,
and the code around them in [pool.rs](../../../executor/src/cpu/pool.rs) and [cpu.rs](../../../executor/src/cpu.rs) is not. These parts of it are
read and assumed, for the default run (no partition, no viewer):

- **The channels** (`Pool::start`, `Delivered`). Each worker has one channel for commands, to which only the coordinator sends, and one for batches, to which
  the workers send, itself included. The coordinator has one channel for replies. The messages of a sender arrive in the order in which it sent them, and a
  message arrives at most once (`Arrived`). Nothing is assumed about time or about the order between senders.
- **The calls of a worker on its channels** (`WorkerChannels`, `Hears`), and those of the coordinator (`CoordinatorChannels`, `Leads`).
- **The thread of a worker** (`worker_thread`, `Worker.Thread`). It opens its processes with `build_owned_lps` and replaces the event list and the pinned packets of each process by a clone, which is the same value.
  Then it calls `open_worker` and `least_pending`, sets one counter to zero and sends `Ready`. It selects `work` once with the port flag supplied
  by the pool and sends `Finished` with its processes when the call returns. `Worker.Thread` checks the flag against the image of every LP.
  A worker with no LP can dispatch no event, so the proof allows either flag for that worker.
- **The start of the coordinator** (`pool::coordinator`, `Coordinator.Thread`).
- **The start of a run** (`Placed`, and the premises about `nodes` and `stop` in `Threads`). `run_end` refuses an end after the largest 64-bit time.
  `accepted_threads` ([Engine.lean](Engine.lean)) proves `Placed` from the loader and the two functions of the placement (`begun`, `dealt_placed`). What is read here is their caller,
  `place_static_ownership`, see [The loader](#the-loader). The Rust tests fail if the
  lists or the inboxes go to the threads in reverse order.

Only runs in which each thread returns `Ok` are covered. That a run ends is not shown.

### The result

[End](End) proves what `assemble_result` returns. All functions that it calls are translated. `gather` goes through the processes in the order in which the coordinator has them, which depends on
the order of the replies. So each list is sorted afterwards.

At the end of a full run the horizon exceeds the inclusive stop. A completion for an earlier choice
would still be eligible, contradicting `Ended.quiet`. Consequently every remaining copy has exactly the
serial choice (`Last.current`). This argument also applies to an accepted saved image. At startup
`Opening.sprays_exact` puts the saved entries on the workers without an earlier copy. The proof makes
no assumption about the history of those ranks.

| What | Theorem |
|---|---|
| Each LP adds its own parts to those gathered so far | `EndCode.gather_lp_adds` ([Code.lean](End/Code.lean)) |
| Together these are the parts of the serial state, whatever the order of the LPs | `EndCode.gathers` ([Gives.lean](End/Gives.lean)) |
| Each adaptive switch replaces its own memory in the vector of the image, and the vector has the serial contents and length | `EndCode.AddsAll.memory_row`, `EndCode.Last.memories` ([Memory.lean](End/Memory.lean)) |
| The sorts return the elements in the order of the serial engine. A packet that two LPs hold is kept once, and the two copies are equal | [Sorts.lean](End/Sorts.lean), [Merged.lean](End/Merged.lean), [Flows.lean](End/Flows.lean) |
| The last state of the serial engine and the processes of the workers meet the premises of these theorems | `EndCode.accepted_last` ([Ends.lean](End/Ends.lean)) |
| Both results are equal | `EndCode.same_result` ([Same.lean](End/Same.lean)) |

`same_result` has the premises of `accepted_threads`, and these:

- Both calls return: `finish` returns a result (`serial`), and `assemble_result` returns `Ok` (`multicore`). That either engine returns `Ok` is not shown. `assemble_result` can return an error, for
  example if two LPs hold different packets with the same id. The theorem does not say that this never happens.
- The mode is `Summary`, and one process of the program has all LPs (no partition).
- `events_sorts` ([Sorts.lean](End/Sorts.lean)) proves that the sort of the events meets its contract (`sorts`).

These parts of the code are read and not proved: `run_scalar_event_loop` ends with `into_sorted_vec`, `run_scalar` calls `finish` with its result, and `pool.rs` calls `assemble_result` with the
processes of the coordinator.

### Cases

- `round_case` ([Case.lean](Code/Case.lean)): a worker with two switches that meets all premises of `run_round`. Lean evaluates the call (`round_runs`): it returns `Ok`, and the
  worker handles two events and sends one message to the other worker.
- `threads_case` ([Case.lean](Threads/Case.lean)): a run that meets all premises of `ThreadCode.threads`, with two workers and the coordinator. There are two rounds, and
  one message in each direction. One worker takes the message of the other worker before the command for the round in which it was sent. Lean evaluates the calls of all three threads
  (`runs₀`, `runs₁`, `runs₂`), and each returns `Ok`. The states are made by hand and are not from an accepted image, so this is no case for `Shipped.threads`.
- [`adaptive_same`](Adaptive/Same.lean) applies `same_result` to the ten calls of
  [`adaptive_run`](Adaptive/Spec.lean). The coordinator assigns all six processes to one worker.
  The first round sends two segments to the leaf. The second sends them to different spines.
  At the stop, the four pending events include the two arrivals. The leaf and one spine both
  hold packet 6. [Order.lean](Adaptive/Order.lean) checks that the two ranks agree and the sort
  keeps one. Both engines return the same complete `Summary` result, with ranks 1 and 0 for
  packets 0 and 6 and port 2 remembered after two decisions at the first leaf.
- `reno_same` ([End/CaseSame.lean](End/CaseSame.lean)): a run that meets all premises of `same_result`. The image is the one of `reno_loaded`, and one worker has all six processes. Lean evaluates `share_all`, `deal`, `locate`, `build_owned_lps`,
  the threads of the worker and of the coordinator (`works`, `leads_run`), `finish` (`finishes`) and `assemble_result` (`assembles`). It evaluates the calls of the serial loop one by one, and `Calls.replay` joins them to the `drive` that returned. In the one round, the host sends a packet to a switch port of the same
  worker. So two processes have this packet, and three events are left. The premises therefore have a case together, and both calls return a result.
