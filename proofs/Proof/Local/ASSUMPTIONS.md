# A call on the state of one worker

A worker of the multicore engine calls the same event handlers as the serial engine, on a state that
holds one LP: `local_node = some n`, and the tables of `n` at slot 0. This folder proves, for five of the
nine handlers, that such a call does what the serial call does.
It says nothing yet about a whole multicore run.

## What is proved

`Part n g l` ([Part.lean](Part.lean)) says that the worker's state `l` is the part of the serial state
`g` that belongs to `n`. For `host_tx_complete`, `switch_remote_arrival`, `switch_tx_complete`,
`switch_tx_ready_with` and `host_remote_arrival`:

- *At `n` itself* (the theorems with the ending `_same`): both calls emit the same events, cancel the same retransmission timers, add the same records, and `Part n` holds again.
- *At another LP `m`* (the ending `_elsewhere`): the serial call keeps `Part n`, also while `n` still transmits
  the packet that arrives at `m`, and when `n` has received the packet that `m` completes. This follows from the first
  statement by `Twin.keeps`, for any handler that has it.

The handlers of a switch cover FIFO, static priority, WFQ, DRR and WRR, tail drop, the ECN ramp, PFC with
its pause and resume frames, and credits with their returns. The records are the totals, the observed
packets, the departures and the arrivals, in `Summary` and in `Full`. [Witness.lean](Witness.lean) has a
network and states that meet all premises. The arrival and the completions in it take the path of a FIFO port with an
ECN ramp, and [ReadyCase.lean](ReadyCase.lean) starts a packet at a DRR port. Both are in `Full`, without PFC and credits.
No call with WFQ, PFC or credits is evaluated.

An arrival at a host covers all kinds of packets but those of HPCC: TCP and DCTCP, DCQCN with its CNPs, RoCE with
go-back-N and with selective repeat, pauses, credits, the end of a stage, and packets without a transport. It covers
what follows the arrival at the host: the transition of the sender, new and repeated segments,
the reply, the ledger of sent segments, timers, and the stages of a collective that it completes or starts.
A packet of Swift is counted here as one without a transport, as the source does it.
[TcpCase.lean](TcpCase.lean) has an acknowledgment that takes a segment out of the ledger and sends a new one.

## Limits of the statements

- **Both calls must return.** The final theorem will say: "if the serial run and the multicore run both
  return without an error, their results are equal". The theorems do not say that the worker's call returns
  whenever the serial one does. This would need three more facts in `Part`: the worker has each packet that waits
  or is in service at a switch `n` or is in service at a host `n`, its lists of records are not longer than the serial ones, and its packet table has
  room.
- **The other worker's call returned as well**, in the theorems about another LP. This is the same limit.
- **`share`, `away` and `fresh` are premises.** They must follow from an invariant of the whole round:
  - For each packet, the serial count of its transmissions is the sum of the counts at all workers. This gives `share`.
  - While an arrival of a packet at `m` is pending, each worker other than `m` that has the packet transmits it.
    This gives `away`. **It does not hold yet for four kinds of packets**: pauses, resumes, credit returns and stage
    notices. No port transmits them. The worker that sends one enters it into its table with the count 0, copies it into
    the message to the other worker, and never removes its own entry. The serial engine has one entry, and removes it when
    the packet is consumed. So after such an arrival the sender has a packet that the serial state lacks, and `Part` of
    the sender is false. No result depends on these entries: nothing reads them again, and the final gathering of the
    states leaves them out. But they stay in memory for the whole run. The engine will change: the sender will release
    the entry when it writes the message, if the count is 0 and the packet is not pinned. Then `away` holds for these
    packets too, because the sender no longer has them. Until then, the theorems with the ending `_elsewhere`
    say nothing about the arrival of such a packet from another worker.
  - A worker takes a received packet into its table with the count 0, and refuses one that it has already. This
    gives `fresh`.
- **`out`: a packet that arrives does not wait at the host.** The arrival takes the packet out of the worker's
  table, and `Part` says that each waiting packet is there. The two queues are equal, so this is a fact about the serial state alone, and
  the serial proofs have it (`away` in [ArrivalArm.lean](../Dispatch/ArrivalArm.lean)).
- **`Chosen`: what the serial engine knows about selective repeat.** Its flag `has_selective_roce` is set if the host
  uses selective repeat (`flag`), and a host that does not has no state of it (`bare`). The serial proofs have both: `Still.flag` and
  `Still.records` in [Facts.lean](../Dispatch/Facts.lean). The flag of a worker speaks of its own host only. So for a host without selective repeat, the
  serial engine can run the selective variant of a handler, and the worker the plain one ([Selective.lean](Selective.lean)).
- **Taking a received packet into the table** is not covered. There the copy in the message must equal the serial
  packet, because `Part` asks for an exact copy of a packet that the worker does not transmit.
- **No spraying: the premise `g.spray = none`.** All theorems about a handler have it (each name with the ending
  `_same` or `_elsewhere`), and `Part.twin`. `Part`, `Twin.part` and `Twin.keeps` do not need it. `Part` has a clause for the
  sprayer (`Sprays`), which no theorem uses yet.
- **No HPCC and no Swift.** The theorems about a switch and about an arrival at a host are for `HPCC = false`, and none is about a handler of Swift.
  `Part` has a clause for the Swift tables (`scales`), which no theorem uses yet.

## What `Part` takes from the image

The image never changes, so these clauses hold from the start of a run if they hold there.

- `owns`: flow `f` starts at host `n`. The ledger of a worker has the sent TCP segments of these flows, and
  exactly the serial entries. Two LPs with different ids own different flows, so a call at `m` keeps the ledger of `n`.
- `finds`: the index of the host finds only flows that start there. The start must show it: the index is built
  from the generators, and the validator puts each generator at the source of its flow.
- `level`: a store that finds the state of the host also finds its stage index. A worker builds both at the start.
- `selective`: a worker has `has_selective_roce` exactly if its host has selective RoCE in the image.
- The numbers of new packets need no clause. An engine refuses a number that its table has, and each worker's table
  is a part of the serial one.

## What `Part` leaves free

- **The congestion bit of a packet that `n` transmits.** The serial engine keeps one copy of a packet. If the
  next switch marks it while `n` still transmits it, the serial copy has the bit and the copy of `n` does not. This
  happens: an arrival comes before a completion in the same nanosecond, and the validator accepts a link without
  propagation delay. The `departed` record of `n` can then name a packet without the bit (`Alike`), so it cannot be made exact.
  The results of the two engines still agree. A row about a departure holds the packet's number and the time, but no bit. The
  totals read only sizes. The observed packets have the bit, but each engine joins it over all records of a packet
  with OR, and the switch that sets the bit records the marked packet. A stop at this nanosecond executes both events
  or neither, so no worker keeps a stale copy at the end. We compared the two engines on two such networks, with 1, 2
  and 4 workers, in both modes, for the whole run and for eight earlier stops: 108 comparisons, all equal.
- **The tables of TCP, AQM and mechanism transitions, and the probes.** No theorem compares them.
- **The source time of a packet**, except for a packet that waits at a host. Only a host reads it.
