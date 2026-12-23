# A call on the state of one worker

A worker of the multicore engine calls the same event handlers as the serial engine, on a state that
holds one LP: `local_node = some n`, and the tables of `n` at slot 0. This folder proves, for three of the
nine handlers, that such a call does what the serial call does. It is a pilot. It says nothing yet about
a whole multicore run.

## What is proved

`Part n g l` ([Part.lean](Part.lean)) says that the worker's state `l` is the part of the serial state
`g` that belongs to `n`. For `host_tx_complete`, `switch_remote_arrival` and `switch_tx_complete`:

- *At `n` itself* (the theorems with the ending `_same`): both calls emit the same events, add the same records, and `Part n` holds again.
- *At another LP `m`* (the ending `_elsewhere`): the serial call keeps `Part n`, also while `n` still transmits
  the packet that arrives at `m`, and when `n` has received the packet that `m` completes. This follows from the first
  statement by `Twin.keeps`, for any handler that has it.

The handlers of a switch cover FIFO, static priority, WFQ, DRR and WRR, tail drop, the ECN ramp, PFC with
its pause and resume frames, and credits with their returns. The records are the totals, the observed
packets, the departures and the arrivals, in `Summary` and in `Full`. [Witness.lean](Witness.lean) has a
network and states that meet all premises. Its calls take the path of a FIFO port with an ECN ramp, in `Full`, without
PFC and credits. No call with another scheduler, PFC or credits is evaluated. [SwitchStart.lean](SwitchStart.lean) has lemmas for a fourth
handler, `switch_tx_ready_with`, which is not finished.

## Limits of the statements

- **Both calls must return.** The final theorem will say: "if the serial run and the multicore run both
  return without an error, their results are equal". Open is that the call on the worker's state returns
  whenever the serial one does. It needs three more facts in `Part`: the worker has each packet that waits
  or is in service at `n`, its lists of records are not longer than the serial ones, and its packet table has
  room. The walk through the two programs stays the same, but each lemma about a table, a packet or a list
  must also say that the second call returns.
- **The other worker's call returned as well**, in the theorems about another LP. This is the same limit.
- **`share`, `away` and `fresh` are premises.** They must follow from an invariant of the whole round:
  - For each packet, the serial count of its transmissions is the sum of the counts at all workers. This gives `share`.
  - While an arrival of a packet at `m` is pending, each worker other than `m` that has the packet transmits it.
    This gives `away`.
  - A worker takes a received packet into its table with the count 0, and refuses one that it has already. This
    gives `fresh`.
- **Taking a received packet into the table** is not covered. There the copy in the message must equal the serial
  packet, because `Part` asks for an exact copy of a packet that the worker does not transmit.
- **No spraying, no HPCC and no Swift.** `Part` requires `spray = none` in both states. The theorems about
  a switch are for `HPCC = false`, and none is about a handler of Swift.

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
- **The ledger of sent TCP segments and `has_selective_roce`.** Each worker has its own. The three handlers do not read them.
- **The tables of TCP, AQM and mechanism transitions, and the probes.** No theorem compares them.
- **The source time of a packet**, except for a packet that waits at a host. Only a host reads it.
