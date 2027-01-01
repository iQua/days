# A call on the state of one worker

A worker of the multicore engine calls the same event handlers as the serial engine, on a state that
holds one LP: `local_node = some n`, and the tables of `n` at slot 0. This folder proves, for all nine
handlers and for those of Swift, that such a call does what the serial call does. In a run with HPCC the two states
differ by the telemetry records that were sent in this round, and there is a theorem of its own for these runs.
It says nothing about a whole multicore run. [Round](../Round/ASSUMPTIONS.md) uses it to prove the theorem about one.

## What is proved

`Part n g l` ([Part.lean](Part.lean)) says that the worker's state `l` is the part of the serial state
`g` that belongs to `n`. For the three handlers of a switch (`switch_remote_arrival`, `switch_tx_ready_with`,
`switch_tx_complete`) and the six of a host (`host_packet_arrival`, `host_remote_arrival`, `host_tx_ready`,
`host_tx_complete`, `dispatch_host_pacing_timer`, `dispatch_host_retransmission_timeout`):

- *At `n` itself* (the theorems with the ending `_same`): both calls emit the same events, cancel the same retransmission timers, add the same records, and `Part n` holds again.
- *At another LP `m`* (the ending `_elsewhere`): the serial call keeps `Part n`, also while `n` still transmits
  the packet that arrives at `m`, and when `n` has received the packet that `m` completes. This follows from the first
  statement by `Twin.keeps`, for any handler that has it.
- *A start that sends an acknowledgment with SACK blocks* is different in one point. The serial engine moves the blocks to the next LP in the call, and a worker sends them in
  the message. So the theorems about starts give a state `z`: the serial state after the call, with the blocks still at their old LP. The state of the worker is the part of `z`, and
  `z` and the new serial state differ only in the tables of the blocks (`HostHanding` for a host, `Switched` for a switch). See "SACK blocks on their way" below.

The handlers of a switch cover FIFO, static priority, WFQ, DRR and WRR, tail drop, the ECN ramp, PFC with
its pause and resume frames, and credits with their returns. The records are the totals, the observed
packets, the departures and the arrivals, in `Summary` and in `Full`. [Witness.lean](Witness.lean) has a
network and states that meet all premises. The arrival and the completions in it take the path of a FIFO port with an
ECN ramp, and [ReadyCase.lean](ReadyCase.lean) starts a packet at a DRR port. Both are in `Full`, without PFC and credits.
No call with WFQ, PFC or credits is evaluated, no switch cuts a packet or marks one at its departure, and no packet carries SACK blocks. [Round](../Round/ASSUMPTIONS.md) has whole runs.

An arrival at a host covers TCP and DCTCP, RoCE with go-back-N and with selective repeat (including NSCC), pauses, credits, the end of a stage,
and packets without a transport. The proof covers the sender transition, new and repeated segments, the reply,
the ledger of sent segments, timers, and the stages of a collective that the arrival completes or starts. HPCC is covered below.
This handler treats a packet of Swift as one without a transport. In a run with Swift, another handler takes it (see below).
[TcpCase.lean](TcpCase.lean) has an acknowledgment that takes a segment out of the ledger and sends a new one.

The other host handlers cover the first packet of a source (constant, TCP, or put into the image), queue-pair pacing timers,
the two timers that end collective stages, retransmission timeouts of TCP and queue pairs, and the start of a transmission.
A queue pair makes no packet at its pacing timer. The timer puts the pair into the line of senders at the card of its host, and wakes the
card. The start then takes either a packet that waits in the queue or the pair whose turn it is. In the second case the same call builds the next
packet of the pair, puts it into the table and starts to send it ([HostFrame.lean](HostFrame.lean)). So a start can make a packet with a new number, and in
a run with spraying it draws the path choice of this packet.

A TCP sender with BBR has its row, its packet records and its scoreboard in the state of its host, so a worker has all of them. The worker makes the same
step as the serial engine for an acknowledgment, a timeout, a start and a departure event ([HostBbr.lean](HostBbr.lean), [HostStage.lean](HostStage.lean),
[SackArrival.lean](SackArrival.lean)). The packet of the departure event stays with its sender, like the token of a queue pair (`held` in
[HostPacing.lean](HostPacing.lean)). This needs no new premise.
[PairCase.lean](PairCase.lean) has three states of a host that differ in the queue, the card and the timer. Six calls start from them: a pacing timer, a timeout, a start that
takes a packet from the queue, and one that builds a packet, all with selective repeat; and at a host without selective repeat
the first packet of a constant source and an arrival. These examples do not evaluate the stages of a collective.

All nine cover a run with spraying. With a fixed path per packet, when a data packet of a sprayed flow starts, its host chooses a path and keeps the
choice in a table. A receiver copies that choice under the id of each reply. The reply uses the rank of the data packet
with the host slots exchanged. Each switch on the way reads the choice, and the last node drops it. The serial engine has one table of flows and one of
choices. A worker has the flows that its host sends and the choices of the packets in its own table. `Sprays` in `Part` says how
they belong together. [SprayCase.lean](SprayCase.lean) evaluates five calls from one state. Two constant sources choose paths for their
packets. One already has a pending `TxReady` and the other wakes its idle link. The other calls start a packet that waits with its choice,
deliver a packet to a switch where the choice decides the port, and deliver one to a host where the choice is dropped. No start that builds a packet of a sprayed flow is evaluated, and no call that carries the choice of a packet back in an acknowledgment.

In adaptive mode the host starts data and replies at rank zero. At a switch,
[switch_arrival_same](AdaptiveArrival.lean) includes the call to the router before admission.
[AdaptiveReplay.lean](AdaptiveReplay.lean) identifies both draws and the remembered candidate
from the physical switch number and its row of memory. [AdaptiveLoad.lean](AdaptiveLoad.lean)
compares waiting bytes, the high queue and the reservation on that physical link. If the next
switch has already cut the packet, the worker still has the sent descriptor and the serial
engine charges the saved length. [AdaptiveStore.lean](AdaptiveStore.lean) relates the two
updates of the rank and the row. Filtering SACK and Falcon replies in flight preserves all
these reads ([RowsAdaptive.lean](RowsAdaptive.lean)).

In a run with Swift the serial engine calls another dispatcher (`dispatch_swift_selected`), which treats four events of a host in its own way: an arrival, a
start, a pacing timer and a timeout. [SwiftCall.lean](SwiftCall.lean) has the theorems about them. A worker calls this dispatcher only
if its LP is a host with a sender or a receiver of Swift, and the common dispatcher otherwise, so the theorems compare the
serial call with both. They cover data and the reply of its receiver, acknowledgments and the two negative ones, the timers of the sender and of the receiver, a timeout,
and the start of a transmission, where both engines write the departure time into the packet. A pause and a credit are common to all transports: they change the state of the card,
and wake it if a sender can go on. All other calls go to the common dispatcher in both engines (`Handles.common`), and the theorems above apply to them.
[SwiftCase.lean](SwiftCase.lean) has three states of a host, as above. Seven calls start from them: a pacing timer, a timeout, a start of a packet from the queue, a start that builds a packet, data, an acknowledgment, and at a host without Swift
an arrival, where the engines use different dispatchers. No call with a pause, a credit or a negative acknowledgment of Swift is evaluated.

In a run with HPCC a switch or a host sends the telemetry record of a packet to the next LP when the packet leaves. The serial engine writes the record into the
table of the next LP at once. A worker writes it into its outbox, and the owner of the next LP installs it at the barrier. So the state of a
worker is a part of the serial state without the records that were sent in this round. We call this state `k`, and `Ahead W g k` ([Ahead.lean](Ahead.lean)) says that `k` is
the serial state `g` without the records `W`. The theorem [`call_hpcc`](Hpcc.lean) covers all nine handlers:

- The two calls schedule the same events, and the worker's state is again a part of a state `k'` that is the new serial state without the records on their way (`Ahead W' g' k'`).
- `W'` is `W`, or `W` and one more record. This record is at the next LP in the serial engine, and in the outbox of the worker, with the same target (`Mails`, `Posted`). The copy of the packet in the
  outbox may differ in the congestion bit.
- Each record that is sent has the arrival of its packet at the same LP among the new events. This is what the theorem about rounds needs: a record is on its way only while the arrival is pending.

`call_hpcc_elsewhere` says that the call for another LP keeps the part of `n`.

At the barrier each worker installs the records that it got. [Manifest.lean](Manifest.lean) says for the messages `ms` of a round that they have the records in `W`, each once (`Manifest`). A call that sends a
record adds its message (`Manifest.mails`). `Part.receives` is one installation: the state of this worker is then its part of the serial state without the records of the other
messages, and so are the states of the other workers. The messages may come in any order. When none is left, each state is its part of `g` itself (`Manifest.over`).
These theorems speak of `install_hpcc_int_at`, which the loop of a worker calls for each message. That it does so for each message, and that no message is lost, belongs to the theorem about rounds.
[HpccCase.lean](HpccCase.lean) has a switch where a packet starts while the record of an earlier one is on its way, and the barrier at the next switch. The case `hpcc_multicore` of [Round](../Round/ASSUMPTIONS.md) evaluates
a whole run with HPCC.

## Limits of the statements

- **Both calls must return.** `same_result` of [Round](../Round/ASSUMPTIONS.md) says: if the serial run and the multicore run both
  return without an error, their results are equal. The theorems do not say that the worker's call returns
  whenever the serial one does. This would need three more facts in `Part`: the worker has each packet that waits
  or is in service at a switch `n` or is in service at a host `n`, its lists of records are not longer than the serial ones, and its packet table has
  room.
- **The other worker's call returned as well**, in the theorems about another LP. This is the same limit.
- **`share`, `away` and `fresh` are premises.** They follow from an invariant of the whole round, which [Round](../Round/ASSUMPTIONS.md) proves:
  - For each packet, the serial count of its transmissions is the sum of the counts at all workers. This gives `share`.
  - While an arrival of a packet at `m` is pending, each worker other than `m` that has the packet transmits it.
    This gives `away`. A packet that a port sends is in transmission when its arrival is scheduled. Pauses, resumes, credit
    returns and stage notices are not: no port transmits them. The worker that sends one enters it into its table with the count 0,
    copies it into the message to the other worker, and releases its own entry (`hand_over` in `residency.rs`). After that it does not have
    the packet, so `away` holds for these kinds too. `StoreProof.hand_over_refines` says what the call does to the table,
    and `Part.hands` that `Part` still holds after it. A pinned packet is the exception: its entry stays with the count 0. Pinned are the
    tokens of pacing timers, those of BBR's departure events among them, and the packets of the image that no pending event names, except a completion. No handler
    sends one of these to another node: a token stays with its sender, and the others neither wait in a queue nor arrive. This is an argument about the
    code. [Round](../Round/ASSUMPTIONS.md) proves what a run needs of it: no event brings a pinned packet (`Once.pinned`,
    [Turn.lean](../Round/Turn.lean)).
  - A worker takes a received packet into its table with the count 0. If it has the packet already, it accepts it when the
    descriptor is the same, whatever the count is (`install_packet` in `scalar.rs`). So nothing at the receiver gives `fresh`. It
    follows from the fact behind `away`: while an arrival of a packet is pending, only its sender transmits it, so the worker of `m` does not.
- **`out`: a packet that arrives does not wait at this LP.** A host, or a switch that drops the packet, takes it out of the worker's
  table, and `Part` says that each waiting packet is there. The two queues are equal, so this is a fact about the serial state alone, and
  the serial proofs have it (`away` in [ArrivalArm.lean](../Dispatch/ArrivalArm.lean) for a host, `absent` in
  [SwitchLands.lean](../Dispatch/SwitchLands.lean) for a switch).
- **`once`: no packet waits twice at a host or at a switch**, for a start. The start takes one packet out of the queue, and the
  worker's packet then no longer waits. The two queues are equal, so this is a fact about the serial state alone. The serial
  proofs have it (`once` in [Queues.lean](../Dispatch/Queues.lean)).
- **`roots`: the flow of each sender of the host starts at this host**, for a start. The packet that the start builds then belongs to a flow of the host. The validator
  puts each sender at the source of its flow, and no call adds one.
- **The packet of an event that a host makes for itself.** The premises `fresh` and `away` also stand in the theorems about
  `host_packet_arrival` and the pacing timer (`absent` in the place of `away`), but no message brings this packet:
  - The first packet of a source and the packet of a stage timer were never started, so their count is 0, and only the
    worker of their host has them. An invariant of the round must say this about packets that wait for an event of their host.
  - The token of a queue pair stays with its sender. A call for the token does not own it, so it needs neither premise.
- **`Tokened`: the worker has the token if the serial engine has it**, for a timeout. A timeout of a queue pair and one of TCP are told
  apart by the packet of the event. A TCP segment may be gone in both engines, and the token of a queue pair is
  never removed. The invariant is that each token is in the table of its host's worker from the start of the run.
- **`Chosen`: what the serial engine knows about selective repeat.** Its flag `has_selective_roce` is set if the host
  uses selective repeat (`flag`), and a host that does not has no state of it (`bare`). The serial proofs have both: `Still.flag` and
  `Still.records` in [Facts.lean](../Dispatch/Facts.lean). The flag of a worker speaks of its own host only. So for a host without selective repeat, the
  serial engine can run the selective variant of a handler, and the worker the plain one ([Selective.lean](Selective.lean)).
- **The departure of an NSCC acknowledgment.** [HostSigns.lean](HostSigns.lean) moves the write past the event calculation. Neither the size nor the route depends on its time.
  `Twin.nscc` in [NsccWrite.lean](NsccWrite.lean) gives the same header and observation at both copies, including an insertion in Full mode.
  - `SameFlag` in [HostReady.lean](HostReady.lean) asks for the same two flags only if a packet in service after the call is an NSCC ACK.
    The serial flag covers the image, the worker flag its own host. For a run, an ACK can leave only from its selective receiver.
    The same premise applies in a run with Swift. Swift's second write leaves an NSCC header alone.
  - `host_tx_ready_stamped` permits the write only on the packet in service, which the worker took from its queue or made in this call.
    The two headers agree. At the other workers the argument is the same as `alone` for Swift below.
  - `host_tx_ready_same` and `host_tx_ready_elsewhere` keep the conclusion that no header changed.
    `NoWrite` holds if the packet is of any other kind, even in a mixed run, or both flags are off.
- **What the worker does around a handler is not covered.** Some packets are pinned: the tokens of queue pairs, and the
  packets of the image that no pending event names, except a completion. Before an event with such a packet, the worker reads the
  packet, and puts it back after the handler. The theorems are about the handler alone. The theorem about rounds must show that the serial engine still has a packet that was put back.
- **Taking a received packet into the table** is not covered. There the copy in the message must equal the serial
  packet, because `Part` asks for an exact copy of a packet that the worker does not transmit.
- **What a run with spraying adds.** The two engines run the same variant of a handler, so the constant `SPRAY` is the same in
  both calls, and it is set exactly if the state has a sprayer (`on`). There are six more premises. In a run without spraying they are all trivial:
  - `ready`: a data packet or reply of a sprayed flow that waits at the host, or that the switch has, has its choice in the serial table. Without a choice, both
    engines take the route of the image. But a worker looks only into its own table, so the two could differ in what they do later.
    The serial proofs have this (`InRun` in [InRun.lean](../Dispatch/InRun.lean)). It is a fact about the serial state alone.
  - `steered`, for a start at a host: the sprayer has a state for each flow of the image, at the place of its number. A start that builds a packet draws the choice from it, so
    the packet has its choice when the host looks for the way. This is a fact about the serial state alone.
  - `plain`: a pause, a credit return or a stage notice has no choice. The handlers release these packets as in a run
    without spraying, so a choice would stay behind. Only data packets and the
    acknowledgments that answer them get one. This is a fact about the serial state alone.
  - `hears`, for an arrival at a host: the flows of the image are listed by their numbers, and a packet of a queue pair with go-back-N has no choice (`Hears.bare`). The
    handlers of go-back-N release a packet as in a run without spraying, so a choice would stay behind. A run can have such pairs beside flows that choose paths with PLB, but the
    validator accepts PLB only for flows with a Swift or Falcon sender. A queue pair with selective repeat may have choices. It answers with kinds of its own, and `Hears` says nothing about them.
    The validator checks the list of flows.
  - `starts`, for the first packet of a source: a data packet that starts at a host belongs to a flow of this host. The
    validator checks it for the packets of the image, and a source makes only packets of its own flow.
  - `bare`, for a pacing timer, says that the packet of a stage timer has no path choice. The timer packet has never been sent.
    This follows from `unnoted` in [InRun.lean](../Dispatch/InRun.lean).
- **Adaptive routing at a switch.** `choosing` supplies the live choice table and valid
  memory from the serial invariant. `planned` matches the runtime to the image. The
  `fabric` premise uses the accepted placement, switch slots, checked plan and link
  tables. `Service.busy` comes from the counts of outstanding transmissions. The
  saved-copy invariant gives `Service.cut`, including the shortened header and the
  single remaining transmission. These are statements about the state at this call.
- **Current choices at a start.** `Sprays.memory` relates row zero to the physical
  switch and leaves a host with no row. `Tracks` keeps an exact choice for an idle
  holder and for every ordinary route. A transmitting worker may still hold an
  earlier rank of the same packet if a downstream adaptive call replaced the live
  entry. Only an actual call with both entries present can witness each change
  (`Advanced`). At an arrival the worker does not transmit the arriving packet.
  At a switch start `clear` excludes an older choice. Round supplies this from
  event order, since all completions at that time precede service starts. HPCC
  has no sprayer. `Twin.prior` prevents a call from leaving its own worker behind.
- **`absent` gives the host exclusive access to a packet starting at its source or carried by a stage timer.**
  The host may choose a path for the packet. Another worker with a copy would lack that choice.
  The packet reaches another worker only by a message after its start.
- **What the worker does with the sprayer outside the handlers is not covered**: how a worker's tables are taken from the image,
  the choice that a message to another worker carries, and the list of departed choices (`departed`), which `Part` leaves free.
- **What a run with Swift or Falcon adds.** There are six more premises. The last one is for the theorem about another LP. A run with Swift may choose paths with PLB, so the premises for
  spraying stand in these theorems too.
  - `form`: the worker takes its dispatcher from its store (`swifted`). It does so at the start, and no call changes the form of the store (`Twin.same_form`).
  - `idle` means that a host using the ordinary dispatcher has no Swift or Falcon endpoint. The worker is built this way
    (`host_has_swift`), and no call adds one.
  - `plain` excludes Swift and Falcon packets from a host using the ordinary dispatcher. Otherwise only the serial engine would write the departure time into the packet. A
    host sends such a packet only as a sender or receiver of its protocol. This is a fact about the serial state alone, and `Shipped.plain` ([Leaving.lean](../Round/Leaving.lean)) proves it for a run.
  - `known'` provides the `Tokened` fact at timeout for a Swift or Falcon sender.
  - `typed` restricts the Swift and Falcon pacing tokens to those kinds of queue pairs. The Rust code finds the pair by its flow and its
    token, and does not compare the kinds. `Accepted.swift_typed` and `Accepted.falcon_typed` ([SenderKinds.lean](../Accept/SenderKinds.lean)) prove it for an accepted image, and no call changes
    a token (`Shipped.typed` in [Swifts.lean](../Round/Swifts.lean)).
  - `alone`, for a start at another host: only the worker of that host has the packet that leaves, because the serial call changes its header. Either it waited there when the call
    began, so this is the same fact as `absent`, or the call built it, and then no table had it before. The serial half of the first case, that nobody transmits it, is `Shipped.alone` in the same file.
- **What a switch that cuts packets adds.** A switch with trimming cuts a data packet of a queue pair with selective repeat to its header. If the switch upstream still transmits the
  packet, then the serial engine has one entry for both, and saves the old length in it (`saved`). A worker never does: the packet came to it in a message.
  - `sole`, for an arrival at a switch: a port that cuts packets has no PFC and no telemetry. The validator refuses this (`Accepted.compatible`), and no call changes it (`Shipped.sole` in [Ports.lean](../Round/Ports.lean)).
  - `small`, for the same arrival: a packet that may be cut has a size between 0 and 2^32, so the saved length is exact. This holds for each packet of such a pair (`Shipped.small`).
  - `single`, for a completion and in the theorems about another LP: a packet with a saved length has one transmission. So its end clears the length.
  - `dry`, for a start: no packet has a saved length. A length is saved only when a packet arrives while the switch upstream still transmits it. This transmission ends in the same nanosecond, and the starts come after the completions (`Backed.dry`).
  - A switch may also set the congestion bit of a packet when it leaves (`leaving` in [SwitchReady.lean](SwitchReady.lean)). The packet waited there, so the worker and the serial engine set the same bit.
- **What a run with HPCC adds.** `call_hpcc` has the premises of the theorems above (`Fits`), and these:
  - `off`, `plain`: the run has no sprayer, and the image no spraying. The validator refuses HPCC together with spraying.
  - `Hands`, in the result: a start gives a state `z` as above. For all other handlers `z` is the new state `k'`.
  - `alone`: the serial engine has no selective repeat. The validator refuses HPCC together with selective repeat and with Swift.
    The host-start case of `Fits` also records that the worker flag is off, by `Part.selective` and the absence of selective rows in the image.
  - `Ahead W g k` contains that each table of telemetry is in the order of the packets, with one record for a packet. Each call keeps this, so it is needed only at the start of a run (`Ahead.start`).
    There the validator has checked each table with `live_int_is_sorted`. `Accepted.sorted` says so for the image, and `accepted_ahead` ([Ahead.lean](../Round/Ahead.lean)) for the state at the start.
  - `Unsent`: no record that the call may read is on its way. For an arrival this is the record of the packet that arrives, and for a start those of the packets that wait there.
    `Settled.unsent` in [Telemetry.lean](../Round/Telemetry.lean) proves it from two facts. The first is `Settled`, which holds between two events of the serial run: a packet waits at one LP, or it has one pending arrival. The
    second is `Ferried`: each record in `W` has the arrival of its packet pending at that LP, and not before the horizon. `Ferried.mails` says that a call keeps it. The theorem about rounds must still show that the new events of a call are not before the horizon.

## What `Part` takes from the image

The image never changes, so these clauses hold from the start of a run if they hold there.

- `owns`: flow `f` starts at host `n`, and its number fits into a machine word. The second part is always true on a machine with 64 bits, and for
  each flow of the image, because its number is its place in a list. The ledger of a worker has the sent TCP segments of these flows, and
  exactly the serial entries. Two LPs with different ids own different flows, so a call at `m` keeps the ledger of `n`.
- `finds`: the index of the host finds only flows that start there. The start must show it: the index is built
  from the generators, and the validator puts each generator at the source of its flow.
- `level`: a store that finds the state of the host also finds its stage index. A worker builds both at the start.
- `selective`: a worker has `has_selective_roce` exactly if its host has selective RoCE in the image.
- The numbers of new packets need no clause. An engine refuses a number that its table has, and each worker's table
  is a part of the serial one.

## What `Part` says about waiting packets

A worker has each packet that waits at its host (`held`) or in a queue of its switch (`rests`), and does not transmit it. The queue of the headers of cut packets counts as well. Its copy is then exactly
the serial packet. This also holds for a queue with ECN: a switch sets the congestion bit in the entry when the packet comes into the queue, so both
engines have it from then on. A switch that marks at the departure sets the bit in the same call in both engines. Every handler keeps this, so no later handler has it as a premise. But it must hold at the start of a run: an image may have
packets in its queues, and a worker takes them into its table with the count 0. This is not proved yet.

## What a call does to the packets of others

`Twin` in [Part.lean](Part.lean) relates both states before and after a call. It says for each call which packets it may touch (`Owned`): those that it
owns (they arrived with the event or start here), the packet whose transmission ends in the call (`ends`), and the packet whose header a start changes
(`stamped`: a host with Swift writes the departure time, and a switch may set the congestion bit). No other transmission ends, and no other header changes. `Books` says that both engines
make the same changes to their records, in the same order, and that each change of the worker is about a packet that it owns or had in its table before or after the call.

`Moved` compares the tables of both engines before and after a call. A statement about a round uses these parts of it for a packet `p` that the call does not own:

- `stays`: a copy that the worker had and did not transmit is still there, with the same descriptor. If the call wrote the departure time into it, then
  the new header is that of the serial table (last clause of `swift_ready_same`).
- `both`: if the worker had a copy and did not transmit it, then the copies of the two engines have the same descriptor after the call, also if a start changed it.
- `comes`: if `p` was new, then the worker has it as well, with the same descriptor as in the serial table.
- `was`: if `p` was in the serial table before and had not ended, then the worker got no new copy of it, and its own copy has the same descriptor as before.
  If the worker does not transmit its copy now, it did not transmit it before either: a sender removes its copy when it ends its last transmission.

## SACK blocks on their way

The serial engine moves a SACK reply to its next owner when the ACK starts transmission. The worker takes it into a message and the receiving worker installs it at the merge. `Owing R g k` in [Rows.lean](Rows.lean) removes precisely these entries from the whole serial state `g` to obtain `k`. Each entry is keyed by the destination's kind and home slot and by payload id. A host uses the live table of its TCP receivers. A switch uses the live table on queue zero even when another port is serving or dropping a packet. Other fields and the order of surviving entries are preserved. Several replies to the same owner may be in flight. The SACK filter and the HPCC telemetry filter commute by `Owing.first` and `Owing.last`.

* **Dispatch.** [RowsDispatch.lean](RowsDispatch.lean) and [RowsSwift.lean](RowsSwift.lean) take `O whole store own run`. The relation `O` comes from `During` and `Behind`. `whole` is `O.whole`, also obtained from `Part.whole` across the two filters. `Part.store` supplies `StoreInv payloadOf` because neither filter changes packets. `run` is the successful serial call from `Calls`. `Undue` follows from `Settled`, `Carried`, `Flying`, the pending parent before the horizon and handler selection. An arrival, a waiting packet (including a high trim header), and a payload absent from the packet store cannot be the packet of a row in flight. All other handlers have trivial `Undue`. Children and the ordinary dispatcher's returned telemetry are identical. The new states satisfy the same filter. No flag restriction or limit on the number of workers or replies is added.
* **Sending and merging.** `Passed` supplies the source take, target membership and destination put for `Owing.leaves` and `Owing.fresh`. The image is unchanged by the row operations. A successful insertion in the filtered view shows its key was free of earlier mail. `Owing.unput` needs just the final put. `Part.takes` identifies the worker's reply and state from the acting part and the successful takes in `Passed` and `Takes.take`. `Part.take_aside` uses the other LP's part and `Apart` from distinct node ids and slots within each kind. `Carried.due`, the receiver's part and `Blocks.cons` give `Part.puts_row`. It restores this exact row, clears just its debt and preserves all other LPs' parts. `Owing.receive` is its whole-state operation. `Owing.join` and `Owing.add` compose existing filters. `Carried.over` and `Owing.over` recover the serial state when the messages have been merged.
* **The port flag.** Both calls use the same flag for host wakes, host arrivals and switch drops. With the flag off, they skip the reply tables and `HostHanding` gives equality of the two serial states. With it on, `HostHanding` is `Handing`. This flag comes from the shared image. The per-host selective-repeat flag discussed above is independent.
* **One start.** `Handing.passed` ([Handing.lean](Handing.lean)) and `Switched.passed` ([SwitchTxReady.lean](SwitchTxReady.lean)) say which packet took its blocks along: the only packet with blocks for another LP among the new events, or none. Their premise `away` says that no such packet comes back to its LP (`Shipped.away` in [Ports.lean](../Round/Ports.lean)). A switch moves no blocks if the engine runs without the flag for SACK, or if the port works with credits. The code refuses SACK with credits (`enable_sack` in `executor/src/image.rs`), and `Shipped.lacks` and `lacks_credited` prove that such a switch has no table for blocks.
* **Starting.** `Owing.start sorted whole` uses a serial state with `local_node = none` and strict payload order of the live host and first-queue tables (`RowsSorted`). Newly enabled tables in `executor/src/image.rs` start empty. A preloaded Rust `SackReplies` is a `BTreeMap<PayloadId, SackReply>`, represented by its entries in increasing key order. The Lean external type stores a list, so `SackOrdered` supplies the TCP and switch order at the representation boundary. The validator also compares successive IDs in the Falcon host tables. The ownership checks in `validate/sack.rs` permit preloaded live ACKs. They do not force every table to be empty. `Owing.sorted` preserves the order for subsequent rounds. `Owing.unique` follows from equal filters on the same serial state. No additional axiom or validator exclusion is used.

## Extended ACKs of Falcon

The host keeps the bitmap of an extended ACK separately from TCP replies. The switch uses one map
for both. A row with zero acknowledged bytes carries the two bitmap words. The TCP validator
requires a positive length for a TCP reply. The handoff moves the row under the payload ID of
the packet. The filters in `Owing` remove the row from the serial view until the worker receives it.
[RowsFalconHost](RowsFalconHost.lean) and [RowsFalconReply](RowsFalconReply.lean) show that an
unrelated change of the filtered view leaves the endpoints and the PLB operation intact.

At startup the bitmap tables must have strictly increasing payload IDs. The accepted scan
supplies this for every host. The representation of the shared switch map is the same as for
TCP. A completed sender and a receiver with a pending ACK may coexist in a worker state.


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
