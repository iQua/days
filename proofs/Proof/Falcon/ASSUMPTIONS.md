# The Falcon transport (R45)

[Spec](Spec.lean) is written from the Falcon Networking Transport Protocol Specification 1.2.0, before any Rust.
[Examples](Examples.lean) has its worked cases and [BRANCHES](BRANCHES.md) its audit. The theorems are about the functions of
`executor/src/falcon.rs`, `falcon_window.rs` and `falcon_cc.rs`, and about the code of the host that calls them
(`executor/src/scalar/host/falcon.rs`), extracted with the group Time (`Proof/Time/roots.d/R45`).

## What is proved

For each step: it never fails, it equals the step of the specification, and the relation between the two states holds after it.

- **The window ([Tree](Tree.lean), [Window](Window.lean)).** Two rings of bits, a tree of departure times and an array of counts are
  the list of packets of the specification (`Holds`). Each function on them changes the list as its name says. The three searches
  give the lowest waiting packet, the next packet that left at a given time or before, and the earliest departure.
- **The congestion control ([Cc](Cc.lean)).** `on_reply_event` and `on_repeat` equal `Control.onReply` and `Control.onRepeat`. They
  call the functions of Swift, whose proofs are used here. `plb_event` gives the numbers for PLB.
- **The sender ([Sender](Sender.lean), [Lose](Lose.lean), [Timers](Timers.lean), [Reply](Reply.lean)).** `choice`, `need`,
  `on_frame`, `on_reply`, `on_timer` and `due_ns` equal the functions of the specification with the same names. `Sends` is the relation.
  `FrameIs` identifies repetitions by the first unsent PSN before the step. `OutcomeIs` gives the newly acknowledged count,
  the single transition to completion and the optional PLB input. Ignored replies report zero and cannot complete again.
- **The receiver ([Pool](Pool.lean), [Receiver](Receiver.lean), [Arrive](Arrive.lean)).** `on_data` and `on_ack_timer` equal `onData` and
  `onAckTimer`, applied after the packets whose time is before the event have left the buffer. `drained` repeats `onDrain` for these
  packets. `departs_spec`: a reply of the receiver with the time `T3` that Swift writes is a reply that `on_reply_spec` takes.
  `PoolIs.empty` requires zeroes in both words of every unused slot. Arrivals preserve the posted event even when an immediate
  ACK clears the deadline. Each timer dispatch consumes the event and keeps the token.
- **The start ([Start](Start.lean)).** `check_config` accepts exactly the parameters that `Config.valid` accepts and with which a full
  receive buffer empties in `2^62` ns. The first states are those of the specification.
- **The steps of a sender at its host ([Holds](Holds.lean), [Tick](Tick.lean), [Replied](Replied.lean), [Host](Host.lean)).** `Stands` relates
  the sender, its generator and its handle to the sender of the specification between two steps: the state, the place at the card, the
  counts of packets and bytes, and the pending timeout, which is `dueNs` within the stop time. A tick is `onTick`, a frame `onFrame`, a reply
  `onReply` and a pending timeout `onTimer`. Each theorem also gives the timeout that is set and the one that is taken back
  (`Replaces`), and the next tick. `expired_ran`: a timeout that is not the pending one changes nothing. `table_built`: the table of
  square roots that the host builds is the one of `TableOk`.
- **The steps of a receiver at its host ([Answer](Answer.lean), [Receive](Receive.lean)).** Data is `onData`, and the event of the ACK timer
  is `onAckTimer` if an ACK is due. `AnswerIs`: the packet of an answer has the kind, the header, the bitmap, the size and the label that
  the specification gives. `ack_timer_ran`: a waiting ACK has one event at its due time, if this is within the stop time.
- **The history of a pair** ([FalconHistory](../Dispatch/OnSpec/FalconHistory.lean), [FalconSteps](../Dispatch/OnSpec/FalconSteps.lean),
  [FalconInitial](../Accept/FalconInitial.lean)). `Known` and `Hears` hold after each step of the two ends, `Dormant` holds until a stage starts,
  and `travels` takes a reply from the receiver to the sender. An ACK that waits leaves exactly at its time. The first states
  follow from the validator ([FalconStart](../Accept/FalconStart.lean), see below).
- **A run ([Witness](Witness.lean)).** `tests/falcon_witness.rs` captures each event of three small runs, and goes on from a checkpoint at each instant.
  `tests/CheckFalcon.lean` runs the specification on them and evaluates the premises and conclusions above after each event. It changes
  one word of each line in turn, and all of these lines are refused.

## Premises on a run

- **A round trip takes time** (`Arrives.trip`): a reply comes later than the packet it answers left. The code keeps one time for the
  timers of RACK, and the specification one for each packet. The two differ if a packet leaves in the nanosecond in which a reply
  comes whose packet left in the same nanosecond. A frame takes at least 1 ns, so no run has this: `Left` and `Made` carry it.
- **The clock.** Times are at most `2^56 - 1` ns, the limit of Swift. Beyond it the functions refuse. The events come in the order of
  time.
- **Fewer than `2^64 - 1` departures** (`on_frame_spec`). `Known.few` proves it: each frame takes at least 1 ns, so there are no more
  departures than nanoseconds. It asks that a frame starts when the one before has left, which is the promise of the card.
- **A free space at equal times.** A packet that leaves the receive buffer at the time of an arrival is still in it for this arrival.
  The specification has two events at one time there and names no order.

## From a pair of steps to a run

[`accepted_falcon_on_spec`](../Accept/RunFalcon.lean) proves these laws across the driver calls for a pair
whose next new packet number starts at zero. [The dispatcher](../Dispatch/OnSpec/FalconWhole.lean)
keeps one history of both ends, including the clocks, packet times, queue and reply rows. Its
[steps](../Dispatch/OnSpec/FalconActions.lean) use the actual host calls. The shared driver proof accounts
for timer removal and replacement. The proof of the turn supplies the serialization interval.

## What the caller supplies

- **The turn.** `tick_spec` proves that the tick is the armed one (`CardProof.Due`), and all steps prove `Stands.pacer`. That the card gives a sender
  its turn in the order of the queue, and frees itself between two frames, is proved for all transports with the port
  (`Proof/Card`, `Proof/Dispatch`).
- **PLB.** The move of the label is the function of [R29](../Plb/ASSUMPTIONS.md). `reply_spec` proves the numbers for it (`OutcomeIs`). That
  `host_falcon_reply` hands them on is proved in Dispatch with the parameters of this flow. The run checks compare the labels.
- **Timers.** `replied_ran`, `expired_ran`, `tick_spec`, `frame_spec` and `ack_timer_ran` give the events that a step posts. That the event list
  keeps them until their time, and removes one that is taken back, is the premise that the caller proves for a run. `falcon_held_ack`
  itself refuses an event with a foreign token or without the mark, so `ackTimer r = (parent.payload, true)` is a conclusion there.
- **The table of square roots.** `table_built` asks that `scalar::swift::sender_table` has made it. That the host still has it at a reply is proved
  for both Swift and Falcon by [SwiftStore](../Dispatch/SwiftStore.lean).
- **The validator.** `validate::falcon::flow` is not extracted, because it takes the pending timers as `&dyn Fn`. It calls
  `validate::falcon::start`, which is extracted, and refuses the image if that fails. `start_ran` in [First](First.lean) says what a
  successful call has found. [FalconStart](../Accept/FalconStart.lean) concludes: the parameters of each pair are valid (`start_valid`), and
  a pair that has sent nothing satisfies `Passed`, `Known` or `Dormant`, and `Hears`. `start_known` also holds for a later cut before the
  first frame. For the first image, `start_first` asks that the compiler sets the first tick if it is within the run, and else stops the
  sender. `tests/falcon_witness.rs` checks this on its runs. That `flow` makes the call for each pair, with the handle of its generator, is
  read. So is the count of the pending events.
- **A saved state.** For a pair that has already sent, [the continuation theorem](../Accept/RunFalcon.lean)
  asks for the [history at that cut](../Dispatch/OnSpec/FalconBook.lean). This includes `Known`, `Hears`, the
  clocks, the last use of the card and the packets still in flight. The image lacks the earlier sequence of
  transmissions. A completed sender may still have a peer with a pending ACK. The [general results for
  accepted images](../Accept/ASSUMPTIONS.md) require no such history.
- **The parameters of Swift and PLB** are checked by their own functions.
- **The compiler.** `src/scenario/compile/falcon.rs` is not extracted: it parses text. Tests check each range and default.
- **The kernels.** `executor/src/kernels/falcon.inc` is not extracted. A test compiles it as C++ and compares it with the Rust on random
  runs.

`proofs/mutate-falcon.sh` lists 53 planted errors. The two added for the run concern the byte count of the last packet
and the blocked status of a sender waiting for a stage. The join checked the search text and theorem names only.
