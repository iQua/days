# BBR version 3

[Spec](Spec.lean) is written from draft-ietf-ccwg-bbr-05, before any Rust. [Examples](Examples.lean)
has its worked cases and [BRANCHES](BRANCHES.md) its audit. The theorems are about the functions of
`executor/src/bbr.rs` and `executor/src/bbr/packets.rs`, about the sender on the scoreboard of SACK
(`executor/src/sack/bbr.rs`), its steps in a host (`executor/src/scalar/host/bbr.rs`), and the first
state that the validator accepts (`executor/src/validate/bbr.rs`).

## What is proved

`Whole` ([Whole](Whole.lean)) says that the record of BBR, what it is told of the TCP sender, and the
store of the packet records stand for one state of the specification. `Room` ([Room](Room.lean))
bounds the numbers of this state by a budget. Each function that the sender calls never fails, equals
its rule of the specification, and keeps both.

- **The start ([Start](Start.lean)).** `accept` admits exactly the flows of `Admitted`. For these,
  `new` gives the state of `begin` before its first packet, and `Whole` and `Room` hold.
- **An ACK.** `check_if_application_limited`, `deliver` ([Arrive](Arrive.lean)), `sample_rtt`,
  `lose_below` ([LossEvents](LossEvents.lean)), `save_cwnd`, `restore_cwnd` and `update_on_ack`
  ([Update](Update.lean), [Calls](Calls.lean)) are the steps of `onAck` with these names. `deliver`
  is the fold of `UpdateRateSample` over the packets of one range, and `lose_below` is `markLost`.
  `Whole.advance` takes the acknowledged packets from the list.
- **A timeout.** `on_timeout` is `markLost` for all packets, `SaveCwnd` and the window of one segment.
- **Sending ([Send](Send.lean)).** `send` is `transmit`. `departure`, `has_room` and
  `note_full_window` are `due`, `room` and the last line of `act`. `whole_packet` computes the index
  and the size that `next` computes from its segment; its theorem has the two formulas and does not
  name `next`.
- **The store ([Ring](Ring.lean)).** After `reserve`, each packet of the window has a slot of its own,
  and the store finds the records of before.

`Holds` ([Joined](Joined.lean)) adds the TCP sender and its scoreboard: the three rows of a flow stand
for one sender of the specification.

- **The sender.** `begin`, `on_ack`, `on_timeout` and `on_tick` are those of the specification
  ([Open](Open.lean), [Ack](Ack.lean), [Expire](Expire.lean), [Begin](Begin.lean)): the state after
  the step, the packets, and what happens to the resend timer. What the functions of BBR
  need from their caller is proved here: the ranges of an ACK, the end of the lost packets, and that
  each packet is a whole one.
- **The departure event.** `arm` gives the time of the next departure, if its event is not set yet
  (`arm_spec`). An event at another time changes nothing (`on_tick_spec`).
- **The host ([Host](Host.lean)).** One call of `step` for a start, an ACK, a timeout or a departure
  event gives the packets of the specification with their numbers and headers, the timer that it
  withdraws and the next one, the departure event, the completion, and the counters of the
  generator. All other rows of the host stay.
- **A flow from event to event** ([BbrHistory](../Dispatch/OnSpec/BbrHistory.lean)). `Known` holds
  between two events. At most one departure event is later than the last step (`one_tick`), and a
  packet that waits for its time has its event (`waits`). [BbrSteps](../Dispatch/OnSpec/BbrSteps.lean)
  says which calls of the host take these steps, and in which order their events are set.
- **The first state.** A sender that passes the comparison of the validator is in the state from
  which the history begins ([First](First.lean), [BbrInitial](../Accept/BbrInitial.lean)), also in a
  stage that waits. If the event that starts the flow also sends its first packet, `first_packet`
  gives the state after it.

## What the premises are

- **Ranges.** Times are at most `2^52` ns, 52 days. A rate sample is at most `2^40` bytes per second,
  8.8 Tbit/s. The clock of the pacer stays below `2^64`, in 1/1024 ns.
- **The budget** is at most `2^57`. An ACK can use 4 and twice the octets that it delivers, a loss the
  size of the packet and 2, a departure or a timeout one packet and 1. So it covers a flow that sends
  about `2^53` octets, with everything that it sends again.
- **The window** has fewer than `2^30` packets. A step uses at most about three windows of the budget
  for an ACK (`ackCost`), so the budget covers some `10^9` ACKs with a window of 40 MB.
- **The pace.** A packet needs at most 52 days at the pacing rate (`Paces`).
- **An ACK** acknowledges and reports whole packets (`Whole.Ack`). [Receiver](Receiver.lean) proves
  this for each ACK of a receiver that gets the packets of the flow.

`tests/bbr_witness.rs` computes all of these premises on captured runs, compares each state, packet
and event with the specification, and checks that it refuses 61 kinds of wrong lines.
It also checks each departure event that withdraws the resend timer of its flow against the rule of the
run model, and eight wrong forms of it ([BbrTimerWitness](../Dispatch/BbrTimerWitness.lean)).

## What the caller supplies

- **The run.** An event comes at its time and not later than any other of the flow, and the event
  list keeps the timer and the departure events until then. The theorems of the history have this as
  premises (`later`, `front`, `due`). For a whole run of an accepted image they are proved:
  [`accepted_bbr_on_spec`](../Accept/RunBbr.lean) has no such premise.
- **The first state.** The theorem uses `bbr::accept`, which the validator calls before, that a flow
  has at least one octet (`validate/tcp.rs`), and that its size plus 5 fits into a `usize`
  (`validate/sack.rs`). Both checks are read and not extracted.
  `built` shows that the constructors give well-formed ring buffers.
- **`row.state` of a sender that has sent nothing.** The validator compares it with that of
  `Bbr::new` beside the call of `fresh`, because Aeneas cannot print the comparison of this struct.
  This line is reviewed and not proved. No theorem rests on it: `begin` writes the state anew, and
  its result does not depend on the old one (`begin_state`).
- **A saved state.** For a flow that has already sent, `Known` is a premise: the image does not have
  the history of the flow. The validator checks its records, its departure event and its token.
- **The compiler and the kernels.** `src/scenario/compile/bbr.rs` and `executor/src/kernels/bbr.inc`
  are not extracted. A test compiles the kernel text as C++ and compares it with the Rust, the whole
  state after each call.

`proofs/mutate-bbr.sh` plants forty-five errors in the Rust. Each must fail at its theorem. They have not
been run yet.
