# RoCE queue pairs

[RoceSpec](Spec.lean) gives the sources and the differences from
InfiniBand and RoCEv2. The steps of a sender and of a receiver are
specified in the executable [LeanGuard transport
semantics](../../../lean/LeanGuard/Days/Roce/Semantics.lean), the rate
in the [DCQCN semantics](../../../lean/LeanGuard/Days/Dcqcn/Semantics.lean),
and the turns of a sender in
[Turn](../../../lean/LeanGuard/Days/Turn.lean). This group is about
Go-back-N. [Selective](../Selective/ASSUMPTIONS.md) builds on it.
[Registration](group.toml) lists the checked results.

## The four steps of a sender

| Step | Rust | Specification | Theorem |
| --- | --- | --- | --- |
| Its tick comes | `host::pair::go_back_n_tick` | `onTick` | `tick_spec` |
| The card has chosen it | `host::pair::go_back_n_frame` | `onFrame` | `frame_spec` |
| An ACK or a NACK arrives | `qp::feedback` | `onFeedback`, `control` | `feedback_spec` |
| Its timeout comes | `qp::timeout` | `onTimeout` | `timeout_spec` |

Each theorem is about a call that returns `Ok`. It gives the new state,
the packet, the tick, the timeouts that start and stop, and the row of a
full trace. A tick sends no packet: the sender then waits at the
[card](../Card/Spec.lean) of its host, which serves its waiting senders
in turn.

- **Between two steps** (`Stands`): the positions are ends of packets
  with `snd_una ≤ next_psn ≤ bytes_emitted ≤ total`, the controller is
  ready, and the status and the tick agree with what the sender can do
  next. `Stands.waits`: the card takes exactly the senders for waiting
  that wait in the specification. `Stands.can_send`: each of them has a
  packet to send and an open window. Every step keeps `Stands`.
- **First state** (`admission_refines`, `first_stands`): a sender that
  the validator accepts stands. If its stage has not started, it is
  `Fresh`, and it stands once the stage starts (`release_refines`).
- **Rate** (`phase_one_spec`, `control_refines`): a tick, a frame and a
  timeout see the timers of the controller up to and with their own
  nanosecond. A reply sees them before its own nanosecond. Then it cuts
  the rate for a CE echo, or it freezes the controller if it ends the
  flow.
- **Sender and receiver** ([Coupled](Coupled.lean)): the byte that the
  receiver expects lies between `snd_una` and `bytes_emitted`, also when
  a sender has gone back behind it. A packet that was good when it left
  is good when it arrives. These laws are about the specification alone.
- **Receiver** ([Receiver](Receiver.lean), [Arrival](Arrival.lean),
  [Delivery](Delivery.lean)): progress in order, one report for each
  gap, duplicates, the group of packets for one ACK, and the echoes of
  CE and of the send time. The stage of the flow counts the new bytes
  before the reply is built.

## What the caller supplies

- **The compiler.** It binds the key of a flow, the MTU, the positive
  length, the start, a unique flow and token, and the line rate of the
  first link. For DCQCN the validated traffic key has the parameters of
  the controller. [Setup](Setup.lean), [Line](Line.lean) and
  [Opening](Opening.lean) cover the controller, the interval of a full
  packet at the line rate, and the first state of the sender and of the
  receiver. A flow without congestion control needs 3 bit/s or more. The
  allocation of the tables, routing, the first event key and the order
  of the stages are the work of the caller.
- **The validator.** Its lookups must return the owner, the generator,
  the reverse route, the receiver and the token of the same flow, and
  its counts of pending events must be right. `Inventory`
  ([Admission](Admission.lean)) names them. Enumeration, indexing, the
  checks of routes and priorities, and the texts of the errors are
  reviewed, not proved.
- **The handlers.** The event is for the host that runs it, and flow,
  token, packet, slot and class are those of one transfer. A reply
  carries whether it is an ACK or a NACK. The host gives its number, the
  number of nodes, its own counters and its card.
  [Dispatch](../Dispatch/ASSUMPTIONS.md) proves for Scalar that the
  handlers do this, the order of the events, the removal of a cancelled
  timer, and the composition into a whole run that returns without an
  error. `accepted_on_spec` ([Run](../Accept/Run.lean)) says that every
  RoCE step of such a run from an accepted image is the step of its
  specification. The [PFC](../Pfc/ASSUMPTIONS.md),
  [credit](../Credit/ASSUMPTIONS.md) and
  [packet-store](../PacketStore/ASSUMPTIONS.md) contracts apply.
- **One premise of `feedback_spec`:** the acknowledged byte is the end
  of a packet. The receiver takes only whole packets, and `Coupled.reply`
  is the law for it.

## The LeanGuard checkers take the rows that Rust writes

- **Transport** ([RoceEventLog](../../../lean/LeanGuard/Days/RoceEventLog.lean)).
  `tick_passes`, `frame_passes`, `reply_passes` and `timeout_passes`:
  the checker computes from the row of each step the state, the packet
  and the status of the specification. `Passes.accepted`: it takes the
  row and goes on with the new sender. `check_receiver_row_iff` is the
  same for a receiver. Its row needs more than the step itself, for
  example a send time that is not after the arrival.
- **Rate.** `Written.accepted` ([Join](Join.lean)): the row of the
  controller is there exactly when the checker expects it, and the
  checker takes the rate from it.
- **Tables and timers.** `advance_row`, `snapshot_row` and the four
  `*_timers` results ([WitnessTable](WitnessTable.lean)): after each row
  the checker has the Rust sender, its two tables show it, and the
  timers that it computes are those of the step.
  `sender_binding_iff` and `receiver_binding_iff`
  ([WitnessBinding](WitnessBinding.lean)) say which rows fit an event.
- **The stop time.** A checker may not know it. Every stop time that
  fits the new pacer gives the same state, so the choice does not matter.

These are results about one row at a time. The parser, the hash tables,
the join of the logs in time, and the last state of a log are not
covered.

## Words and errors

The translation uses the pinned models of the core library. The
specification has natural numbers, explicit rounding and the limits of
the machine words. A step that returns `Ok` had room for its counters,
payloads and times. A returned error is described only where a theorem
names it: [Allocate](Allocate.lean), [Answer](Answer.lean),
`arrival_refused`, `receive_overflow` and `mode_refines`. The validator
counts the frames that a pair can still send through the stop time
([Schedule](Schedule.lean)). That this count is large enough is not
proved. The theorems about steps and runs do not use it: a counter that
overflows ends a run with an error.

No theorem here promises progress. A lost last packet stays lost if the
timeout is off.

The [threat model](../../THREAT_MODEL.md) lists the trusted base. The
Metal and CUDA kernels are compared by tests, not proved.
