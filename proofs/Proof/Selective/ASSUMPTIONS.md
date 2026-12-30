# Selective recovery of RoCE queue pairs

The specification is the [LeanGuard semantics of selective
recovery](../../../lean/LeanGuard/Days/RoceSelective/Semantics.lean),
written from Ultra Ethernet Specification 1.0.2 (reliable unordered
delivery). Its head gives the sections and the differences.
[Spec](Spec.lean) is a short name for it, so the checker and the proofs
use the same definitions. The rate and the turns of a sender are those of
the [Go-back-N sender](../Roce/ASSUMPTIONS.md): the DCQCN controller and
the [card](../Card/Spec.lean) of the host. This group builds on that one.
[Registration](group.toml) lists the checked results.

## The five steps of a sender

| Step | Rust | Specification | Theorem |
| --- | --- | --- | --- |
| Its tick comes | `host::pair::selective_tick` | `onTick` | `tick_spec` |
| The card has chosen it | `host::pair::selective_frame` | `onFrame` | `frame_spec` |
| An ACK arrives | `selective::feedback_ack` | `onAck`, `control` | `ack_spec` |
| A NACK arrives | `selective::feedback_nack` | `onNack`, `control` | `nack_spec` |
| Its timeout comes | `selective::timeout` | `onTimeout` | `timeout_spec` |

Each theorem is about a call that returns `Ok`. It gives the new state,
the packet, the tick, the timeouts that start and stop, and the row of a
full trace. A tick sends no packet: the sender then waits at the card.

The table is about a pair without NSCC: the functions get `none` for the
controller and give it back. With the controller of NSCC they are the
steps of `NsccSpec`, see [Nscc](../Nscc/ASSUMPTIONS.md). `settle_by` is
the part that both kinds share. [Lookup](Lookup.lean) says which row and
which controller the host finds for a flow, and that a change of them
leaves every other flow alone.

- **Between two steps** (`Stands`): the sets of acknowledged packets and
  of packets to send again are apart, lie between the first missing and
  the next new packet, and have the counts that the sender keeps. The
  controller is ready, and the status and the tick agree with what the
  sender can do next. `Stands.waits`: the card takes exactly the senders
  for waiting that wait in the specification. `Stands.can_send`: each of
  them has a packet to send. Every step keeps `Stands`.
- **First state** (`admission_refines`, `first_stands`): a sender that
  the validator accepts, and that has no controller of NSCC, stands. If its stage has not started, it is
  `Fresh`, and it stands once the stage starts (`release_refines`).
- **Repeated packets.** The first packet to send again is the smallest
  one (`nextOrdinal_min_repair`), and it passes the two windows (UE
  §3.5.12.6), but it waits for its turn like a new packet. `CursorLeMin`
  in `Stands` says that the search of the code starts at or before it.
- **ACK** (`applyAck_adds`, `ack_applied`): an ACK only adds packets to
  the acknowledged ones. A clear bit says nothing (UE §3.5.11.14). Only
  an ACK that advances the first missing packet restores the initial interval.
- **NACK** (`applyNack_one`, `applyNack_no_retry`, `nack_applied`). A new
  request queues just the named packet and restarts the current interval.
  Even a request for the first gap uses no retry.
- **Timeout** (`applyTimeout_repairs`, `applyTimeout_doubles`,
  `applyTimeout_exhausts`, `timeout_applied`). An expiry queues every
  unacknowledged packet in order and doubles the interval. After the
  configured number of retries, the next expiry ends the sender.
  A superseded timer changes nothing (`onTimeout_stale`, and the case
  `none` of `timeout_spec`). Days treats `retry_limit = 15` as finite,
  while UE uses 15 for unlimited retries.

## Receiver and bit maps

- **Bit maps** ([Bits](Bits.lean), [Ring](Ring.lean)). A set of packets is
  a ring of 64-bit words, with zero bits outside its window. Two packets
  of a window never share a bit, also after the ring has gone round
  (`no_alias_after_wrap`). Each function on the words is the function on
  finite sets.
- **Receiver** ([Receiver](Receiver.lean)). `receive_selective` is
  `onData`, and it keeps the invariant. Each ACK is legal
  (`legalAckAnchor_of_onData`). The stage of the flow gets each byte once,
  when all bytes before it are there (`frontier_credited_at_most_once`).
  With the order `0, 2, 2, 1`, the second `2` counts no byte, and `1`
  counts those of `1` and `2` (`reorder_0_2_2_1_short_tail`).

## Trimmed data

[Admission](Admit.lean) checks that a header belongs to a configured
trim scenario, names a sent packet at an MTU boundary and carries the
right size even on a short final packet. A trim NACK must report the
original size. The missing-packet reason excludes a retransmission bit.

[The receiver step](Trim.lean) returns the borrowed receiver unchanged.
A silent response leaves the whole host unchanged. A NACK allocates a
payload and can reserve a wake, with no progress in the receiver bitmap
or byte frontier. The proof assumes the matching receiver lookup and an
MTU below 2³². The path test reads the matching generator and sender with
a nonzero MTU and 1 to 510 words before feedback. [The trim
proofs](../Trim/ASSUMPTIONS.md) relate those steps to the repair and
spray rules and include a live witness. The caller supplies the original
path choice and orders the calls.

## What the caller supplies

- **The compiler.** It accepts `roce.recovery = "selective"` only with 1
  to 32,640 packets in the window, a retry limit of at least 1, a timeout,
  ACKs of 32 bytes or more, and an ACK for each packet. It gives each side
  `⌈window / 64⌉` words for each bit map.
- **The validator.** Its look-ups must return the generator, the reverse
  route, the receiver and the token of the same flow, and its counts of
  pending events must be right (`Inventory`). For a packet on its way,
  [Admit](Admit.lean) says what `validate::selective::packet` has checked.
- **The handlers.** As for Go-back-N:
  [Dispatch](../Dispatch/ASSUMPTIONS.md) proves for Scalar that they call
  these functions with the event, the flow and the state of one transfer.
- `ack_spec` and `nack_spec` have no premise about the header. With a
  header that the specification refuses, the call returns an error.

## The LeanGuard checker takes the rows that Rust writes

- `accepts_iff` ([Replay](Replay.lean)): the checker accepts the row of a
  sender exactly when it is the step of the specification from the state
  that the row before it left, and shows both states.
- `tick_passes`, `frame_passes`, `ack_passes`, `nack_passes` and
  `timeout_passes` ([Rows](Rows.lean)): the row of each step passes, and
  `Passes.accepted`: the checker then has the new state of the Rust
  sender. It needs `Traced`: a valid configuration, and a tick within the
  run. A sender that starts has it, and each step keeps it.
- `Ticks.join`, `Frames.join` and `Reacts.join`: the row of the rate
  controller is there exactly when the checker expects it.
- The checker does not know the stop time of the run. Every stop time that
  fits the new pacer gives the same state (`settle_free`).

These are results about one row at a time. The parser, the join of the
logs in time, and the last state of a log are not covered.

## Limits

A step that returns `Ok` had room for its counters and timer generations.
The specification counts time in natural numbers. The code and trace store
a later deadline at the last tick of the 64-bit clock and keep its generation
so that the next ACK can cancel it (`selective_deadline_refines`, `onClock`).
Validation requires a stop before that tick. At every time through the stop,
the same timers are live (`live_onClock`). No theorem promises progress under loss. The [threat
model](../../THREAT_MODEL.md) lists the trusted base. The Metal and CUDA
kernels are compared by tests (`tests/roce_selective.rs`), not proved.
