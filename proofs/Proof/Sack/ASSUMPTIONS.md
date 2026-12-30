# TCP with selective acknowledgements (R43)

[SackSpec](Spec.lean) gives the Days interpretation of RFC 2018 and RFC 6675.
[The receiver and sender](../../../executor/src/sack.rs) and
[the TCP controllers](../../../executor/src/tcp.rs) are extracted together
with the executor through [the Time roots](../Time/roots.d/R43).

## What is proved

- `receiver_new_spec`, `receive_spec`, `blocks_spec` and `option_bytes_spec`
  relate the two receiver rings, cumulative frontier, reported blocks and option
  length to the specification.
- [Controller](Controller.lean) proves the window, growth, cut, timeout and RTT
  rules using [the TCP proofs](../Tcp/ASSUMPTIONS.md). These are theorems over
  the same generated functions that the sender calls. In particular,
  `Controller.leave` changes only fast recovery to avoidance. This preserves
  the uninflated window before the timeout and preserves slow start on a
  repeated expiry. `expire_spec` then proves the threshold selection.
- `new_refines`, `fill_spec`, `on_ack_refines` and `on_timeout_refines` give
  the segments and state of `Sender.fill`, `Sender.onAck` and `Sender.onTimeout`
  and preserve `Rep`. The ACK theorem accepts arbitrary block contents.
- `onAck_keeps` and `onTimeout_keeps` preserve a separate, ascending scoreboard
  between SND.UNA and SND.NXT. The ring proofs use logical indices and cover
  every valid head position.

## Inputs and bounds

- `Holds` requires a valid receiver, two permutations of its held blocks
  and the matching cumulative frontier. `Rep` requires a valid sender and
  scoreboard with a correct count of retransmitted octets still outstanding.
- `Ready` requires positive SMSS and the CUBIC window and DCTCP estimate
  bounds of the TCP proofs. A loss uses the smaller of the loss flight and
  cwnd. A timeout supplies the full outstanding flight to the controller so
  it can recover SND.UNA. The controller bounds the loss calculation itself.
- The flow size plus 5 fits in `usize`. An ACK has room in the output vector
  for `2 * total + 3` additional segments. As with the other executor proofs,
  successful allocation is assumed.
- The caller applies `TimerAction` using the new RTO, matches expiry to the
  live timer and arms the next one after a timeout. ACKs may arrive out of
  order. RTT sampling uses `max (now - echo) 1`.

## Live witness and limits

[The adapter](../../../tests/sack_witness.rs) reads six validated checkpoints
of [the incast](../../../configs/tcp_sack.toml) on Scalar. Flow 1 extends its
held range and the resulting ACK starts recovery. The adapter reads the wire
header and the unique option row from the host or switch at both cuts. Flow 2's
active timer fires while recovery is still in progress.

[The theorem](Witness.lean) specializes the extracted receiver, blocks, option
length, ACK and timeout results to the observed inputs. It checks the resulting
sender projections, retransmitted segments and deadlines. The adapter checks
the duplicated controller and timer fields, flight count, pending event,
capacity and logical ranges. Lean represents each four-cell ring at head zero
with zero padding. The initial receiver has one range, so the sorted and recent
lists agree. Physical indices and vacant cells are outside this observation.

The Rust capture, JSON encoding and [comparison](../../../tests/CheckSack.lean)
bind the run to the concrete values. Nine corruptions check this binding.
The general results concern individual extracted steps. Scheduling, side-table
transport, validation of arbitrary checkpoints and device kernels remain
outside this group's proof.
