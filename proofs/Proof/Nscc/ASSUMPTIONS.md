# NSCC, the congestion control of Ultra Ethernet (R42)

[Spec](Spec.lean) is written from the Ultra Ethernet Specification 1.1, §3.6.13, before any Rust.
[Examples](Examples.lean) has its worked cases and [BRANCHES](BRANCHES.md) its audit. The theorems
are about the functions of `executor/src/nscc.rs`, extracted with the group Time
(`Proof/Time/roots.d/R42`).

## What is proved

- **The controller ([Steps](Steps.lean)).** Each function equals its rule in the specification and
  never fails: `on_ack`, `on_nack`, `on_inferred_loss`, `on_send`, `on_unmark`, `can_send`. Each
  theorem also gives `Room` of the next state ([Room](Room.lean)), which keeps every sum and product
  in its word, so the theorems compose along a run.
- **The parameters and the admission ([Config](Config.lean)).** `NsccConfig::new` accepts exactly the
  parameters that the specification calls valid, with a threshold for quick adapt of at least 1 ns.
  `admits` accepts exactly the flows with `Admitted`, the premise of the theorems about the steps.
- **The ACK in 24 bytes ([Pack](Pack.lean)).** `ack_carries`: the sender reads out what the receiver
  put in, and the selective ACK comes back unchanged. The time in it is the departure of the data
  packet plus the service time.
- **The send time is not stored.** `last_copy` ([Config](Config.lean)): whenever a round trip counts,
  the copy that is answered is the last one. So its own time is that in the record of the
  specification, and the sender keeps only how often it sent a packet again (two bits).
- **The sender ([Sender](Sender.lean)).** `Stands` relates the Rust sender to `NsccSpec.Sender`. A new
  sender stands for `initSender`, and `frame`, `ack`, `nack` and `timeout` keep it. `need` equals
  `NsccSpec.need`: retransmissions wait for the window too. `waiting_bytes` is the sum of the sizes
  of the packets that wait, without a walk over them ([Lists](Lists.lean)).
- **Event bytes ([Sender](Sender.lean)).** Each charged step gives `Stands` with its exact new budget.
  A frame costs its size, including a retransmission. A NACK costs the size of the packet it newly
  queues. A timeout costs the positive increase in waiting bytes. An ACK costs the bytes it takes
  off the waiting list plus `newlyRcvd`. Ignored feedback and `need` cost zero.
  For any such sequence, `charges_bound` gives `budget ≤ 3 * sent + 256 * units`, where `sent`
  counts retransmissions and `units` is the largest receiver report processed so far. This is
  at most `4 * sent` if `256 * units ≤ sent`. The receiver rounds up each cumulative report.
  Charging only increases leaves one rounding error over the run, giving `4 * sent + 255`
  under the delivery premise below. One byte, a timeout and a late ACK cost 259 bytes.

- **The steps of the host ([Turn](Turn.lean), [Reply](Reply.lean), [Expiry](Expiry.lean)).** `Holds`
  ([Holds](Holds.lean)) adds to `Stands` what the generic host code keeps between two steps: the
  place of the sender at the card, the byte counts, and that such a pair has neither DCQCN nor a
  byte window. `selective_tick`, `selective_frame`, `feedback_ack`, `feedback_nack` and
  `selective::timeout`, called with the controller of the pair, are `tick`, `frame`, `ack`, `nack`
  and `timeout` of the specification. Each theorem gives the deadlines, the next tick, the packet or
  the end of a stage that the function returns, and `Holds` of the next state with its new budget.
  Clamped deadlines are as in the group Selective (`onClock`).
- **The start of a later stage ([Release](Release.lean)).** `start_roce` gives such a pair a new
  controller state, and from then on it is `initSender` with the time of that event.
- **A run ([Witness](Witness.lean)).** The scalar run of `tests/nscc/witness.toml` has a timeout, two
  NACKs of trimmed packets and a late ACK. `replay` gives all fourteen states of the sender from the
  specification. Its inputs are the times of the events, the two cuts, and that no packet is marked.
  `witnessed`: on the captured states, the extracted timeout, second NACK and late ACK give the
  captured controller. `tests/CheckNscc.lean` compares the capture with `replay`; fourteen changed
  captures are refused.

## Narrower than the specification

`Config.valid` alone does not keep `inc_bytes` in 64 bits. `admits` refuses a flow if one of these
does not hold, with `B` its size in whole units of 256 bytes:

- `B` is less than `2^40` (1 TB), and the flow has fewer than `2^32` packets;
- `alpha * target` in Q16.16 fits in 64 bits;
- `B` times the largest increase per byte, and `B * BDP`, fit in 63 bits (this one decides at real
  sizes);
- `7 * MaxWnd * target` fits in 64 bits.

With an MTU of 4096 bytes, a target equal to the base round trip and a link of 800 Gb/s, the largest
flow is 1.1 TB at a base round trip of 10 µs, 922 GB at 100 µs and 10 GB at 1 ms. It falls in
proportion to the rate and to the round trip.

## What the caller supplies

- **Selective recovery.** The theorems of [Sender](Sender.lean) take each step of recovery as given,
  in the form in which the group [Selective](../Selective/ASSUMPTIONS.md) proves it (`ack_applied`,
  `nack_applied`, `timeout_applied`, `emit_spec`).
- **The same MTU on both ends.** `Stands.mtu`: the MTU of the controller is that of the queue pair.
  The receiver has to use it too, or `frontier` of `ack_carries` does not hold.
- **The clock.** A run ends within `2^41 - 1` ns (36 minutes). `selective::controller` checks it.
- **What `Holds` needs at the start.** The rate of the pacer is the link rate of the controller
  (`line`), and the receiver has not counted more than the flow has (`known`, `early`).
- **What an ACK says (`Says`, `meant`).** `Says` relates the packed header to the ACK of the
  specification. `ack_carries` gives it for a header that the receiver has just written and
  `depart_refines` keeps it when the packet leaves. `meant`: if the round trip counts, the time in the
  header is that of the last copy, which `last_copy` gives. A run has to carry both for each ACK on
  its way. A valid checkpoint alone does not give them.
- **Recovery and delivery.** Show `Charges` for each prefix starting at zero, including the prefix
  before a checkpoint. Count as `live` the outstanding bytes outside the repair queue, zero on
  exhaustion. A frame adds its size to `live` and cannot grow the queue. For a NACK or timeout,
  `live' + (waiting' - waiting) ≤ live` with subtraction at zero. A newly queued NACK adds exactly
  the target size to the queue. At exhaustion both counts fall to zero. For a NACK in this case
  `nack_idle` gives the unchanged controller and the caller supplies the changed recovery state.
  An ACK grows neither set. Each processed report must come from bytes already sent by that
  flow, so `units ≤ rcvdUnits sent` even if ACKs arrive out of order.
- **Room for the next step.** Bound the sent bytes including the next frame to ensure
  `4 * sent + 255 < 2^62`. In `2^41` ns a link of 800 Gb/s sends less than `2^48` bytes.
- **The echo of a NACK.** `nack` takes the send time of the trimmed packet and whether that was a
  retransmission. Packet trimming returns them.

## Not proved

- `NsccSender::new` is not extracted, because it boxes slices. It takes the state from
  `NsccState::new`, which is proved, and two rings of zeros. `start_refines` starts there.
- That an event of the engine calls the right one of these functions, with the entry of its own flow.
  The groups Dispatch, Local and Round prove this for the other transports. Their theorems do not
  cover pairs with NSCC yet.
- That a checkpoint whose pair has already sent satisfies `Holds`. The image does not have the send times
  of the packets on their way. A pair that has sent nothing is covered: `Proof/Accept/NsccInitial.lean`
  takes `Holds` from the call of the validator, and `Proof/Dispatch/OnSpec/NsccSteps.lean` carries it
  through the steps, with the premises above taken from the history of the pair.
- `inflight` can be negative, and the specification gives no lower limit: the receiver counts in units
  of 256 bytes, rounded up. The proof uses only that its size is at most the sum above.
- `src/scenario/compile/nscc.rs` parses text and is not extracted. Tests check its ranges, defaults
  and refusals.
- `executor/src/kernels/nscc.inc` is not extracted. A test compiles it as C++ and compares it with the
  Rust on random events.

`proofs/mutate-nscc.sh` plants twenty-two errors in the Rust, five of them in the host code, and names
the theorem at which each must fail.
