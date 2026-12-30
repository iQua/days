# Packet trimming (R31)

[Spec](Spec.lean) is written from the Ultra Ethernet Specification 1.1 before any Rust.
[Examples](Examples.lean) has its worked cases and [BRANCHES](BRANCHES.md) its audit. The theorems are
about the functions of `executor/src/trim.rs`, `validate::trim::high` and the switch and host
steps extracted with Time. [Registration](group.toml) lists the checked results.

## What is proved

- **Admission ([Admit](Admit.lean)).** `refusal` gives the first refusal of `TrimSpec.refusal`. The last
  one, a limit above `2^64 - 1`, cannot occur for the words of Rust. The parser of TOML refuses it.
- **The switch ([Switch](Switch.lean)).** `Holds` relates the state of a port to the class `high` of the
  specification. An empty port holds, and `arrive`, `next_high` with `take_high` keep it. `arrive`
  equals `TrimSpec.arrive`. Its outcome determines what the caller does
  with the data and the packet (`after`). `serve_high` and `serve_data`
  give the high FIFO priority at each service opportunity under every
  data discipline. Service of data leaves the empty high FIFO unchanged.
- **The receiver ([Reply](Reply.lean)).** `answer_trimmed` equals `TrimSpec.onTrimmed` for an MTU below
  `2^32`. The NACK also has the sent time and the original size of the packet.
- **The sender ([Reply](Reply.lean)).** `blames_path` says whether `TrimSpec.penalized` reports the path
  choice.
- **A checkpoint ([Stored](Stored.lean)).** `validate::trim::high` accepts exactly the states whose packets
  belong to `high`, with the right number of bytes and within the limit.

## Joined steps

- [Ingress](Ingress.lean) derives `Tells` for data from the extracted queue
  decision on the waiting data alone, for both marking points and tail
  drop. A later header and an ordinary control packet use the same FIFO
  with their respective limits. Each preserves the resident copy and
  the trim count. Neither takes another mark.
- [Port access](Switch.lean) covers the standalone high queue and
  the same queue in a SACK port. Writing it back leaves the option
  table, pause state and telemetry attached to that port unchanged.
- [Adapter](Adapter.lean) proves the RoCE branch of `scalar::queue::trim`.
  It uses the source sender table for eligibility and the egress link's
  target for the last hop. On a cut it writes the header into the packet
  store, keeping the payload, flow, PSN, send time, retransmission bit
  and CE. The new size is the lesser of the prior size and the configured
  limit. A pending upstream completion sees the data size once and a
  later completion sees the header.
- [Service](Service.lean) proves the shipped `serve_high` step for any
  data discipline. Given the matching port reads, successful residency
  start and route lookup, it clears the pending wake, installs the head
  in service and updates only the high FIFO in the queue's scheduling
  state. The waiting data, their charge and the scheduler are unchanged.
- [Queue](../Queue/ASSUMPTIONS.md) covers the precomputed egress choice,
  wake token, counters and both observation orders. A switch charges the
  shortened length. A receiver records the header without adding a delivery.
- [Selective](../Selective/Trim.lean) proves that the receiver and its
  bitmap are unchanged and describes the reply, source counters and wake
  on a successful call. The path test reads the original sender.
  [Feedback](Feedback.lean) relates the named repair and timer to
  `TrimSpec.onNack`. A NACK preserves the retry count, exhaustion and
  acknowledgments. Only its target can be added to the pending set.
  `path_feedback` relates the path test and the extracted FIFO penalty to
  `TrimSpec.onPathFeedback`. A stale reply and a last-hop cut without CE
  leave the path alone.

## What the caller supplies

- A consistent image, event, packet and port. The image and table reads
  in `roce_arrival` must locate the flow, source, actual egress link and
  resident packet. `Holds` describes the high FIFO. Data length and
  charge must describe the same waiting packets. The validator must
  accept the policy. The waiting count has a 64-bit successor and fewer
  than 2⁶⁴ cuts occur at one port.
- The size removed from the high FIFO equals the size placed there.
  The saved data size of an outstanding transmission is positive and
  fits 32 bits. Dispatch must order its completion before a later one.
- `targeted_repair` is about a sender without NSCC. The trim NACK of a
  sender with NSCC is `NsccProof.nack_spec`, whose premise `meant` is that
  the NACK has the send time of the copy that was cut.
- The sender has a positive MTU and 1 to 510 acknowledgment words.
  The receiver MTU fits 32 bits. The sender satisfies `Stands`. For
  spraying, the caller supplies the saved choice, the feedback FIFO
  invariant and its expiry bound. It tests the original sender before
  processing the NACK. The handler's sequencing is outside this group.
- `Facts` relates the eight aggregate inputs of `TrimScenario` to the
  scenario. The image walk in `validate::trim::facts` uses iterators
  and is outside extraction. The TOML compiler and GPU kernels have
  separate tests. The proofs here do not cover complete runs.

## Live witness and sensitivity

[The Scalar test](../../../tests/trim_witness.rs) reads the eight facts
from the compiled three-flow image. [Witness](Witness.lean) checks them
against the scenario, proves admission and replays the simultaneous
arrivals, the cut of payload 17 from 4,096 to 64 bytes, its high service,
two data departure decisions, and the last-hop NACK for PSN 0.
The test compares the receiver before and after the header.

See the planted errors for [packet trimming](../../mutate-trim.sh) and
[selective recovery](../../mutate-selective.sh).
