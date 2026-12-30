# Swift delay-based congestion control (R28)

[SwiftSpec](Spec.lean) specifies the selected single-path OCP Falcon v1.2.0
§§10.1–10.3.6 and §10.5 Swift profile on Days' reliable Go-Back-N RoCE
transport, together with the Kumar et al. (SIGCOMM 2020) §3.5
endpoint-preserving flow-scaling formula (recording the Falcon §10.3.4
inverted-denominator discrepancy). The unit is the shipped Swift protocol
module ([swift.rs](../../../executor/src/swift.rs)) and its validator
([validate/swift.rs](../../../executor/src/validate/swift.rs)), extracted
directly from `days-executor` through Charon and Aeneas with no external
stubs. [Registration](group.toml) lists all audited results. The optional
[PLB](../Plb/ASSUMPTIONS.md) sender uses the Swift step and adds a path label.

## What the caller supplies

- **Admission (`Validate.lean`).** The validator checks every sender
  configuration, sender state, timer inventory, receiver configuration,
  circular reservation ring, drain timer, and resident packet descriptor
  (including imported cuts). `validate_sender_config_sound`,
  `validate_sender_state_sound`, `validate_sender_timers_sound`,
  `validate_receiver_state_sound`, and
  `validate_packet_sound` derive `SwiftSpec.validSenderConfig`,
  `SwiftSpec.validSenderState`, `SwiftSpec.validReceiverConfig`,
  `SwiftSpec.validReceiverState`, `SenderInv`, `RingInv`, zeroed inactive
  ring slots, and exact pending timer counts (`ticks`, `rto_total`,
  `rto_at_deadline`, `drain_total`, `drain_at_head`). `receiver_ack_cadence`
  derives one ACK per packet and a zero count since the last ACK for every
  accepted Swift receiver, including imported state. `state_spec` and
  `first_stands` ([State.lean](State.lean)) conclude that every Swift sender
  in the first state of a run stands (`Stands`). No Swift sender waits for
  a stage of a collective, because `scalar::stage::opening` has no way to
  start one. The enclosing
  validator scans the host and switch tables, computes `forward_hops`,
  matches flow/token/route ownership, and tallies pending events across
  the image; those outer scans and error formatting are reviewed wiring.
- **Scale table (`Scale.lean`).** Each Swift sender owns a 130-entry
  config-time scaling table built once by `swift::build_scale_table` from
  `(min_cwnd_q16, max_cwnd_packets * Q16, flow_scale_ns)`.
  `build_scale_table_refines` proves the table satisfies
  `ScaleTableMatches s table` on all 130 bins (`0..130`), and
  `lookup_flow_scale_refines` proves lookup equals
  `SwiftSpec.flowScaleDelay` with zero floating-point arithmetic. The
  caller supplies the table built from the sender's own bounds.
- **Host handler wiring.** At each Swift host event in
  [scalar/swift.rs](../../../executor/src/scalar/swift.rs), the caller
  routes the event to the matching Swift generator or receiver, invokes
  the proved step (`host::pair::tick`, `host::pair::frame`, `on_feedback`,
  `on_timeout`, `on_data`, `on_drain`, `stamp_data_departure`,
  `stamp_feedback_departure`), writes back the returned state, updates
  host counters (`next_payload_seq`, `sourced_packets`,
  `received_packets`, `departed_packets`), installs/cancels physical
  timer events in the FEL, and hands emitted data/feedback packets to the
  host egress queue. Packet store residency, FEL dispatch, event key
  order, PFC class pause/resume delivery, and stage completion observer
  wiring belong to their respective contracts
  ([PacketStore](../PacketStore/ASSUMPTIONS.md),
  [Fel](../Fel/ASSUMPTIONS.md), [Pfc](../Pfc/ASSUMPTIONS.md),
  [Stage](../Stage/ASSUMPTIONS.md)).
- **Shared-path isolation.** Non-Swift RoCE flows (DCQCN and fixed-rate)
  never invoke Swift handlers, carry no Swift timestamps or receiver
  pools, and remain on the unchanged RoCE path. Selection happens once at
  the generator/packet-kind dispatch boundary.

## Proved properties and domains

- **Exact integer arithmetic (`Arith.lean`).** `div_ceil_u128`,
  `div_ceil_u64`, `clamp_u64`, `clamp_u128_to_u64`, `packet_size`,
  `aligned`, `ema_update_u64`, and `ema_update_u128` refine their
  natural-number specifications without overflow on all valid inputs
  (`ema_q16 ≤ Q16`, `lo ≤ hi`, `psn ≤ total`).
- **Wire timestamping and metadata packing (`Timestamp.lean`).**
  `pack_ack_meta`, `ack_meta_valid`, `ack_meta_time`, `ack_meta_level`,
  `ack_meta_departed`, `stamp_data_departure`, and
  `stamp_feedback_departure` prove exact 56-bit timestamp/turnaround,
  5-bit `rx_buffer_level`, 1-bit `departed`, and zero reserved-bit
  encoding, refusing double-stamping, non-monotone turnaround
  (`now < T2`), and timestamps above `2^56 - 1`.
- **Discrete inverse-square-root scaling (`Scale.lean`).**
  `isqrt_u64_domain_spec`, `sqrt_scale_refines`,
  `flow_scale_exact_refines`, `octave_of_refines`, `mantissa_of_refines`,
  `scale_bin_refines`, `interior_rep_refines`, `bin_window_refines`,
  `build_scale_table_refines`, `lookup_flow_scale_refines`, and
  `fabric_delay_target_refines` prove exact agreement between the
  64/128-bit integer implementation and `SwiftSpec.fabricDelayTarget`
  across the full `[1, 2^32]` Q16.16 window domain.
- **Receiver pool and Go-Back-N receipt (`Receiver.lean`).**
  `rx_service_ns_refines`, `quantize_pool_u128_refines`,
  `rx_buffer_level_refines`, `sends_feedback_refines`,
  `build_receiver_feedback_refines`, `on_drain_refines`,
  `reserve_rx_pool_refines`, and `on_data_refines` prove FIFO reservation
  admission/drain on the bounded circular ring (`rx_packets ≤ 4096`),
  both occupancy EMA updates, 5-bit max-pool quantization (`0..=31`),
  pool-exhaustion `SwiftResourceNack` without advancing `expected_psn`,
  in-order/duplicate/out-of-order Go-Back-N feedback, refusal of
  unstamped/non-monotone/overflowing arrivals, and `RingInv`
  preservation.
- **Sender dual-window controller (`Sender.lean`).**
  `effective_cwnd_q16_refines`, `allowed_packets_refines`,
  `in_flight_packets_refines`, `window_open_refines`,
  `has_rtt_elapsed_refines`, `update_time_marker_refines`,
  `compute_ipg_refines`, `compute_fabric_window_refines`,
  `compute_nic_window_refines`, `compute_nic_resource_nack_refines`,
  `compute_nic_for_feedback_refines`, `validate_feedback_header_refines`,
  `on_feedback_refines`, `live_timeout_refines`, and `on_timeout_refines`
  prove exact refinement of `SwiftSpec` for all admitted inputs (including
  target tie `<=`, RTT decrease guards, `ResourceNack` NIC cuts, sub-unity
  `inter_packet_gap_ns = ceil(rtt / cwnd)`, consecutive-timeout `fcwnd`
  reset after `SWIFT_RETRANSMIT_LIMIT = 5`, and `SenderInv` preservation).
- **What a sender does next (`Settle.lean`, `Stands.lean`).** Each step
  ends with `scalar::swift::settle`. `need_refines` and `settle_spec` say
  that it is `SwiftSpec.settle`: a sender with an open window and data left
  waits at the card of its host once its turn has come, and it sets a tick
  before that. Its turn is the gap after its last packet. `Stands` is what
  holds between two steps. `Stands.waits`: the card takes exactly the
  senders for waiting that wait in the specification, and `Stands.can_send`:
  each of them has a packet to send.
- **A tick and a frame (`Tick.lean`, `Send.lean`, `Frame.lean`).**
  `tick_spec` and `frame_spec` are about `host::pair::tick` and
  `host::pair::frame`. A tick is `SwiftSpec.onTick`, and no packet leaves
  with it. A frame leaves when the card of the host has chosen the sender
  ([Card](../Card/Spec.lean)). It is `SwiftSpec.onFrame`: the next packet
  (`emit_spec`), and then the next turn as of the end of the packet. Both
  theorems give the row of the trace too, and the sender still stands.
- **A timeout and a reply (`Timeout.lean`, `Reply.lean`).**
  `timeout_spec` and `feedback_spec` are about `scalar::swift::timeout` and
  `scalar::swift::feedback`, each with the `settle` at its end. They are
  `SwiftSpec.onTimeout` and `SwiftSpec.onFeedback`. `live_timeout_spec`: a
  timeout counts only while a packet is on its way and only at the deadline
  of the sender. `feedback_spec` needs the scale table of the sender. It
  gives the row of the trace, except for the two measured values in it, the
  RTT and the fabric delay. The two are the ones of `on_feedback`.
- **Feedback for PLB ([Plb](Plb.lean)).** `reply_frontier` gives a
  nondecreasing byte frontier after a successful feedback step.
  `plb_event_refines` needs that ordering, the sender invariant and its
  matching scale table. It proves the exact condition for an event, the
  newly acknowledged packet count, the updated smoothed delay, and the
  pre-update target and effective window. `plb_window_bound` discharges
  the arithmetic bound. [Feedback](../Plb/Feedback.lean) composes the
  result with the Swift reply and PLB counter step.
- **The retransmission timer (`Spec.lean`, `Sender.lean`, `Send.lean`).**
  The timer of a sender runs exactly while something is on its way
  (`onItsWay`: `snd_una < next_psn`). It starts with the first packet that
  leaves, also with one that is sent again (`emit_spec`). An ACK of something
  new starts it again if more is on its way, and stops it if not
  (`on_feedback_refines`). After a timeout nothing is on its way, so it stands
  until the next packet leaves (`on_timeout_refines`). Falcon (Sections 9 and
  9.1.5) has one timer for each packet. Days has one for each sender, as TCP
  does. The timeout of the oldest packet on its way can come later than in
  Falcon, by at most the time between its departure and the last new ACK. It
  never comes earlier.
- **No sender is left behind (`Served.lean`).** A sender with data left and
  nothing on its way gets no ACK and no timeout. `Alive` says that it waits
  at the card or has a tick, or that its turn comes after the end of the run.
  It also says that the timer runs exactly while something is on its way. The
  first state has it (`Alive.start`, and `first_alive` for an accepted image),
  and each step keeps it (`Alive.tick`, `Alive.frame`, `Alive.feedback`,
  `Alive.timeout`). `Alive.wakes`: a sender with data left and a timeout
  that is not 0 waits, or has a tick or a running timer, or its turn comes
  after the end of the run. `Alive.feedback` and `Alive.timeout` have premises
  about their step only. `first_alive` has one premise about the image: a
  running timer is not set for 0 ns.
- **A NACK that reports a loss cuts the window (`Loss.lean`).**
  `cut_for_loss_refines` links the code to `cutForLoss`, for the first
  timeout and for a `SwiftNack`. `nack_cuts_window` is the rule for one
  step of `onFeedback`: if the RTT that the NACK measured has passed since
  the time marker, the step moves the marker to now and cuts the window,
  either by the rule for each ACK or by `maxCut`. Its premises: the NACK
  is not stale and does not finish the flow, and `minCwnd ≤ maxCwnd`,
  which validation checks (`SenderInv.min_le_max`).

## LeanGuard bridge and scope boundary

[LeanGuardBridge](LeanGuardBridge.lean) formally characterizes how
LeanGuard's existing checkers interact with Swift traffic:

- **RoCE v1 checker (`RoceEventLog`) is explicitly out of scope for Swift
  congestion control.** `roce_event_log_v1_scope`,
  `roce_event_log_excludes_swift_cc`, and
  `roce_event_log_excludes_resource_nack` prove that
  `LeanGuard.Days.RoceEventLog` accepts only `congestion_control ∈ {"dcqcn", "none"}`
  and only feedback kinds `ACK`/`NACK`/`DuplicateAck`. Swift's dual-window
  (`fcwnd`, `ncwnd`) delay controller, `T1`/`T2`/`T3`/`T4` wire timestamps,
  `SwiftResourceNack`, and receiver drain ring therefore lie outside the
  RoCE v1 replay checker; Swift's own transitions are emitted as
  `MechanismTransitionRecord::Swift` and verified directly by the
  extracted Rust refinement theorems and the live CI witness.
- **Fabric-level LeanGuard checkers (`AqmEventLog`, `TailDropEventLog`,
  `LinkReplay`, `EcmpEventLog`) cover Swift packets uniformly.**
  `aqm_event_log_swift_kinds`, `taildrop_swift_priorities`, and
  `link_replay_swift_priorities` prove that `SwiftData`, `SwiftAck`,
  `SwiftNack`, and `SwiftResourceNack` are recognized as data/feedback
  packet kinds with split data/feedback priorities (matching
  `FlowDescriptor::packet_priority` in `executor/src/image.rs`).

## Checks and limits

- **Recorded steps of real runs** ([Witness](Witness.lean),
  `tests/swift_witness.rs`, `CheckSwift.lean`). CI compares ten steps and
  tables of Scalar runs with the specification, with the whole new state:
  a delay at the target and 1 ns above it, two ACKs within one RTT, an
  arrival at a full receiver pool, its `SwiftResourceNack` at the sender
  with the frame that follows in the same nanosecond, a drain, a window
  below one packet with the frame at the turn after the gap, and the table
  of 130 entries. The test also changes one value, and the check then fails.
  The PLB witness uses the same Swift reply capture. The PLB replay
  consumes a Swift sample to check the round decision and packet paths.
- **Planted errors (`proofs/mutate-swift.sh`).** The named theorems cover
  the delay tie, two RTT guards, the cut after a loss, the gap of a window
  of exactly one packet and the test for outstanding data. The PLB cases
  remove the stale guard and read the previous smoothed delay.
- **Backends and boundaries.** CPU-1, CPU-16, Metal, and CUDA
  implementations are verified by complete-state byte-identity tests
  against Scalar across ordinary runs, Full mode, intermediate cuts, and
  split-priority PFC. Host-handler glue, TOML lowering, FEL dispatch,
  and GPU kernels lie outside the Charon/Aeneas extraction boundary
  (see [THREAT_MODEL.md](../../THREAT_MODEL.md)).
