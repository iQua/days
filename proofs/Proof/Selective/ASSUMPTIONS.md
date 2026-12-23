# Selective recovery and out-of-order placement (R25)

[SelectiveSpec](Spec.lean) is the independent Tier-1 specification written from
Ultra Ethernet Specification 1.0.2 §§3.5.7.1, 3.5.10.6, 3.5.11.4.5–7,
3.5.11.13–14, 3.5.12.3.1, 3.5.12.5–7, 3.5.15.1–3 and 3.5.20.3, committed alone
at `ca686cea0d03dd7daf699243142b553153d45512` before any Rust implementation or
proof. [Registration](group.toml) lists all audited results extracted directly
from `executor/src/roce_selective.rs`, `executor/src/scalar/selective.rs` and
`executor/src/validate/selective.rs` through `Proof/Time/roots` (`RustTime`),
reusing the existing RoCE (`Proof/Roce/`) and DCQCN (`Proof/Dcqcn/`) executor
types without duplicating enum discriminants.

## What the caller supplies

- **Configuration and lowering.** `src/scenario/compile.rs` admits
  `roce.recovery = "selective"` only with `reorder_packets ∈ 1..=32640`,
  `retry_limit ∈ 1..=u32::MAX`, `retransmit_timeout_ns > 0`,
  `ack_size_bytes ≥ 32`, `ack_every_packets == 1`, and `duplicate_ack == true`.
  Go-Back-N remains the default and allocates no `HostSelectiveRoceState`.
- **Bitmap word allocation and sizing.** `RoceSelectiveReceiverState` and
  `RoceSelectiveSenderState` allocate `bitmap_words(reorder_packets) =
  (reorder_packets + 63) / 64` 64-bit circular words (at least 1 word, at most
  510 words). Validation checks this length on every fresh and imported image.
- **Host lookups and event dispatch.** At each host step, `scalar/host.rs`
  resolves the owning host, flow descriptor, generator slot, selective sender
  or receiver slot, packet descriptor, and DCQCN/PFC/credit state, then emits
  returned child events and S1 contiguous byte-frontier credits in the order
  specified. The separate [RoCE](../Roce/ASSUMPTIONS.md),
  [DCQCN](../Dcqcn/ASSUMPTIONS.md), [PFC](../Pfc/ASSUMPTIONS.md),
  [credit](../Credit/ASSUMPTIONS.md) and
  [packet-store](../PacketStore/ASSUMPTIONS.md) contracts apply.

- **A tick that the link stops.** `SelectiveSpec.onBlockedTick` states a pacing
  tick that a pause of the data class (IEEE Std 802.1Qbb-2011) or a missing
  credit (`CreditSpec`) stops: no packet, no credit earned, a parked pacer
  without a next tick, status blocked, or stopped after exhaustion. Its form is
  the class-paused tick of LeanGuard's `replaySenderStep`. `Stops` in `Gate.lean`
  states the test. The set of parked pairs that the test also updates belongs
  to the [PFC](../Pfc/ASSUMPTIONS.md) contract.
- **Time floor of LeanGuard.** `replayFloor`, the earliest time of the next tick
  after an ACK or a NACK, is a value of LeanGuard's replay and not of
  `SelectiveSpec`. `tick_refines` states it; the ACK and NACK theorems do not.
- **Repair cursor.** `Valid` requires that `repair_cursor` is at or before the
  first queued repair. Every fresh image satisfies it and every step keeps it.
  The validator does not check it: an edited checkpoint can break it, and the
  sender then repairs a later packet first.

## State invariants and proved properties

- **Circular bitmap projection and wrap safety (`Ring.lean`).**
  Every circular bitmap `words` with `words.len() = ⌈W/64⌉` and zero bits
  outside `[lo, hi)` (where `hi - lo ≤ W ≤ 64 * words.len()`) projects bijectively
  to a canonical sorted duplicate-free finite ordinal set in `[lo, hi)`.
  No two distinct ordinals in `[lo, hi)` ever alias to the same `(word, bit)`
  slot, even across arbitrary wrap-arounds (`no_alias_after_wrap`).
  `popcount64`, `ctz64`, `cto64`, `ring_test`, `ring_set`, `ring_clear`,
  `ring_clear_range`, `ring_close_prefix`, `ring_extract_sack`, `ring_or_sack`,
  `ring_find_first_set`, `ring_fill_unacked`, `bitmap_popcount`,
  `ring_zero_outside`, and `bitmaps_disjoint` refine their finite-set
  specifications exactly.
- **Selective receiver and S1 byte frontier (`Receiver.lean`).**
  `receive_selective` refines `SelectiveSpec.onData` on every valid receiver
  state and data packet, preserving the receiver bitmap invariant and zero-outside
  property after prefix closure and wrap. Every emitted `RoceSelectiveAckHeader`
  satisfies `legal_ack_anchor`. Contiguous byte frontier publication credits
  each byte of `[0, total_bytes)` at most once — including a short tail packet
  and the `0, 2, 2, 1` sequence where duplicate `2` credits `0` bytes and `1`
  credits both `1` and `2`.
- **Selective sender reliability (`Sender.lean`).**
  - `apply_selective_ack` ORs positive evidence from `cack_ord`, `trigger_ord`,
    and `sack_bitmap`, never clears an acknowledged bit or infers loss from a
    clear SACK bit, cancels newly acknowledged pending repairs, preserves
    `acked ∩ pending_repairs = ∅` and `pending_repair_count = |pending_repairs|`,
    and resets `retry_count` and the generation-tagged timer only when `una_ord`
    strictly advances.
  - `apply_selective_nack` schedules only the named outstanding unacknowledged
    ordinal (ignoring already-acknowledged or already-queued ordinals), never
    rewinds `high_ord`, and cleanly exhausts when `target_ord == una_ord` and
    `retry_count ≥ retry_limit`.
  - `live_selective_timeout` suppresses every stale generation or mismatched
    deadline with zero state change.
  - `apply_selective_timeout` enumerates all unacknowledged ordinals
    `[una_ord, high_ord) \ acked` in strictly increasing order (`next_ordinal`
    always returns the minimum pending repair), increments `retry_count`, and
    transitions to terminal exhaustion (`pending_repairs = ∅`, timer disarmed,
    `exhausted = true`) once `retry_limit` is exceeded.
  - `selective_window_bound`, `selective_armed_status`, and
    `settled_selective_status` refine `SelectiveSpec`, ensuring retransmissions
    bypass the reorder and byte windows (UE §3.5.12.6) while still being charged
    to the pacer.
- **Whole sender steps (`Tick.lean`, `Gate.lean`, `Restart.lean`, `Resume.lean`,
  `Ack.lean`, `Nack.lean`, `Timeout.lean`, `Start.lean`).** For each step, if
  the state is valid (`Live`: `Valid` and a valid DCQCN controller; `tick`
  needs `Valid` only) and the shipped call returned without an error, then the
  new state, the packet and the timer changes are those of `SelectiveSpec`, and
  the state is valid again (after a tick: `Ticked.live`). The rate and the due time that the specification
  reads are those of the DCQCN controller after the step, which the theorems
  also state. `validated_sender` gives the valid start from the checks of the
  validator, and `stage_start_refines` the release of a stage that waits.
  A record of a step (`full`) is outside these statements.
  `SenderWitness.lean` evaluates the shipped functions on one transfer and
  applies each theorem to it.
- **Admission and cut preservation (`Admit.lean`).**
  Every admitted fresh or imported checkpoint state accepted by
  `validate::selective::validate_sender` and `validate::selective::packet`
  satisfies the selective sender/receiver/bitmap preconditions, and every
  transition preserves them across checkpoint cuts.

## LeanGuard bridge (decision 1110)

[Guard](Guard.lean) proves step-for-step equality between
[LeanGuard.Days.RoceSelective](../../../lean/LeanGuard/Days/RoceSelective/Semantics.lean)
(executed by `days_roce_check selective-receiver` and
`days_roce_check selective-trace`) and `SelectiveSpec` for receiver arrivals,
initial state, ticks, ACKs, NACKs, timeouts, and resumes. CSV decoding,
whole-trace joins, and CLI I/O remain outside the local step proof, matching
H3's LeanGuard replay scope.

## Checks and limits

- **Real-run witness (`Witness.lean`, `tests/CheckSelective.lean`,
  `tests/selective_roce_witness.rs`).** CI checks real unedited Scalar runs
  covering `0, 2, 2, 1` with a short 500 B tail, dropped last ACK recovery via
  RTO + `DuplicateAck`, and circular bitmap wrap past slot 64 across an unedited
  checkpoint cut, plus 3 negative corrupted captures that fail the checker.
  Targeted NACK repair scheduling/cancellation and retry exhaustion are proved
  in `Sender.lean`, mutated in `mutate-selective.sh`, and tested end-to-end
  across backends in `tests/roce_selective.rs`.
- **Mutation suite (`proofs/mutate-selective.sh`).** Mutating SACK OR to
  assignment, frontier credit to one MTU, targeted NACK to Go-Back-N rewind,
  stale timer generation suppression, and retry exhaustion boundary each
  changes the extracted Lean and fails its named proof.
- **Multi-backend parity and off-path gate.** Scalar, CPU-1, CPU-16, Metal,
  and CUDA complete-state identity is tested across both existing and selective
  corpora. Go-Back-N and non-selective images allocate no selective state and
  execute the unchanged non-selective Metal/CUDA round kernels.
- **Low-severity boundaries.** Unrepresentable 64-bit timestamps or
  `timer_generation` (`u64::MAX`) return explicit `GeneratorTimeOverflow`
  errors rather than wrapping. Global progress/liveness under arbitrary loss
  is not claimed.
