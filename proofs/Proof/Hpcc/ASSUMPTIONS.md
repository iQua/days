# INT-based HPCC

The [specification](Spec.lean) was committed alone first (`a2faaca550be52e7f91b1e603e0a16ba2714ca40`).
It cites Li et al., *"HPCC: High Precision Congestion Control"*, ACM SIGCOMM 2019,
§§3.1–3.2, Eqs. 1–4, and Algorithm 1 (aggregate-window variant), pp. 47–49, cross-checked
against the pinned ns-3 (`alibaba-edu/High-Precision-Congestion-Control` at `9f4be2a9`)
and `Broadcom/csg-htsim` (`841d9e7b`) implementations, and documents the differences from
the standard that we know of. The [threat model](../../THREAT_MODEL.md) applies. Every theorem quantifies
over all admitted inputs in its domain, including imported checkpoints, independent of
their producer.

## Results

| Step | Result in `HpccProof` | Observable consequence |
| --- | --- | --- |
| Spec laws | `HpccSpec.targetQ32_pos`, `targetQ32_le_one`, `windowMin_le_windowMax`, `clampWindow_bounds`, `rateFromWindow_bounds`, `ewmaQ32_le_max`, `ewmaQ32_fits_u64`, `computeWind_zero_load_at_stage_limit`, `computeWind_bounds`, `initialState_valid`, `onAck_stale_preserves`, `onAck_fast_preserves_wc_stage` | Executable specification invariants: positive Q32.32 target `η <= 1`, non-empty `[W_min, W_max]`, EWMA upper bound and 64-bit fit, zero-load upper clamp at stage limit, stale-vector no-op, and fast-ACK preservation of `(W_c, inc_stage, last_update_seq)`. |
| Arithmetic | `target_q32_refines`, `window_max_checked_refines`, `window_max_refines`, `window_min_refines`, `clamp_window_u128_refines`, `clamp_window_refines`, `rate_from_window_refines`, `valid_config_refines`, `int_wire_bytes_refines`, `data_wire_bytes_refines`, `feedback_wire_bytes_refines`, `pacing_interval_ns_refines`, `window_bound_refines`, `packet_payload_bytes_refines`, `can_reach_acks_refines`, `mul_div_floor_q32_refines`, `link_util_q32_refines`, `ewma_q32_refines`, `compute_wind_refines` | Every pure arithmetic helper in `days_executor::hpcc` computes the exact integer formula in `HpccSpec` without floating point or silent overflow. In particular, `mul_div_floor_q32_refines` proves the 32-step restoring-division loop computes exact `⌊bytes * 8e9 * 2^32 / (denom_a * denom_b)⌋` across the full `u64` domain, and `link_util_q32_refines` proves `min(q_curr, q_prev)` with checked 64-bit summation. |
| INT & tables | `stamp_dequeue_refines`, `reconstruct_samples_refines`, `is_stale_vector_refines`, `live_int_insert_spec`, `live_int_remove_spec`, `history_index_spec` | Switch egress stamping charges every serialized packet on a participating egress (including cross traffic) and appends `(waiting_after_dequeue, now_ns, tx_before)` only for `HpccData` when `stamps = true`. Sample reconstruction binds raw hops to validated `(link_id, rate_bps)` pairs. Staleness checks match `HpccSpec.isStaleVector`. Sorted `live_int` and sender-history tables preserve strict ascending key order across insertion, removal, and lookup, and refuse duplicate payload IDs. |
| Controller | `initial_control_state_refines`, `valid_control_state_refines`, `on_ack_refines`, `onAck_preserves_valid` | `hpcc::on_ack` refines `HpccSpec.onAck` across every regime: empty-vector refusal, first-ACK seeding, path-length reseed, stale-vector no-op, same-tick skip, unmatched-link slot reseed, first-hop equal-maxima tie-breaking, fast ACK (`ack_seq <= last_update_seq`) preserving `(W_c, inc_stage, last_update_seq)`, and full-RTT ACK (`ack_seq > last_update_seq`) updating them. Every successful step preserves `HpccSpec.validState`. |
| Host & switch | `packet_wire_bytes_refines`, `packet_cost_refines`, `armed_status_refines`, `settled_status_refines`, `settle_sender_refines`, `restart_time_ns_refines`, `released_credit_refines`, `restart_pacer_refines`, `pace_window_park_refines`, `data_packet_refines`, `receive_data_in_order_refines`, `feedback_control_refines`, `live_timeout_refines`, `timeout_refines`, `switch_int_drop_refines`, `switch_int_dequeue_data_refines` | Host pacing, window parking, floor-aware restart, `HpccData` packet building, Go-Back-N receiver arrival (advancing `expected_psn` by `header.payload_bytes` rather than wire size and echoing CE/`sent_time_ns`), feedback handling (completed pairs ignore feedback; live pairs run `reconstruct_samples` + `on_ack`), RTO rewind without window reduction, and switch INT drop/dequeue lifecycle refine the specification and preserve sorted `live_int`. |
| Admission | `validate_config_sound`, `validate_config_props`, `validate_generator_state_sound`, `validate_receiver_sound`, `live_int_is_sorted_iff`, `histories_are_sorted_iff`, `live_int_matches_iff` | Configuration, sender state, receiver compatibility, sorted table checks, and live-INT hop-count match checks in `days_executor::validate::hpcc` establish the exact preconditions required by the controller and runtime steps, including on imported checkpoints. |
| Sender steps | `start_spec`, `gate_spec`, `pace_spec`, `feedback_spec`, `restart_spec`, `live_spec`, `timeout_spec` | Every step of the shipped sender that returns `Ok` is the step of [`HpccSpec.Sender`](SenderSpec.lean), has its outputs, and keeps the sender valid (`SenderHolds`). `feedback_spec` covers every ACK and NACK: new bytes, no new bytes, the ACK that ends a flow, and a late reply to a flow that has ended. `restart_spec` is the restart after a pause of the link or a return of credits. |
| Wait for the window | `released_credit_refines`, `HpccSpec.waited_covers`, `waited_bound`, `waited_sends` | `released_credit` always returns and is the exact credit of `Sender.waited`. The tick at the release has the credit of the whole time since the floor and of its own interval, or what the next packet costs. The wait never raises it above that cost. If the time since the floor pays for the packet, the tick at the release sends it. |
| Sender validity | `admitted`, `admitted_whole`, `HpccSpec.tick_whole`, `reply_whole`, `restart_whole`, `timeout_whole` | A sender that the validator accepts is valid. The `whole` results say that sequence numbers stay on packet boundaries and that `next_psn` stays at or below the bytes sent. `reply_whole` needs an acknowledgment on a packet boundary. |
| Receiver | `receive_spec`, `receiver_admitted` | Every data packet that the shipped receiver accepts, in order or not, has the result of `LeanGuard.Days.Roce.onData`: the next expected byte, the ACK, duplicate ACK, NACK or suppressed NACK, and the fields of the reply. The receiver stays valid. |
| Step witness | `HpccProof.SenderWitness` | Runs of the shipped functions on one flow of three packets that meet the premises of the theorems of the last three rows. |
| Witness | `HpccProof.Witness.applies` | Connects CI (`tests/hpcc_witness.rs` + `CheckHpcc.lean`) to six captured ACK transitions and in-flight switch `live_int` cuts from a real Scalar run of `configs/roce/hpcc_int.toml` covering initial history seeding, full-RTT stage advance, fast-path multiplicative window cut, full-RTT multiplicative cut with `inc_stage` reset, heavy bottleneck-1 congestion, and bottleneck-2 late-regime additive increase, plus concrete extracted-step witnesses for equal-maxima first-hop tie-breaking, stale-sample no-op, and an anti-vacuity corrupted-capture rejection check. |

## Premises at the boundary

- **Caller bindings in `executor/src/scalar/{host,switch}.rs` and `executor/src/validate.rs`.**
  The theorems of this group are about single steps. Their callers, the event handlers, must
  pass the validated route's `(link_id, rate_bps)` slice, the matching
  `HpccSenderHistory` entry for the flow, the switch's `SwitchIntState` with strictly
  sorted `live_int`, and the packet's `is_first_switch_hop` flag, and must invoke
  `live_int_insert` on incoming switch arrivals and `live_int_remove` on deliveries or
  drops. The handlers of the Scalar engine are extracted. `accepted_on_spec`
  ([Run](../Accept/Run.lean)) proves that every HPCC step of a successful Scalar run from an
  accepted image is the step of `HpccSpec`. The [ledger](../Dispatch/ASSUMPTIONS.md) of Dispatch
  names what stays open, also about the `live_int` records. The full-image validator is not
  extracted, so some premises about the image join it by review
  ([Accept](../Accept/ASSUMPTIONS.md)). The five-backend identity tests (`tests/hpcc.rs`,
  `tests/hpcc_device.rs`) also compare these calls.
- **LeanGuard bridge boundary (decision 1110).** `LeanGuard.Days.AqmEventLog`,
  `TailDropEventLog`, `EcmpEventLog`, `LinkReplay`, `Sources`, `Transport`, and
  `TransportStages` handle HPCC packet kinds (`hpcc_data`, `hpcc_ack`, `hpcc_nack`,
  `hpcc_pacing_timer`) and `"roce_hpcc"` ECMP manifest entries. `LeanGuard.Days.Roce`
  (`roce_transitions.csv`) remains scoped to fixed-rate and DCQCN CE-echo transitions
  because its CSV schema carries neither per-hop INT `(qlen_bytes, ts_ns, tx_bytes)`
  tuples nor HPCC sender history/EWMA/stage state. Real HPCC controller runs are
  formally checked by `tests/hpcc_witness.rs` and `proofs/CheckHpcc.lean` against
  `HpccSpec` and the extracted Rust step `hpcc::on_ack`.
- **Start states that the validator does not check.** `admitted`, `admitted_whole` and
  `receiver_admitted` name four conditions as premises: a sender that waits is `Blocked`;
  `next_psn` is at or below `bytes_emitted`; the receiver's count of packets since the last ACK is
  below `ack_every_packets`; its last NACK is not beyond the expected byte. Every image that the
  compiler makes meets them, because no packet has been sent. The step results above
  keep them (the second one through the `whole` results). The validator accepts an edited image that breaks one of them.
- **Source of the sender specification.** `SenderSpec.lean` names the paper, the authors' ns-3
  code and the Days documents for its rules, and lists the differences that we know of. The start of a flow by its stage
  (`Sender.start`) has no source outside Days.
- **Table size bounds.** `stamp_dequeue_refines` and `live_int_insert_spec` require the
  vector length to remain strictly below `usize::MAX` (`2^64 - 1` on 64-bit targets,
  `2^32 - 1` on 32-bit targets) so `Vec::push` cannot overflow `usize`.
- **Existing PFC inventory proof (`Proof/Pfc/Inventory.lean`).** `PfcControl.Host`
  proves host PFC inventory reconstruction for `RoceGenerator` tables; its theorems
  record the explicit premise `noHpcc` (`∀ g ∈ generators, ∀ h, g.kind ≠ .Hpcc h`).
  HPCC host-link PFC and credit coexistence is tested across Scalar, CPU, Metal, and
  CUDA in `tests/hpcc.rs` and `tests/hpcc_device.rs`.
- **Selective recovery (R25).** HPCC is specified over Go-Back-N. The compiler refuses a queue
  pair that combines HPCC with `recovery = "selective"`, and `validate_hpcc_state` refuses an
  image that holds both. These two refusals are tested in `tests/hpcc.rs`, not proved.
- **Out of scope.** The composition of the steps into a full run and the delivery of events are
  proved in [Dispatch](../Dispatch/ASSUMPTIONS.md), for Scalar only. Progress is not proved.
  Metal (`metal_kernels.metal` + `device_hpcc.rs`)
  and CUDA (`cuda_kernels.cu` + `device_hpcc.rs`) device kernels are verified by the
  five-backend byte-identity gate (`Scalar == CPU-1 == CPU-16 == Metal == CUDA`).

## Known gaps

- The theorems about the steps are about one queue pair. The table of parked senders, the event
  queue and the telemetry of a reply belong to the handlers, which `Proof/Dispatch` covers.
- A returned error is not described: the theorems say what a step does when it returns `Ok`.
