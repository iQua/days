# Per-packet spraying and entropy-based multipath selection (R26)

[SpraySpec](Spec.lean) is the independent Tier-1 specification written from
Ultra Ethernet Specification 1.0.2 (January 2026) §§3.5.10.1, 3.6.16.1, and
3.6.16.3–3.6.16.4, committed alone at
`4a8e94d97b61b20d8be94a0263ae662f1f64c11e` before any Rust implementation or
proof. [Registration](group.toml) lists all audited results extracted directly
from `executor/src/spray.rs` and `executor/src/validate/spray.rs` through
`Proof/Time/roots` (`roots.d/R26`, `RustTime`), reusing the existing
`SeededSpec`, `FatTreeSpec`, `RailSpec`, and `SelectiveSpec` specifications
without duplicating enum discriminants.

## What the caller supplies

- **Configuration and lowering.** `src/scenario/compile/spray.rs` admits
  `[routing] policy = "Spray"` only on canonical k-ary FatTree (`k ≥ 2`, even)
  and SpectrumX Rail (`asws ≥ 1, psws ≥ 1`) topologies, rejecting stray
  `spray` / `entropy_count` / `hold_ns` / `saturated_pct` options on static
  policies, and rejecting Go-Back-N RoCE queue pairs that request spraying
  (requiring R25 selective recovery, UE §3.6.16.1). Static routing is the
  default. It allocates a `SprayImage` only when a flow requests
  [PLB](../Plb/ASSUMPTIONS.md). That image can also contain static neighbors.
- **Structured fabric link tables.** `SprayFabric` indexes physical links by
  structured fabric coordinates (`host_switch`, `host_uplink`, `host_downlink`,
  `link_a`..`link_d`). Validation (`validate_fabric_links`) checks that every
  table entry points to the exact directed physical link between the named
  switches or host/leaf endpoints. For a routed pair the canonical forward
  and reverse routes use rank zero. Static neighbors keep their ordinary
  routes. Every host in the image must attach to a leaf.
- **Host / switch dispatch and union channels.** At image entry, Scalar, CPU,
  Metal, and CUDA select the static or sprayed path once (`<const SPRAY: bool>`
  on Scalar/CPU; dedicated `DAYS_SPRAY` modules on Metal/CUDA), keeping static
  hot paths, struct sizes, and existing CUDA fatbins `0..=5` unchanged.
  Feedback, TCP ACKs with or without SACK, selective ACKs and NACKs and NSCC
  ACKs carry the choice of the data packet that triggered the reply. The
  spray decoder finds the rank with the original endpoints, then exchanges
  them to retrace the path. A PLB reply uses the triggering label with a
  separate feedback key. PFC covers all candidate links in both directions.
  Link credits are refused when PLB is present. Link control frames and
  stage notifications never spray.

## State invariants and proved properties

- **Seeded hash and flow key (`Hash.lean`).** `hash_words`, `hash2`, `hash4`,
  and `flow_key` refine `SpraySpec.hashWords` and `SpraySpec.flowKey` using
  `splitmix::mix` (`SeededSpec.mix`), with no wall clock, worker ID, unordered
  iteration, or global PRNG entering any choice.
- **Oblivious spraying and seeded affine permutation (`SpecLaws.lean`,
  `Permute.lean`).** `permuteInEpoch` and `permute` form a bijection on
  `0 .. d - 1` within every epoch (`permuteInEpoch_inj`, `permuteInEpoch_surj`,
  `permute_epoch_nodup`, `permute_epoch_surj`), hitting every candidate
  exactly once per epoch even for non-power-of-two fanout (`k=6`, `psws=3`).
  Extracted `epoch_params`, `permute_in_epoch`, `permute`,
  `cached_epoch_params`, `cached_permute`, `select_random`, `select_permute`,
  and `select_ecmp` refine `SpraySpec`, and the runtime epoch cache preserves
  exact stateless equivalence (`cached_permute_refines`).
- **Feedback-aware penalty FIFO and saturation bypass (`SpecLaws.lean`,
  `Feedback.lean`).** Extracted `is_saturated`, `feedback_expire`,
  `feedback_penalize`, `feedback_select`, and `feedback_fifo_valid` refine
  `SpraySpec`. Every concrete two-array doubly-linked FIFO passing
  `feedback_fifo_valid` corresponds to a valid `SpraySpec.fifoValid` queue
  whose length equals `blockedCount` (`fifo_length_eq_blockedCount`). While
  unsaturated, `feedback_select` terminates in at most `E` probes, skips every
  unexpired penalized EV, and consumes skipped cursor positions; when
  saturated (`blockedCount * 100 ≥ E * saturatedPct`), it ignores penalties
  for that selection, selects `permute(cursor)`, and advances `cursor` by 1.
- **Structured path decoding and union-channel completeness (`Path.lean`,
  `Channels.lean`).** Extracted `candidate_count`, `ecmp_rank`,
  `choice_to_rank`, and `decode_path_links` refine `SpraySpec.Fabric` on both
  FatTree and SpectrumX Rail topologies, and `collect_pair_forward_hops`
  covers every `(link, next_link_opt)` hop of every canonical candidate path
  in either direction. The forward and reverse claims are
  `packetLinks_covered_by_flowUnionChannels`,
  `feedbackLinks_covered_by_flowUnionChannels`,
  `collect_pair_forward_hops_covers_all_ranks` and `collect_reply_hops`.
- **Admission and checkpoint cuts (`Admit.lean`).** Extracted `config_valid`,
  `fabric_shape_valid`, `validate_flow_spray_state`, `packet_choices_sorted`,
  `valid_packet_choice`, and `lookup_packet_choice` enforce `SpraySpec`
  config validity, Go-Back-N RoCE refusal on sprayed rows, FIFO cut consistency
  (`untilNs ≤ minPending + holdNs`), strictly sorted live packet choices,
  exact binary-search lookup, and legal choice domain bounds across cuts.
  `routed_iff` identifies paths by unequal host slots. `validate_static_neighbor`
  characterizes an empty static row independently of its ordinary route
  and Go-back-N flag. `CheckedPolicy` keeps a labelled row free of a FIFO
  and spray ordinal and checks its PLB state and configuration. The projection
  to `SpraySpec` uses the zero fields of Random to check a Static config.
  Choice refinement requires an active spray mode. `static_no_spray` proves
  a zero choice domain and no decoded spray rank for Static.

## LeanGuard bridge (decision 1110)

[Guard](Guard.lean) proves step-for-step equality between
[LeanGuard.Days.Spray](../../../lean/LeanGuard/Days/Spray/Semantics.lean)
(executed by `days_mechanisms_check spray`) and `SpraySpec` across config
validation, hash folds, permutations, ECMP hop hashing, oblivious selection,
marked-feedback penalization, feedback-aware selection, and transport
admission. CSV decoding and CLI I/O remain outside the local step proof,
matching the repository's LeanGuard replay boundary.

## Checks and limits

- **Real-run witness (`Witness.lean`, `tests/CheckSpray.lean`,
  `tests/spray_witness.rs`).** CI checks unedited Scalar runs covering
  non-power-of-two fanout (`k=6` FatTree `m=9` over 2 full epochs and Rail
  `psws=3`), all-paths-penalized feedback saturation bypass (`fifo_count = 3`
  of `E = 3`), and Selective RoCE retry across an unedited checkpoint cut with
  live in-flight choices. The witness checks the queues each reply visits
  against the reversed path of its data packet. There are five corruptions rejected by
  `CheckSpray.lean` and positive/negative `days_mechanisms_check spray` runs.
- **Premises met by real runs (`Premises.lean`, `SprayWitness.premises`).** The
  path and channel theorems assume `FabricWired`: every link table entry joins
  the two nodes its index names. The feedback theorems assume
  `ConcreteFifoInv`. The witness captures the lowered tables of a `k=6` FatTree
  and a `psws=3` Rail run, the endpoints of every image link, and the penalty
  queue with all three values blocked. The kernel checks these values, and
  `FabricCapture.wired` and `fifo_linked` derive the two assumptions from the
  checks. For other images, `validate_fabric_links` makes the same wiring check
  at admission; that Rust function is tested, not extracted.
- **Mutation suite (`proofs/mutate-spray.sh`).** Mutating the permutation
  epoch, omitting one candidate channel hop, bypassing penalized EV checks,
  altering the saturation boundary, swapping the directions of the two paths
  and admitting Go-Back-N RoCE under spraying each target a named proof.
  The static-neighbor case targets rejection of ordinary Go-back-N beside PLB.
- **Multi-backend parity and off-path gate.** Scalar, CPU-1, CPU-16, Metal,
  and CUDA complete-state identity is verified across both existing and
  sprayed corpora; partitioned execution explicitly rejects sprayed images,
  and so does the viewer, which draws one route per flow. A Full run records
  the choice of every data packet that moved (`observed_choices`), and the
  packet and FIFO exports derive each path from it.
- **Low-severity boundaries.** 64-bit counter/timestamp overflow (`j + 1`,
  `cursor + step + 1`, `now + hold_ns`) returns explicit `None` / overflow
  errors rather than wrapping. Topologies outside canonical k-ary FatTree and
  SpectrumX Rail are explicitly refused at lowering and validation.
