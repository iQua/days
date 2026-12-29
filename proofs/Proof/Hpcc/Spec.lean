import Std

/-!
# INT-based High Precision Congestion Control (HPCC)

Yuliang Li, Rui Miao, Hongqiang Harry Liu, Yan Zhuang, Fei Feng, Lingbo Tang,
Zheng Cao, Ming Zhang, Frank Kelly, Mohammad Alizadeh, and Minlan Yu,
*"HPCC: High Precision Congestion Control"*, ACM SIGCOMM 2019, §§3.1–3.2,
Eqs. 1–4, and Algorithm 1 (aggregate-window variant), pp. 47–49.
No RFC defines this control law (the IETF HPCC++ material is an informational draft).

Cross-checked for telemetry fields, dequeue boundary, and the two ACK regimes
against the pinned simulator implementations (without inheriting their floating-point
rounding or mismatched queue boundaries):
* HPCC ns-3 (`alibaba-edu/High-Precision-Congestion-Control` at `9f4be2a9`):
  `simulation/src/point-to-point/model/rdma-hw.cc:744–913` (`HandleAckHp`, `UpdateRateHp`),
  `switch-node.cc:195, 223–224` (`SwitchNotifyDequeue`), and `int-header.h`.
* `Broadcom/csg-htsim` at `841d9e7b`:
  `sim/hpcc.cpp:192–203, 355–418, 498–512` and `sim/queue_lossless_output.cpp:124–141`.

## Differences from the standard

* **Minimal INT tuple and route binding.** Each measured switch egress stamps a
  3-word tuple `(qlen_bytes, ts_ns, tx_bytes)` with no fixed five-hop cap and no
  hardware bitfield quantization (unlike ns-3 `IntHop`'s 128 B / 80 B / 24-bit fields).
  Link bandwidth `B_i` (bit/s) and directed link identity `link_id` are recovered from
  the validated route (`route[1..=H]`) and immutable link descriptors. The controller
  compares link identities before differencing so dynamic paths never subtract unrelated
  counters.
* **Stamping boundary.** A participating switch egress stamps an HPCC data packet at
  dequeue (`TxReady`), *after* removing it from waiting queue bytes (`qlen_bytes`
  excludes the dequeued packet and any earlier in-service packet) and *before* adding
  its wire size to the port's cumulative `tx_bytes` counter. Every serialized packet
  on a participating switch egress link, including cross traffic, increments `tx_bytes`
  with checked 64-bit addition. This matches ns-3 `SwitchNotifyDequeue`; htsim stamps
  `qlen` before subtracting the dequeued packet.
* **Wire overhead versus payload PSNs.** Logical telemetry storage (`24H` bytes per
  live packet across `H` measured switch hops) is separate from configured wire overhead
  `int_bytes_per_hop` (zero permitted). Total INT wire overhead `H * int_bytes_per_hop`
  is charged on both data packets (`payload_bytes + int_wire_bytes`) and echoed feedback
  packets (`ack_size_bytes + int_wire_bytes`) in link serialization, switch queueing,
  MTU/headroom, pacing, and channel lookahead. Application PSNs, `total_bytes`,
  `expected_psn`, `snd_una`, `next_psn`, and `bytes_emitted` count application payload
  bytes only.
* **Q32.32 fixed-point arithmetic.** No floating point appears on the simulation path.
  Normalized link load uses Q32.32 (`Q32 = 2^32`) with exact integer floor per term:
  `u_i = floor(min(q_i, q_i_prev) * 8*10^9 * 2^32 / (B_i * T)) + floor(Δtx_i * 8*10^9 * 2^32 / (B_i * Δt_i))`,
  refusing any term or sum exceeding `2^64 - 1`. Target utilization is
  `η_q32 = floor(target_ppm * 2^32 / 1_000_000)`. EWMA smoothing uses exact integer floor
  `U' = floor(((T - τ) * U + τ * u_max) / T)` with `τ = min(Δt_max, T)` and initial `U = 1`
  as in the authors' ns-3 code (htsim starts with `U = η`; the paper gives no value). Multiplicative window scaling uses exact
  integer floor `W = floor(W_c * η_q32 / U') + ai_bytes` clamped to `[W_min, W_max]`.
* **Aggregate-window variant, ties, and zero-load limit.** Only Algorithm 1's aggregate
  window variant is modeled (no per-hop `multipleRate` and no HPCC-PINT). Maximum-hop
  selection breaks exact `u_i` ties in favor of the first (smallest-index) measured hop,
  including when every measured hop reports `u_i = 0`. A zero-load smoothed utilization
  (`U' = 0`) when `inc_stage >= max_stage` clamps directly to `W_max`.
* **History, staleness, and path changes.** The first complete INT vector (`H >= 1`)
  establishes sample history without altering `(U, W, W_c, R, inc_stage)` and updates
  `last_update_seq` to `snd_nxt` only if `ack_seq > last_update_seq`. If a subsequent
  vector has a different hop count, history is reseeded with no controller update. If hop
  counts match and any matched link has `ts_new < ts_prev` or `tx_new < tx_prev`, the
  entire vector is stale and alters neither history nor controller state. Otherwise,
  unmatched links reseed their slot without differencing, same-tick matched links
  (`ts_new == ts_prev`) neither difference nor overwrite history, and strictly newer
  matched links (`ts_new > ts_prev`) are measured and refresh their slot on both full-RTT
  (`ack_seq > last_update_seq`) and fast-react (`ack_seq <= last_update_seq`) replies.
* **Loss of the first packet.** Days saves the first complete INT vector even on
  NACK 0. The next ACK can then change the window. The authors' ns-3 code tests
  `m_lastUpdateSeq == 0` and uses that ACK to start its history again. For example,
  at 100 Gb/s with T = 13 μs, let NACK 0 report a queue of 100 kB and ACK 1000
  report 120 kB. After that ACK the window is 95,645 bytes in Days and 162,500
  bytes with the ns-3 history rule.
* **Window bounds, pacing, and Days RoCE transport.** Initial and maximum window is the
  bandwidth-delay product `W_max = floor(max_rate_bps * T / (8 * 10^9)) >= 1`, minimum
  window is `W_min = max(1, floor(min_rate_bps * T / (8 * 10^9)))`, and pacing rate is
  `R(W) = clamp(floor(W * 8 * 10^9 / T), min_rate_bps, max_rate_bps)`. Underlying
  reliability is Days' Go-Back-N RoCE queue pair (nonwrapping byte PSNs, cumulative
  ACKs and NACKs both echoing the triggering packet's INT prefix, optional fixed RTO
  without timeout-driven window reduction, host-link PFC and link credits). After
  the first send, the pair can take its next turn once
  `ceil(wire_bytes * 8 * 10^9 / R)` ns have passed since its last send at the
  card. The calculation uses the current rate and the full MTU plus INT bytes.
  The pair also needs room in its window and a turn at the card. Completed pairs
  (`snd_una >= total_bytes`) ignore further feedback.
-/

namespace HpccSpec

def maxU32 : Nat := 2^32 - 1
def maxU64 : Nat := 2^64 - 1
def maxU128 : Nat := 2^128 - 1

/-- Q32.32 fixed-point unit (`1.0`). -/
def q32One : Nat := 2^32

/-- Bits per byte per nanosecond (`1 B/ns = 8 * 10^9 bit/s`). -/
def bitsPerByteNs : Nat := 8_000_000_000

/-- Parts-per-million denominator for `target_ppm`. -/
def ppmScale : Nat := 1_000_000

/-- Immutable HPCC controller configuration (`[flow.traffic.hpcc]`). -/
structure Config where
  /-- Baseline propagation RTT `T` in nanoseconds (§3.2). -/
  baseRttNs : Nat
  /-- Target link utilization `η` in parts per million (`1..=1_000_000`, §3.3). -/
  targetPpm : Nat
  /-- Additive increase step `W_AI` in bytes (Algorithm 1, lines 13 & 17). -/
  aiBytes : Nat
  /-- Maximum consecutive AI stages `maxStage` (Algorithm 1, line 12). -/
  maxStage : Nat
  /-- Minimum pacing rate `R_min` in bit/s. -/
  minRateBps : Nat
  /-- Maximum (and initial BDP) rate `R_max` in bit/s. -/
  maxRateBps : Nat
  /-- Per-hop INT wire overhead in bytes (0 permitted). -/
  intBytesPerHop : Nat
  deriving Repr, DecidableEq

/-- Target utilization `η` quantized to Q32.32 (`floor(target_ppm * 2^32 / 10^6)`). -/
def targetQ32 (c : Config) : Nat :=
  c.targetPpm * q32One / ppmScale

/-- Maximum (and initial) window from BDP: `floor(R_max * T / (8 * 10^9))` (§3.2). -/
def windowMax (c : Config) : Nat :=
  c.maxRateBps * c.baseRttNs / bitsPerByteNs

/-- Minimum legal window: `max(1, floor(R_min * T / (8 * 10^9)))`. -/
def windowMin (c : Config) : Nat :=
  max 1 (c.minRateBps * c.baseRttNs / bitsPerByteNs)

/-- Pacing rate derived from window `W` and base RTT `T`:
    `clamp(floor(W * 8 * 10^9 / T), R_min, R_max)` (§3.2, Algorithm 1 line 27). -/
def rateFromWindow (c : Config) (windowBytes : Nat) : Nat :=
  let raw := windowBytes * bitsPerByteNs / c.baseRttNs
  min c.maxRateBps (max c.minRateBps raw)

/-- Clamp a candidate window to `[W_min, W_max]`. -/
def clampWindow (c : Config) (w : Nat) : Nat :=
  min (windowMax c) (max (windowMin c) w)

/-- Admission rules for `[flow.traffic.hpcc]`. -/
def validConfig (c : Config) : Bool :=
  0 < c.baseRttNs && c.baseRttNs ≤ maxU64 &&
  0 < c.targetPpm && c.targetPpm ≤ ppmScale &&
  0 < c.aiBytes && c.aiBytes ≤ maxU64 &&
  0 < c.maxStage && c.maxStage ≤ maxU32 &&
  0 < c.minRateBps && c.minRateBps ≤ c.maxRateBps && c.maxRateBps ≤ maxU64 &&
  c.intBytesPerHop ≤ maxU64 &&
  0 < windowMax c && windowMax c ≤ maxU64

/-- Total INT wire overhead on a path with `hops` measured switch egress links. -/
def intWireBytes (c : Config) (hops : Nat) : Option Nat :=
  let total := hops * c.intBytesPerHop
  if total ≤ maxU64 then some total else none

/-- Wire size of a data packet carrying `payloadBytes` over `hops` measured switches. -/
def dataWireBytes (c : Config) (hops payloadBytes : Nat) : Option Nat := do
  let overhead ← intWireBytes c hops
  let wire := payloadBytes + overhead
  if wire ≤ maxU64 then some wire else none

/-- Wire size of an echoed ACK or NACK over `hops` measured switches. -/
def feedbackWireBytes (c : Config) (hops ackSizeBytes : Nat) : Option Nat := do
  let overhead ← intWireBytes c hops
  let wire := ackSizeBytes + overhead
  if wire ≤ maxU64 then some wire else none

/-- Line-rate pacing interval `ceil(wire_mtu * 8 * 10^9 / max_rate_bps)`. -/
def pacingIntervalNs (wireMtu maxRateBps : Nat) : Option Nat :=
  if wireMtu = 0 ∨ maxRateBps = 0 then none
  else
    let num := wireMtu * bitsPerByteNs
    let period := (num + maxRateBps - 1) / maxRateBps
    if period ≤ maxU64 then some period else none

/-- Minimal 3-word INT hop sample stored on live packets (`24` bytes per hop). -/
structure IntHop where
  /-- Egress waiting bytes AFTER removing the stamped packet from the queue. -/
  qlenBytes : Nat
  /-- Dequeue timestamp `now_ns` at the switch egress. -/
  tsNs : Nat
  /-- Cumulative serialized bytes on the switch egress BEFORE charging this packet. -/
  txBytes : Nat
  deriving Repr, DecidableEq

/-- Reconstructed per-hop telemetry sample passed to the HPCC controller. -/
structure LinkSample where
  linkId : Nat
  rateBps : Nat
  hop : IntHop
  deriving Repr, DecidableEq

/-- Previous-sample history slot stored per hop at the HPCC sender. -/
structure HistoryEntry where
  linkId : Nat
  hop : IntHop
  deriving Repr, DecidableEq

/-- Switch egress dequeue accounting and optional HPCC INT stamping.
    `waitingAfterDequeue` is queue bytes AFTER removing the packet; `txBytesBefore`
    is cumulative serialized bytes BEFORE charging `packetWireBytes`. -/
def stampDequeue (stamps isHpccData : Bool) (waitingAfterDequeue nowNs txBytesBefore packetWireBytes : Nat)
    (prefixHops : List IntHop) : Option (Nat × List IntHop) :=
  let nextTx := txBytesBefore + packetWireBytes
  if nextTx > maxU64 then none
  else
    let nextPrefix :=
      if stamps && isHpccData then
        prefixHops ++ [⟨waitingAfterDequeue, nowNs, txBytesBefore⟩]
      else
        prefixHops
    some (nextTx, nextPrefix)

/-- Reconstruct `LinkSample`s from a raw INT prefix and the validated switch route
    `switchLinks : List (Nat × Nat)` of `(linkId, rateBps)` pairs. -/
def reconstructSamples (switchLinks : List (Nat × Nat)) (hops : List IntHop) :
    Option (List LinkSample) :=
  if switchLinks.length ≠ hops.length then none
  else
    let pairs := switchLinks.zip hops
    if pairs.all fun ((_, rate), _) => decide (0 < rate ∧ rate ≤ maxU64) then
      some (pairs.map fun ((lid, rate), h) => ⟨lid, rate, h⟩)
    else none

/-- Exact checked Q32.32 ratio `floor(bytes * 8 * 10^9 * 2^32 / (denomA * denomB))`.
    Returns `none` if either divisor is zero or the quotient exceeds `maxU64`. -/
def mulDivFloorQ32 (bytes denomA denomB : Nat) : Option Nat :=
  let denom := denomA * denomB
  if denom = 0 then none
  else
    let q := bytes * bitsPerByteNs * q32One / denom
    if q ≤ maxU64 then some q else none

/-- Single-link normalized inflight utilization `u_i` in Q32.32 (Li et al., Eq. 2 &
    Algorithm 1 lines 4–5), flooring each term separately and checking 64-bit bounds. -/
def linkUtilQ32 (baseRttNs : Nat) (prev curr : IntHop) (rateBps : Nat) : Option Nat := do
  if curr.tsNs ≤ prev.tsNs ∨ curr.txBytes < prev.txBytes then none
  let dt := curr.tsNs - prev.tsNs
  let dtx := curr.txBytes - prev.txBytes
  let qMin := min curr.qlenBytes prev.qlenBytes
  let qTerm ← mulDivFloorQ32 qMin rateBps baseRttNs
  let txTerm ← mulDivFloorQ32 dtx rateBps dt
  let total := qTerm + txTerm
  if total ≤ maxU64 then some total else none

/-- Exact integer EWMA smoothing (Algorithm 1 lines 8–9):
    `τ = min(dt, T)`, `U' = floor(((T - τ) * U + τ * u) / T)`. -/
def ewmaQ32 (baseRttNs prevU uMax dt : Nat) : Nat :=
  let tau := min dt baseRttNs
  ((baseRttNs - tau) * prevU + tau * uMax) / baseRttNs

/-- Mutable HPCC controller state (separate from DCQCN). -/
structure State where
  windowBytes : Nat
  referenceWindowBytes : Nat
  currentRateBps : Nat
  lastUpdateSeq : Nat
  smoothedUQ32 : Nat
  incStage : Nat
  history : List HistoryEntry
  deriving Repr, DecidableEq

/-- Initial controller state at flow opening: window and reference window equal
    BDP (`W_max`), `U = 1`, `inc_stage = 0`, `last_update_seq = 0`, empty history. -/
def initialState (c : Config) : State :=
  let w := windowMax c
  { windowBytes := w
    referenceWindowBytes := w
    currentRateBps := rateFromWindow c w
    lastUpdateSeq := 0
    smoothedUQ32 := q32One
    incStage := 0
    history := [] }

/-- Whether an incoming vector of equal length is stale relative to stored history:
    some matched link has an earlier timestamp or smaller cumulative byte counter. -/
def isStaleVector (prev : List HistoryEntry) (incoming : List LinkSample) : Bool :=
  (prev.zip incoming).any fun (p, s) =>
    p.linkId == s.linkId && (s.hop.tsNs < p.hop.tsNs || s.hop.txBytes < p.hop.txBytes)

/-- Outcome of walking matched hops in `measureInflight`. -/
structure MeasureResult where
  /-- `some (u_max_q32, best_dt_ns)` if at least one matched link had `Δt > 0`. -/
  peak : Option (Nat × Nat)
  /-- Refreshed sender sample history. -/
  nextHistory : List HistoryEntry
  deriving Repr, DecidableEq

/-- Walk `prev` and `incoming` of equal length (after confirming not stale):
    - Unmatched link ID: reseed history slot, do not difference.
    - Matched link with `ts_new == ts_prev`: same-tick; do not difference and do not overwrite.
    - Matched link with `ts_new > ts_prev`: compute `u_i`, keep strict maximum (first hop on ties),
      and refresh history slot. -/
def measureWalk (baseRttNs : Nat) :
    List HistoryEntry → List LinkSample → Option (Nat × Nat) → List HistoryEntry →
    Option MeasureResult
  | [], [], peak, acc => some ⟨peak, acc.reverse⟩
  | p :: ps, s :: ss, peak, acc =>
    if p.linkId ≠ s.linkId then
      measureWalk baseRttNs ps ss peak (⟨s.linkId, s.hop⟩ :: acc)
    else if s.hop.tsNs = p.hop.tsNs then
      measureWalk baseRttNs ps ss peak (p :: acc)
    else do
      let u ← linkUtilQ32 baseRttNs p.hop s.hop s.rateBps
      let dt := s.hop.tsNs - p.hop.tsNs
      let nextPeak := match peak with
        | none => some (u, dt)
        | some (uBest, dtBest) =>
          if u > uBest then some (u, dt) else some (uBest, dtBest)
      measureWalk baseRttNs ps ss nextPeak (⟨s.linkId, s.hop⟩ :: acc)
  | _, _, _, _ => none

/-- Window and stage computation (Algorithm 1 lines 11–20), with clamps and
    zero-load upper clamp at the stage limit. -/
def computeWind (c : Config) (wc incStage uNext : Nat) : Nat × Nat :=
  let eta := targetQ32 c
  if uNext ≥ eta ∨ incStage ≥ c.maxStage then
    let w :=
      if uNext = 0 then windowMax c
      else clampWindow c (wc * eta / uNext + c.aiBytes)
    (w, 0)
  else
    let w := clampWindow c (wc + c.aiBytes)
    (w, incStage + 1)

/-- Full HPCC ACK/NACK controller transition (Algorithm 1 lines 21–27).
    - `ackSeq`: cumulative acknowledgment carried by the reply (`header.acknowledgment`).
    - `sndNxt`: sender's current `next_psn` (after any NACK Go-Back-N rewind).
    - `incoming`: reconstructed per-hop samples (`incoming.length ≥ 1`).
    Returns `none` only on empty/invalid samples or checked utilization overflow. -/
def onAck (c : Config) (s : State) (ackSeq sndNxt : Nat) (incoming : List LinkSample) :
    Option State :=
  if incoming.isEmpty then none
  else if s.history.isEmpty then
    -- First complete vector establishes history without modifying window or rate.
    let seeded := incoming.map fun x => ⟨x.linkId, x.hop⟩
    let nextSeq := if ackSeq > s.lastUpdateSeq then max s.lastUpdateSeq sndNxt else s.lastUpdateSeq
    some { s with lastUpdateSeq := nextSeq, history := seeded }
  else if s.history.length ≠ incoming.length then
    -- Path length changed: reseed history without differencing.
    some { s with history := incoming.map fun x => ⟨x.linkId, x.hop⟩ }
  else if isStaleVector s.history incoming then
    -- Stale vector cannot replace newer history or alter controller state.
    some s
  else
    match measureWalk c.baseRttNs s.history incoming none [] with
    | none => none
    | some measured =>
      match measured.peak with
      | none =>
        -- All matched hops were same-tick or all hops were unmatched (path changed).
        some { s with history := measured.nextHistory }
      | some (uMax, dt) =>
        let uNext := ewmaQ32 c.baseRttNs s.smoothedUQ32 uMax dt
        let cw := computeWind c s.referenceWindowBytes s.incStage uNext
        let wNew := cw.1
        let stageProposed := cw.2
        let rNew := rateFromWindow c wNew
        let fullUpdate := ackSeq > s.lastUpdateSeq
        some {
          windowBytes := wNew
          referenceWindowBytes := if fullUpdate then wNew else s.referenceWindowBytes
          currentRateBps := rNew
          lastUpdateSeq := if fullUpdate then max s.lastUpdateSeq sndNxt else s.lastUpdateSeq
          smoothedUQ32 := uNext
          incStage := if fullUpdate then stageProposed else s.incStage
          history := measured.nextHistory
        }

/-- Valid controller state invariant (also checked on checkpoint import). -/
def validState (c : Config) (hops : Nat) (s : State) : Bool :=
  windowMin c ≤ s.windowBytes && s.windowBytes ≤ windowMax c &&
  windowMin c ≤ s.referenceWindowBytes && s.referenceWindowBytes ≤ windowMax c &&
  s.currentRateBps == rateFromWindow c s.windowBytes &&
  s.smoothedUQ32 ≤ maxU64 &&
  s.incStage ≤ c.maxStage &&
  s.lastUpdateSeq ≤ maxU64 &&
  (s.history.isEmpty || s.history.length == hops)

/-- Sender window bound (`next_psn - snd_una >= W`), matching RoCE `IsWinBound`. -/
def windowBound (nextPsn sndUna windowBytes : Nat) : Bool :=
  nextPsn - sndUna ≥ windowBytes

/-- Payload bytes of packet at `psn` (`min(mtu, total - psn)`). -/
def packetPayloadBytes (mtu total psn : Nat) : Nat :=
  min mtu (total - psn)

/-- Credit quanta cost of a packet with wire size `wireBytes`. -/
def packetCreditCost (wireBytes : Nat) : Nat :=
  wireBytes * bitsPerByteNs

/-- Whether a sender with `rtoNs = 0` can always reach its ACK cadence even at `W_min`. -/
def canReachAcks (c : Config) (mtu total rtoNs ackEvery : Nat) : Bool :=
  rtoNs ≠ 0 || ackEvery == 1 ||
    let pkts := (total + mtu - 1) / mtu
    let minReach := (windowMin c + mtu - 1) / mtu
    minReach ≥ min ackEvery pkts

/-! ### Specification laws -/

theorem targetQ32_pos {c : Config} (h : validConfig c = true) : 0 < targetQ32 c := by
  simp only [validConfig, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : 1 ≤ c.targetPpm := by omega
  have h2 : 1 * q32One / ppmScale ≤ c.targetPpm * q32One / ppmScale :=
    Nat.div_le_div_right (Nat.mul_le_mul_right q32One h1)
  have h3 : 0 < 1 * q32One / ppmScale := by
    simp only [q32One, ppmScale]
    omega
  exact Nat.lt_of_lt_of_le h3 h2

theorem targetQ32_le_one {c : Config} (h : validConfig c = true) : targetQ32 c ≤ q32One := by
  simp only [validConfig, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : c.targetPpm ≤ ppmScale := by omega
  have h2 : c.targetPpm * q32One ≤ ppmScale * q32One := Nat.mul_le_mul_right q32One h1
  calc targetQ32 c = c.targetPpm * q32One / ppmScale := rfl
    _ ≤ ppmScale * q32One / ppmScale := Nat.div_le_div_right h2
    _ = q32One := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_cancel q32One (by simp [ppmScale])

theorem windowMin_le_windowMax {c : Config} (h : validConfig c = true) :
    windowMin c ≤ windowMax c := by
  simp only [validConfig, Bool.and_eq_true, decide_eq_true_eq] at h
  have hrate : c.minRateBps ≤ c.maxRateBps := by omega
  have hpos : 0 < windowMax c := by omega
  have hdiv : c.minRateBps * c.baseRttNs / bitsPerByteNs ≤ windowMax c :=
    Nat.div_le_div_right (Nat.mul_le_mul_right c.baseRttNs hrate)
  simp only [windowMin]
  omega

theorem clampWindow_bounds {c : Config} (h : validConfig c = true) (w : Nat) :
    windowMin c ≤ clampWindow c w ∧ clampWindow c w ≤ windowMax c := by
  have hle := windowMin_le_windowMax h
  simp only [clampWindow]
  omega

theorem rateFromWindow_bounds {c : Config} (h : validConfig c = true) (w : Nat) :
    c.minRateBps ≤ rateFromWindow c w ∧ rateFromWindow c w ≤ c.maxRateBps := by
  simp only [validConfig, Bool.and_eq_true, decide_eq_true_eq] at h
  have hle : c.minRateBps ≤ c.maxRateBps := by omega
  simp only [rateFromWindow]
  omega

theorem ewmaQ32_le_max (T prevU uMax dt : Nat) (hT : 0 < T) :
    ewmaQ32 T prevU uMax dt ≤ max prevU uMax := by
  simp only [ewmaQ32]
  have htau : min dt T ≤ T := Nat.min_le_right dt T
  have h1 : (T - min dt T) * prevU + min dt T * uMax ≤
      (T - min dt T) * max prevU uMax + min dt T * max prevU uMax :=
    Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))
                   (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))
  have h2 : (T - min dt T) * max prevU uMax + min dt T * max prevU uMax = T * max prevU uMax := by
    rw [← Nat.add_mul, Nat.sub_add_cancel htau]
  calc ((T - min dt T) * prevU + min dt T * uMax) / T
      ≤ (T * max prevU uMax) / T := Nat.div_le_div_right (h2 ▸ h1)
    _ = max prevU uMax := Nat.mul_div_cancel_left (max prevU uMax) hT

theorem ewmaQ32_fits_u64 (T prevU uMax dt : Nat) (hT : 0 < T)
    (h1 : prevU ≤ maxU64) (h2 : uMax ≤ maxU64) :
    ewmaQ32 T prevU uMax dt ≤ maxU64 := by
  have hle := ewmaQ32_le_max T prevU uMax dt hT
  omega

theorem computeWind_zero_load_at_stage_limit {c : Config} (wc incStage : Nat)
    (hStage : incStage ≥ c.maxStage) :
    computeWind c wc incStage 0 = (windowMax c, 0) := by
  simp [computeWind, hStage]

theorem computeWind_bounds {c : Config} (h : validConfig c = true) (wc incStage uNext : Nat) :
    windowMin c ≤ (computeWind c wc incStage uNext).1 ∧
    (computeWind c wc incStage uNext).1 ≤ windowMax c ∧
    (computeWind c wc incStage uNext).2 ≤ c.maxStage := by
  unfold computeWind
  by_cases hcond : uNext ≥ targetQ32 c ∨ incStage ≥ c.maxStage
  · simp only [hcond, ↓reduceIte]
    by_cases hzero : uNext = 0
    · simp only [hzero, ↓reduceIte]
      exact ⟨windowMin_le_windowMax h, Nat.le_refl _, Nat.zero_le _⟩
    · simp only [hzero, ↓reduceIte]
      have hb := clampWindow_bounds h (wc * targetQ32 c / uNext + c.aiBytes)
      exact ⟨hb.1, hb.2, Nat.zero_le _⟩
  · simp only [hcond, ↓reduceIte]
    have hlt : incStage < c.maxStage := by omega
    have hb := clampWindow_bounds h (wc + c.aiBytes)
    exact ⟨hb.1, hb.2, hlt⟩

theorem initialState_valid {c : Config} (h : validConfig c = true) (hops : Nat) :
    validState c hops (initialState c) = true := by
  have hle := windowMin_le_windowMax h
  simp [validState, initialState, hle, q32One, maxU64]

theorem onAck_stale_preserves {c : Config} {s : State} {ackSeq sndNxt : Nat}
    {incoming : List LinkSample}
    (hne : incoming.isEmpty = false)
    (hhist : s.history.isEmpty = false)
    (hlen : s.history.length = incoming.length)
    (hstale : isStaleVector s.history incoming = true) :
    onAck c s ackSeq sndNxt incoming = some s := by
  unfold onAck
  simp only [hne, hhist, hlen, hstale, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]

theorem onAck_fast_preserves_wc_stage {c : Config} {s s' : State} {ackSeq sndNxt : Nat}
    {incoming : List LinkSample}
    (hfast : ackSeq ≤ s.lastUpdateSeq)
    (hstep : onAck c s ackSeq sndNxt incoming = some s') :
    s'.referenceWindowBytes = s.referenceWindowBytes ∧
    s'.incStage = s.incStage ∧
    s'.lastUpdateSeq = s.lastUpdateSeq := by
  have hnotgt : ¬(ackSeq > s.lastUpdateSeq) := by omega
  unfold onAck at hstep
  split at hstep
  · cases hstep
  · split at hstep
    · cases hstep
      exact ⟨rfl, rfl, rfl⟩
    · split at hstep
      · cases hstep
        exact ⟨rfl, rfl, rfl⟩
      · split at hstep
        · cases hstep
          exact ⟨rfl, rfl, rfl⟩
        · cases hm : measureWalk c.baseRttNs s.history incoming none [] with
          | none => simp only [hm] at hstep; cases hstep
          | some res =>
            simp only [hm] at hstep
            cases hp : res.peak with
            | none =>
              simp only [hp] at hstep
              cases hstep
              exact ⟨rfl, rfl, rfl⟩
            | some pair =>
              simp only [hp] at hstep
              cases hstep
              simp only [hnotgt, ↓reduceIte, and_self]

end HpccSpec
