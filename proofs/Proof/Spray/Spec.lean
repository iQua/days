import Proof.FatTree.Spec

/-!
# Per-packet spraying and entropy-based multipath selection (R26)

## Normative standard (Tier 1)

Ultra Ethernet Consortium, *Ultra Ethernet Specification*, version 1.0.2
(January 2026), Packet Delivery Sublayer (PDS) and Congestion Management
Sublayer (CMS):

* **§3.5.10.1 (Entropy value):** a source endpoint assigns a per-packet entropy
  value (EV) in the packet header (e.g., UDP source port or UET entropy header)
  so fabric switches spread packets of one flow across equal-cost paths.
* **§3.5.12.2 and §3.5.12.7 (Entropy value of the feedback):** "PDS ACKs MUST
  use the entropy from the packet that triggered the ACK generation." "NACKs
  MUST use the EV from the packet that triggered the NACK." So ACKs and NACKs
  spread over the paths as the data do, and a congestion indication can be
  attributed to the EV of the data (§3.6.16.4). UE 1.1 has the same sentences.
* **§3.6.16.1 (Multipath Path Selection Overview):** separates logical entropy
  values from physical next-hop ports, permits per-packet spraying across
  equal-cost shortest paths, and requires reliable multi-path streams to
  tolerate packet reordering (RUD selective recovery, row R25).
* **§3.6.16.3 (Oblivious Packet Spraying / Entropy Selection):** selects a
  per-packet path or entropy value across equal-cost candidates without switch
  state so consecutive packets—including retransmissions—disperse across the
  fabric's parallel paths (`random`, `permute`, and `ecmp` modes).
* **§3.6.16.4 (Feedback-Aware / Congestion-Guided Path Selection):** when
  congestion feedback (an ECN-marked echo carrying EV `ev`) arrives at the
  source, the source penalizes `ev` for a hold interval so subsequent sends
  skip penalized EVs and select unpenalized alternatives, falling back when
  the configured saturated fraction of the EV domain is penalized.

## Differences from the standard

* **Seeded deterministic choice:** replaces hardware/PRNG entropy generation
  with `SplitMix64::mix` (`SeededSpec.mix`, wrapping 64-bit arithmetic) folded
  through `H(seed, tag, words)` over `image.seed`, a precomputed semantic flow
  key, and a zero-based per-flow physical send ordinal `j` (or checkpointed
  cursor in `feedback` mode). No wall clock, worker ID, unordered iteration,
  or global PRNG enters any choice.
* **No vendor switch hash equivalence:** in `ecmp` and `feedback` modes, each
  equal-cost switch hop selects its uplink by
  `H(seed, tagHop, [flowKey, ev, physicalSwitchId, hopIndex]) mod fanout`.
  Distinct entropy values may collide onto the same physical path, faithfully
  modeling EV-to-ECMP hashing without claiming bit-level equivalence to any
  vendor switch ASIC hash function.
* **The ACK or NACK of a packet takes the path of that packet, reversed**, in all
  four modes (`Fabric.feedbackLinks`). The source fixes only its entropy value.
  A real switch hashes that value with the rest of the reverse header, so the
  reply can pass other switches than its packet did. Here it passes the same
  switches in reverse order, as the feedback of `FatTreeSpec` does. The packet
  is the one whose arrival makes the receiver send the reply. A packet that is
  sent again has a new choice, and its ACK follows that one.
* **The ACK of TCP follows the same rule.** UE does not speak of TCP, and no
  source of the TCP rows gives a path for its ACKs. A receiver answers each
  segment with one ACK, so the ACK takes the path of that segment, reversed.
  Reordering alone can cause retransmissions. On a lossless FatTree with
  k = 8, `SwitchOffsetHalf` and seed 26, 128 Reno flows of 400,000 bytes
  require 51,200 full data packets of 1,000 bytes. `permute` sent 56,474
  (10.3% extra) and per-flow `FatTreeEcmp` sent 51,456.
* **Days routing underneath (structured fabrics):** applies to canonical
  equal-cost shortest paths of a k-ary FatTree (using `(agg_group, core)`
  coordinates, `FatTreeSpec.Tree`) or a SpectrumX Rail fabric (using PSW spine
  ordinals, `RailSpec.Fabric`), canonicalized by ascending physical `LinkId`.
  Any topology other than a canonical k-ary FatTree or SpectrumX Rail fabric,
  or any routed endpoint not attached to a legal leaf switch / GPU, is refused.
  Link control frames (`Pfc`, `CreditReturn`) and out-of-band `StageNotify`
  never spray.
* **Seeded affine permutation:** for domain size `d ≥ 1` and ordinal `j`, write
  `(epoch, i) = (j / d, j % d)`. The permutation is `(a * i + b) mod d` with
  `b = H(seed, tagOffset, [flowKey, epoch]) mod d` and `a = 1` when bit 0 of
  `H(seed, tagStride, [flowKey, epoch])` is zero and `d - 1` otherwise (both
  coprime to `d`; for `d = 1` the result is `0`). This is a deterministic
  seeded bijection per epoch with no claim of uniformity over all `d!`
  permutations. Between pods of a FatTree, ranks in a block of k/2 share
  an aggregation switch. Since the order steps by one in either direction,
  `permute` can send k/2 consecutive packets to the same aggregation switch.
* **Feedback-mode cursor walk and constant-hold FIFO:** `feedback` mode walks
  a checkpointed `cursor` through one fixed epoch permutation (`epoch =
  cursor / E`) for at most `E` probes `(startI + step) mod E`, consuming
  skipped positions (`cursor' = cursor + step + 1`), and ignores penalties for
  that selection when `blockedCount * 100 ≥ E * saturatedPct`. Penalties expire
  when `blockedUntil[ev] ≤ now` (at or before `now`), use constant positive
  `hold_ns`, and refresh via `blockedUntil[ev] = max(old, now + hold_ns)`.
* **Reliable transport boundary and overflow bounds:** reliable RoCE queue
  pairs under `[routing] policy = "Spray"` require R25 selective recovery
  (`roce.recovery = "selective"`); Go-Back-N RoCE queue pairs are refused at
  lowering and validation. `entropy_count` is bounded by `1 ..= 65536` (16-bit
  EV space matching UE UDP source-port width), `hold_ns ≥ 1`, and
  `saturated_pct ∈ 1 ..= 100`. Time is integral in nanoseconds; 64-bit
  overflow on `j + 1`, `cursor + step + 1`, or `now + hold_ns` is refused
  explicitly rather than wrapping.
-/

namespace SpraySpec

open SeededSpec (word mix)
open RailSpec (Node links)

/-! ## Frozen hash tags and seeded choice function `H` -/

/-- Upper bound on `entropy_count` (16-bit entropy value space, UE 1.0.2 §3.5.10.1). -/
def maxEntropyCount : Nat := 65536

/-- Tag for deriving a flow's canonical semantic spray key (`"SPRAY_KE"`). -/
def tagFlowKey : Nat := 0x53505241595f4b45

/-- Tag for oblivious `random` path selection (`"SPRAY_RN"`). -/
def tagRandom : Nat := 0x53505241595f524e

/-- Tag for per-epoch permutation offset `b` (`"SPRAY_OF"`). -/
def tagOffset : Nat := 0x53505241595f4f46

/-- Tag for per-epoch permutation stride `a ∈ {1, d - 1}` (`"SPRAY_ST"`). -/
def tagStride : Nat := 0x53505241595f5354

/-- Tag for per-switch ECMP hop hashing in `ecmp` and `feedback` modes (`"SPRAY_HP"`). -/
def tagHop : Nat := 0x53505241595f4850

/-- Direction tag for forward data traffic. Feedback has no key of its own: it takes the path that the key of its
data packet gives, reversed (`Fabric.feedbackLinks`). -/
def dirForward : Nat := 0

/-- Exact seeded hash `H(seed, tag, words)`:
`x₀ = mix (seed ^^^ tag)`, followed in order by `x_{k+1} = mix (x_k ^^^ w_k)`. -/
def hashWords (seed tag : Nat) (words : List Nat) : Nat :=
  words.foldl (fun x w => mix (x ^^^ (w % word))) (mix ((seed % word) ^^^ (tag % word)))

/-- Precomputed flow key derived from `image.seed`, the flow's canonical semantic
seed (`FatTreeSpec` / `generator_seed`), direction, and canonical host endpoints. -/
def flowKey (seed semanticSeed direction srcHost dstHost : Nat) : Nat :=
  hashWords seed tagFlowKey [semanticSeed, direction, srcHost, dstHost]

/-! ## Seeded affine permutation on `0 .. d - 1` (UE §3.6.16.3) -/

/-- Epoch parameters `(offset, descending)` for domain `d ≥ 1` and `epoch`.
When `descending = false`, stride `a = 1`; when `descending = true`, stride `a = d - 1`. -/
def epochParams (seed key d epoch : Nat) : Nat × Bool :=
  if d ≤ 1 then
    (0, false)
  else
    let b := hashWords seed tagOffset [key, epoch] % d
    let desc := (hashWords seed tagStride [key, epoch] &&& 1) ≠ 0
    (b, desc)

/-- Stride `a ∈ {1, d - 1}` corresponding to `descending`. -/
def epochStride (d : Nat) (desc : Bool) : Nat :=
  if d ≤ 1 then 0 else if desc then d - 1 else 1

/-- Evaluates `(a * i + b) mod d` for `i < d` using the epoch parameters `(b, desc)`. -/
def permuteInEpoch (d b : Nat) (desc : Bool) (i : Nat) : Nat :=
  if d ≤ 1 then
    0
  else
    ((epochStride d desc) * (i % d) + (b % d)) % d

/-- Seeded permutation value at ordinal `j` on domain `d ≥ 1`. -/
def permute (seed key d j : Nat) : Nat :=
  if d ≤ 1 then
    0
  else
    let epoch := j / d
    let i := j % d
    let (b, desc) := epochParams seed key d epoch
    permuteInEpoch d b desc i

/-! ## Configuration and admission -/

inductive SprayMode where
  | random
  | permute
  | ecmp
  | feedback
  deriving DecidableEq, Repr

structure RawConfig where
  mode : SprayMode
  entropyCount : Option Nat
  holdNs : Option Nat
  saturatedPct : Option Nat
  deriving DecidableEq, Repr

structure Config where
  mode : SprayMode
  /-- Domain size `E` for `ecmp` and `feedback`; `0` for `random` and `permute`. -/
  entropyCount : Nat
  /-- Positive penalty hold interval in nanoseconds for `feedback`; `0` otherwise. -/
  holdNs : Nat
  /-- Saturation threshold percentage `1 ..= 100` for `feedback`; `0` otherwise. -/
  saturatedPct : Nat
  deriving DecidableEq, Repr

inductive ConfigRefusal where
  | missingEntropy
  | emptyEntropy
  | entropyOverflow
  | unexpectedEntropy
  | missingHold
  | zeroHold
  | missingSaturatedPct
  | invalidSaturatedPct
  | unexpectedFeedbackOption
  deriving DecidableEq, Repr

/-- Exact config admission rules for `[routing] policy = "Spray"`. -/
def acceptConfig (raw : RawConfig) : Except ConfigRefusal Config :=
  match raw.mode with
  | .random | .permute =>
    if raw.entropyCount.isSome then
      .error .unexpectedEntropy
    else if raw.holdNs.isSome || raw.saturatedPct.isSome then
      .error .unexpectedFeedbackOption
    else
      .ok { mode := raw.mode, entropyCount := 0, holdNs := 0, saturatedPct := 0 }
  | .ecmp =>
    if raw.holdNs.isSome || raw.saturatedPct.isSome then
      .error .unexpectedFeedbackOption
    else
      match raw.entropyCount with
      | none => .error .missingEntropy
      | some 0 => .error .emptyEntropy
      | some e =>
        if e > maxEntropyCount then .error .entropyOverflow
        else .ok { mode := .ecmp, entropyCount := e, holdNs := 0, saturatedPct := 0 }
  | .feedback =>
    match raw.entropyCount with
    | none => .error .missingEntropy
    | some 0 => .error .emptyEntropy
    | some e =>
      if e > maxEntropyCount then
        .error .entropyOverflow
      else
        match raw.holdNs with
        | none => .error .missingHold
        | some 0 => .error .zeroHold
        | some h =>
          match raw.saturatedPct with
          | none => .error .missingSaturatedPct
          | some p =>
            if p = 0 || p > 100 then .error .invalidSaturatedPct
            else .ok { mode := .feedback, entropyCount := e, holdNs := h, saturatedPct := p }

def Config.valid (c : Config) : Prop :=
  match c.mode with
  | .random | .permute =>
    c.entropyCount = 0 ∧ c.holdNs = 0 ∧ c.saturatedPct = 0
  | .ecmp =>
    1 ≤ c.entropyCount ∧ c.entropyCount ≤ maxEntropyCount ∧
    c.holdNs = 0 ∧ c.saturatedPct = 0
  | .feedback =>
    1 ≤ c.entropyCount ∧ c.entropyCount ≤ maxEntropyCount ∧
    1 ≤ c.holdNs ∧ 1 ≤ c.saturatedPct ∧ c.saturatedPct ≤ 100

/-! ## Structured topologies and canonical equal-cost path sets -/

/-- Supported structured multipath fabrics for per-packet spraying. -/
inductive Fabric where
  /-- Canonical k-ary FatTree (`2 ≤ t.k`, `t.k % 2 = 0`). -/
  | fatTree (t : FatTreeSpec.Tree)
  /-- SpectrumX Rail fabric with `asws` access switches and `psws` spine switches. -/
  | rail (asws psws : Nat)
  deriving DecidableEq

def Fabric.valid : Fabric → Prop
  | .fatTree t => 2 ≤ t.k ∧ t.k % 2 = 0
  | .rail asws psws => 1 ≤ asws ∧ 1 ≤ psws

/-- Whether switch index `s` is a valid host-attachment leaf switch in `fabric`. -/
def Fabric.isLeaf : Fabric → Nat → Bool
  | .fatTree t, s => decide (s < t.leaves)
  | .rail asws _, s => decide (s < asws)

/-- Number `m` of equal-cost shortest switch paths from leaf `srcSw` to leaf `dstSw`,
or `0` when an endpoint switch is not a valid leaf. -/
def Fabric.candidateCount : Fabric → Nat → Nat → Nat
  | .fatTree t, srcSw, dstSw =>
    if srcSw < t.leaves ∧ dstSw < t.leaves then
      if srcSw = dstSw then 1
      else if t.pod srcSw = t.pod dstSw then t.width
      else t.width * t.width
    else 0
  | .rail asws psws, srcSw, dstSw =>
    if srcSw < asws ∧ dstSw < asws then
      if srcSw = dstSw then 1 else psws
    else 0

/-- Canonical equal-cost shortest switch path of rank `rank < candidateCount` from
leaf `srcSw` to leaf `dstSw`, ordered by ascending physical `LinkKey` (and therefore
ascending physical `LinkId`).

* On a k-ary FatTree:
  - same edge (`rank = 0`): `[srcSw]`
  - same pod (`rank = g < width`): `[srcSw, agg(pod, g), dstSw]`
  - cross pod (`rank = g * width + c < width²`):
    `[srcSw, agg(pod_s, g), core(g, c), agg(pod_d, g), dstSw]`
* On a SpectrumX Rail fabric:
  - same ASW (`rank = 0`): `[srcSw]`
  - different ASW (`rank = p < psws`): `[srcSw, asws + p, dstSw]` -/
def Fabric.switchPath : Fabric → Nat → Nat → Nat → Option (List Nat)
  | .fatTree t, srcSw, dstSw, rank =>
    if srcSw < t.leaves ∧ dstSw < t.leaves then
      if srcSw = dstSw then
        if rank = 0 then some [srcSw] else none
      else if t.pod srcSw = t.pod dstSw then
        if rank < t.width then some [srcSw, t.agg (t.pod srcSw) rank, dstSw] else none
      else
        if rank < t.width * t.width then
          let g := rank / t.width
          let c := rank % t.width
          some [srcSw, t.agg (t.pod srcSw) g, t.core g c, t.agg (t.pod dstSw) g, dstSw]
        else none
    else none
  | .rail asws psws, srcSw, dstSw, rank =>
    if srcSw < asws ∧ dstSw < asws then
      if srcSw = dstSw then
        if rank = 0 then some [srcSw] else none
      else
        if rank < psws then some [srcSw, asws + rank, dstSw] else none
    else none

/-- Every canonical equal-cost shortest switch path for `(srcSw, dstSw)` in ascending rank order. -/
def Fabric.allSwitchPaths (f : Fabric) (srcSw dstSw : Nat) : List (List Nat) :=
  (List.range (f.candidateCount srcSw dstSw)).filterMap (f.switchPath srcSw dstSw)

/-- Physical link sequence of rank `rank` from host `srcHost` (attached to `srcSw`) to host
`dstHost` (attached to `dstSw`), reusing `RailSpec.links`. -/
def Fabric.routeLinks (f : Fabric) (srcHost dstHost srcSw dstSw rank : Nat) :
    Option (List (Node × Node)) :=
  (f.switchPath srcSw dstSw rank).map (links srcHost dstHost)

/-- Per-switch ECMP hop hashing in `ecmp` and `feedback` modes (UE §3.6.16.3):
hashes `[key, ev, physicalSwitchId, hopIdx]` modulo the switch's equal-cost fanout at each
branching tier, producing a canonical path rank `< candidateCount`. Distinct EVs may collide
onto the same rank. -/
def Fabric.ecmpRank (f : Fabric) (seed key srcSw dstSw ev : Nat) : Option Nat :=
  match f with
  | .fatTree t =>
    if srcSw < t.leaves ∧ dstSw < t.leaves then
      if srcSw = dstSw then
        some 0
      else if t.pod srcSw = t.pod dstSw then
        if t.width = 0 then none
        else some (hashWords seed tagHop [key, ev, srcSw, 0] % t.width)
      else
        if t.width = 0 then none
        else
          let g := hashWords seed tagHop [key, ev, srcSw, 0] % t.width
          let aSrc := t.agg (t.pod srcSw) g
          let c := hashWords seed tagHop [key, ev, aSrc, 1] % t.width
          some (g * t.width + c)
    else none
  | .rail asws psws =>
    if srcSw < asws ∧ dstSw < asws then
      if srcSw = dstSw then
        some 0
      else if psws = 0 then none
      else some (hashWords seed tagHop [key, ev, srcSw, 0] % psws)
    else none

/-- Switch path chosen by `ecmp` / `feedback` for entropy value `ev`. -/
def Fabric.ecmpSwitchPath (f : Fabric) (seed key srcSw dstSw ev : Nat) : Option (List Nat) :=
  (f.ecmpRank seed key srcSw dstSw ev).bind (f.switchPath srcSw dstSw)

/-- Physical link sequence chosen by `ecmp` / `feedback` for entropy value `ev`. -/
def Fabric.ecmpRouteLinks (f : Fabric) (seed key srcHost dstHost srcSw dstSw ev : Nat) :
    Option (List (Node × Node)) :=
  (f.ecmpSwitchPath seed key srcSw dstSw ev).map (links srcHost dstHost)

/-- Resolves a stored packet choice (`pathRank` for `random`/`permute`, or `ev` for
`ecmp`/`feedback`) to its canonical path rank `< candidateCount`. -/
def Fabric.choiceToRank (f : Fabric) (mode : SprayMode) (seed key srcSw dstSw choice : Nat) :
    Option Nat :=
  match mode with
  | .random | .permute =>
    if choice < f.candidateCount srcSw dstSw then some choice else none
  | .ecmp | .feedback =>
    f.ecmpRank seed key srcSw dstSw choice

/-- Physical link sequence traversed by a data packet carrying immutable `choice`. -/
def Fabric.packetLinks (f : Fabric) (mode : SprayMode)
    (seed key srcHost dstHost srcSw dstSw choice : Nat) : Option (List (Node × Node)) :=
  (f.choiceToRank mode seed key srcSw dstSw choice).bind (f.routeLinks srcHost dstHost srcSw dstSw)

/-! ## The path of the feedback (UE §§3.5.12.2, 3.5.12.7)

An ACK or NACK carries the `choice` of the data packet whose arrival makes the receiver send it. `key`, `srcHost`,
`dstHost`, `srcSw` and `dstSw` are those of the data, not exchanged. -/

/-- Switches of the feedback for a packet that carried `choice`: those of the packet, in reverse order. -/
def Fabric.feedbackSwitchPath (f : Fabric) (mode : SprayMode) (seed key srcSw dstSw choice : Nat) :
    Option (List Nat) :=
  ((f.choiceToRank mode seed key srcSw dstSw choice).bind (f.switchPath srcSw dstSw)).map List.reverse

/-- Physical link sequence of the feedback, from `dstHost` back to `srcHost`. -/
def Fabric.feedbackLinks (f : Fabric) (mode : SprayMode)
    (seed key srcHost dstHost srcSw dstSw choice : Nat) : Option (List (Node × Node)) :=
  (f.feedbackSwitchPath mode seed key srcSw dstSw choice).map (links dstHost srcHost)

/-! ## Union of reachable `(link, targetLp)` channels -/

/-- Logical process identity of a route's next hop: either a host LP or the switch-port LP
owning the next directed physical link. -/
inductive TargetLp where
  | host (id : Nat)
  | switchPort (nextLink : Node × Node)
  deriving DecidableEq

/-- Consecutive `(link, targetLp)` channel hops along a physical link sequence terminating
at `terminalHost`. -/
def routeChannels (terminalHost : Nat) : List (Node × Node) → List ((Node × Node) × TargetLp)
  | [] => []
  | [l] => [(l, .host terminalHost)]
  | l :: l2 :: rest => (l, .switchPort l2) :: routeChannels terminalHost (l2 :: rest)

/-- The union (as a list) of all reachable forward `(link, targetLp)` channels across every
canonical candidate path `0 .. m - 1` of one routed flow `(srcHost, dstHost, srcSw, dstSw)`. -/
def Fabric.forwardUnionChannels (f : Fabric) (srcHost dstHost srcSw dstSw : Nat) :
    List ((Node × Node) × TargetLp) :=
  (f.allSwitchPaths srcSw dstSw).flatMap fun sp =>
    routeChannels dstHost (links srcHost dstHost sp)

/-- The union of all reachable `(link, targetLp)` channels of the feedback of that flow: every canonical candidate
path, reversed. -/
def Fabric.feedbackUnionChannels (f : Fabric) (srcHost dstHost srcSw dstSw : Nat) :
    List ((Node × Node) × TargetLp) :=
  (f.allSwitchPaths srcSw dstSw).flatMap fun sp =>
    routeChannels srcHost (links dstHost srcHost sp.reverse)

/-- All reachable `(link, targetLp)` channels of one routed flow, including those of its feedback
when `hasFeedback = true`. -/
def Fabric.flowUnionChannels (f : Fabric) (srcHost dstHost srcSw dstSw : Nat)
    (hasFeedback : Bool) : List ((Node × Node) × TargetLp) :=
  let fwd := f.forwardUnionChannels srcHost dstHost srcSw dstSw
  if hasFeedback then fwd ++ f.feedbackUnionChannels srcHost dstHost srcSw dstSw else fwd

/-! ## Oblivious selection steps (`random`, `permute`, `ecmp`, UE §3.6.16.3) -/

/-- Committed injection in `random` mode: selects `H(seed, tagRandom, [key, j]) mod m`
(or `0` for `m = 1`) and advances `j` by `1`. Returns `none` on `m = 0` or `j + 1 ≥ 2^64`. -/
def selectRandom (seed key m j : Nat) : Option (Nat × Nat) :=
  if m = 0 || j + 1 ≥ word then none
  else
    let rank := if m = 1 then 0 else hashWords seed tagRandom [key, j] % m
    some (rank, j + 1)

/-- Committed injection in `permute` mode: selects `permute seed key m j` and advances `j`
by `1`. Returns `none` on `m = 0` or `j + 1 ≥ 2^64`. -/
def selectPermute (seed key m j : Nat) : Option (Nat × Nat) :=
  if m = 0 || j + 1 ≥ word then none
  else some (permute seed key m j, j + 1)

/-- Committed injection in `ecmp` mode: selects `ev = permute seed key E j` and advances `j`
by `1`. Returns `none` on `E = 0` or `j + 1 ≥ 2^64`. -/
def selectEcmp (seed key E j : Nat) : Option (Nat × Nat) :=
  if E = 0 || j + 1 ≥ word then none
  else some (permute seed key E j, j + 1)

/-! ## Feedback-aware selection (UE §3.6.16.4) -/

/-- Abstract per-flow state for `feedback` mode.
`blockedUntil ev` is `0` when `ev` is unblocked, or the expiry timestamp (`> 0`) at which
`ev` becomes eligible again (entries with `blockedUntil ev ≤ now` are expired). -/
structure FeedbackState where
  sendOrdinal : Nat
  cursor : Nat
  blockedUntil : Nat → Nat

/-- Initial feedback state at `t = 0`: ordinal `0`, cursor `0`, no penalized EVs. -/
def FeedbackState.init : FeedbackState :=
  { sendOrdinal := 0, cursor := 0, blockedUntil := fun _ => 0 }

/-- Expires every penalty with `blockedUntil ev ≤ now`. -/
def expirePenalties (now : Nat) (f : Nat → Nat) : Nat → Nat :=
  fun ev => if f ev ≤ now then 0 else f ev

/-- The finite list of unexpired penalized EVs in `0 .. E - 1` at time `now`. -/
def activePenalized (E now : Nat) (f : Nat → Nat) : List Nat :=
  (List.range E).filter (fun ev => f ev > now)

/-- Number of unexpired penalized EVs in `0 .. E - 1` at time `now`. -/
def blockedCount (E now : Nat) (f : Nat → Nat) : Nat :=
  (activePenalized E now f).length

/-- Exact integer saturation test (no floating point):
penalties are ignored for a selection when `blockedCount / E ≥ saturatedPct / 100`. -/
def isSaturated (E saturatedPct count : Nat) : Bool :=
  decide (count * 100 ≥ E * saturatedPct)

/-- Applies a marked congestion echo for entropy value `ev` at time `now`:
1. Expires penalties `≤ now`.
2. Records `blockedUntil[ev] := max old (now + holdNs)`.
Returns `none` if `ev ≥ E` or `now + holdNs ≥ 2^64`. -/
def onMarkedFeedback (E holdNs now ev : Nat) (st : FeedbackState) : Option FeedbackState :=
  if ev ≥ E || holdNs = 0 || now + holdNs ≥ word then
    none
  else
    let expired := expirePenalties now st.blockedUntil
    let untilNs := now + holdNs
    let updated : Nat → Nat := fun x =>
      if x = ev then max (expired x) untilNs else expired x
    some { st with blockedUntil := updated }

/-- Walks at most `E` probes in the fixed permutation `(b, desc)` starting at `startI` to find
the smallest `step < E` whose candidate `ev = permuteInEpoch E b desc ((startI + step) % E)`
is unblocked (`blockedUntil ev ≤ now`). Returns `(ev, step)`. -/
def findEligibleAux (E b : Nat) (desc : Bool) (startI now : Nat)
    (blockedUntil : Nat → Nat) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | fuel + 1, step =>
    let idx := (startI + step) % E
    let ev := permuteInEpoch E b desc idx
    if blockedUntil ev ≤ now then
      some (ev, step)
    else
      findEligibleAux E b desc startI now blockedUntil fuel (step + 1)

/-- Committed injection in `feedback` mode at time `now` (UE §3.6.16.4):
1. Expire entries with `blockedUntil[ev] ≤ now` before reading the blocked count.
2. Compute the fixed epoch permutation `(b, desc)` for `epoch = cursor / E`, `startI = cursor % E`.
3. If `isSaturated E saturatedPct (blockedCount E now expired)`:
   ignore penalties for this selection, return `ev = permuteInEpoch E b desc startI`,
   advance `cursor' = cursor + 1` and `sendOrdinal' = sendOrdinal + 1`.
4. Otherwise (`blockedCount < E`), walk `step = 0 .. E - 1` in that fixed permutation to the
   first eligible `ev`, consuming skipped positions: `cursor' = cursor + step + 1` and
   `sendOrdinal' = sendOrdinal + 1`.
Returns `none` on invalid domain/threshold or 64-bit counter overflow. -/
def selectFeedback (seed key E saturatedPct now : Nat) (st : FeedbackState) :
    Option (Nat × FeedbackState) :=
  if E = 0 || saturatedPct = 0 || saturatedPct > 100 || st.sendOrdinal + 1 ≥ word then
    none
  else
    let expired := expirePenalties now st.blockedUntil
    let epoch := st.cursor / E
    let startI := st.cursor % E
    let (b, desc) := epochParams seed key E epoch
    let cnt := blockedCount E now expired
    if isSaturated E saturatedPct cnt then
      if st.cursor + 1 ≥ word then none
      else
        let ev := permuteInEpoch E b desc startI
        some (ev, {
          sendOrdinal := st.sendOrdinal + 1
          cursor := st.cursor + 1
          blockedUntil := expired
        })
    else
      match findEligibleAux E b desc startI now expired E 0 with
      | none => none
      | some (ev, step) =>
        if st.cursor + step + 1 ≥ word then none
        else
          some (ev, {
            sendOrdinal := st.sendOrdinal + 1
            cursor := st.cursor + step + 1
            blockedUntil := expired
          })

/-! ## Abstract FIFO representation for constant-hold feedback penalties -/

/-- One entry in the time-ordered blocked-EV FIFO queue. -/
structure FifoEntry where
  ev : Nat
  untilNs : Nat
  deriving DecidableEq, Repr

/-- Validity invariant of a time-ordered FIFO queue of blocked EVs for domain `E`:
1. Every entry has `ev < E` and `untilNs > 0`.
2. EVs are pairwise distinct.
3. Expiry timestamps `untilNs` are non-decreasing from head to tail. -/
def fifoValid (E : Nat) (q : List FifoEntry) : Prop :=
  (∀ e ∈ q, e.ev < E ∧ e.untilNs > 0) ∧
  (q.map (·.ev)).Nodup ∧
  (q.map (·.untilNs)).Pairwise (· ≤ ·)

/-- Projects a valid FIFO queue to its abstract `blockedUntil` map. -/
def fifoLookup (q : List FifoEntry) (ev : Nat) : Nat :=
  match q.find? (fun e => e.ev == ev) with
  | some e => e.untilNs
  | none => 0

/-- Expires the head prefix of a non-decreasing FIFO through `now`. -/
def fifoExpire (now : Nat) (q : List FifoEntry) : List FifoEntry :=
  q.dropWhile (fun e => e.untilNs ≤ now)

/-- Constant-hold refresh: expires through `now`, removes any prior entry for `ev`, and
appends `(ev, max old (now + holdNs))` at the tail. Under the monotone-time invariant
(`∀ e ∈ q, e.untilNs ≤ now + holdNs`), `max old (now + holdNs) = now + holdNs` and the
appended entry preserves non-decreasing `untilNs` order. -/
def fifoPenalize (now holdNs ev : Nat) (q : List FifoEntry) : List FifoEntry :=
  let q1 := fifoExpire now q
  let old := fifoLookup q1 ev
  let untilNs := max old (now + holdNs)
  let q2 := q1.filter (fun e => e.ev != ev)
  q2 ++ [{ ev := ev, untilNs := untilNs }]

/-! ## Reliable transport, packet choices, and checkpoint admission rules -/

/-- Valid domain size for a flow's stored packet choice (`m` for `random`/`permute`,
`E` for `ecmp`/`feedback`). -/
def choiceDomain (cfg : Config) (m : Nat) : Nat :=
  match cfg.mode with
  | .random | .permute => m
  | .ecmp | .feedback => cfg.entropyCount

/-- Whether a stored packet choice (path rank or entropy value) lies inside the legal
domain for `(cfg, m)`. -/
def validPacketChoice (cfg : Config) (m choice : Nat) : Prop :=
  choice < choiceDomain cfg m

/-- Transport family classification for spray admission. -/
inductive FlowTransport where
  | constant
  | tcp
  | roceGoBackN
  | roceSelective
  deriving DecidableEq, Repr

/-- Reliable RoCE queue pairs require R25 selective recovery under per-packet spraying;
Go-Back-N RoCE queue pairs are refused (UE §3.6.16.1). -/
def transportAllowedForSpray : FlowTransport → Bool
  | .roceGoBackN => false
  | _ => true

/-- Cut consistency condition for a checkpointed feedback FIFO with earliest pending event
time `minPendingTimeNs`: every stored penalty timestamp must be achievable by an event at or
before `minPendingTimeNs` under constant `holdNs`, ensuring subsequent monotone penalties
maintain FIFO order (`untilNs ≤ now + holdNs`). -/
def fifoCutConsistent (holdNs minPendingTimeNs : Nat) (q : List FifoEntry) : Prop :=
  ∀ e ∈ q, e.untilNs ≤ minPendingTimeNs + holdNs

/-- Whether a declared channel set `declared` covers every reachable `(link, targetLp)` hop
of every candidate path (forward union, plus the reverse union if the flow has feedback) for a routed flow. -/
def channelsCoverFlow (f : Fabric) (srcHost dstHost srcSw dstSw : Nat)
    (hasFeedback : Bool) (declared : List ((Node × Node) × TargetLp)) : Prop :=
  ∀ ch ∈ f.flowUnionChannels srcHost dstHost srcSw dstSw hasFeedback, ch ∈ declared

end SpraySpec
