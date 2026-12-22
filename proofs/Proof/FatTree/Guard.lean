import Proof.Shortest.GuardTrace
import Proof.Shortest.GuardStep
import Proof.FatTree.Spec

/-!
# LeanGuard bridge for FatTree ECMP (C3)

Bridges `lean/LeanGuard/Days/EcmpEventLog.lean` (`mixWord`, `foldWords`, `mixTrafficSeed`,
`fatTreeFlowHash`, `verifyFabric`, `computeFlowRoutes`) and `lean/LeanGuard/Days/SplitMix.lean`
to `FatTreeSpec` (`Tree`, `Tree.Is`, `Tree.cables`, `Tree.uplinks`, `Tree.down`, `Tree.route`,
`Traffic.words`, `Key.hash`, `Tree.routesFrom`, `routes`).

Exact domain of agreement:
- `FatTreeEcmp` manifests with even `k ≥ 2`, all declared hosts attached to edge switches
  (`h.switchId < t.leaves`), valid binary traffic bit tokens (`ValidTrafficBits`), `checkFlowSets m = .ok ()`,
  and contiguous flow IDs `0, 1, ...` where every routed flow has `traffic = some t` and key `≠ .nonRouted`.

Recorded remainder (explicitly witnessed without widening LeanGuard):
- **Unrouted off-edge host (C3 LOW false refusal)**: `verifyFabric` rejects any FatTree manifest
  declaring a host on an aggregation/core switch (`h.switchId ≥ t.leaves`), even if no routed flow
  uses that host; `FatTreeSpec.Tree.routesFrom` only inspects switches of routed flows (`offEdge_unrouted_remainder`).
- `verifyFabric` checks `2 ≤ k ∧ k % 2 = 0` without re-checking the `< 2^32` builder limits of
  `FatTreeSpec.Config.accept`.
- `FatTreeSpec.Key.compute` corresponds to non-routed compute stages (`FlowKeyInputs.nonRouted`)
  which are skipped before `fatTreeFlowHash` runs.
-/

namespace FatTreeGuard

open LeanGuard.Days.MechanismEventLog.EcmpLog
open ShortestGuard FatTreeSpec

open private verifyFabric computeReverseDistances shortestNextSwitches
  pickCandidate materializeHops computeFlowRoutes checkFlowSets
  from LeanGuard.Days.EcmpEventLog

/-! ## 1. SplitMix64 and semantic flow-hash bridge -/

theorem splitMix_eq_seeded (v : Nat) :
    LeanGuard.Days.SplitMix.mix v = SeededSpec.mix v := by
  unfold LeanGuard.Days.SplitMix.mix LeanGuard.Days.SplitMix.finish LeanGuard.Days.SplitMix.wrap
    LeanGuard.Days.SplitMix.modulus LeanGuard.Days.SplitMix.golden
    SeededSpec.mix SeededSpec.output SeededSpec.finalize SeededSpec.word SeededSpec.gamma
  simp only [Nat.one_mul]

theorem mixWord_eq (state word : Nat) :
    mixWord state word = SeededSpec.mix (state ^^^ word) :=
  splitMix_eq_seeded (state ^^^ word)

theorem foldWords_eq (state : Nat) (words : List Nat) :
    foldWords state words = FatTreeSpec.absorb state words := by
  unfold foldWords FatTreeSpec.absorb
  induction words generalizing state with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.foldl_cons, mixWord_eq]
    exact ih (SeededSpec.mix (state ^^^ w))

private theorem absorb_append (s : Nat) (xs ys : List Nat) :
    FatTreeSpec.absorb s (xs ++ ys) = FatTreeSpec.absorb (FatTreeSpec.absorb s xs) ys :=
  List.foldl_append

/-- Binary flag validity enforced by `EcmpEventLog.parseBitToken`. -/
def ValidDcqcnBits (d : DcqcnInputs) : Prop :=
  d.clampTargetRate = 0 ∨ d.clampTargetRate = 1

def ValidTrafficBits (t : TrafficInputs) : Prop :=
  match t.kind with
  | .dcqcn d => ValidDcqcnBits d
  | .roceDcqcn d _ _ _ dupAck _ winBytes varWin _ =>
    ValidDcqcnBits d ∧ (dupAck = 0 ∨ dupAck = 1) ∧ (winBytes ≠ 0 → varWin = 0 ∨ varWin = 1)
  | .roceLineRate _ _ _ _ dupAck _ winBytes varWin _
  | .roceHpcc _ _ _ _ dupAck _ winBytes varWin _ =>
    (dupAck = 0 ∨ dupAck = 1) ∧ (winBytes ≠ 0 → varWin = 0 ∨ varWin = 1)
  | .roceSwift _ _ _ _ dupAck _ winBytes varWin _ =>
    (dupAck = 0 ∨ dupAck = 1) ∧ (winBytes ≠ 0 → varWin = 0 ∨ varWin = 1)
  | _ => True

def specDcqcnOf (d : DcqcnInputs) : FatTreeSpec.Dcqcn :=
  { initialRate := d.initialRateBps
    minimumRate := d.minimumRateBps
    maximumRate := d.maximumRateBps
    additiveRate := d.additiveRateBps
    hyperRate := d.hyperRateBps
    g := d.gQ63
    alphaInterval := d.alphaIntervalNs
    decreaseInterval := d.decreaseIntervalNs
    increaseInterval := d.increaseIntervalNs
    fastRecoverySteps := d.fastRecoverySteps
    clampTargetRate := d.clampTargetRate != 0
    cnpInterval := d.cnpIntervalNs
    pacingInterval := d.pacingIntervalNs
    cnpPriority := d.cnpPriority }

def specSwiftOf (s : SwiftInputs) : FatTreeSpec.Swift :=
  { baseTarget := s.baseTargetNs
    hop := s.hopNs
    flowScale := s.flowScaleNs
    minCwnd := s.minCwndQ16
    maxCwndPackets := s.maxCwndPackets
    initialCwnd := s.initialCwndQ16
    rxPackets := s.rxPackets
    rxBytes := s.rxBytes
    rxServiceBps := s.rxServiceBps
    ai := s.aiQ16
    beta := s.betaQ16
    maxCut := s.maxCutQ16
    ema := s.emaQ16
    rxTarget := s.rxTarget
    feedbackPriority := s.feedbackPriority }

def specHpccOf (h : HpccInputs) : FatTreeSpec.Hpcc :=
  { baseRttNs := h.baseRttNs
    targetPpm := h.targetPpm
    aiBytes := h.aiBytes
    maxStage := h.maxStage
    minRateBps := h.minRateBps
    maxRateBps := h.maxRateBps
    intBytesPerHop := h.intBytesPerHop
    feedbackPriority := h.feedbackPriority }

def specRecoveryOf : RoceRecoveryInputs → FatTreeSpec.Recovery
  | .goBackN => .goBackN
  | .selective rp rl => .selective rp rl

def specTrafficOf (t : TrafficInputs) : FatTreeSpec.Traffic :=
  { initialDelay := t.initialDelayNs
    interval := t.intervalNs
    packetSize := t.packetSizeBytes
    termination := match t.termination with
      | .bytes b => .bytes b
      | .durationNs ns => .duration ns
    kind := match t.kind with
      | .constant => .constant
      | .tcpReno => .reno
      | .tcpCubic => .cubic
      | .tcpDctcp => .dctcp
      | .dcqcn d => .dcqcn (specDcqcnOf d)
      | .roceDcqcn d rto ackEvery nackInt dupAck ackSize winBytes varWin rec =>
        .roce { control := .dcqcn (specDcqcnOf d), retransmitTimeout := rto, ackEvery,
                nackInterval := nackInt, duplicateAck := dupAck != 0, ackSize, window := winBytes,
                variableWindow := varWin != 0, recovery := specRecoveryOf rec }
      | .roceLineRate fbPrio rto ackEvery nackInt dupAck ackSize winBytes varWin rec =>
        .roce { control := .lineRate fbPrio, retransmitTimeout := rto, ackEvery,
                nackInterval := nackInt, duplicateAck := dupAck != 0, ackSize, window := winBytes,
                variableWindow := varWin != 0, recovery := specRecoveryOf rec }
      | .roceSwift swift rto ackEvery nackInt dupAck ackSize winBytes varWin rec =>
        .roce { control := .swift (specSwiftOf swift), retransmitTimeout := rto, ackEvery,
                nackInterval := nackInt, duplicateAck := dupAck != 0, ackSize, window := winBytes,
                variableWindow := varWin != 0, recovery := specRecoveryOf rec }
      | .roceHpcc h rto ackEvery nackInt dupAck ackSize winBytes varWin rec =>
        .roce { control := .hpcc (specHpccOf h), retransmitTimeout := rto, ackEvery,
                nackInterval := nackInt, duplicateAck := dupAck != 0, ackSize, window := winBytes,
                variableWindow := varWin != 0, recovery := specRecoveryOf rec } }

def specPairingOf : LeanGuard.Days.MechanismEventLog.EcmpLog.Pairing → FatTreeSpec.Pairing
  | .random => .random
  | .switchOffsetHalf => .switchOffsetHalf
  | .sameSwitchNext => .sameSwitchNext

def specKeyOf (fl : FlowDecl) (t : TrafficInputs) : Option FatTreeSpec.Key :=
  match fl.key with
  | .explicit prio dup => some (.explicit fl.srcHost fl.dstHost prio (specTrafficOf t) dup)
  | .setMember fc prio pair dup mem =>
    some (.member fc prio (specPairingOf pair) (specTrafficOf t) dup mem fl.srcHost fl.dstHost)
  | .collectiveStage fc dup ph ch rk st =>
    some (.stage fc (specTrafficOf t) dup ph ch rk st)
  | .nonRouted => none

private theorem bit_bne_zero (n : Nat) (h : n = 0 ∨ n = 1) : FatTreeSpec.bit (n != 0) = n := by
  rcases h with rfl | rfl <;> rfl

private theorem dcqcn_seedWords_eq (d : DcqcnInputs) (h : ValidDcqcnBits d) :
    d.seedWords = (specDcqcnOf d).words := by
  simp only [DcqcnInputs.seedWords, FatTreeSpec.Dcqcn.words, specDcqcnOf, bit_bne_zero _ h]

private theorem swift_seedWords_eq (s : SwiftInputs) :
    s.seedWords = (specSwiftOf s).words := rfl

private theorem absorb_nil (s : Nat) : FatTreeSpec.absorb s [] = s := rfl

private theorem absorb_cons (s w : Nat) (ws : List Nat) :
    FatTreeSpec.absorb s (w :: ws) = FatTreeSpec.absorb (SeededSpec.mix (s ^^^ w)) ws := rfl

private theorem absorb_one (s w : Nat) :
    FatTreeSpec.absorb s [w] = SeededSpec.mix (s ^^^ w) := by
  rw [absorb_cons, absorb_nil]

private theorem mixWord_eq_absorb (s w : Nat) :
    mixWord s w = FatTreeSpec.absorb s [w] := by
  rw [mixWord_eq, absorb_one]

/-- The words that the spec folds for a transport. -/
private def kindWords (k : TrafficKindInputs) : List Nat :=
  match k with
  | .constant => []
  | .tcpReno => [FatTreeSpec.tag "TPC_RENO"]
  | .tcpCubic => [FatTreeSpec.tag "TPC_CUBI"]
  | .tcpDctcp => [FatTreeSpec.tag "TPC_DCTC"]
  | .dcqcn d => FatTreeSpec.tag "DCQCN" :: (specDcqcnOf d).words
  | .roceDcqcn d rto ackEvery nackInt dupAck ackSize winBytes varWin rec =>
    ({ control := .dcqcn (specDcqcnOf d), retransmitTimeout := rto, ackEvery,
       nackInterval := nackInt, duplicateAck := dupAck != 0, ackSize, window := winBytes,
       variableWindow := varWin != 0, recovery := specRecoveryOf rec } : FatTreeSpec.Roce).words
  | .roceLineRate fbPrio rto ackEvery nackInt dupAck ackSize winBytes varWin rec =>
    ({ control := .lineRate fbPrio, retransmitTimeout := rto, ackEvery,
       nackInterval := nackInt, duplicateAck := dupAck != 0, ackSize, window := winBytes,
       variableWindow := varWin != 0, recovery := specRecoveryOf rec } : FatTreeSpec.Roce).words
  | .roceSwift swift rto ackEvery nackInt dupAck ackSize winBytes varWin rec =>
    ({ control := .swift (specSwiftOf swift), retransmitTimeout := rto, ackEvery,
       nackInterval := nackInt, duplicateAck := dupAck != 0, ackSize, window := winBytes,
       variableWindow := varWin != 0, recovery := specRecoveryOf rec } : FatTreeSpec.Roce).words
  | .roceHpcc h rto ackEvery nackInt dupAck ackSize winBytes varWin rec =>
    ({ control := .hpcc (specHpccOf h), retransmitTimeout := rto, ackEvery,
       nackInterval := nackInt, duplicateAck := dupAck != 0, ackSize, window := winBytes,
       variableWindow := varWin != 0, recovery := specRecoveryOf rec } : FatTreeSpec.Roce).words

private theorem mixTrafficKind_eq (s1 : Nat) (k : TrafficKindInputs)
    (hBits : match k with
      | .dcqcn d => ValidDcqcnBits d
      | .roceDcqcn d _ _ _ dup _ win varWin _ =>
        ValidDcqcnBits d ∧ (dup = 0 ∨ dup = 1) ∧ (win ≠ 0 → varWin = 0 ∨ varWin = 1)
      | .roceLineRate _ _ _ _ dup _ win varWin _
      | .roceHpcc _ _ _ _ dup _ win varWin _ =>
        (dup = 0 ∨ dup = 1) ∧ (win ≠ 0 → varWin = 0 ∨ varWin = 1)
      | .roceSwift _ _ _ _ dup _ win varWin _ =>
        (dup = 0 ∨ dup = 1) ∧ (win ≠ 0 → varWin = 0 ∨ varWin = 1)
      | _ => True) :
    (match (generalizing := false) k with
      | .constant => s1
      | .tcpReno => mixWord s1 0x5450435f52454e4f
      | .tcpCubic => mixWord s1 0x5450435f43554249
      | .tcpDctcp => mixWord s1 0x5450435f44435443
      | .dcqcn dcqcn => foldWords (mixWord s1 0x444351434e000000) dcqcn.seedWords
      | .roceDcqcn dcqcn rto ackEvery nackInt dupAck ackSize winBytes varWin recovery =>
        let s := foldWords (mixWord s1 0x524f43455f515000) dcqcn.seedWords
        let s := foldWords s [rto, ackEvery, nackInt, dupAck, ackSize]
        let s := if winBytes != 0 then foldWords s [winBytes, varWin] else s
        match (generalizing := false) recovery with
        | .goBackN => s
        | .selective reorderPackets retryLimit =>
          foldWords s [0x53454c4543544956, reorderPackets, retryLimit]
      | .roceLineRate fbPrio rto ackEvery nackInt dupAck ackSize winBytes varWin recovery =>
        let s := mixWord (mixWord (mixWord s1 0x524f43455f515000) 0x4e4f43434c494e45) fbPrio
        let s := foldWords s [rto, ackEvery, nackInt, dupAck, ackSize]
        let s := if winBytes != 0 then foldWords s [winBytes, varWin] else s
        match (generalizing := false) recovery with
        | .goBackN => s
        | .selective reorderPackets retryLimit =>
          foldWords s [0x53454c4543544956, reorderPackets, retryLimit]
      | .roceSwift swift rto ackEvery nackInt dupAck ackSize winBytes varWin recovery =>
        let s := foldWords (mixWord (mixWord s1 0x524f43455f515000) 0x53574946545f4343)
          swift.seedWords
        let s := foldWords s [rto, ackEvery, nackInt, dupAck, ackSize]
        let s := if winBytes != 0 then foldWords s [winBytes, varWin] else s
        match (generalizing := false) recovery with
        | .goBackN => s
        | .selective reorderPackets retryLimit =>
          foldWords s [0x53454c4543544956, reorderPackets, retryLimit]
      | .roceHpcc hpcc rto ackEvery nackInt dupAck ackSize winBytes varWin recovery =>
        let s := foldWords (mixWord (mixWord s1 0x524f43455f515000) 0x48504343494e5400)
          hpcc.seedWords
        let s := foldWords s [rto, ackEvery, nackInt, dupAck, ackSize]
        let s := if winBytes != 0 then foldWords s [winBytes, varWin] else s
        match (generalizing := false) recovery with
        | .goBackN => s
        | .selective reorderPackets retryLimit =>
          foldWords s [0x53454c4543544956, reorderPackets, retryLimit]) =
    FatTreeSpec.absorb s1 (kindWords k) := by
  have hReno : FatTreeSpec.tag "TPC_RENO" = 0x5450435f52454e4f := by decide
  have hCubic : FatTreeSpec.tag "TPC_CUBI" = 0x5450435f43554249 := by decide
  have hDctcp : FatTreeSpec.tag "TPC_DCTC" = 0x5450435f44435443 := by decide
  have hDcqcn : FatTreeSpec.tag "DCQCN" = 0x444351434e000000 := by decide
  have hRoce : FatTreeSpec.tag "ROCE_QP" = 0x524f43455f515000 := by decide
  have hNoCC : FatTreeSpec.tag "NOCCLINE" = 0x4e4f43434c494e45 := by decide
  have hSwift : FatTreeSpec.tag "SWIFT_CC" = 0x53574946545f4343 := by decide
  have hInt : FatTreeSpec.tag "HPCCINT" = 0x48504343494e5400 := by decide
  have hSel : FatTreeSpec.tag "SELECTIV" = 0x53454c4543544956 := by decide
  cases k with
  | constant => rfl
  | tcpReno => simp only [kindWords, mixWord_eq_absorb, hReno]
  | tcpCubic => simp only [kindWords, mixWord_eq_absorb, hCubic]
  | tcpDctcp => simp only [kindWords, mixWord_eq_absorb, hDctcp]
  | dcqcn d =>
    simp only [kindWords, foldWords_eq, mixWord_eq_absorb, ← absorb_append, hDcqcn,
      dcqcn_seedWords_eq d hBits, List.cons_append, List.nil_append]
  | roceDcqcn d rto ackEvery nackInt dupAck ackSize winBytes varWin rec =>
    obtain ⟨hD, hDup, hVar⟩ := hBits
    have hB := bit_bne_zero dupAck hDup
    have hS := dcqcn_seedWords_eq d hD
    by_cases hWin : winBytes = 0
    · subst hWin
      cases rec <;>
        simp only [foldWords_eq, mixWord_eq_absorb, ← absorb_append, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte] <;>
        refine congrArg (FatTreeSpec.absorb s1) ?_ <;>
        simp [kindWords, FatTreeSpec.Roce.words, specRecoveryOf, hB, hS, hRoce, hSel]
    · have hW : (winBytes != 0) = true := by simp [hWin]
      have hV := bit_bne_zero varWin (hVar hWin)
      cases rec <;>
        simp only [foldWords_eq, mixWord_eq_absorb, ← absorb_append, hW, ↓reduceIte] <;>
        refine congrArg (FatTreeSpec.absorb s1) ?_ <;>
        simp [kindWords, FatTreeSpec.Roce.words, specRecoveryOf, hB, hS, hRoce, hSel, hWin, hV]
  | roceLineRate fbPrio rto ackEvery nackInt dupAck ackSize winBytes varWin rec =>
    obtain ⟨hDup, hVar⟩ := hBits
    have hB := bit_bne_zero dupAck hDup
    by_cases hWin : winBytes = 0
    · subst hWin
      cases rec <;>
        simp only [foldWords_eq, mixWord_eq_absorb, ← absorb_append, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte] <;>
        refine congrArg (FatTreeSpec.absorb s1) ?_ <;>
        simp [kindWords, FatTreeSpec.Roce.words, specRecoveryOf, hB, hRoce, hNoCC, hSel]
    · have hW : (winBytes != 0) = true := by simp [hWin]
      have hV := bit_bne_zero varWin (hVar hWin)
      cases rec <;>
        simp only [foldWords_eq, mixWord_eq_absorb, ← absorb_append, hW, ↓reduceIte] <;>
        refine congrArg (FatTreeSpec.absorb s1) ?_ <;>
        simp [kindWords, FatTreeSpec.Roce.words, specRecoveryOf, hB, hRoce, hNoCC, hSel, hWin, hV]
  | roceSwift swift rto ackEvery nackInt dupAck ackSize winBytes varWin rec =>
    obtain ⟨hDup, hVar⟩ := hBits
    have hB := bit_bne_zero dupAck hDup
    by_cases hWin : winBytes = 0
    · subst hWin
      cases rec <;>
        simp only [foldWords_eq, mixWord_eq_absorb, ← absorb_append, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte] <;>
        refine congrArg (FatTreeSpec.absorb s1) ?_ <;>
        simp [kindWords, FatTreeSpec.Roce.words, specRecoveryOf, hB, swift_seedWords_eq swift, hRoce, hSwift, hSel]
    · have hW : (winBytes != 0) = true := by simp [hWin]
      have hV := bit_bne_zero varWin (hVar hWin)
      cases rec <;>
        simp only [foldWords_eq, mixWord_eq_absorb, ← absorb_append, hW, ↓reduceIte] <;>
        refine congrArg (FatTreeSpec.absorb s1) ?_ <;>
        simp [kindWords, FatTreeSpec.Roce.words, specRecoveryOf, hB, swift_seedWords_eq swift, hRoce, hSwift, hSel, hWin, hV]
  | roceHpcc h rto ackEvery nackInt dupAck ackSize winBytes varWin rec =>
    obtain ⟨hDup, hVar⟩ := hBits
    have hS : h.seedWords = (specHpccOf h).words := rfl
    have hB := bit_bne_zero dupAck hDup
    by_cases hWin : winBytes = 0
    · subst hWin
      cases rec <;>
        simp only [foldWords_eq, mixWord_eq_absorb, ← absorb_append, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte] <;>
        refine congrArg (FatTreeSpec.absorb s1) ?_ <;>
        simp [kindWords, FatTreeSpec.Roce.words, specRecoveryOf, hB, hS, hRoce, hInt, hSel]
    · have hW : (winBytes != 0) = true := by simp [hWin]
      have hV := bit_bne_zero varWin (hVar hWin)
      cases rec <;>
        simp only [foldWords_eq, mixWord_eq_absorb, ← absorb_append, hW, ↓reduceIte] <;>
        refine congrArg (FatTreeSpec.absorb s1) ?_ <;>
        simp [kindWords, FatTreeSpec.Roce.words, specRecoveryOf, hB, hS, hRoce, hInt, hSel, hWin, hV]

private def termWords : TerminationInputs → List Nat
  | .bytes b => [FatTreeSpec.tag "BYTES", b]
  | .durationNs ns => [FatTreeSpec.tag "DURATION", ns]

private theorem traffic_words (t : TrafficInputs) :
    (specTrafficOf t).words =
      [t.initialDelayNs, t.intervalNs, t.packetSizeBytes] ++ termWords t.termination ++
        kindWords t.kind := by
  obtain ⟨di, iv, ps, term, kind⟩ := t
  cases term <;> cases kind <;> rfl

theorem mixTrafficSeed_eq (state : Nat) (t : TrafficInputs) (hBits : ValidTrafficBits t) :
    mixTrafficSeed state t = FatTreeSpec.absorb state (specTrafficOf t).words := by
  have hBytes : FatTreeSpec.tag "BYTES" = 0x4259544553000000 := by decide
  have hDur : FatTreeSpec.tag "DURATION" = 0x4455524154494f4e := by decide
  rw [traffic_words, absorb_append]
  unfold mixTrafficSeed
  refine (mixTrafficKind_eq _ t.kind hBits).trans
    (congrArg (fun s => FatTreeSpec.absorb s (kindWords t.kind)) ?_)
  cases t.termination <;>
    simp only [termWords, mixWord_eq_absorb, ← absorb_append, hBytes, hDur, List.cons_append,
      List.nil_append]

/-- Bidirectional semantic flow-hash bridge: on any valid traffic descriptor, `fatTreeFlowHash`
succeeds with `h` iff the flow key is routed (`specKeyOf fl t = some k`) and `h = k.hash seed`. -/
theorem fatTreeFlowHash_iff (seed : Nat) (fl : FlowDecl) (t : TrafficInputs)
    (hBits : ValidTrafficBits t) (h : Nat) :
    fatTreeFlowHash seed fl t = .ok h ↔
      ∃ k, specKeyOf fl t = some k ∧ h = k.hash seed := by
  have core : ∀ k, specKeyOf fl t = some k → fatTreeFlowHash seed fl t = .ok (k.hash seed) := by
    intro k hk
    have hEcmp : FatTreeSpec.tag "ECMP_HAS" = 0x45434d505f484153 := by decide
    have hExpl : FatTreeSpec.tag "EXPLICIT" = 0x4558504c49434954 := by decide
    have hSetM : FatTreeSpec.tag "SET_MEMB" = 0x5345545f4d454d42 := by decide
    have hPOff : FatTreeSpec.tag "PAIR_OFF" = 0x504149525f4f4646 := by decide
    have hPRac : FatTreeSpec.tag "PAIR_RAC" = 0x504149525f524143 := by decide
    have hColl : FatTreeSpec.tag "COLLECTI" = 0x434f4c4c45435449 := by decide
    have hOpt : ∀ s w v, (if (w != 0) = true then mixWord s v else s) =
        FatTreeSpec.absorb s (if w ≠ 0 then [v] else []) := by
      intro s w v
      by_cases hw : w = 0
      · subst hw; rfl
      · rw [ite_eq_left (by simpa using hw), ite_eq_left hw, mixWord_eq_absorb]
    rw [FatTreeSpec.Key.hash, FatTreeSpec.Key.seed, hEcmp, FatTreeSpec.iv]
    unfold fatTreeFlowHash
    simp only [splitMix_eq_seeded, mixTrafficSeed_eq _ t hBits, hOpt]
    unfold specKeyOf at hk
    generalize SeededSpec.mix _ = s0
    cases hKey : fl.key with
    | nonRouted => rw [hKey] at hk; cases hk
    | explicit prio dup =>
      rw [hKey] at hk
      cases hk
      refine congrArg Except.ok ?_
      simp only [mixWord_eq_absorb, ← absorb_append]
      exact congrArg _ (by simp [FatTreeSpec.Key.words, FatTreeSpec.priorityWords, hExpl])
    | setMember fc prio pair dup mem =>
      rw [hKey] at hk
      cases hk
      refine congrArg Except.ok ?_
      cases pair <;>
        simp only [mixWord_eq_absorb, ← absorb_append] <;>
        exact congrArg _ (by simp [FatTreeSpec.Key.words, FatTreeSpec.priorityWords,
          FatTreeSpec.Pairing.words, specPairingOf, hSetM, hPOff, hPRac])
    | collectiveStage fc dup ph ch rk st =>
      rw [hKey] at hk
      cases hk
      refine congrArg Except.ok ?_
      simp only [mixWord_eq_absorb, ← absorb_append]
      exact congrArg _ (by simp [FatTreeSpec.Key.words, hColl, Nat.shiftLeft_eq])
  cases hk : specKeyOf fl t with
  | some k =>
    rw [core k hk]
    constructor
    · intro e; cases e; exact ⟨k, rfl, rfl⟩
    · rintro ⟨k', e, rfl⟩; cases e; rfl
  | none =>
    have hKey : fl.key = .nonRouted := by
      unfold specKeyOf at hk
      cases h : fl.key <;> rw [h] at hk <;> first | rfl | cases hk
    constructor
    · intro e
      unfold fatTreeFlowHash at e
      rw [hKey] at e
      cases e
    · rintro ⟨_, e, _⟩; cases e

/-! ## 2. FatTree fabric model and `verifyFabric` bidirectional bridge -/

/-- Exact parameter precondition checked by `verifyFabric` on a FatTree topology. -/
def FatTreeValid (t : Tree) : Prop :=
  2 ≤ t.k ∧ t.k % 2 = 0

/-- Directed physical edges of a `k`-ary fat tree with host declarations `hosts`. -/
def fatTreeEdge (t : Tree) (hosts : List HostDecl) (u v : Endpoint) : Prop :=
  (∃ h ∈ hosts, (u = .host h.hostId ∧ v = .switch h.switchId) ∨
    (u = .switch h.switchId ∧ v = .host h.hostId)) ∨
  (∃ p i g, p < t.k ∧ i < t.width ∧ g < t.width ∧
    ((u = .switch (t.edge p i) ∧ v = .switch (t.agg p g)) ∨
     (u = .switch (t.agg p g) ∧ v = .switch (t.edge p i)))) ∨
  (∃ p g c, p < t.k ∧ g < t.width ∧ c < t.width ∧
    ((u = .switch (t.agg p g) ∧ v = .switch (t.core g c)) ∨
     (u = .switch (t.core g c) ∧ v = .switch (t.agg p g))))

/-- Switch-switch edges of `fatTreeEdge` are exactly `t.cables` in either orientation. -/
theorem fatTreeEdge_switch_iff_cables (t : Tree) (hosts : List HostDecl) (a b : Nat) :
    fatTreeEdge t hosts (.switch a) (.switch b) ↔
      (a, b) ∈ t.cables ∨ (b, a) ∈ t.cables := by
  simp only [fatTreeEdge, Tree.cables, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_range, Prod.mk.injEq, Endpoint.switch.injEq, reduceCtorEq, false_and, and_false,
    or_self, exists_false, false_or]
  constructor
  · rintro (⟨p, i, g, hp, hi, hg, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
            ⟨p, g, c, hp, hg, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl (Or.inl ⟨p, hp, i, hi, g, hg, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨p, hp, i, hi, g, hg, rfl, rfl⟩)
    · exact Or.inl (Or.inr ⟨p, hp, g, hg, c, hc, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨p, hp, g, hg, c, hc, rfl, rfl⟩)
  · rintro ((⟨p, hp, i, hi, g, hg, rfl, rfl⟩ | ⟨p, hp, g, hg, c, hc, rfl, rfl⟩) |
            (⟨p, hp, i, hi, g, hg, rfl, rfl⟩ | ⟨p, hp, g, hg, c, hc, rfl, rfl⟩))
    · exact Or.inl ⟨p, i, g, hp, hi, hg, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨p, g, c, hp, hg, hc, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨p, i, g, hp, hi, hg, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨p, g, c, hp, hg, hc, Or.inr ⟨rfl, rfl⟩⟩

private theorem ft_except_ok_bind {α β : Type} (a : α) (k : α → Except String β) :
    (Except.ok a >>= k) = k a := rfl

private theorem nodup_flatMap {α β : Type} {f : α → List β} {xs : List α}
    (h : (∀ x ∈ xs, (f x).Nodup) ∧ xs.Pairwise fun a b => ∀ y, y ∈ f a → y ∈ f b → False) :
    (xs.flatMap f).Nodup :=
  List.pairwise_flatMap.mpr ⟨h.1, h.2.imp fun h x hx y hy e => h x hx (by rw [e]; exact hy)⟩

private theorem fatTree_width_pos {t : Tree} (hV : FatTreeValid t) : 0 < t.width := by
  unfold Tree.width; have := hV.1; omega

private theorem fatTree_edge_lt_leaves {t : Tree} {p i : Nat}
    (hp : p < t.k) (hi : i < t.width) : t.edge p i < t.leaves := by
  unfold Tree.edge Tree.leaves
  have : (p + 1) * t.width ≤ t.k * t.width := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

private theorem fatTree_agg_bounds {t : Tree} {p g : Nat}
    (hp : p < t.k) (hg : g < t.width) : t.leaves ≤ t.agg p g ∧ t.agg p g < 2 * t.leaves := by
  unfold Tree.agg Tree.leaves
  have : (p + 1) * t.width ≤ t.k * t.width := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

private theorem fatTree_core_ge {t : Tree} (g c : Nat) : 2 * t.leaves ≤ t.core g c := by
  unfold Tree.core; omega

private theorem fatTree_edge_inj {t : Tree} {p1 i1 p2 i2 : Nat}
    (hi1 : i1 < t.width) (hi2 : i2 < t.width) (h : t.edge p1 i1 = t.edge p2 i2) :
    p1 = p2 ∧ i1 = i2 := by
  unfold Tree.edge at h
  have hw : 0 < t.width := by omega
  have hq : p1 = p2 := by
    have h1 : (p1 * t.width + i1) / t.width = p1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hi1, Nat.add_zero]
    have h2 : (p2 * t.width + i2) / t.width = p2 := by
      rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hi2, Nat.add_zero]
    rw [← h1, h, h2]
  subst hq
  exact ⟨rfl, by omega⟩

private theorem fatTree_agg_inj {t : Tree} {p1 g1 p2 g2 : Nat}
    (hg1 : g1 < t.width) (hg2 : g2 < t.width) (h : t.agg p1 g1 = t.agg p2 g2) :
    p1 = p2 ∧ g1 = g2 := by
  unfold Tree.agg at h
  have h' : t.edge p1 g1 = t.edge p2 g2 := by unfold Tree.edge; omega
  exact fatTree_edge_inj hg1 hg2 h'

private theorem fatTree_core_inj {t : Tree} {g1 c1 g2 c2 : Nat}
    (hc1 : c1 < t.width) (hc2 : c2 < t.width) (h : t.core g1 c1 = t.core g2 c2) :
    g1 = g2 ∧ c1 = c2 := by
  unfold Tree.core at h
  have h' : t.edge g1 c1 = t.edge g2 c2 := by unfold Tree.edge; omega
  exact fatTree_edge_inj hc1 hc2 h'

private theorem fatTree_hostLoop_spec (hs : List HostDecl) (numLayer : Nat) :
    (forIn hs PUnit.unit (fun h _ => do
      LeanGuard.Shared.require h.line (h.switchId < numLayer)
        s!"FatTree host {h.hostId} attaches to non-edge switch {h.switchId}"
      pure (.yield PUnit.unit)) : Except String PUnit) = .ok PUnit.unit ↔
    ∀ h ∈ hs, h.switchId < numLayer := by
  induction hs with
  | nil => simp
  | cons h hs ih =>
    rw [List.forIn_cons, bind_assoc, require_bind_ok_iff, pure_bind, ih]
    simp

private theorem fatTree_edgeAggInner_mem (e numLayer pod halfK : Nat) (gs : List Nat)
    (init : Std.HashSet (Endpoint × Endpoint)) (uv : Endpoint × Endpoint) :
    uv ∈ gs.foldl (fun ee g =>
      let agg := numLayer + pod * halfK + g
      (ee.insert (.switch e, .switch agg)).insert (.switch agg, .switch e)) init ↔
    uv ∈ init ∨ ∃ g ∈ gs,
      uv = (.switch e, .switch (numLayer + pod * halfK + g)) ∨
      uv = (.switch (numLayer + pod * halfK + g), .switch e) := by
  induction gs generalizing init with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, Std.HashSet.mem_insert, beq_iff_eq]
    constructor
    · rintro ((rfl | rfl | hI) | ⟨g', hg', hEq⟩)
      · exact Or.inr ⟨g, List.mem_cons_self, Or.inr rfl⟩
      · exact Or.inr ⟨g, List.mem_cons_self, Or.inl rfl⟩
      · exact Or.inl hI
      · exact Or.inr ⟨g', List.mem_cons_of_mem g hg', hEq⟩
    · rintro (hI | ⟨g', hg', hEq⟩)
      · exact Or.inl (Or.inr (Or.inr hI))
      · rcases List.mem_cons.mp hg' with rfl | hg''
        · rcases hEq with rfl | rfl
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨g', hg'', hEq⟩

private theorem fatTree_edgeAggLoop_spec (numLayer halfK : Nat) (es : List Nat)
    (init : Std.HashSet (Endpoint × Endpoint)) :
    ∃ out,
      (forIn es init (fun e ee => do
        let pod := e / halfK
        let ee' ← forIn (List.range halfK) ee (fun g s =>
          let agg := numLayer + pod * halfK + g
          pure (.yield ((s.insert (.switch e, .switch agg)).insert (.switch agg, .switch e))))
        pure (.yield ee')) : Except String (Std.HashSet (Endpoint × Endpoint))) = .ok out ∧
      (∀ uv, uv ∈ out ↔ uv ∈ init ∨
        ∃ e ∈ es, ∃ g < halfK,
          uv = (.switch e, .switch (numLayer + (e / halfK) * halfK + g)) ∨
          uv = (.switch (numLayer + (e / halfK) * halfK + g), .switch e)) := by
  induction es generalizing init with
  | nil => exact ⟨init, rfl, by simp⟩
  | cons e es ih =>
    let next := (List.range halfK).foldl (fun ee g =>
      let agg := numLayer + (e / halfK) * halfK + g
      (ee.insert (.switch e, .switch agg)).insert (.switch agg, .switch e)) init
    obtain ⟨out, hOut, hMem⟩ := ih next
    refine ⟨out, ?_, fun uv => ?_⟩
    · rw [List.forIn_cons]
      exact (bind_ok_iff _ _ _).mpr ⟨.yield next, (bind_ok_iff _ _ _).mpr
        ⟨next, list_forIn_except_eq_id _ _ _, rfl⟩, hOut⟩
    rw [hMem uv, fatTree_edgeAggInner_mem]
    constructor
    · rintro ((hI | ⟨g, hg, hEq⟩) | ⟨e', he', g, hg, hEq⟩)
      · exact Or.inl hI
      · exact Or.inr ⟨e, List.mem_cons_self, g, List.mem_range.mp hg, hEq⟩
      · exact Or.inr ⟨e', List.mem_cons_of_mem e he', g, hg, hEq⟩
    · rintro (hI | ⟨e', he', g, hg, hEq⟩)
      · exact Or.inl (Or.inl hI)
      · rcases List.mem_cons.mp he' with rfl | he''
        · exact Or.inl (Or.inr ⟨g, List.mem_range.mpr hg, hEq⟩)
        · exact Or.inr ⟨e', he'', g, hg, hEq⟩

private theorem fatTree_aggCoreInner_mem (agg coreStart g halfK : Nat) (cs : List Nat)
    (init : Std.HashSet (Endpoint × Endpoint)) (uv : Endpoint × Endpoint) :
    uv ∈ cs.foldl (fun ee c =>
      let core := coreStart + g * halfK + c
      (ee.insert (.switch agg, .switch core)).insert (.switch core, .switch agg)) init ↔
    uv ∈ init ∨ ∃ c ∈ cs,
      uv = (.switch agg, .switch (coreStart + g * halfK + c)) ∨
      uv = (.switch (coreStart + g * halfK + c), .switch agg) := by
  induction cs generalizing init with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, ih, Std.HashSet.mem_insert, beq_iff_eq]
    constructor
    · rintro ((rfl | rfl | hI) | ⟨c', hc', hEq⟩)
      · exact Or.inr ⟨c, List.mem_cons_self, Or.inr rfl⟩
      · exact Or.inr ⟨c, List.mem_cons_self, Or.inl rfl⟩
      · exact Or.inl hI
      · exact Or.inr ⟨c', List.mem_cons_of_mem c hc', hEq⟩
    · rintro (hI | ⟨c', hc', hEq⟩)
      · exact Or.inl (Or.inr (Or.inr hI))
      · rcases List.mem_cons.mp hc' with rfl | hc''
        · rcases hEq with rfl | rfl
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨c', hc'', hEq⟩

private theorem fatTree_aggCoreMid_spec (numLayer coreStart pod halfK : Nat) (gs : List Nat)
    (init : Std.HashSet (Endpoint × Endpoint)) :
    ∃ out,
      (forIn gs init (fun g ee => do
        let agg := numLayer + pod * halfK + g
        let ee' ← forIn (List.range halfK) ee (fun c s =>
          let core := coreStart + g * halfK + c
          pure (.yield ((s.insert (.switch agg, .switch core)).insert (.switch core, .switch agg))))
        pure (.yield ee')) : Except String (Std.HashSet (Endpoint × Endpoint))) = .ok out ∧
      (∀ uv, uv ∈ out ↔ uv ∈ init ∨
        ∃ g ∈ gs, ∃ c < halfK,
          uv = (.switch (numLayer + pod * halfK + g), .switch (coreStart + g * halfK + c)) ∨
          uv = (.switch (coreStart + g * halfK + c), .switch (numLayer + pod * halfK + g))) := by
  induction gs generalizing init with
  | nil => exact ⟨init, rfl, by simp⟩
  | cons g gs ih =>
    let next := (List.range halfK).foldl (fun ee c =>
      let core := coreStart + g * halfK + c
      (ee.insert (.switch (numLayer + pod * halfK + g), .switch core)).insert
        (.switch core, .switch (numLayer + pod * halfK + g))) init
    obtain ⟨out, hOut, hMem⟩ := ih next
    refine ⟨out, ?_, fun uv => ?_⟩
    · rw [List.forIn_cons]
      exact (bind_ok_iff _ _ _).mpr ⟨.yield next, (bind_ok_iff _ _ _).mpr
        ⟨next, list_forIn_except_eq_id _ _ _, rfl⟩, hOut⟩
    rw [hMem uv, fatTree_aggCoreInner_mem]
    constructor
    · rintro ((hI | ⟨c, hc, hEq⟩) | ⟨g', hg', c, hc, hEq⟩)
      · exact Or.inl hI
      · exact Or.inr ⟨g, List.mem_cons_self, c, List.mem_range.mp hc, hEq⟩
      · exact Or.inr ⟨g', List.mem_cons_of_mem g hg', c, hc, hEq⟩
    · rintro (hI | ⟨g', hg', c, hc, hEq⟩)
      · exact Or.inl (Or.inl hI)
      · rcases List.mem_cons.mp hg' with rfl | hg''
        · exact Or.inl (Or.inr ⟨c, List.mem_range.mpr hc, hEq⟩)
        · exact Or.inr ⟨g', hg'', c, hc, hEq⟩

private theorem fatTree_aggCoreOuter_spec (numLayer coreStart halfK : Nat) (pods : List Nat)
    (init : Std.HashSet (Endpoint × Endpoint)) :
    ∃ out,
      (forIn pods init (fun pod ee => do
        let ee' ← forIn (List.range halfK) ee (fun g ee2 => do
          let agg := numLayer + pod * halfK + g
          let ee3 ← forIn (List.range halfK) ee2 (fun c s =>
            let core := coreStart + g * halfK + c
            pure (.yield ((s.insert (.switch agg, .switch core)).insert (.switch core, .switch agg))))
          pure (.yield ee3))
        pure (.yield ee')) : Except String (Std.HashSet (Endpoint × Endpoint))) = .ok out ∧
      (∀ uv, uv ∈ out ↔ uv ∈ init ∨
        ∃ pod ∈ pods, ∃ g < halfK, ∃ c < halfK,
          uv = (.switch (numLayer + pod * halfK + g), .switch (coreStart + g * halfK + c)) ∨
          uv = (.switch (coreStart + g * halfK + c), .switch (numLayer + pod * halfK + g))) := by
  induction pods generalizing init with
  | nil => exact ⟨init, rfl, by simp⟩
  | cons pod pods ih =>
    rw [List.forIn_cons]
    obtain ⟨mid, hMid, hMidMem⟩ := fatTree_aggCoreMid_spec numLayer coreStart pod halfK (List.range halfK) init
    rw [hMid]
    simp only [bind, Except.bind, except_pure]
    obtain ⟨out, hOut, hMem⟩ := ih mid
    refine ⟨out, hOut, fun uv => ?_⟩
    rw [hMem uv, hMidMem uv]
    constructor
    · rintro ((hI | ⟨g, hg, c, hc, hEq⟩) | ⟨p', hp', g, hg, c, hc, hEq⟩)
      · exact Or.inl hI
      · exact Or.inr ⟨pod, List.mem_cons_self, g, List.mem_range.mp hg, c, hc, hEq⟩
      · exact Or.inr ⟨p', List.mem_cons_of_mem pod hp', g, hg, c, hc, hEq⟩
    · rintro (hI | ⟨p', hp', g, hg, c, hc, hEq⟩)
      · exact Or.inl (Or.inl hI)
      · rcases List.mem_cons.mp hp' with rfl | hp''
        · exact Or.inl (Or.inr ⟨g, List.mem_range.mpr hg, c, hc, hEq⟩)
        · exact Or.inr ⟨p', hp'', g, hg, c, hc, hEq⟩

private theorem fatTree_expectedEdges_equiv (m : Manifest) (k : Nat) (hV : FatTreeValid ⟨k⟩)
    (ee0 ee1 ee : Std.HashSet (Endpoint × Endpoint))
    (hEe0 : ∀ e, e ∈ ee0 ↔ ∃ h ∈ m.hosts,
      e = (.host h.hostId, .switch h.switchId) ∨ e = (.switch h.switchId, .host h.hostId))
    (hEe1 : ∀ uv, uv ∈ ee1 ↔ uv ∈ ee0 ∨
      ∃ e ∈ List.range (k * (k / 2)), ∃ g < k / 2,
        uv = (.switch e, .switch (k * (k / 2) + (e / (k / 2)) * (k / 2) + g)) ∨
        uv = (.switch (k * (k / 2) + (e / (k / 2)) * (k / 2) + g), .switch e))
    (hEe2 : ∀ uv, uv ∈ ee ↔ uv ∈ ee1 ∨
      ∃ pod ∈ List.range k, ∃ g < k / 2, ∃ c < k / 2,
        uv = (.switch (k * (k / 2) + pod * (k / 2) + g), .switch (2 * (k * (k / 2)) + g * (k / 2) + c)) ∨
        uv = (.switch (2 * (k * (k / 2)) + g * (k / 2) + c), .switch (k * (k / 2) + pod * (k / 2) + g))) :
    ∀ uv, uv ∈ ee ↔ fatTreeEdge ⟨k⟩ m.hosts uv.1 uv.2 := by
  have hw : 0 < k / 2 := fatTree_width_pos hV
  intro ⟨u, v⟩
  rw [hEe2 (u, v), hEe1 (u, v), hEe0 (u, v)]
  simp only [fatTreeEdge, Tree.edge, Tree.agg, Tree.core, Tree.leaves, Tree.width, List.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro ((⟨h, hh, hEq | hEq⟩ | ⟨e, he, g, hg, hEq | hEq⟩) | ⟨pod, hp, g, hg, c, hc, hEq | hEq⟩)
    · exact Or.inl ⟨h, hh, Or.inl hEq⟩
    · exact Or.inl ⟨h, hh, Or.inr hEq⟩
    · have hp : e / (k / 2) < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hi : e % (k / 2) < k / 2 := Nat.mod_lt e hw
      have hDivMod : (e / (k / 2)) * (k / 2) + e % (k / 2) = e := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod e (k / 2)
      exact Or.inr (Or.inl ⟨e / (k / 2), e % (k / 2), g, hp, hi, hg, Or.inl (by simpa [hDivMod] using hEq)⟩)
    · have hp : e / (k / 2) < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hi : e % (k / 2) < k / 2 := Nat.mod_lt e hw
      have hDivMod : (e / (k / 2)) * (k / 2) + e % (k / 2) = e := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod e (k / 2)
      exact Or.inr (Or.inl ⟨e / (k / 2), e % (k / 2), g, hp, hi, hg, Or.inr (by simpa [hDivMod] using hEq)⟩)
    · exact Or.inr (Or.inr ⟨pod, g, c, hp, hg, hc, Or.inl hEq⟩)
    · exact Or.inr (Or.inr ⟨pod, g, c, hp, hg, hc, Or.inr hEq⟩)
  · rintro (⟨h, hh, hEq | hEq⟩ | ⟨p, i, g, hp, hi, hg, hEq | hEq⟩ | ⟨p, g, c, hp, hg, hc, hEq | hEq⟩)
    · exact Or.inl (Or.inl ⟨h, hh, Or.inl hEq⟩)
    · exact Or.inl (Or.inl ⟨h, hh, Or.inr hEq⟩)
    · have hLt : p * (k / 2) + i < k * (k / 2) := fatTree_edge_lt_leaves (t := ⟨k⟩) hp hi
      have hDiv : (p * (k / 2) + i) / (k / 2) = p := by
        rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hi, Nat.add_zero]
      exact Or.inl (Or.inr ⟨p * (k / 2) + i, hLt, g, hg, Or.inl (by simpa [hDiv] using hEq)⟩)
    · have hLt : p * (k / 2) + i < k * (k / 2) := fatTree_edge_lt_leaves (t := ⟨k⟩) hp hi
      have hDiv : (p * (k / 2) + i) / (k / 2) = p := by
        rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hi, Nat.add_zero]
      exact Or.inl (Or.inr ⟨p * (k / 2) + i, hLt, g, hg, Or.inr (by simpa [hDiv] using hEq)⟩)
    · exact Or.inr ⟨p, hp, g, hg, c, hc, Or.inl hEq⟩
    · exact Or.inr ⟨p, hp, g, hg, c, hc, Or.inr hEq⟩

/-- An accepted link was not seen before, and it is the only endpoint pair the step adds. -/
private theorem link_step {hostLp : Std.HashMap Nat Nat} {ee : Std.HashSet (Endpoint × Endpoint)}
    {l : LinkDecl} {acc : LinkAcc} {step : ForInStep LinkAcc}
    (h : verifyLinkStep hostLp ee l acc = .ok step) :
    ∃ mid, step = .yield mid ∧ (l.src, l.dst) ∉ acc.2.2.1 ∧
      ∀ uv, uv ∈ mid.2.2.1 ↔ uv ∈ acc.2.2.1 ∨ uv = (l.src, l.dst) := by
  obtain ⟨lpOwn, lId, lEp, swEg, fwd, rev⟩ := acc
  simp only [verifyLinkStep, require_bind_ok_iff] at h
  obtain ⟨_, hNew, _, h⟩ := h
  have hNotIn : (l.src, l.dst) ∉ lEp := fun hIn => by
    rw [Std.HashMap.contains_iff_mem.mpr hIn] at hNew; cases hNew
  have hAdd : ∀ uv, uv ∈ lEp.insert (l.src, l.dst) l ↔ uv ∈ lEp ∨ uv = (l.src, l.dst) := by
    intro uv
    rw [Std.HashMap.mem_insert, beq_iff_eq]
    exact ⟨fun h => h.symm.imp id Eq.symm, fun h => (h.imp id Eq.symm).symm⟩
  cases hSrc : l.src with
  | host hid =>
    rw [hSrc] at h
    dsimp only at h
    cases hG : hostLp.get? hid with
    | none => rw [hG] at h; cases h
    | some hlp =>
      rw [hG] at h
      dsimp only at h
      rw [require_bind_ok_iff] at h
      cases h.2
      rw [← hSrc]
      exact ⟨_, rfl, hNotIn, fun uv => by dsimp only; rw [hSrc]; rw [hSrc] at hAdd; exact hAdd uv⟩
  | switch sw =>
    rw [hSrc] at h
    dsimp only at h
    rw [require_bind_ok_iff] at h
    cases h.2
    rw [← hSrc]
    exact ⟨_, rfl, hNotIn, fun uv => by dsimp only; rw [hSrc]; rw [hSrc] at hAdd; exact hAdd uv⟩

/-- Soundness of `verifyFabric` for FatTree manifests, including `FatTreeSpec.Tree.Is` on the
canonical undirected switch cables. -/
theorem verifyFabric_fatTree_sound (m : Manifest) (k : Nat) (fabric : VerifiedFabric)
    (hPol : m.policy = .fatTreeEcmp) (hTopo : m.topology = .fatTree k)
    (hOk : verifyFabric m = .ok fabric) :
    let t : Tree := ⟨k⟩
    FatTreeValid t ∧
    (∀ h ∈ m.hosts, h.switchId < t.leaves) ∧
    FabricModel m (fatTreeEdge t m.hosts) fabric ∧
    (let switchCables := m.links.filterMap fun l =>
      match l.src, l.dst with
      | .switch u, .switch v => if u < v then some (u, v) else none
      | _, _ => none
     t.Is t.nodes switchCables) := by
  unfold verifyFabric at hOk
  rw [bind_ok_iff] at hOk
  obtain ⟨⟨ha, hl, lo, ee0⟩, hHostLoop, hRest⟩ := hOk
  obtain ⟨hNdId, hNdLp, _, hHa, hHl, hLo, hEe0⟩ :=
    (verifyHostLoop_spec m.hosts ({}, {}, {}, {}) (by simp)).1 (ha, hl, lo, ee0) hHostLoop
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_empty, reduceCtorEq, false_or,
    Std.HashSet.not_mem_empty] at hHa hHl hLo hEe0
  rw [hPol, hTopo] at hRest
  dsimp only at hRest
  by_cases hBad : (decide (k < 2) || (k % 2 != 0)) = true
  · rw [ite_eq_left hBad] at hRest
    cases hRest
  · have hV : FatTreeValid ⟨k⟩ := by
      change 2 ≤ k ∧ k % 2 = 0
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hBad
      omega
    rw [ite_eq_right hBad] at hRest
    rw [bind_ok_iff] at hRest
    obtain ⟨uUnit, hHostCheck, hRest2⟩ := hRest
    cases uUnit
    have hHostEdge : ∀ h ∈ m.hosts, h.switchId < (⟨k⟩ : Tree).leaves :=
      (fatTree_hostLoop_spec m.hosts (k * (k / 2))).mp hHostCheck
    obtain ⟨ee1, hLoop1, hEe1⟩ := fatTree_edgeAggLoop_spec (k * (k / 2)) (k / 2) (List.range (k * (k / 2))) ee0
    rw [hLoop1, ft_except_ok_bind] at hRest2
    obtain ⟨ee, hLoop2, hEe2⟩ := fatTree_aggCoreOuter_spec (k * (k / 2)) (2 * (k * (k / 2))) (k / 2) (List.range k) ee1
    rw [hLoop2, ft_except_ok_bind, bind_ok_iff] at hRest2
    obtain ⟨out, hLinkLoop, hRest3⟩ := hRest2
    by_cases hNe : (out.2.2.1.size != ee.size) = true
    · simp [hNe, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRest3
    · have hSz : out.2.2.1.size = ee.size := by simpa using hNe
      simp only [hNe, Bool.false_eq_true, ↓reduceIte, except_pure, Except.ok.injEq] at hRest3
      subst hRest3
      have hEdgeEquiv := fatTree_expectedEdges_equiv m k hV ee0 ee1 ee hEe0 hEe1 hEe2
      have hModel := finish_verifyFabric hNdId hNdLp hHa hHl hLo hEdgeEquiv hLinkLoop hSz
      -- Also prove `t.Is t.nodes switchCables` for canonical `u < v` switch links!
      set t : Tree := ⟨k⟩
      set switchCables := m.links.filterMap fun l =>
        match l.src, l.dst with
        | .switch u, .switch v => if u < v then some (u, v) else none
        | _, _ => none
      have hCableLt : ∀ e ∈ t.cables, e.1 < e.2 := by
        intro e he
        simp only [Tree.cables, List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_range] at he
        rcases he with ⟨p, hp, i, hi, g, hg, rfl⟩ | ⟨p, hp, g, hg, c, hc, rfl⟩
        · have h1 := fatTree_edge_lt_leaves (t := t) hp hi
          have h2 := (fatTree_agg_bounds (t := t) hp hg).1
          omega
        · have h1 := (fatTree_agg_bounds (t := t) hp hg).2
          have h2 := fatTree_core_ge (t := t) g c
          omega
      have hCablesNodup : t.cables.Nodup := by
        -- Distinct by tier disjointness and `edge`/`agg`/`core` injectivity.
        have hEA : (((List.range t.k).flatMap fun p => (List.range t.width).flatMap fun i =>
            (List.range t.width).map fun g => (t.edge p i, t.agg p g))).Nodup := by
          apply nodup_flatMap
          refine ⟨fun p hp => ?_, List.pairwise_lt_range.imp fun hNe x hx1 hx2 => ?_⟩
          · apply nodup_flatMap
            refine ⟨fun i hi => ?_, List.pairwise_lt_range.imp fun hNe x hx1 hx2 => ?_⟩
            · refine List.pairwise_map.mpr (List.nodup_range.imp fun hne h => hne ?_)
              have := (Prod.mk.inj h).2
              unfold Tree.agg at this
              omega
            · simp only [List.mem_map, List.mem_range] at hx1 hx2
              obtain ⟨g1, hg1, rfl⟩ := hx1
              obtain ⟨g2, hg2, hEq⟩ := hx2
              simp only [Prod.mk.injEq] at hEq
              have := hEq.1
              unfold Tree.edge at this
              omega
          · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx1 hx2
            obtain ⟨i1, hi1, g1, _, rfl⟩ := hx1
            obtain ⟨i2, hi2, g2, _, hEq⟩ := hx2
            simp only [Prod.mk.injEq] at hEq
            have hP := (fatTree_edge_inj hi2 hi1 hEq.1).1
            omega
        have hAC : (((List.range t.k).flatMap fun p => (List.range t.width).flatMap fun g =>
            (List.range t.width).map fun c => (t.agg p g, t.core g c))).Nodup := by
          apply nodup_flatMap
          refine ⟨fun p hp => ?_, List.pairwise_lt_range.imp fun hNe x hx1 hx2 => ?_⟩
          · apply nodup_flatMap
            refine ⟨fun g hg => ?_, List.pairwise_lt_range.imp fun hNe x hx1 hx2 => ?_⟩
            · refine List.pairwise_map.mpr (List.nodup_range.imp fun hne h => hne ?_)
              have := (Prod.mk.inj h).2
              unfold Tree.core at this
              omega
            · simp only [List.mem_map, List.mem_range] at hx1 hx2
              obtain ⟨c1, hc1, rfl⟩ := hx1
              obtain ⟨c2, hc2, hEq⟩ := hx2
              simp only [Prod.mk.injEq] at hEq
              have hG := (fatTree_core_inj hc2 hc1 hEq.2).1
              omega
          · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx1 hx2
            obtain ⟨g1, hg1, c1, _, rfl⟩ := hx1
            obtain ⟨g2, hg2, c2, _, hEq⟩ := hx2
            simp only [Prod.mk.injEq] at hEq
            have hP := (fatTree_agg_inj hg2 hg1 hEq.1).1
            omega
        apply List.nodup_append.mpr
        refine ⟨hEA, hAC, fun x hx1 y hy2 => ?_⟩
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx1 hy2
        obtain ⟨p1, hp1, i1, hi1, _, _, rfl⟩ := hx1
        obtain ⟨p2, hp2, g2, hg2, _, _, rfl⟩ := hy2
        intro hEq
        simp only [Prod.mk.injEq] at hEq
        have h1 := fatTree_edge_lt_leaves (t := t) hp1 hi1
        have h2 := (fatTree_agg_bounds (t := t) hp2 hg2).1
        omega
      -- Every `l ∈ m.links` has a distinct `(l.src, l.dst)` because `verifyLinkLoop_sound` ran on
      -- `m.links` and rejected duplicates; prove `(switchCables.map undirected).Nodup` and same membership.
      have hSwMem : ∀ e, e ∈ switchCables.map undirected ↔ e ∈ t.cables := by
        intro ⟨a, b⟩
        simp only [List.mem_map, switchCables, List.mem_filterMap, undirected]
        constructor
        · rintro ⟨⟨u, v⟩, ⟨l, hlM, hF⟩, hUnd⟩
          have hEnds : l.src = .switch a ∧ l.dst = .switch b ∧ a < b := by
            cases hS : l.src <;> cases hD : l.dst <;> rw [hS, hD] at hF <;> simp at hF
            obtain ⟨hLt, rfl, rfl⟩ := hF
            simp only [Nat.min_eq_left (Nat.le_of_lt hLt), Nat.max_eq_right (Nat.le_of_lt hLt),
              Prod.mk.injEq] at hUnd
            obtain ⟨rfl, rfl⟩ := hUnd
            exact ⟨rfl, rfl, hLt⟩
          obtain ⟨hS, hD, hLt⟩ := hEnds
          have hIn := (hModel.linkByEndpoints_mem (.switch a, .switch b)).mp (by
            -- `l ∈ m.links` -> `(l.src, l.dst) ∈ linkByEndpoints`!
            have hLinkMem := (verifyLinkLoop_sound hl ee m.links m.links (fun _ h => h)
              (lo, {}, {}, {}, {}, {}) out
              ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp,
               fun hid hlp hG => by
                 obtain ⟨h, hh, rfl, rfl⟩ := (hHl hid hlp).mp hG
                 exact (hLo h.hostLp (.host h.hostId)).mpr ⟨h, hh, rfl, rfl⟩,
               by simp⟩ hLinkLoop).2 (.switch a, .switch b)
            exact hLinkMem.mpr (Or.inr ⟨l, hlM, by simp [hS, hD]⟩))
          rcases (fatTreeEdge_switch_iff_cables t m.hosts a b).mp hIn with hCab | hCab
          · exact hCab
          · have := hCableLt (b, a) hCab; omega
        · intro hCab
          have hLt := hCableLt (a, b) hCab
          have hEdge : fatTreeEdge t m.hosts (.switch a) (.switch b) :=
            (fatTreeEdge_switch_iff_cables t m.hosts a b).mpr (Or.inl hCab)
          have hInEp : (Endpoint.switch a, Endpoint.switch b) ∈ out.2.2.1 :=
            (hModel.linkByEndpoints_mem _).mpr hEdge
          obtain ⟨l, hlG⟩ := Option.isSome_iff_exists.mp ((hm_mem_iff_isSome_get? _ _).mp hInEp)
          obtain ⟨hlM, hS, hD, _⟩ := hModel.linkByEndpoints_spec _ l hlG
          refine ⟨(a, b), ⟨l, hlM, by simp [hS, hD, hLt]⟩, ?_⟩
          simp [Nat.min_eq_left (Nat.le_of_lt hLt), Nat.max_eq_right (Nat.le_of_lt hLt)]
      -- Prove `(switchCables.map undirected).Nodup` from `verifyLinkLoop_sound` (no duplicate `(l.src, l.dst)`).
      have hLinksEpNodup : (m.links.map fun l => (l.src, l.dst)).Nodup := by
        have hNoDupLoop : ∀ (ls : List LinkDecl) (acc out' : LinkAcc),
            (forIn ls acc (verifyLinkStep hl ee) : Except String LinkAcc) = .ok out' →
            (ls.map fun l => (l.src, l.dst)).Nodup ∧
            ∀ l ∈ ls, (l.src, l.dst) ∉ acc.2.2.1 := by
          intro ls
          induction ls with
          | nil => intro _ _ _; exact ⟨List.nodup_nil, by simp⟩
          | cons l rest ih =>
            intro acc out' hL
            rw [List.forIn_cons] at hL
            cases hS : verifyLinkStep hl ee l acc with
            | error _ => rw [hS] at hL; cases hL
            | ok step =>
                obtain ⟨mid, rfl, hMidEp⟩ := link_step hS
                rw [hS, ft_except_ok_bind] at hL
                obtain ⟨hNdRest, hFreshRest⟩ := ih mid out' hL
                refine ⟨List.nodup_cons.mpr ⟨?_, hNdRest⟩, fun l' hl' => ?_⟩
                · intro hIn
                  obtain ⟨l', hl', hEq⟩ := List.mem_map.mp hIn
                  exact hFreshRest l' hl' ((hMidEp.2 _).mpr (Or.inr hEq))
                · rcases List.mem_cons.mp hl' with rfl | hl''
                  · exact hMidEp.1
                  · intro hInAcc
                    exact hFreshRest l' hl'' ((hMidEp.2 _).mpr (Or.inl hInAcc))
        exact (hNoDupLoop m.links (lo, {}, {}, {}, {}, {}) out hLinkLoop).1
      have hSwNodup : (switchCables.map undirected).Nodup := by
        have hGen : ∀ ls : List LinkDecl, (ls.map fun l => (l.src, l.dst)).Nodup →
            ((ls.filterMap fun l =>
              match l.src, l.dst with
              | .switch u, .switch v => if u < v then some (u, v) else none
              | _, _ => none).map undirected).Nodup := by
          intro ls
          induction ls with
          | nil => intro _; exact List.nodup_nil
          | cons l rest ih =>
            intro hNd
            obtain ⟨hNotIn, hNd'⟩ := List.nodup_cons.mp hNd
            cases hS : l.src <;> cases hD : l.dst
            · simp only [List.filterMap_cons, hS, hD]; exact ih hNd'
            · simp only [List.filterMap_cons, hS, hD]; exact ih hNd'
            · simp only [List.filterMap_cons, hS, hD]; exact ih hNd'
            · rename_i u v
              by_cases hLt : u < v
              · simp only [List.filterMap_cons, hS, hD, hLt, ↓reduceIte, List.map_cons]
                refine List.nodup_cons.mpr ⟨?_, ih hNd'⟩
                intro hIn
                obtain ⟨⟨u', v'⟩, hMem', hUndEq⟩ := List.mem_map.mp hIn
                obtain ⟨l', hl', hF'⟩ := List.mem_filterMap.mp hMem'
                cases hS' : l'.src <;> cases hD' : l'.dst <;> simp [hS', hD'] at hF'
                obtain ⟨hLt', rfl, rfl⟩ := hF'
                simp only [undirected, Nat.min_eq_left (Nat.le_of_lt hLt),
                  Nat.max_eq_right (Nat.le_of_lt hLt), Nat.min_eq_left (Nat.le_of_lt hLt'),
                  Nat.max_eq_right (Nat.le_of_lt hLt'), Prod.mk.injEq] at hUndEq
                obtain ⟨rfl, rfl⟩ := hUndEq
                exact hNotIn (List.mem_map.mpr ⟨l', hl', by simp [hS, hD, hS', hD']⟩)
              · simp only [List.filterMap_cons, hS, hD, hLt, ↓reduceIte]
                exact ih hNd'
        exact hGen m.links hLinksEpNodup
      have hPerm : (switchCables.map undirected).Perm t.cables :=
        (List.perm_ext_iff_of_nodup hSwNodup hCablesNodup).mpr hSwMem
      exact ⟨hV, hHostEdge, hModel, ⟨hV.1, hV.2, rfl, hPerm⟩⟩

/-- Completeness of `verifyFabric` for well-formed FatTree manifests. -/
theorem verifyFabric_fatTree_complete (m : Manifest) (k : Nat)
    (hPol : m.policy = .fatTreeEcmp) (hTopo : m.topology = .fatTree k)
    (hV : FatTreeValid ⟨k⟩)
    (hNdHostId : (m.hosts.map (·.hostId)).Nodup)
    (hNdHostLp : (m.hosts.map (·.hostLp)).Nodup)
    (hHostEdge : ∀ h ∈ m.hosts, h.switchId < (⟨k⟩ : Tree).leaves)
    (hIdNd : (m.links.map (·.linkId)).Nodup)
    (hEpNd : (m.links.map fun l => (l.src, l.dst)).Nodup)
    (hSwLpNd : ((m.links.filter fun l => match l.src with | .switch _ => true | .host _ => false).map (·.sendingLp)).Nodup)
    (hSwLpDisj : ∀ l ∈ m.links, ∀ sw, l.src = .switch sw → ∀ h ∈ m.hosts, l.sendingLp ≠ h.hostLp)
    (hHostLink : ∀ l ∈ m.links, ∀ hid, l.src = .host hid → ∃ h ∈ m.hosts, h.hostId = hid ∧ h.hostLp = l.sendingLp)
    (hLinksSub : ∀ l ∈ m.links, fatTreeEdge ⟨k⟩ m.hosts l.src l.dst)
    (hLinksCov : ∀ u v, fatTreeEdge ⟨k⟩ m.hosts u v → ∃ l ∈ m.links, l.src = u ∧ l.dst = v) :
    ∃ fabric, verifyFabric m = .ok fabric ∧ FabricModel m (fatTreeEdge ⟨k⟩ m.hosts) fabric := by
  have hHostInit : ∀ h ∈ m.hosts,
      (!({} : Std.HashMap Nat Nat).contains h.hostId) = true ∧
      (!({} : Std.HashMap Nat Endpoint).contains h.hostLp) = true := by simp
  obtain ⟨⟨ha, hl, lo, ee0⟩, hHostLoop⟩ :=
    (verifyHostLoop_spec m.hosts ({}, {}, {}, {}) (by simp)).2 hNdHostId hNdHostLp hHostInit
  obtain ⟨_, _, _, hHa, hHl, hLo, hEe0⟩ :=
    (verifyHostLoop_spec m.hosts ({}, {}, {}, {}) (by simp)).1 (ha, hl, lo, ee0) hHostLoop
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_empty, reduceCtorEq, false_or,
    Std.HashSet.not_mem_empty] at hHa hHl hLo hEe0
  have hHostCheck := (fatTree_hostLoop_spec m.hosts (k * (k / 2))).mpr hHostEdge
  obtain ⟨ee1, hLoop1, hEe1⟩ := fatTree_edgeAggLoop_spec (k * (k / 2)) (k / 2) (List.range (k * (k / 2))) ee0
  obtain ⟨ee, hLoop2, hEe2⟩ := fatTree_aggCoreOuter_spec (k * (k / 2)) (2 * (k * (k / 2))) (k / 2) (List.range k) ee1
  have hEdgeEquiv := fatTree_expectedEdges_equiv m k hV ee0 ee1 ee hEe0 hEe1 hEe2
  obtain ⟨out, hLinkLoop, hOutSz⟩ := verifyLinkLoop_complete hl ee m.links (lo, {}, {}, {}, {}, {})
    hIdNd hEpNd hSwLpNd (by simp) (by simp)
    (fun l hlM => (hEdgeEquiv (l.src, l.dst)).mpr (hLinksSub l hlM))
    (fun l hlM hid hSrc => by
      obtain ⟨h, hh, rfl, hLp⟩ := hHostLink l hlM hid hSrc
      exact (hHl h.hostId l.sendingLp).mpr ⟨h, hh, rfl, hLp⟩)
    (fun l hlM sw hSrc => by
      simp only [Bool.not_eq_true']
      cases hC : lo.contains l.sendingLp with
      | false => rfl
      | true =>
        obtain ⟨ep, hEp⟩ := Option.isSome_iff_exists.mp (by rw [← hm_contains_iff_isSome lo]; exact hC)
        obtain ⟨h, hh, hLp, _⟩ := (hLo l.sendingLp ep).mp hEp
        exact absurd hLp.symm (hSwLpDisj l hlM sw hSrc h hh))
  have hSub1 : (m.links.map fun l => (l.src, l.dst)) ⊆ ee.toList := by
    intro uv huv
    obtain ⟨l, hlM, rfl⟩ := List.mem_map.mp huv
    exact Std.HashSet.mem_toList.mpr ((hEdgeEquiv _).mpr (hLinksSub l hlM))
  have hSub2 : ee.toList ⊆ (m.links.map fun l => (l.src, l.dst)) := by
    intro uv huv
    obtain ⟨l, hlM, hS, hD⟩ := hLinksCov uv.1 uv.2 ((hEdgeEquiv uv).mp (Std.HashSet.mem_toList.mp huv))
    exact List.mem_map.mpr ⟨l, hlM, by rcases uv with ⟨u, v⟩; simp [hS, hD]⟩
  have hEeNd : ee.toList.Nodup :=
    (Std.HashSet.distinct_toList (m := ee)).imp fun h hEq => by subst hEq; simp at h
  have hLe1 := nodup_length_le_of_subset hEpNd hSub1
  have hLe2 := nodup_length_le_of_subset hEeNd hSub2
  rw [List.length_map, Std.HashSet.length_toList] at hLe1 hLe2
  have hSzEq : out.2.2.1.size = ee.size := by
    rw [hOutSz, Std.HashMap.size_empty, Nat.zero_add]; omega
  have hBadF : (decide (k < 2) || (k % 2 != 0)) = false := by
    have h1 : 2 ≤ k := hV.1
    have h2 : k % 2 = 0 := hV.2
    simp [show ¬ k < 2 by omega, h2]
  have hVer : verifyFabric m = .ok
      { hostAttach := ha, hostLp := hl, linkById := out.2.1, linkByEndpoints := out.2.2.1,
        lpOwner := out.1, switchLpEgress := out.2.2.2.1, fwdAdj := out.2.2.2.2.1,
        revAdj := out.2.2.2.2.2 } := by
    unfold verifyFabric
    rw [bind_ok_iff]
    refine ⟨(ha, hl, lo, ee0), hHostLoop, ?_⟩
    simp only [hPol, hTopo, hBadF, Bool.false_eq_true, ↓reduceIte]
    rw [bind_ok_iff]
    refine ⟨PUnit.unit, hHostCheck, ?_⟩
    rw [bind_ok_iff]
    refine ⟨ee1, hLoop1, ?_⟩
    rw [bind_ok_iff]
    refine ⟨ee, hLoop2, ?_⟩
    rw [bind_ok_iff]
    refine ⟨out, hLinkLoop, ?_⟩
    simp only [hSzEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, except_pure]
  exact ⟨_, hVer, finish_verifyFabric hNdHostId hNdHostLp hHa hHl hLo hEdgeEquiv hLinkLoop hSzEq⟩

/-! ## 3. Exact closed-form reverse BFS distances and ascending next-hop sets on FatTree -/

private theorem host_unique_of_nodup {hosts : List HostDecl}
    (hNd : (hosts.map (·.hostId)).Nodup) {h1 h2 : HostDecl}
    (hMem1 : h1 ∈ hosts) (hMem2 : h2 ∈ hosts) (hId : h1.hostId = h2.hostId) :
    h1 = h2 := nodup_map_inj hNd hMem1 hMem2 hId

private theorem ftEdge_to_host {t : Tree} {hosts : List HostDecl}
    (hNd : (hosts.map (·.hostId)).Nodup) {hD : HostDecl} (hhD : hD ∈ hosts) (u : Endpoint) :
    fatTreeEdge t hosts u (.host hD.hostId) ↔ u = .switch hD.switchId := by
  constructor
  · rintro (⟨h, hh, ⟨_, h2⟩ | ⟨rfl, h2⟩⟩ | ⟨_, _, _, _, _, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩ |
            ⟨_, _, _, _, _, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩)
    · cases h2
    · have hEq := host_unique_of_nodup hNd hh hhD (Endpoint.host.inj h2).symm
      rw [hEq]
    · cases h2
    · cases h2
    · cases h2
    · cases h2
  · rintro rfl
    exact Or.inl ⟨hD, hhD, Or.inr ⟨rfl, rfl⟩⟩

private theorem ftEdge_switch_edge {t : Tree} {hosts : List HostDecl} (hV : FatTreeValid t)
    {e : Nat} (he : e < t.leaves) (x : Nat) :
    fatTreeEdge t hosts (.switch x) (.switch e) ↔ ∃ g < t.width, x = t.agg (t.pod e) g := by
  have hw := fatTree_width_pos hV
  have hPodLt : t.pod e < t.k := Nat.div_lt_of_lt_mul (by unfold Tree.leaves at he; rwa [Nat.mul_comm])
  have hModLt : e % t.width < t.width := Nat.mod_lt e hw
  have hEd : t.edge (t.pod e) (e % t.width) = e := by
    unfold Tree.edge Tree.pod; rw [Nat.mul_comm]; exact Nat.div_add_mod e t.width
  constructor
  · rintro (⟨_, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨p, i, g, hp, hi, hg, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
            ⟨p, g, c, hp, hg, hc, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · cases h1
    · cases h2
    · have h2 := Endpoint.switch.inj h2; have := (fatTree_agg_bounds hp hg).1; omega
    · have hPodE : t.pod e = p := by
        rw [Endpoint.switch.inj h2]
        unfold Tree.pod Tree.edge; rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hi, Nat.add_zero]
      exact ⟨g, hg, by rw [hPodE]; exact Endpoint.switch.inj h1⟩
    · have h2 := Endpoint.switch.inj h2; have := fatTree_core_ge (t := t) g c; omega
    · have h2 := Endpoint.switch.inj h2; have := (fatTree_agg_bounds hp hg).1; omega
  · rintro ⟨g, hg, rfl⟩
    exact Or.inr (Or.inl ⟨t.pod e, e % t.width, g, hPodLt, hModLt, hg, Or.inr ⟨rfl, by rw [hEd]⟩⟩)

private theorem ftEdge_switch_agg {t : Tree} {hosts : List HostDecl}
    {p g : Nat} (hp : p < t.k) (hg : g < t.width) (x : Nat) :
    fatTreeEdge t hosts (.switch x) (.switch (t.agg p g)) ↔
      (∃ i < t.width, x = t.edge p i) ∨ (∃ c < t.width, x = t.core g c) := by
  have hAggB := fatTree_agg_bounds hp hg
  constructor
  · rintro (⟨_, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨p', i, g', hp', hi, hg', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
            ⟨p', g', c, hp', hg', hc, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · cases h1
    · cases h2
    · obtain ⟨rfl, _⟩ := fatTree_agg_inj hg' hg (Endpoint.switch.inj h2).symm
      exact Or.inl ⟨i, hi, Endpoint.switch.inj h1⟩
    · have h2 := Endpoint.switch.inj h2; have := fatTree_edge_lt_leaves hp' hi; omega
    · have h2 := Endpoint.switch.inj h2; have := fatTree_core_ge (t := t) g' c; omega
    · obtain ⟨_, rfl⟩ := fatTree_agg_inj hg' hg (Endpoint.switch.inj h2).symm
      exact Or.inr ⟨c, hc, Endpoint.switch.inj h1⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact Or.inr (Or.inl ⟨p, i, g, hp, hi, hg, Or.inl ⟨rfl, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨p, g, c, hp, hg, hc, Or.inr ⟨rfl, rfl⟩⟩)

private theorem ftEdge_switch_core {t : Tree} {hosts : List HostDecl}
    {g c : Nat} (hg : g < t.width) (hc : c < t.width) (x : Nat) :
    fatTreeEdge t hosts (.switch x) (.switch (t.core g c)) ↔
      ∃ p < t.k, x = t.agg p g := by
  have hCoreGe := fatTree_core_ge (t := t) g c
  constructor
  · rintro (⟨_, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨p', i, g', hp', hi, hg', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
            ⟨p', g', c', hp', hg', hc', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · cases h1
    · cases h2
    · have h2 := Endpoint.switch.inj h2; have := (fatTree_agg_bounds hp' hg').2; omega
    · have h2 := Endpoint.switch.inj h2; have := fatTree_edge_lt_leaves hp' hi; omega
    · obtain ⟨rfl, _⟩ := fatTree_core_inj hc' hc (Endpoint.switch.inj h2).symm
      exact ⟨p', hp', Endpoint.switch.inj h1⟩
    · have h2 := Endpoint.switch.inj h2; have := (fatTree_agg_bounds hp' hg').2; omega
  · rintro ⟨p, hp, rfl⟩
    exact Or.inr (Or.inr ⟨p, g, c, hp, hg, hc, Or.inl ⟨rfl, rfl⟩⟩)

/-- Distance potential assigning the exact FatTree hop distance from every endpoint to `.host hD.hostId`:
used to prove all 6 `MinDist` lower bounds simultaneously by one 1-Lipschitz induction! -/
private def ftPotential (t : Tree) (d : Nat) (hosts : List HostDecl) (hD : HostDecl) : Endpoint → Nat
  | .host hid =>
    if hid = hD.hostId then 0
    else match hosts.find? (fun h => h.hostId == hid) with
      | some h =>
        if h.switchId = d then 2
        else if t.pod h.switchId = t.pod d then 4
        else 6
      | none => 6
  | .switch s =>
    if s < t.leaves then
      if s = d then 1
      else if t.pod s = t.pod d then 3
      else 5
    else if s < 2 * t.leaves then
      if (s - t.leaves) / t.width = t.pod d then 2 else 4
    else 3

private theorem ftPotential_lipschitz {t : Tree} {hosts : List HostDecl} (hV : FatTreeValid t)
    (hNd : (hosts.map (·.hostId)).Nodup) (hEdgeAll : ∀ h ∈ hosts, h.switchId < t.leaves)
    {hD : HostDecl} (hhD : hD ∈ hosts) {u v : Endpoint}
    (hE : fatTreeEdge t hosts u v) :
    ftPotential t hD.switchId hosts hD u ≤ ftPotential t hD.switchId hosts hD v + 1 := by
  have hw := fatTree_width_pos hV
  have hFindMem : ∀ h ∈ hosts, hosts.find? (fun h' => h'.hostId == h.hostId) = some h := by
    intro h hh
    cases hF : hosts.find? (fun h' => h'.hostId == h.hostId) with
    | none =>
      have := List.find?_eq_none.mp hF h hh
      simp at this
    | some h' =>
      have hMem' := List.mem_of_find?_eq_some hF
      have hEqId : h'.hostId = h.hostId := by simpa using List.find?_some hF
      exact congrArg some (host_unique_of_nodup hNd hMem' hh hEqId)
  have hPodEdge : ∀ p i, i < t.width → t.pod (t.edge p i) = p := by
    intro p i hi
    unfold Tree.pod Tree.edge
    rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hi, Nat.add_zero]
  have hAggPod : ∀ p g, g < t.width → (t.agg p g - t.leaves) / t.width = p := by
    intro p g hg
    unfold Tree.agg
    have : t.leaves + p * t.width + g - t.leaves = p * t.width + g := by omega
    rw [this, Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hg, Nat.add_zero]
  rcases hE with ⟨h, hh, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨p, i, g, hp, hi, hg, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨p, g, c, hp, hg, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · -- `(.host h.hostId) → (.switch h.switchId)`
    have hSwLt := hEdgeAll h hh
    simp only [ftPotential, hFindMem h hh, hSwLt, ↓reduceIte]
    by_cases hEqH : h.hostId = hD.hostId
    · simp [hEqH]
    · simp only [hEqH, ↓reduceIte]
      (repeat' split) <;> omega
  · -- `(.switch h.switchId) → (.host h.hostId)`
    have hSwLt := hEdgeAll h hh
    simp only [ftPotential, hFindMem h hh, hSwLt, ↓reduceIte]
    by_cases hEqH : h.hostId = hD.hostId
    · have hSame := host_unique_of_nodup hNd hh hhD hEqH
      subst hSame
      simp
    · simp only [hEqH, ↓reduceIte]
      (repeat' split) <;> omega
  · -- `edge → agg`
    have hELt := fatTree_edge_lt_leaves (t := t) hp hi
    have hAB := fatTree_agg_bounds (t := t) hp hg
    have hP1 := hPodEdge p i hi
    have hP2 := hAggPod p g hg
    have hSame : t.edge p i = hD.switchId → p = t.pod hD.switchId := fun e => by rw [← e, hP1]
    simp only [ftPotential, hELt, show ¬ t.agg p g < t.leaves by omega, hAB.2, hP1, hP2, ↓reduceIte]
    by_cases hX : t.edge p i = hD.switchId
    · simp [hX, ← hSame hX]
    · simp only [hX, ↓reduceIte]
      (repeat' split) <;> omega
  · -- `agg → edge`
    have hELt := fatTree_edge_lt_leaves (t := t) hp hi
    have hAB := fatTree_agg_bounds (t := t) hp hg
    have hP1 := hPodEdge p i hi
    have hP2 := hAggPod p g hg
    have hSame : t.edge p i = hD.switchId → p = t.pod hD.switchId := fun e => by rw [← e, hP1]
    simp only [ftPotential, hELt, show ¬ t.agg p g < t.leaves by omega, hAB.2, hP1, hP2, ↓reduceIte]
    by_cases hX : t.edge p i = hD.switchId
    · simp [hX, ← hSame hX]
    · simp only [hX, ↓reduceIte]
      (repeat' split) <;> omega
  · -- `agg → core`
    have hAB := fatTree_agg_bounds (t := t) hp hg
    have hCG := fatTree_core_ge (t := t) g c
    simp only [ftPotential, show ¬ t.agg p g < t.leaves by omega, hAB.2,
      show ¬ t.core g c < t.leaves by omega, show ¬ t.core g c < 2 * t.leaves by omega, ↓reduceIte]
    (repeat' split) <;> omega
  · -- `core → agg`
    have hAB := fatTree_agg_bounds (t := t) hp hg
    have hCG := fatTree_core_ge (t := t) g c
    simp only [ftPotential, show ¬ t.agg p g < t.leaves by omega, hAB.2,
      show ¬ t.core g c < t.leaves by omega, show ¬ t.core g c < 2 * t.leaves by omega, ↓reduceIte]
    (repeat' split) <;> omega

private theorem ftPotential_lower_bound {t : Tree} {hosts : List HostDecl} (hV : FatTreeValid t)
    (hNd : (hosts.map (·.hostId)).Nodup) (hEdgeAll : ∀ h ∈ hosts, h.switchId < t.leaves)
    {hD : HostDecl} (hhD : hD ∈ hosts) {u : Endpoint} {k : Nat}
    (hR : Reach (fatTreeEdge t hosts) u (.host hD.hostId) k) :
    ftPotential t hD.switchId hosts hD u ≤ k := by
  generalize hv : Endpoint.host hD.hostId = v at hR
  induction hR with
  | refl => subst hv; simp [ftPotential]
  | step hE _ ih =>
    have hLip := ftPotential_lipschitz hV hNd hEdgeAll hhD hE
    have := ih hv
    omega

theorem ft_minDist_dstEdge {t : Tree} {hosts : List HostDecl} (hV : FatTreeValid t)
    (hNd : (hosts.map (·.hostId)).Nodup) (hEdgeAll : ∀ h ∈ hosts, h.switchId < t.leaves)
    {hD : HostDecl} (hhD : hD ∈ hosts) :
    MinDist (fatTreeEdge t hosts) (.switch hD.switchId) (.host hD.hostId) 1 := by
  refine ⟨.step ((ftEdge_to_host hNd hhD _).mpr rfl) .refl, fun k hk => ?_⟩
  have hL := ftPotential_lower_bound hV hNd hEdgeAll hhD hk
  have hSwLt := hEdgeAll hD hhD
  simpa [ftPotential, hSwLt] using hL

theorem ft_minDist_dstPodAgg {t : Tree} {hosts : List HostDecl} (hV : FatTreeValid t)
    (hNd : (hosts.map (·.hostId)).Nodup) (hEdgeAll : ∀ h ∈ hosts, h.switchId < t.leaves)
    {hD : HostDecl} (hhD : hD ∈ hosts) {g : Nat} (hg : g < t.width) :
    MinDist (fatTreeEdge t hosts) (.switch (t.agg (t.pod hD.switchId) g)) (.host hD.hostId) 2 := by
  have hw := fatTree_width_pos hV
  have hSwLt := hEdgeAll hD hhD
  have hPodLt : t.pod hD.switchId < t.k :=
    Nat.div_lt_of_lt_mul (by unfold Tree.leaves at hSwLt; rwa [Nat.mul_comm])
  have hAB := fatTree_agg_bounds hPodLt hg
  refine ⟨.step ((ftEdge_switch_edge hV hSwLt _).mpr ⟨g, hg, rfl⟩)
      (.step ((ftEdge_to_host hNd hhD _).mpr rfl) .refl), fun k hk => ?_⟩
  have hL := ftPotential_lower_bound hV hNd hEdgeAll hhD hk
  have hAP : (t.agg (t.pod hD.switchId) g - t.leaves) / t.width = t.pod hD.switchId := by
    unfold Tree.agg
    have : t.leaves + t.pod hD.switchId * t.width + g - t.leaves = t.pod hD.switchId * t.width + g := by omega
    rw [this, Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hg, Nat.add_zero]
  simpa [ftPotential, show ¬ t.agg (t.pod hD.switchId) g < t.leaves by omega, hAB.2, hAP] using hL

theorem ft_minDist_samePodEdge {t : Tree} {hosts : List HostDecl} (hV : FatTreeValid t)
    (hNd : (hosts.map (·.hostId)).Nodup) (hEdgeAll : ∀ h ∈ hosts, h.switchId < t.leaves)
    {hD : HostDecl} (hhD : hD ∈ hosts) {e : Nat} (he : e < t.leaves)
    (hPod : t.pod e = t.pod hD.switchId) (hNe : e ≠ hD.switchId) :
    MinDist (fatTreeEdge t hosts) (.switch e) (.host hD.hostId) 3 := by
  have hw := fatTree_width_pos hV
  have hSwLt := hEdgeAll hD hhD
  have hPodLt : t.pod e < t.k :=
    Nat.div_lt_of_lt_mul (by unfold Tree.leaves at he; rwa [Nat.mul_comm])
  have hModLt : e % t.width < t.width := Nat.mod_lt e hw
  have hEd : t.edge (t.pod e) (e % t.width) = e := by
    unfold Tree.edge Tree.pod; rw [Nat.mul_comm]; exact Nat.div_add_mod e t.width
  refine ⟨.step ((ftEdge_switch_agg hPodLt hw e).mpr (Or.inl ⟨e % t.width, hModLt, hEd.symm⟩))
      (.step ((ftEdge_switch_edge hV hSwLt _).mpr ⟨0, hw, by rw [hPod]⟩)
      (.step ((ftEdge_to_host hNd hhD _).mpr rfl) .refl)), fun k hk => ?_⟩
  have hL := ftPotential_lower_bound hV hNd hEdgeAll hhD hk
  simpa [ftPotential, he, hNe, hPod] using hL

theorem ft_minDist_core {t : Tree} {hosts : List HostDecl} (hV : FatTreeValid t)
    (hNd : (hosts.map (·.hostId)).Nodup) (hEdgeAll : ∀ h ∈ hosts, h.switchId < t.leaves)
    {hD : HostDecl} (hhD : hD ∈ hosts) {g c : Nat} (hg : g < t.width) (hc : c < t.width) :
    MinDist (fatTreeEdge t hosts) (.switch (t.core g c)) (.host hD.hostId) 3 := by
  have hSwLt := hEdgeAll hD hhD
  have hPodLt : t.pod hD.switchId < t.k :=
    Nat.div_lt_of_lt_mul (by unfold Tree.leaves at hSwLt; rwa [Nat.mul_comm])
  have hCG := fatTree_core_ge (t := t) g c
  refine ⟨.step ((ftEdge_switch_agg hPodLt hg _).mpr (Or.inr ⟨c, hc, rfl⟩))
      (.step ((ftEdge_switch_edge hV hSwLt _).mpr ⟨g, hg, rfl⟩)
      (.step ((ftEdge_to_host hNd hhD _).mpr rfl) .refl)), fun k hk => ?_⟩
  have hL := ftPotential_lower_bound hV hNd hEdgeAll hhD hk
  simpa [ftPotential, show ¬ t.core g c < t.leaves by omega,
    show ¬ t.core g c < 2 * t.leaves by omega] using hL

theorem ft_minDist_otherPodAgg {t : Tree} {hosts : List HostDecl} (hV : FatTreeValid t)
    (hNd : (hosts.map (·.hostId)).Nodup) (hEdgeAll : ∀ h ∈ hosts, h.switchId < t.leaves)
    {hD : HostDecl} (hhD : hD ∈ hosts) {p g : Nat} (hp : p < t.k) (hg : g < t.width)
    (hPodNe : p ≠ t.pod hD.switchId) :
    MinDist (fatTreeEdge t hosts) (.switch (t.agg p g)) (.host hD.hostId) 4 := by
  have hw := fatTree_width_pos hV
  have hSwLt := hEdgeAll hD hhD
  have hPodDLt : t.pod hD.switchId < t.k :=
    Nat.div_lt_of_lt_mul (by unfold Tree.leaves at hSwLt; rwa [Nat.mul_comm])
  have hAB := fatTree_agg_bounds hp hg
  refine ⟨.step ((ftEdge_switch_core hg hw _).mpr ⟨p, hp, rfl⟩)
      (.step ((ftEdge_switch_agg hPodDLt hg _).mpr (Or.inr ⟨0, hw, rfl⟩))
      (.step ((ftEdge_switch_edge hV hSwLt _).mpr ⟨g, hg, rfl⟩)
      (.step ((ftEdge_to_host hNd hhD _).mpr rfl) .refl))), fun k hk => ?_⟩
  have hL := ftPotential_lower_bound hV hNd hEdgeAll hhD hk
  have hAP : (t.agg p g - t.leaves) / t.width = p := by
    unfold Tree.agg
    have : t.leaves + p * t.width + g - t.leaves = p * t.width + g := by omega
    rw [this, Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hg, Nat.add_zero]
  simpa [ftPotential, show ¬ t.agg p g < t.leaves by omega, hAB.2, hAP, hPodNe] using hL

theorem ft_minDist_otherPodEdge {t : Tree} {hosts : List HostDecl} (hV : FatTreeValid t)
    (hNd : (hosts.map (·.hostId)).Nodup) (hEdgeAll : ∀ h ∈ hosts, h.switchId < t.leaves)
    {hD : HostDecl} (hhD : hD ∈ hosts) {e : Nat} (he : e < t.leaves)
    (hPodNe : t.pod e ≠ t.pod hD.switchId) :
    MinDist (fatTreeEdge t hosts) (.switch e) (.host hD.hostId) 5 := by
  have hw := fatTree_width_pos hV
  have hSwLt := hEdgeAll hD hhD
  have hPodELt : t.pod e < t.k :=
    Nat.div_lt_of_lt_mul (by unfold Tree.leaves at he; rwa [Nat.mul_comm])
  have hPodDLt : t.pod hD.switchId < t.k :=
    Nat.div_lt_of_lt_mul (by unfold Tree.leaves at hSwLt; rwa [Nat.mul_comm])
  have hModLt : e % t.width < t.width := Nat.mod_lt e hw
  have hEd : t.edge (t.pod e) (e % t.width) = e := by
    unfold Tree.edge Tree.pod; rw [Nat.mul_comm]; exact Nat.div_add_mod e t.width
  have hNe : e ≠ hD.switchId := fun h => hPodNe (by rw [h])
  refine ⟨.step ((ftEdge_switch_agg hPodELt hw e).mpr (Or.inl ⟨e % t.width, hModLt, hEd.symm⟩))
      (.step ((ftEdge_switch_core hw hw _).mpr ⟨t.pod e, hPodELt, rfl⟩)
      (.step ((ftEdge_switch_agg hPodDLt hw _).mpr (Or.inr ⟨0, hw, rfl⟩))
      (.step ((ftEdge_switch_edge hV hSwLt _).mpr ⟨0, hw, rfl⟩)
      (.step ((ftEdge_to_host hNd hhD _).mpr rfl) .refl)))), fun k hk => ?_⟩
  have hL := ftPotential_lower_bound hV hNd hEdgeAll hhD hk
  simpa [ftPotential, he, hNe, hPodNe] using hL

private theorem fatTreeEdge_symm {t : Tree} {hosts : List HostDecl} {u v : Endpoint}
    (h : fatTreeEdge t hosts u v) : fatTreeEdge t hosts v u := by
  rcases h with ⟨hd, hh, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨p, i, g, hp, hi, hg, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨p, g, c, hp, hg, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact Or.inl ⟨hd, hh, Or.inr ⟨rfl, rfl⟩⟩
  · exact Or.inl ⟨hd, hh, Or.inl ⟨rfl, rfl⟩⟩
  · exact Or.inr (Or.inl ⟨p, i, g, hp, hi, hg, Or.inr ⟨rfl, rfl⟩⟩)
  · exact Or.inr (Or.inl ⟨p, i, g, hp, hi, hg, Or.inl ⟨rfl, rfl⟩⟩)
  · exact Or.inr (Or.inr ⟨p, g, c, hp, hg, hc, Or.inr ⟨rfl, rfl⟩⟩)
  · exact Or.inr (Or.inr ⟨p, g, c, hp, hg, hc, Or.inl ⟨rfl, rfl⟩⟩)

/-- Ascending next-hop sets returned by `shortestNextSwitches` match `Tree.uplinks`, `Tree.down`,
and `[d]` at every tier of a FatTree! -/
theorem ft_next_edge_samePod {m : Manifest} {t : Tree} {fabric : VerifiedFabric}
    (hV : FatTreeValid t) (hEdgeAll : ∀ h ∈ m.hosts, h.switchId < t.leaves)
    (hModel : FabricModel m (fatTreeEdge t m.hosts) fabric)
    {hD : HostDecl} (hhD : hD ∈ m.hosts) {e : Nat} (he : e < t.leaves)
    (hPod : t.pod e = t.pod hD.switchId) (hNe : e ≠ hD.switchId) :
    shortestNextSwitches fabric (computeReverseDistances fabric.revAdj (.host hD.hostId)) e false =
      .ok (t.uplinks e).toArray := by
  have hw := fatTree_width_pos hV
  have hDist := computeReverseDistances_exact hModel.revAdj_iff (dest := .host hD.hostId)
  apply shortestNextSwitches_eq (hModel.fwdAdj_iff _) (hModel.fwdAdj_nodup _) hDist
    (ft_minDist_samePodEdge hV hModel.hosts_nodup hEdgeAll hhD he hPod hNe)
  · intro w
    simp only [Tree.uplinks, he, ↓reduceIte, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨fatTreeEdge_symm ((ftEdge_switch_edge hV he _).mpr ⟨g, hg, rfl⟩),
        by rw [hPod]; exact ft_minDist_dstPodAgg hV hModel.hosts_nodup hEdgeAll hhD hg⟩
    · rintro ⟨hE, _⟩
      obtain ⟨g, hg, rfl⟩ := (ftEdge_switch_edge hV he w).mp (fatTreeEdge_symm hE)
      exact ⟨g, hg, rfl⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, Tree.uplinks, he]
    exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h => by unfold Tree.agg; omega)
  · simp only [Tree.uplinks, he, ↓reduceIte, ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
    omega

theorem ft_next_edge_otherPod {m : Manifest} {t : Tree} {fabric : VerifiedFabric}
    (hV : FatTreeValid t) (hEdgeAll : ∀ h ∈ m.hosts, h.switchId < t.leaves)
    (hModel : FabricModel m (fatTreeEdge t m.hosts) fabric)
    {hD : HostDecl} (hhD : hD ∈ m.hosts) {e : Nat} (he : e < t.leaves)
    (hPodNe : t.pod e ≠ t.pod hD.switchId) :
    shortestNextSwitches fabric (computeReverseDistances fabric.revAdj (.host hD.hostId)) e false =
      .ok (t.uplinks e).toArray := by
  have hw := fatTree_width_pos hV
  have hPodELt : t.pod e < t.k :=
    Nat.div_lt_of_lt_mul (by unfold Tree.leaves at he; rwa [Nat.mul_comm])
  have hDist := computeReverseDistances_exact hModel.revAdj_iff (dest := .host hD.hostId)
  apply shortestNextSwitches_eq (hModel.fwdAdj_iff _) (hModel.fwdAdj_nodup _) hDist
    (ft_minDist_otherPodEdge hV hModel.hosts_nodup hEdgeAll hhD he hPodNe)
  · intro w
    simp only [Tree.uplinks, he, ↓reduceIte, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨fatTreeEdge_symm ((ftEdge_switch_edge hV he _).mpr ⟨g, hg, rfl⟩),
        ft_minDist_otherPodAgg hV hModel.hosts_nodup hEdgeAll hhD hPodELt hg hPodNe⟩
    · rintro ⟨hE, _⟩
      obtain ⟨g, hg, rfl⟩ := (ftEdge_switch_edge hV he w).mp (fatTreeEdge_symm hE)
      exact ⟨g, hg, rfl⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, Tree.uplinks, he]
    exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h => by unfold Tree.agg; omega)
  · simp only [Tree.uplinks, he, ↓reduceIte, ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
    omega

theorem ft_next_otherPodAgg {m : Manifest} {t : Tree} {fabric : VerifiedFabric}
    (hV : FatTreeValid t) (hEdgeAll : ∀ h ∈ m.hosts, h.switchId < t.leaves)
    (hModel : FabricModel m (fatTreeEdge t m.hosts) fabric)
    {hD : HostDecl} (hhD : hD ∈ m.hosts) {p g : Nat} (hp : p < t.k) (hg : g < t.width)
    (hPodNe : p ≠ t.pod hD.switchId) :
    shortestNextSwitches fabric (computeReverseDistances fabric.revAdj (.host hD.hostId)) (t.agg p g) false =
      .ok (t.uplinks (t.agg p g)).toArray := by
  have hw := fatTree_width_pos hV
  have hAB := fatTree_agg_bounds hp hg
  have hModG : (t.agg p g - t.leaves) % t.width = g := by
    unfold Tree.agg
    have : t.leaves + p * t.width + g - t.leaves = p * t.width + g := by omega
    rw [this, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hg]
  have hDist := computeReverseDistances_exact hModel.revAdj_iff (dest := .host hD.hostId)
  apply shortestNextSwitches_eq (hModel.fwdAdj_iff _) (hModel.fwdAdj_nodup _) hDist
    (ft_minDist_otherPodAgg hV hModel.hosts_nodup hEdgeAll hhD hp hg hPodNe)
  · intro w
    simp only [Tree.uplinks, show ¬ t.agg p g < t.leaves by omega, ↓reduceIte, hModG,
      List.mem_map, List.mem_range]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨fatTreeEdge_symm ((ftEdge_switch_agg hp hg _).mpr (Or.inr ⟨c, hc, rfl⟩)),
        ft_minDist_core hV hModel.hosts_nodup hEdgeAll hhD hg hc⟩
    · rintro ⟨hE, hMin3⟩
      rcases (ftEdge_switch_agg hp hg w).mp (fatTreeEdge_symm hE) with ⟨i, hi, rfl⟩ | ⟨c, hc, rfl⟩
      · exfalso
        have hELt := fatTree_edge_lt_leaves (t := t) hp hi
        have hPodE : t.pod (t.edge p i) = p := by
          unfold Tree.pod Tree.edge; rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hi, Nat.add_zero]
        have hMin5 := ft_minDist_otherPodEdge hV hModel.hosts_nodup hEdgeAll hhD hELt (by rwa [hPodE])
        have := minDist_unique hMin3 hMin5
        omega
      · exact ⟨c, hc, rfl⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, Tree.uplinks, show ¬ t.agg p g < t.leaves by omega, hModG]
    exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h => by unfold Tree.core; omega)
  · simp only [Tree.uplinks, show ¬ t.agg p g < t.leaves by omega, ↓reduceIte, ne_eq,
      List.map_eq_nil_iff, List.range_eq_nil]
    omega

theorem ft_next_core {m : Manifest} {t : Tree} {fabric : VerifiedFabric}
    (hV : FatTreeValid t) (hEdgeAll : ∀ h ∈ m.hosts, h.switchId < t.leaves)
    (hModel : FabricModel m (fatTreeEdge t m.hosts) fabric)
    {hD : HostDecl} (hhD : hD ∈ m.hosts) {g c : Nat} (hg : g < t.width) (hc : c < t.width) :
    shortestNextSwitches fabric (computeReverseDistances fabric.revAdj (.host hD.hostId)) (t.core g c) false =
      .ok #[t.down (t.core g c) (t.pod hD.switchId)] := by
  have hw := fatTree_width_pos hV
  have hSwLt := hEdgeAll hD hhD
  have hPodDLt : t.pod hD.switchId < t.k :=
    Nat.div_lt_of_lt_mul (by unfold Tree.leaves at hSwLt; rwa [Nat.mul_comm])
  have hDownEq : t.down (t.core g c) (t.pod hD.switchId) = t.agg (t.pod hD.switchId) g := by
    unfold Tree.down Tree.core
    have : 2 * t.leaves + g * t.width + c - 2 * t.leaves = g * t.width + c := by omega
    rw [this, Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hc, Nat.add_zero]
  have hDist := computeReverseDistances_exact hModel.revAdj_iff (dest := .host hD.hostId)
  rw [hDownEq]
  exact shortestNextSwitches_eq (expected := [t.agg (t.pod hD.switchId) g])
    (hModel.fwdAdj_iff _) (hModel.fwdAdj_nodup _) hDist
    (ft_minDist_core hV hModel.hosts_nodup hEdgeAll hhD hg hc)
    (by
      intro w
      simp only [List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨fatTreeEdge_symm ((ftEdge_switch_core hg hc _).mpr ⟨t.pod hD.switchId, hPodDLt, rfl⟩),
          ft_minDist_dstPodAgg hV hModel.hosts_nodup hEdgeAll hhD hg⟩
      · rintro ⟨hE, hMin2⟩
        obtain ⟨p, hp, rfl⟩ := (ftEdge_switch_core hg hc w).mp (fatTreeEdge_symm hE)
        by_cases hP : p = t.pod hD.switchId
        · rw [hP]
        · exfalso
          have hMin4 := ft_minDist_otherPodAgg hV hModel.hosts_nodup hEdgeAll hhD hp hg hP
          have := minDist_unique hMin2 hMin4
          omega)
    (by simp)
    (List.cons_ne_nil _ _)

theorem ft_next_dstPodAgg {m : Manifest} {t : Tree} {fabric : VerifiedFabric}
    (hV : FatTreeValid t) (hEdgeAll : ∀ h ∈ m.hosts, h.switchId < t.leaves)
    (hModel : FabricModel m (fatTreeEdge t m.hosts) fabric)
    {hD : HostDecl} (hhD : hD ∈ m.hosts) {g : Nat} (hg : g < t.width) :
    shortestNextSwitches fabric (computeReverseDistances fabric.revAdj (.host hD.hostId))
      (t.agg (t.pod hD.switchId) g) false = .ok #[hD.switchId] := by
  have hSwLt := hEdgeAll hD hhD
  have hDist := computeReverseDistances_exact hModel.revAdj_iff (dest := .host hD.hostId)
  exact shortestNextSwitches_eq (expected := [hD.switchId])
    (hModel.fwdAdj_iff _) (hModel.fwdAdj_nodup _) hDist
    (ft_minDist_dstPodAgg hV hModel.hosts_nodup hEdgeAll hhD hg)
    (by
      intro w
      simp only [List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨(ftEdge_switch_edge hV hSwLt _).mpr ⟨g, hg, rfl⟩,
          ft_minDist_dstEdge hV hModel.hosts_nodup hEdgeAll hhD⟩
      · rintro ⟨_, hMin1⟩
        obtain ⟨_, u, hu0, hE⟩ := minDist_succ_iff.mp hMin1
        have huEq : u = .host hD.hostId := minDist_zero_iff.mp hu0
        subst huEq
        have := (ftEdge_to_host hModel.hosts_nodup hhD _).mp hE
        cases this; rfl)
    (by simp)
    (List.cons_ne_nil _ _)

/-! ## 4. Single-flow and end-to-end `computeFlowRoutes` ↔ `FatTreeSpec.Tree.routesFrom` bridge -/

/-- Host attachment map extracted from `fabric.hostAttach` (`0` default for unknown hosts). -/
def attachOf (fabric : VerifiedFabric) (hid : Nat) : Nat :=
  fabric.hostAttach.getD hid 0

/-- Admitted FatTree flow preconditions: every routed flow has a traffic descriptor with valid
binary flag bits, a routed flow key (`≠ .nonRouted`), and declared source/destination hosts. -/
def AdmittedFatTreeFlows (fabric : VerifiedFabric) (flows : List FlowDecl) : Prop :=
  ∀ fl ∈ flows, fl.routed = true →
    (∃ sSw, fabric.hostAttach.get? fl.srcHost = some sSw) ∧
    (∃ dSw, fabric.hostAttach.get? fl.dstHost = some dSw) ∧
    ∃ t k, fl.traffic = some t ∧ ValidTrafficBits t ∧ specKeyOf fl t = some k

/-- Translate admitted manifest flows to `FatTreeSpec.Tree.routesFrom` inputs. -/
def fatTreeFlowRequests (seed : Nat) (flows : List FlowDecl) : List (Option (Nat × Nat × Nat)) :=
  flows.map fun fl =>
    if fl.routed then
      match fl.traffic with
      | some t =>
        match specKeyOf fl t with
        | some k => some (fl.srcHost, fl.dstHost, k.hash seed)
        | none => none
      | none => none
    else none

/-- Check that `er : ExpectedFlowRoutes` materializes the exact `(fwdLinks, revLinks)` returned
by `FatTreeSpec.Tree.routesFrom`. -/
def ExpectedFlowMatches (fabric : VerifiedFabric) (src dst : Nat)
    (specPair : List (RailSpec.Node × RailSpec.Node) × List (RailSpec.Node × RailSpec.Node))
    (er : ExpectedFlowRoutes) : Prop :=
  er.srcHost = src ∧ er.dstHost = dst ∧
  (∃ fwdLinks dstLp,
    (specPair.1.map fun p => (endpointOf p.1, endpointOf p.2)).mapM fabric.linkByEndpoints.get? =
      some fwdLinks ∧
    fabric.hostLp.get? dst = some dstLp ∧
    er.forwardHops.toList = expectedHopsOf fwdLinks dstLp) ∧
  (∃ revLinks srcLp,
    (specPair.2.map fun p => (endpointOf p.1, endpointOf p.2)).mapM fabric.linkByEndpoints.get? =
      some revLinks ∧
    fabric.hostLp.get? src = some srcLp ∧
    er.reverseHops.toList = expectedHopsOf revLinks srcLp)

private abbrev FtLoopState :=
  Std.HashMap Nat ExpectedFlowRoutes ×
  Std.HashMap Endpoint (Std.HashMap Endpoint Nat) ×
  Std.HashMap (Nat × Nat) Nat ×
  Std.HashMap Nat (List (FlowDecl × Nat)) ×
  Nat

private def FtCacheInv (fabric : VerifiedFabric)
    (c : Std.HashMap Endpoint (Std.HashMap Endpoint Nat)) : Prop :=
  ∀ ep dm, c.get? ep = some dm → dm = computeReverseDistances fabric.revAdj ep

private theorem ft_materialize_path {m : Manifest} {t : Tree} {fabric : VerifiedFabric}
    (hModel : FabricModel m (fatTreeEdge t m.hosts) fabric)
    {hA hB : HostDecl} (hhA : hA ∈ m.hosts) (hhB : hB ∈ m.hosts)
    (path : List Nat) (hNe : path ≠ [])
    (hEdges : ∀ e ∈ RailSpec.links hA.hostId hB.hostId path,
      fatTreeEdge t m.hosts (endpointOf e.1) (endpointOf e.2)) :
    ∃ hops ls bLp,
      materializeHops fabric hA.hostId hB.hostId path = .ok hops ∧
      ((RailSpec.links hA.hostId hB.hostId path).map fun p => (endpointOf p.1, endpointOf p.2)).mapM
        fabric.linkByEndpoints.get? = some ls ∧
      fabric.hostLp.get? hB.hostId = some bLp ∧
      hops.toList = expectedHopsOf ls bLp := by
  have hLift : ∀ (ps : List (Endpoint × Endpoint)),
      (∀ uv ∈ ps, ∃ l, fabric.linkByEndpoints.get? uv = some l) →
      ∃ ls, ps.mapM fabric.linkByEndpoints.get? = some ls := by
    intro ps
    induction ps with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons uv rest ih =>
      intro hAll
      obtain ⟨l, hl⟩ := hAll uv List.mem_cons_self
      obtain ⟨ls, hls⟩ := ih (fun x hx => hAll x (List.mem_cons_of_mem uv hx))
      exact ⟨l :: ls, by rw [List.mapM_cons, hl, hls]; rfl⟩
  have hAll : ∀ uv ∈ ((RailSpec.links hA.hostId hB.hostId path).map fun p => (endpointOf p.1, endpointOf p.2)),
      ∃ l, fabric.linkByEndpoints.get? uv = some l := by
    intro uv huv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp huv
    have hIn : (endpointOf e.1, endpointOf e.2) ∈ fabric.linkByEndpoints :=
      (hModel.linkByEndpoints_mem _).mpr (hEdges e he)
    exact Option.isSome_iff_exists.mp ((hm_mem_iff_isSome_get? _ _).mp hIn)
  obtain ⟨ls, hls⟩ := hLift _ hAll
  have hBLp : fabric.hostLp.get? hB.hostId = some hB.hostLp :=
    (hModel.hostLp_iff hB.hostId hB.hostLp).mpr ⟨hB, hhB, rfl, rfl⟩
  refine ⟨(expectedHopsOf ls hB.hostLp).toArray, ls, hB.hostLp, ?_, hls, hBLp, by simp⟩
  apply (materializeHops_iff fabric hA.hostId hB.hostId path _).mpr
  rw [hopPairsOf_eq_links hA.hostId hB.hostId path hNe]
  exact ⟨ls, hB.hostLp, hls, hBLp, by simp⟩

private theorem links_one (a b s : Nat) : RailSpec.links a b [s] =
    [(.host a, .switch s), (.switch s, .host b)] := rfl

private theorem links_three (a b s u d : Nat) : RailSpec.links a b [s, u, d] =
    [(.host a, .switch s), (.switch s, .switch u), (.switch u, .switch d), (.switch d, .host b)] := rfl

private theorem links_five (a b s u c v d : Nat) : RailSpec.links a b [s, u, c, v, d] =
    [(.host a, .switch s), (.switch s, .switch u), (.switch u, .switch c), (.switch c, .switch v),
      (.switch v, .switch d), (.switch d, .host b)] := rfl

/-- The spec's choice among equal-cost next hops, as the checker makes it. -/
private theorem pick_up {xs : List Nat} (hx : 0 < xs.length) (h : Nat) (label : String) :
    pickCandidate xs.toArray (h % xs.toArray.size) label = .ok (Tree.pick xs h) ∧
      Tree.pick xs h ∈ xs := by
  have hSz : xs.toArray.size = xs.length := List.size_toArray
  have hLt : h % xs.length < xs.length := Nat.mod_lt _ hx
  have hEq : Tree.pick xs h = xs[h % xs.length] := getElem!_pos xs _ hLt
  refine ⟨?_, by rw [hEq]; exact List.getElem_mem hLt⟩
  rw [pickCandidate_eq _ _ _ (by rw [hSz]; exact hLt), hEq]
  simp

/-- The checker's queries along a path, by the source's distance to the destination host. -/
def Walks (fabric : VerifiedFabric) (dist : Std.HashMap Endpoint Nat) (s d h : Nat)
    (path : List Nat) : Prop :=
  (dist.get? (.switch s) = some 1 ∧ path = [s]) ∨
  (dist.get? (.switch s) = some 3 ∧ ∃ ups a,
    shortestNextSwitches fabric dist s false = .ok ups ∧
    pickCandidate ups (h % ups.size) "FatTree same-pod agg" = .ok a ∧
    shortestNextSwitches fabric dist a false = .ok #[d] ∧ path = [s, a, d]) ∨
  (dist.get? (.switch s) = some 5 ∧ ∃ ups a tops c b,
    shortestNextSwitches fabric dist s false = .ok ups ∧
    pickCandidate ups (h % ups.size) "FatTree cross-pod agg" = .ok a ∧
    shortestNextSwitches fabric dist a false = .ok tops ∧
    pickCandidate tops ((h >>> 32) % tops.size) "FatTree cross-pod core" = .ok c ∧
    shortestNextSwitches fabric dist c false = .ok #[b] ∧
    pickCandidate #[b] 0 "FatTree dst agg" = .ok b ∧
    shortestNextSwitches fabric dist b false = .ok #[d] ∧ path = [s, a, c, b, d])

theorem ft_walk {m : Manifest} {t : Tree} {fabric : VerifiedFabric}
    (hV : FatTreeValid t) (hEdgeAll : ∀ h ∈ m.hosts, h.switchId < t.leaves)
    (hModel : FabricModel m (fatTreeEdge t m.hosts) fabric)
    {hS hD : HostDecl} (hhS : hS ∈ m.hosts) (hhD : hD ∈ m.hosts) (h : Nat) :
    ∃ path,
      t.route hS.switchId hD.switchId h = some path ∧
      Walks fabric (computeReverseDistances fabric.revAdj (.host hD.hostId)) hS.switchId hD.switchId
        h path ∧
      (∃ fwdHops fwdLinks dstLp,
        materializeHops fabric hS.hostId hD.hostId path = .ok fwdHops ∧
        ((RailSpec.links hS.hostId hD.hostId path).map fun p => (endpointOf p.1, endpointOf p.2)).mapM
          fabric.linkByEndpoints.get? = some fwdLinks ∧
        fabric.hostLp.get? hD.hostId = some dstLp ∧
        fwdHops.toList = expectedHopsOf fwdLinks dstLp) ∧
      (∃ revHops revLinks srcLp,
        materializeHops fabric hD.hostId hS.hostId path.reverse = .ok revHops ∧
        ((RailSpec.links hD.hostId hS.hostId path.reverse).map fun p => (endpointOf p.1, endpointOf p.2)).mapM
          fabric.linkByEndpoints.get? = some revLinks ∧
        fabric.hostLp.get? hS.hostId = some srcLp ∧
        revHops.toList = expectedHopsOf revLinks srcLp) := by
  have hw := fatTree_width_pos hV
  have hSLt := hEdgeAll hS hhS
  have hDLt := hEdgeAll hD hhD
  have hDist := computeReverseDistances_exact hModel.revAdj_iff (dest := .host hD.hostId)
  have hUpLenEdge : (t.uplinks hS.switchId).length = t.width := by
    simp [Tree.uplinks, hSLt]
  by_cases hEqSw : hS.switchId = hD.switchId
  · -- Same edge switch (`dSrc = 1`, path = `[srcSw]`)
    have hRoute : t.route hS.switchId hD.switchId h = some [hS.switchId] := by
      simp [Tree.route, hSLt, hDLt, hEqSw]
    have hD1 : (computeReverseDistances fabric.revAdj (.host hD.hostId)).get? (.switch hS.switchId) = some 1 := by
      rw [hEqSw]; exact (hDist _ _).mpr (ft_minDist_dstEdge hV hModel.hosts_nodup hEdgeAll hhD)
    have hFwdE : ∀ e ∈ RailSpec.links hS.hostId hD.hostId [hS.switchId],
        fatTreeEdge t m.hosts (endpointOf e.1) (endpointOf e.2) := by
      intro e he
      rw [links_one _ _ _] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact Or.inl ⟨hS, hhS, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨hD, hhD, Or.inr ⟨by simp [endpointOf, hEqSw], rfl⟩⟩
    have hRevE : ∀ e ∈ RailSpec.links hD.hostId hS.hostId [hS.switchId].reverse,
        fatTreeEdge t m.hosts (endpointOf e.1) (endpointOf e.2) := by
      intro e he
      rw [show [hS.switchId].reverse = [hS.switchId] from rfl, links_one] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact Or.inl ⟨hD, hhD, Or.inl ⟨rfl, by simp [endpointOf, hEqSw]⟩⟩
      · exact Or.inl ⟨hS, hhS, Or.inr ⟨rfl, rfl⟩⟩
    exact ⟨[hS.switchId], hRoute, Or.inl ⟨hD1, rfl⟩,
      ft_materialize_path hModel hhS hhD _ (List.cons_ne_nil _ _) hFwdE,
      ft_materialize_path hModel hhD hhS _ (by simp) hRevE⟩
  · by_cases hSamePod : t.pod hS.switchId = t.pod hD.switchId
    · -- Same pod, different edge switches (`dSrc = 3`, path = `[srcSw, up, dstSw]`)
      set up := Tree.pick (t.uplinks hS.switchId) h
      have hRoute : t.route hS.switchId hD.switchId h = some [hS.switchId, up, hD.switchId] := by
        simp [Tree.route, hSLt, hDLt, hEqSw, hSamePod, up]
      have hD3 := (hDist _ _).mpr (ft_minDist_samePodEdge hV hModel.hosts_nodup hEdgeAll hhD hSLt hSamePod hEqSw)
      have hNext1 := ft_next_edge_samePod hV hEdgeAll hModel hhD hSLt hSamePod hEqSw
      have hPick1 := (pick_up (xs := t.uplinks hS.switchId) (by rw [hUpLenEdge]; exact hw) h
        "FatTree same-pod agg").1
      have hUpMem : up ∈ t.uplinks hS.switchId :=
        (pick_up (xs := t.uplinks hS.switchId) (by rw [hUpLenEdge]; exact hw) h "").2
      simp only [Tree.uplinks, hSLt, ↓reduceIte, List.mem_map, List.mem_range] at hUpMem
      obtain ⟨g, hg, hUpEq⟩ := hUpMem
      have hUpDstPod : up = t.agg (t.pod hD.switchId) g := by rw [← hUpEq, hSamePod]
      have hNext2 := ft_next_dstPodAgg hV hEdgeAll hModel hhD hg
      have hEdge1 : fatTreeEdge t m.hosts (.switch hS.switchId) (.switch up) :=
        fatTreeEdge_symm ((ftEdge_switch_edge hV hSLt up).mpr ⟨g, hg, hUpEq.symm⟩)
      have hEdge2 : fatTreeEdge t m.hosts (.switch up) (.switch hD.switchId) :=
        (ftEdge_switch_edge hV hDLt up).mpr ⟨g, hg, hUpDstPod⟩
      have hFwdE : ∀ e ∈ RailSpec.links hS.hostId hD.hostId [hS.switchId, up, hD.switchId],
          fatTreeEdge t m.hosts (endpointOf e.1) (endpointOf e.2) := by
        intro e he
        rw [links_three] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨hS, hhS, Or.inl ⟨rfl, rfl⟩⟩
        · exact hEdge1
        · exact hEdge2
        · exact Or.inl ⟨hD, hhD, Or.inr ⟨rfl, rfl⟩⟩
      have hRevE : ∀ e ∈ RailSpec.links hD.hostId hS.hostId [hS.switchId, up, hD.switchId].reverse,
          fatTreeEdge t m.hosts (endpointOf e.1) (endpointOf e.2) := by
        intro e he
        rw [show [hS.switchId, up, hD.switchId].reverse = [hD.switchId, up, hS.switchId] from rfl,
          links_three] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨hD, hhD, Or.inl ⟨rfl, rfl⟩⟩
        · exact fatTreeEdge_symm hEdge2
        · exact fatTreeEdge_symm hEdge1
        · exact Or.inl ⟨hS, hhS, Or.inr ⟨rfl, rfl⟩⟩
      exact ⟨[hS.switchId, up, hD.switchId], hRoute, Or.inr (Or.inl ⟨hD3, _, up, hNext1, hPick1,
        by rw [hUpDstPod]; exact hNext2, rfl⟩),
        ft_materialize_path hModel hhS hhD _ (List.cons_ne_nil _ _) hFwdE,
        ft_materialize_path hModel hhD hhS _ (by simp) hRevE⟩
    · -- Different pods (`dSrc = 5`, path = `[srcSw, up, top, down, dstSw]`)
      set up := Tree.pick (t.uplinks hS.switchId) h
      set top := Tree.pick (t.uplinks up) (h / 2 ^ 32)
      set dn := t.down top (t.pod hD.switchId)
      have hRoute : t.route hS.switchId hD.switchId h = some [hS.switchId, up, top, dn, hD.switchId] := by
        simp [Tree.route, hSLt, hDLt, hEqSw, hSamePod, up, top, dn]
      have hD5 := (hDist _ _).mpr (ft_minDist_otherPodEdge hV hModel.hosts_nodup hEdgeAll hhD hSLt hSamePod)
      have hNext1 := ft_next_edge_otherPod hV hEdgeAll hModel hhD hSLt hSamePod
      have hPick1 := (pick_up (xs := t.uplinks hS.switchId) (by rw [hUpLenEdge]; exact hw) h
        "FatTree cross-pod agg").1
      have hUpMem : up ∈ t.uplinks hS.switchId :=
        (pick_up (xs := t.uplinks hS.switchId) (by rw [hUpLenEdge]; exact hw) h "").2
      simp only [Tree.uplinks, hSLt, ↓reduceIte, List.mem_map, List.mem_range] at hUpMem
      obtain ⟨g, hg, hUpEq⟩ := hUpMem
      have hPodSLt : t.pod hS.switchId < t.k :=
        Nat.div_lt_of_lt_mul (by unfold Tree.leaves at hSLt; rwa [Nat.mul_comm])
      have hPodDLt : t.pod hD.switchId < t.k :=
        Nat.div_lt_of_lt_mul (by unfold Tree.leaves at hDLt; rwa [Nat.mul_comm])
      have hUpAgg : up = t.agg (t.pod hS.switchId) g := hUpEq.symm
      have hUpNotLeaf : ¬ up < t.leaves := by
        rw [hUpAgg]; have := (fatTree_agg_bounds hPodSLt hg).1; omega
      have hUpLenAgg : (t.uplinks up).length = t.width := by
        simp [Tree.uplinks, hUpNotLeaf]
      have hNext2 : shortestNextSwitches fabric (computeReverseDistances fabric.revAdj (.host hD.hostId)) up false =
          .ok (t.uplinks up).toArray := by
        rw [hUpAgg]; exact ft_next_otherPodAgg hV hEdgeAll hModel hhD hPodSLt hg hSamePod
      have hShrEq : h >>> 32 = h / 2 ^ 32 := Nat.shiftRight_eq_div_pow h 32
      have hPick2 : pickCandidate (t.uplinks up).toArray
          ((h >>> 32) % (t.uplinks up).toArray.size) "FatTree cross-pod core" = .ok top := by
        rw [hShrEq]
        exact (pick_up (xs := t.uplinks up) (by rw [hUpLenAgg]; exact hw) (h / 2 ^ 32) _).1
      have hTopMem : top ∈ t.uplinks up :=
        (pick_up (xs := t.uplinks up) (by rw [hUpLenAgg]; exact hw) (h / 2 ^ 32) "").2
      have hModG : (up - t.leaves) % t.width = g := by
        rw [hUpAgg]; unfold Tree.agg
        have : t.leaves + t.pod hS.switchId * t.width + g - t.leaves = t.pod hS.switchId * t.width + g := by omega
        rw [this, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hg]
      simp only [Tree.uplinks, hUpNotLeaf, ↓reduceIte, hModG, List.mem_map, List.mem_range] at hTopMem
      obtain ⟨c, hc, hTopEq⟩ := hTopMem
      have hTopCore : top = t.core g c := hTopEq.symm
      have hNext3 : shortestNextSwitches fabric (computeReverseDistances fabric.revAdj (.host hD.hostId)) top false =
          .ok #[dn] := by
        dsimp only [dn]; rw [hTopCore]; exact ft_next_core hV hEdgeAll hModel hhD hg hc
      have hDnAgg : dn = t.agg (t.pod hD.switchId) g := by
        dsimp only [dn]; rw [hTopCore]; unfold Tree.down Tree.core
        have : 2 * t.leaves + g * t.width + c - 2 * t.leaves = g * t.width + c := by omega
        rw [this, Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hc, Nat.add_zero]
      have hPick3 : pickCandidate #[dn] 0 "FatTree dst agg" = .ok dn :=
        pickCandidate_eq #[dn] 0 "FatTree dst agg" (by simp)
      have hNext4 : shortestNextSwitches fabric (computeReverseDistances fabric.revAdj (.host hD.hostId)) dn false =
          .ok #[hD.switchId] := by
        rw [hDnAgg]; exact ft_next_dstPodAgg hV hEdgeAll hModel hhD hg
      have hE1 : fatTreeEdge t m.hosts (.switch hS.switchId) (.switch up) :=
        fatTreeEdge_symm ((ftEdge_switch_edge hV hSLt up).mpr ⟨g, hg, hUpAgg⟩)
      have hE2 : fatTreeEdge t m.hosts (.switch up) (.switch top) := by
        rw [hUpAgg, hTopCore]; exact (ftEdge_switch_core hg hc _).mpr ⟨t.pod hS.switchId, hPodSLt, rfl⟩
      have hE3 : fatTreeEdge t m.hosts (.switch top) (.switch dn) := by
        rw [hTopCore, hDnAgg]; exact fatTreeEdge_symm ((ftEdge_switch_core hg hc _).mpr ⟨t.pod hD.switchId, hPodDLt, rfl⟩)
      have hE4 : fatTreeEdge t m.hosts (.switch dn) (.switch hD.switchId) := by
        rw [hDnAgg]; exact (ftEdge_switch_edge hV hDLt _).mpr ⟨g, hg, rfl⟩
      have hFwdE : ∀ e ∈ RailSpec.links hS.hostId hD.hostId [hS.switchId, up, top, dn, hD.switchId],
          fatTreeEdge t m.hosts (endpointOf e.1) (endpointOf e.2) := by
        intro e he
        rw [links_five] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨hS, hhS, Or.inl ⟨rfl, rfl⟩⟩
        · exact hE1
        · exact hE2
        · exact hE3
        · exact hE4
        · exact Or.inl ⟨hD, hhD, Or.inr ⟨rfl, rfl⟩⟩
      have hRevE : ∀ e ∈ RailSpec.links hD.hostId hS.hostId [hS.switchId, up, top, dn, hD.switchId].reverse,
          fatTreeEdge t m.hosts (endpointOf e.1) (endpointOf e.2) := by
        intro e he
        rw [show [hS.switchId, up, top, dn, hD.switchId].reverse =
          [hD.switchId, dn, top, up, hS.switchId] from rfl, links_five] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨hD, hhD, Or.inl ⟨rfl, rfl⟩⟩
        · exact fatTreeEdge_symm hE4
        · exact fatTreeEdge_symm hE3
        · exact fatTreeEdge_symm hE2
        · exact fatTreeEdge_symm hE1
        · exact Or.inl ⟨hS, hhS, Or.inr ⟨rfl, rfl⟩⟩
      exact ⟨[hS.switchId, up, top, dn, hD.switchId], hRoute, Or.inr (Or.inr ⟨hD5, _, up, _, top, dn,
        hNext1, hPick1, hNext2, hPick2, hNext3, hPick3, hNext4, rfl⟩),
        ft_materialize_path hModel hhS hhD _ (List.cons_ne_nil _ _) hFwdE,
        ft_materialize_path hModel hhD hhS _ (by simp) hRevE⟩

/-- Single-flow routing agreement: on a verified FatTree fabric, the FatTree branch of
`computeFlowRoutes` produces the exact switch path `t.route srcSw dstSw h`, and `materializeHops`
succeeds on both `path` and `path.reverse`. -/
theorem ft_single_flow_agrees {m : Manifest} {t : Tree} {fabric : VerifiedFabric}
    (hV : FatTreeValid t) (hEdgeAll : ∀ h ∈ m.hosts, h.switchId < t.leaves)
    (hModel : FabricModel m (fatTreeEdge t m.hosts) fabric)
    {hS hD : HostDecl} (hhS : hS ∈ m.hosts) (hhD : hD ∈ m.hosts) (flLine : Nat) (h : Nat) :
    let fwdDist := computeReverseDistances fabric.revAdj (.host hD.hostId)
    let srcSw := hS.switchId
    let dstSw := hD.switchId
    ∃ path,
      t.route srcSw dstSw h = some path ∧
      (match fwdDist.get? (.switch srcSw) with
       | some dSrc =>
         if (dSrc == 1) = true then pure [srcSw]
         else if (dSrc == 3) = true then do
           let aggCands ← shortestNextSwitches fabric fwdDist srcSw false
           let srcAgg ← pickCandidate aggCands (h % aggCands.size) "FatTree same-pod agg"
           let dstCands ← shortestNextSwitches fabric fwdDist srcAgg false
           unless dstCands == #[dstSw] do
             throw s!"FatTree same-pod agg {srcAgg} shortest-path successor mismatch toward host {hD.hostId}"
           pure [srcSw, srcAgg, dstSw]
         else if (dSrc == 5) = true then do
           let aggCands ← shortestNextSwitches fabric fwdDist srcSw false
           let srcAgg ← pickCandidate aggCands (h % aggCands.size) "FatTree cross-pod agg"
           let coreCands ← shortestNextSwitches fabric fwdDist srcAgg false
           let coreSw ← pickCandidate coreCands ((h >>> 32) % coreCands.size) "FatTree cross-pod core"
           let dstAggCands ← shortestNextSwitches fabric fwdDist coreSw false
           unless dstAggCands.size == 1 do
             throw s!"FatTree core {coreSw} expected unique shortest-path dst agg toward host {hD.hostId}"
           let dstAgg ← pickCandidate dstAggCands 0 "FatTree dst agg"
           let dstSwCands ← shortestNextSwitches fabric fwdDist dstAgg false
           unless dstSwCands == #[dstSw] do
             throw s!"FatTree dst agg {dstAgg} shortest-path successor mismatch toward host {hD.hostId}"
           pure [srcSw, srcAgg, coreSw, dstAgg, dstSw]
         else throw s!"unexpected FatTree switch distance {dSrc} from S:{srcSw} to H:{hD.hostId}"
       | none => throw s!"manifest line {flLine}: source switch {srcSw} cannot reach host {hD.hostId}" :
       Except String (List Nat)) = .ok path ∧
      (∃ fwdHops fwdLinks dstLp,
        materializeHops fabric hS.hostId hD.hostId path = .ok fwdHops ∧
        ((RailSpec.links hS.hostId hD.hostId path).map fun p => (endpointOf p.1, endpointOf p.2)).mapM
          fabric.linkByEndpoints.get? = some fwdLinks ∧
        fabric.hostLp.get? hD.hostId = some dstLp ∧
        fwdHops.toList = expectedHopsOf fwdLinks dstLp) ∧
      (∃ revHops revLinks srcLp,
        materializeHops fabric hD.hostId hS.hostId path.reverse = .ok revHops ∧
        ((RailSpec.links hD.hostId hS.hostId path.reverse).map fun p => (endpointOf p.1, endpointOf p.2)).mapM
          fabric.linkByEndpoints.get? = some revLinks ∧
        fabric.hostLp.get? hS.hostId = some srcLp ∧
        revHops.toList = expectedHopsOf revLinks srcLp) := by
  obtain ⟨path, hRoute, hWalk, hFwd, hRev⟩ := ft_walk hV hEdgeAll hModel hhS hhD h
  refine ⟨path, hRoute, ?_, hFwd, hRev⟩
  rcases hWalk with ⟨hd, rfl⟩ | ⟨hd, ups, a, h1, h2, h3, rfl⟩ |
    ⟨hd, ups, a, tops, c, b, h1, h2, h3, h4, h5, h6, h7, rfl⟩
  · simp only [hd]; rfl
  · simp only [hd, show ((3 : Nat) == 1) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
      ↓reduceIte]
    rw [h1, ft_except_ok_bind, h2, ft_except_ok_bind, h3, ft_except_ok_bind]
    simp
  · simp only [hd, show ((5 : Nat) == 1) = false from rfl, show ((5 : Nat) == 3) = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rw [h1, ft_except_ok_bind, h2, ft_except_ok_bind, h3, ft_except_ok_bind, h4, ft_except_ok_bind,
      h5, ft_except_ok_bind]
    simp only [List.size_toArray, List.length_singleton, beq_self_eq_true, ↓reduceIte]
    rw [h6, ft_except_ok_bind, h7, ft_except_ok_bind]
    simp

private theorem ft_cache_insert {fabric : VerifiedFabric}
    {c : Std.HashMap Endpoint (Std.HashMap Endpoint Nat)} (hC : FtCacheInv fabric c)
    (term : Endpoint) :
    FtCacheInv fabric (c.insert term (computeReverseDistances fabric.revAdj term)) := by
  intro ep d hQ
  rw [hm_get?_insert] at hQ
  by_cases hEq : term == ep
  · have : term = ep := beq_iff_eq.mp hEq
    subst this
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hQ
    exact hQ.symm
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hQ
    exact hC ep d hQ

/-- A step that stores the route `er` for flow `eid`. -/
private def FtLands (fabric : VerifiedFabric) (r : Std.HashMap Nat ExpectedFlowRoutes)
    (o : Std.HashMap (Nat × Nat) Nat) (eid : Nat) (er : ExpectedFlowRoutes)
    (e : Except String (ForInStep FtLoopState)) : Prop :=
  ∃ c', e = .ok (.yield (r.insert eid er, c', o, ∅, eid + 1)) ∧ FtCacheInv fabric c'

private theorem FtLands.elim {fabric : VerifiedFabric} {r : Std.HashMap Nat ExpectedFlowRoutes}
    {o : Std.HashMap (Nat × Nat) Nat} {eid : Nat} {er : ExpectedFlowRoutes}
    {e : Except String (ForInStep FtLoopState)} (h : FtLands fabric r o eid er e) {R : Prop}
    {M : ExpectedFlowRoutes → Prop} (hR : R) (hM : M er) :
    ∃ er c', R ∧ e = .ok (.yield (r.insert eid er, c', o, ∅, eid + 1)) ∧ FtCacheInv fabric c' ∧
      M er :=
  let ⟨c', he, hc⟩ := h; ⟨er, c', hR, he, hc, hM⟩

private theorem ft_route_loop_spec (t : Tree) (seed : Nat) (fabric : VerifiedFabric)
    (step : FlowDecl → FtLoopState → Except String (ForInStep FtLoopState))
    (hNonRouted : ∀ fl r c o b eid, fl.flowId = eid → fl.routed = false →
      step fl (r, c, o, b, eid) = .ok (.yield (r, c, o, b, eid + 1)))
    (hRoutedOk : ∀ fl r c o eid tr k, fl.flowId = eid → fl.routed = true →
      fl.traffic = some tr → ValidTrafficBits tr → specKeyOf fl tr = some k →
      (∃ sSw, fabric.hostAttach.get? fl.srcHost = some sSw) →
      (∃ dSw, fabric.hostAttach.get? fl.dstHost = some dSw) →
      FtCacheInv fabric c →
      ∃ path er c',
        t.route (attachOf fabric fl.srcHost) (attachOf fabric fl.dstHost) (k.hash seed) = some path ∧
        step fl (r, c, o, ∅, eid) = .ok (.yield (r.insert eid er, c', o, ∅, eid + 1)) ∧
        FtCacheInv fabric c' ∧
        ExpectedFlowMatches fabric fl.srcHost fl.dstHost
          (RailSpec.links fl.srcHost fl.dstHost path,
           RailSpec.links fl.dstHost fl.srcHost path.reverse) er)
    (flows : List FlowDecl)
    (routes0 : Std.HashMap Nat ExpectedFlowRoutes)
    (cache0 : Std.HashMap Endpoint (Std.HashMap Endpoint Nat))
    (ords0 : Std.HashMap (Nat × Nat) Nat)
    (expId0 : Nat)
    (hAdm : AdmittedFatTreeFlows fabric flows)
    (hContig : ∀ i (hi : i < flows.length), flows[i].flowId = expId0 + i)
    (hRoutesFresh : ∀ k ≥ expId0, routes0.get? k = none)
    (hCache : FtCacheInv fabric cache0) :
    ∃ out rs,
      (forIn flows (routes0, cache0, ords0, ∅, expId0) step : Except String FtLoopState) = .ok out ∧
      t.routesFrom (attachOf fabric) expId0 (fatTreeFlowRequests seed flows) = .ok rs ∧
      out.2.2.2.1 = ∅ ∧
      rs.length = flows.length ∧
      (∀ k < expId0, out.1.get? k = routes0.get? k) ∧
      (∀ i (hi : i < flows.length),
        let fl := flows[i]
        if fl.routed then
          ∃ er, out.1.get? (expId0 + i) = some er ∧
            ExpectedFlowMatches fabric fl.srcHost fl.dstHost rs[i]! er
        else out.1.get? (expId0 + i) = none ∧ rs[i]! = ([], [])) := by
  induction flows generalizing routes0 cache0 expId0 with
  | nil =>
    exact ⟨(routes0, cache0, ords0, ∅, expId0), [], rfl, rfl, rfl, rfl, fun _ _ => rfl,
      fun i hi => by simp at hi⟩
  | cons fl rest ih =>
    have hFlId : fl.flowId = expId0 := (hContig 0 (Nat.succ_pos _)).trans (Nat.add_zero _)
    have hContigRest : ∀ i (hi : i < rest.length), rest[i].flowId = (expId0 + 1) + i := by
      intro i hi
      have := hContig (i + 1) (by simpa using Nat.succ_lt_succ hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
    have hAdmRest : AdmittedFatTreeFlows fabric rest :=
      fun fl' hMem hR => hAdm fl' (List.mem_cons_of_mem fl hMem) hR
    cases hRouted : fl.routed with
    | false =>
      have hStep := hNonRouted fl routes0 cache0 ords0 ∅ expId0 hFlId hRouted
      obtain ⟨out, rs', hL, hSpec, hBy, hLen, hPres, hRestA⟩ :=
        ih routes0 cache0 (expId0 + 1) hAdmRest hContigRest (fun k hk => hRoutesFresh k (by omega)) hCache
      refine ⟨out, ([], []) :: rs', ?_, ?_, hBy, by simp [hLen], fun k hk => hPres k (by omega), fun i hi => ?_⟩
      · rw [List.forIn_cons, hStep]; exact hL
      · simp only [fatTreeFlowRequests, List.map_cons, hRouted, Bool.false_eq_true, ↓reduceIte,
          Tree.routesFrom]
        simp only [fatTreeFlowRequests] at hSpec
        rw [hSpec]; rfl
      · cases i with
        | zero =>
          simp only [List.getElem_cons_zero, hRouted, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact ⟨by rw [hPres expId0 (by omega)]; exact hRoutesFresh expId0 (Nat.le_refl _), rfl⟩
        | succ j =>
          have hj : j < rest.length := by simpa using hi
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using hRestA j hj
    | true =>
      obtain ⟨hSrcEx, hDstEx, tr, k, hTr, hBits, hKey⟩ := hAdm fl List.mem_cons_self hRouted
      obtain ⟨path, er0, cache1, hRoute, hStep, hCache1, hMatch0⟩ :=
        hRoutedOk fl routes0 cache0 ords0 expId0 tr k hFlId hRouted hTr hBits hKey hSrcEx hDstEx hCache
      set routes1 := routes0.insert expId0 er0
      have hFresh1 : ∀ m ≥ expId0 + 1, routes1.get? m = none := by
        intro m hm
        rw [hm_get?_insert, beq_false_of_ne (by omega)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hRoutesFresh m (by omega)
      obtain ⟨out, rs', hL, hSpec, hBy, hLen, hPres, hRestA⟩ :=
        ih routes1 cache1 (expId0 + 1) hAdmRest hContigRest hFresh1 hCache1
      refine ⟨out, (RailSpec.links fl.srcHost fl.dstHost path,
        RailSpec.links fl.dstHost fl.srcHost path.reverse) :: rs', ?_, ?_, hBy,
        by simp [hLen], fun m hm => ?_, fun i hi => ?_⟩
      · rw [List.forIn_cons, hStep]; exact hL
      · simp only [fatTreeFlowRequests, List.map_cons, hRouted, ↓reduceIte, hTr, hKey,
          Tree.routesFrom, hRoute]
        simp only [fatTreeFlowRequests] at hSpec
        rw [hSpec]; rfl
      · rw [hPres m (by omega), hm_get?_insert, beq_false_of_ne (by omega)]; rfl
      · cases i with
        | zero =>
          simp only [List.getElem_cons_zero, hRouted, ↓reduceIte, Nat.add_zero]
          refine ⟨er0, ?_, hMatch0⟩
          rw [hPres expId0 (by omega), hm_get?_insert]; simp
        | succ j =>
          have hj : j < rest.length := by simpa using hi
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using hRestA j hj

private theorem ft_bind_forIn_routes_spec (t : Tree) (seed : Nat) (fabric : VerifiedFabric)
    (flows : List FlowDecl)
    (step : FlowDecl → FtLoopState → Except String (ForInStep FtLoopState))
    (post : FtLoopState →
      Except String (Std.HashMap Nat ExpectedFlowRoutes × Std.HashMap Endpoint (Std.HashMap Endpoint Nat)))
    (hNonRouted : ∀ fl r c o b eid, fl.flowId = eid → fl.routed = false →
      step fl (r, c, o, b, eid) = .ok (.yield (r, c, o, b, eid + 1)))
    (hRoutedOk : ∀ fl r c o eid tr k, fl.flowId = eid → fl.routed = true →
      fl.traffic = some tr → ValidTrafficBits tr → specKeyOf fl tr = some k →
      (∃ sSw, fabric.hostAttach.get? fl.srcHost = some sSw) →
      (∃ dSw, fabric.hostAttach.get? fl.dstHost = some dSw) →
      FtCacheInv fabric c →
      ∃ path er c',
        t.route (attachOf fabric fl.srcHost) (attachOf fabric fl.dstHost) (k.hash seed) = some path ∧
        step fl (r, c, o, ∅, eid) = .ok (.yield (r.insert eid er, c', o, ∅, eid + 1)) ∧
        FtCacheInv fabric c' ∧
        ExpectedFlowMatches fabric fl.srcHost fl.dstHost
          (RailSpec.links fl.srcHost fl.dstHost path,
           RailSpec.links fl.dstHost fl.srcHost path.reverse) er)
    (hPost : ∀ out : FtLoopState, out.2.2.2.1 = ∅ → post out = .ok (out.1, out.2.1))
    (hAdm : AdmittedFatTreeFlows fabric flows)
    (hContig : ∀ i (hi : i < flows.length), flows[i].flowId = i) :
    ∃ routes cache rs,
      (forIn flows ({}, {}, {}, ∅, 0) step >>= post) = .ok (routes, cache) ∧
      t.routesFrom (attachOf fabric) 0 (fatTreeFlowRequests seed flows) = .ok rs ∧
      rs.length = flows.length ∧
      ∀ i (hi : i < flows.length),
        let fl := flows[i]
        if fl.routed then
          ∃ er, routes.get? i = some er ∧
            ExpectedFlowMatches fabric fl.srcHost fl.dstHost rs[i]! er
        else routes.get? i = none ∧ rs[i]! = ([], []) := by
  obtain ⟨out, rs, hL, hSpec, hBy, hLen, _, hAgree⟩ :=
    ft_route_loop_spec t seed fabric step hNonRouted hRoutedOk flows {} {} {} 0 hAdm
      (fun i hi => by simpa using hContig i hi)
      (fun k _ => by simp [Std.HashMap.get?_eq_getElem?])
      (fun ep dm hG => by simp [Std.HashMap.get?_eq_getElem?] at hG)
  refine ⟨out.1, out.2.1, rs, ?_, hSpec, hLen, fun i hi => by simpa using hAgree i hi⟩
  rw [bind_ok_iff]
  exact ⟨out, hL, hPost out hBy⟩

/-- End-to-end FatTree ECMP routing bridge: on a verified FatTree manifest with `checkFlowSets m = .ok ()`,
contiguous flow IDs, and admitted FatTree flows (`AdmittedFatTreeFlows`), `computeFlowRoutes m fabric`
succeeds AND agrees on every flow (both forward and reversed hops) with `FatTreeSpec.Tree.routesFrom`. -/
theorem computeFlowRoutes_fatTree_agrees (m : Manifest) (k : Nat) (fabric : VerifiedFabric)
    (hPol : m.policy = .fatTreeEcmp) (hTopo : m.topology = .fatTree k)
    (hVer : verifyFabric m = .ok fabric)
    (hFlowSets : checkFlowSets m = .ok ())
    (hAdm : AdmittedFatTreeFlows fabric m.flows)
    (hContig : ∀ i (hi : i < m.flows.length), m.flows[i].flowId = i) :
    let t : Tree := ⟨k⟩
    ∃ routes cache rs,
      computeFlowRoutes m fabric = .ok (routes, cache) ∧
      t.routesFrom (attachOf fabric) 0 (fatTreeFlowRequests m.seed m.flows) = .ok rs ∧
      rs.length = m.flows.length ∧
      ∀ i (hi : i < m.flows.length),
        let fl := m.flows[i]
        if fl.routed then
          ∃ er, routes.get? i = some er ∧
            ExpectedFlowMatches fabric fl.srcHost fl.dstHost rs[i]! er
        else routes.get? i = none ∧ rs[i]! = ([], []) := by
  set t : Tree := ⟨k⟩
  obtain ⟨hV, hEdgeAll, hModel, _⟩ := verifyFabric_fatTree_sound m k fabric hPol hTopo hVer
  suffices hEx : ∃ (step : FlowDecl → FtLoopState → Except String (ForInStep FtLoopState))
      (post : FtLoopState →
        Except String (Std.HashMap Nat ExpectedFlowRoutes × Std.HashMap Endpoint (Std.HashMap Endpoint Nat))),
      computeFlowRoutes m fabric = (forIn m.flows ({}, {}, {}, ∅, 0) step >>= post) ∧
      (∀ fl r c o b eid, fl.flowId = eid → fl.routed = false →
        step fl (r, c, o, b, eid) = .ok (.yield (r, c, o, b, eid + 1))) ∧
      (∀ fl r c o eid tr key, fl.flowId = eid → fl.routed = true →
        fl.traffic = some tr → ValidTrafficBits tr → specKeyOf fl tr = some key →
        (∃ sSw, fabric.hostAttach.get? fl.srcHost = some sSw) →
        (∃ dSw, fabric.hostAttach.get? fl.dstHost = some dSw) →
        FtCacheInv fabric c →
        ∃ path er c',
          t.route (attachOf fabric fl.srcHost) (attachOf fabric fl.dstHost) (key.hash m.seed) = some path ∧
          step fl (r, c, o, ∅, eid) = .ok (.yield (r.insert eid er, c', o, ∅, eid + 1)) ∧
          FtCacheInv fabric c' ∧
          ExpectedFlowMatches fabric fl.srcHost fl.dstHost
            (RailSpec.links fl.srcHost fl.dstHost path,
             RailSpec.links fl.dstHost fl.srcHost path.reverse) er) ∧
      (∀ out : FtLoopState, out.2.2.2.1 = ∅ → post out = .ok (out.1, out.2.1)) by
    obtain ⟨step, post, hEq, h1, h2, h3⟩ := hEx
    rw [hEq]
    exact ft_bind_forIn_routes_spec t m.seed fabric m.flows step post h1 h2 h3 hAdm hContig
  unfold computeFlowRoutes
  rw [hFlowSets, ft_except_ok_bind]
  refine ⟨_, _, rfl, ?_, ?_, ?_⟩
  · intro fl r c o b eid hId hNR
    subst hId
    refine GuardStep.bound (Q := (· = _)) (a := ()) (by simp [LeanGuard.Shared.require]) ?_
    dsimp -zeta only
    step_value
    exact GuardStep.yes (P := (· = _)) (by rw [hNR]; rfl) rfl
  · intro fl r c o eid tr key hId hR hTr hBits hKey ⟨sSw, hSG⟩ ⟨dSw, hDG⟩ hC
    subst hId
    obtain ⟨hS, hhS, hSId, hSSw⟩ := (hModel.hostAttach_iff fl.srcHost sSw).mp hSG
    obtain ⟨hD, hhD, hDId, hDSw⟩ := (hModel.hostAttach_iff fl.dstHost dSw).mp hDG
    have hAttS : attachOf fabric fl.srcHost = hS.switchId := by
      unfold attachOf; rw [hm_getD_eq, hSG]; exact hSSw.symm
    have hAttD : attachOf fabric fl.dstHost = hD.switchId := by
      unfold attachOf; rw [hm_getD_eq, hDG]; exact hDSw.symm
    have hHashOk : fatTreeFlowHash m.seed fl tr = .ok (key.hash m.seed) :=
      (fatTreeFlowHash_iff m.seed fl tr hBits (key.hash m.seed)).mpr ⟨key, hKey, rfl⟩
    obtain ⟨path, hRoute, hWalk, ⟨fwdHops, fwdLinks, dstLp, hMatF, hMapF, hLpF, hListF⟩,
      ⟨revHops, revLinks, srcLp, hMatR, hMapR, hLpR, hListR⟩⟩ :=
      ft_walk hV hEdgeAll hModel hhS hhD (key.hash m.seed)
    generalize key.hash m.seed = hash at hHashOk hRoute hWalk
    rw [hSId] at hMatF hMapF hMatR hMapR hLpR
    rw [hDId] at hWalk hMatF hMapF hMatR hMapR hLpF
    rw [hSSw] at hWalk
    rw [hDSw] at hWalk
    rw [hAttS, hAttD, hRoute]
    refine ⟨path, ?_⟩
    refine FtLands.elim (er := ⟨fl.srcHost, fl.dstHost, fwdHops, revHops⟩) ?_ rfl
      ⟨rfl, rfl, ⟨fwdLinks, dstLp, hMapF, hLpF, hListF⟩, ⟨revLinks, srcLp, hMapR, hLpR, hListR⟩⟩
    dsimp -zeta only
    repeat step_value
    refine GuardStep.bound (a := ()) (by simp [LeanGuard.Shared.require]) ?_
    dsimp -zeta only
    step_value
    refine GuardStep.no (by rw [hR]; decide) ?_
    rw [hSG, hDG]
    dsimp -zeta only
    refine GuardStep.no (by rw [hPol]; decide) ?_
    step_value
    step_let route hRouteV
    have atRoute : ∀ c1, FtCacheInv fabric c1 → FtLands fabric r o fl.flowId
        ⟨fl.srcHost, fl.dstHost, fwdHops, revHops⟩
        (route (computeReverseDistances fabric.revAdj (.host fl.dstHost)) c1) := by
      intro c1 hC1
      rw [hRouteV]
      dsimp -zeta only
      step_let store hStore
      have atStore : FtLands fabric r o fl.flowId ⟨fl.srcHost, fl.dstHost, fwdHops, revHops⟩
          (store (path, path.reverse) c1 o) := by
        rw [hStore]
        dsimp -zeta only
        refine GuardStep.bound hMatF ?_
        refine GuardStep.bound hMatR ?_
        exact ⟨c1, rfl, hC1⟩
      clear hStore hRouteV
      rw [hPol, hTopo]
      dsimp -zeta only
      rw [hTr]
      dsimp -zeta only
      refine GuardStep.bound hHashOk ?_
      rcases hWalk with ⟨hd, rfl⟩ | ⟨hd, ups, a, h1, h2, h3, rfl⟩ |
        ⟨hd, ups, a, tops, c, b, h1, h2, h3, h4, h5, h6, h7, rfl⟩
      · rw [hd]
        dsimp -zeta only
        step_let back hBack
        refine GuardStep.yes (by decide) ?_
        rw [hBack]
        exact atStore
      · rw [hd]
        dsimp -zeta only
        step_let back hBack
        refine GuardStep.no (by decide) (GuardStep.yes (by decide) ?_)
        refine GuardStep.bound h1 (GuardStep.bound h2 (GuardStep.bound h3 ?_))
        step_value
        refine GuardStep.yes (by simp) ?_
        rw [hBack]
        exact atStore
      · rw [hd]
        dsimp -zeta only
        step_let back hBack
        refine GuardStep.no (by decide) (GuardStep.no (by decide) (GuardStep.yes (by decide) ?_))
        refine GuardStep.bound h1 (GuardStep.bound h2 (GuardStep.bound h3 (GuardStep.bound h4
          (GuardStep.bound h5 ?_))))
        step_let one hOne
        refine GuardStep.yes (by simp) ?_
        rw [hOne]
        dsimp -zeta only
        refine GuardStep.bound h6 (GuardStep.bound h7 ?_)
        step_value
        refine GuardStep.yes (by simp) ?_
        rw [hBack]
        exact atStore
    clear hRouteV
    cases hG : c.get? (.host fl.dstHost) with
    | some dm => cases hC _ _ hG; exact atRoute c hC
    | none => exact atRoute _ (ft_cache_insert hC _)
  · rintro ⟨rO, cO, oO, bO, eO⟩ hB
    dsimp only at hB
    subst hB
    have hEmp : (∅ : Std.HashMap Nat (List (FlowDecl × Nat))).isEmpty = true := rfl
    have hToList : (∅ : Std.HashMap Nat (List (FlowDecl × Nat))).toList = [] := by
      simp [EmptyCollection.emptyCollection]
    simp [hEmp, Std.HashMap.forIn_eq_forIn_toList, hToList, pure, Except.pure]
    rfl

/-! ## 5. Recorded remainder witness (C3 LOW: unrouted off-edge host) -/

/-- Minimal `k = 2` FatTree manifest with an unrouted host attached to aggregation switch `2`
(`t.leaves = 2`). -/
def offEdgeUnroutedManifest : Manifest :=
  { policy := .fatTreeEcmp
    seed := 0
    topology := .fatTree 2
    hosts := [⟨0, 0, 2, 2⟩]
    links :=
      [ ⟨0, .host 0, .switch 2, 0, 3⟩, ⟨1, .switch 2, .host 0, 1, 4⟩,
        ⟨2, .switch 0, .switch 2, 2, 5⟩, ⟨3, .switch 2, .switch 0, 3, 6⟩,
        ⟨4, .switch 1, .switch 3, 4, 7⟩, ⟨5, .switch 3, .switch 1, 5, 8⟩,
        ⟨6, .switch 2, .switch 4, 6, 9⟩, ⟨7, .switch 4, .switch 2, 7, 10⟩,
        ⟨8, .switch 3, .switch 4, 8, 11⟩, ⟨9, .switch 4, .switch 3, 9, 12⟩ ]
    emptyRandomSets := 0
    flows := [] }

/-- Exact recorded remainder: `FatTreeSpec.Tree.routesFrom` accepts an empty flow list (or any flow
list that never routes through the off-edge host), while LeanGuard's `verifyFabric` eagerly rejects
every FatTree manifest declaring a host on a non-edge switch (`switchId ≥ t.leaves`). -/
theorem offEdge_unrouted_remainder :
    (⟨2⟩ : Tree).routesFrom (fun _ => 2) 0 [] = .ok [] ∧
    (verifyFabric offEdgeUnroutedManifest).isOk = false := by
  refine ⟨rfl, ?_⟩
  cases hV : verifyFabric offEdgeUnroutedManifest with
  | error _ => rfl
  | ok fabric =>
    obtain ⟨_, hEdge, _, _⟩ := verifyFabric_fatTree_sound offEdgeUnroutedManifest 2 fabric rfl rfl hV
    have hLt := hEdge ⟨0, 0, 2, 2⟩ (by simp [offEdgeUnroutedManifest])
    simp [Tree.leaves, Tree.width] at hLt

end FatTreeGuard
