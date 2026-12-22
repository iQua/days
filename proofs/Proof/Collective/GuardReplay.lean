import Proof.Collective.Guard
import Proof.Recursive.GuardReplay

/-!
# The collective log checker replays the spec's stages

`LeanGuard/Days/CollectiveEventLog.lean` checks each logged release of a collective stage. For the
standard algorithms (rings in rank order, uniform all-to-all, send/recv) `partition_iff` states
that `checkPartition` accepts a row exactly when its offset and size are those of the spec's stage
at the row's position, its predecessors have the shape and bytes that the stage waits for, and its
event phase fits its cause. `stage_mem` places that stage in `CollectiveSpec.stages`.

Outside this statement: explicit channels, whose sizes `checkCoverage` derives from the logged
channel count and whose order `checkChannelRings` reads off the log, and seeded pairs, whose bytes
come from the reconstructed matrix (`SeededGuard.bytes_eq`). `CollectiveGuard.ring_stage` covers
explicit channels in the declaration reader.
-/

namespace CollectiveGuard

open CollectiveSpec CollectiveProof LeanGuard.Days.CollectiveEventLog
open private checkPartition checkCarrier from LeanGuard.Days.CollectiveEventLog
open private RecursiveGuard.require_then RecursiveGuard.replayRow_iff RecursiveGuard.exists_ok
  from Proof.Recursive.GuardReplay

private theorem require_ok {n : Nat} {b : Bool} {msg : String} :
    LeanGuard.Shared.require n b msg = .ok () ↔ b = true := by
  cases b
  · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

private theorem empty_iff {xs : List Nat} {n : Nat} :
    (xs.isEmpty = decide (n = 0)) ↔ (xs = [] ↔ n = 0) := by
  cases xs <;> by_cases h : n = 0 <;> simp [h]

/-- A log row's collective: one ring in rank order, a uniform all-to-all or a send/recv. -/
structure Standard (row : Row) (a : Algorithm) (ch : Chunk) : Prop where
  algorithm : a.standard = true
  sends : row.channelPolicy = some (match a with
    | .allToAll => .allPairs | .sendRecv => .pair | _ => .ringNext)
  chunk : row.chunkPolicy = some (policy ch)
  divides : match a with
    | .allToAll => ch = .uniformFloor
    | .sendRecv => ch = .equalRemainderLast
    | _ => ch ≠ .seeded
  channel : row.channel = 0

/-- `policiesAgree` admits exactly these rows, explicit channels and seeded pairs. -/
theorem policy_iff (row : Row) {a : Algorithm} (ha : a.standard = true) :
    policiesAgree row (named a) = true ↔
      (∃ ch, Standard row a ch) ∨
      (a.phases ≠ [] ∧ row.channelPolicy = some .channels ∧ row.chunkPolicy = some .uniformFloor) ∨
      (a = .allToAll ∧ row.channelPolicy = some .allPairs ∧ row.channel = 0 ∧
        row.chunkPolicy = some .seeded) := by
  constructor
  · intro h
    cases hs : row.channelPolicy with
    | none => cases hc : row.chunkPolicy <;> simp [policiesAgree, hs, hc] at h
    | some sends =>
      cases hc : row.chunkPolicy with
      | none => simp [policiesAgree, hs, hc] at h
      | some c =>
        cases a <;> cases ha <;> cases sends <;> cases c <;>
          simp [policiesAgree, hs, hc, named] at h <;>
          first
            | exact Or.inl ⟨.equalRemainderLast, rfl, hs, hc, by simp, h⟩
            | exact Or.inl ⟨.uniformFloor, rfl, hs, hc, by simp, h⟩
            | exact Or.inr (Or.inl ⟨by simp [Algorithm.phases], rfl, rfl⟩)
            | exact Or.inr (Or.inr ⟨rfl, rfl, h, rfl⟩)
  · rintro (⟨ch, h⟩ | ⟨h, hs, hc⟩ | ⟨rfl, hs, h0, hc⟩)
    · obtain ⟨_, hs, hc, hd, h0⟩ := h
      cases a <;> cases ha <;> cases ch <;>
        simp_all [policiesAgree, named, policy]
    · cases a <;> cases ha <;> simp_all [policiesAgree, named, Algorithm.phases]
    · simp [policiesAgree, named, hs, hc, h0]

/-- The declared collective of a row. -/
def declared (row : Row) (a : Algorithm) (ch : Chunk) : Collective :=
  { algorithm := a
    n := row.groupSize
    total := row.declaredTotalBytes
    chunk := ch
    channels := []
    pairs := if a = .allToAll then uniformPairs row.declaredTotalBytes row.groupSize else [] }

/-- The spec's stage at phase `ph`, rank `r` and step `s`. -/
def stageAt (C : Collective) (ph : Phase) (r s : Nat) : Stage :=
  match C.algorithm with
  | .allToAll => ⟨⟨.allToAll, 0, r, s⟩, (r + s) % C.n, 0, C.total / C.n, .entry⟩
  | .sendRecv => ⟨⟨.sendRecv, 0, 0, 1⟩, 1, 0, C.total, .entry⟩
  | _ => ringStage C (C.algorithm.phases.idxOf ph) 0 r s

/-- A position of a standard collective among `n` ranks. -/
def Legal (a : Algorithm) (n : Nat) (ph : Phase) (r s : Nat) : Prop :=
  match a with
  | .allToAll => ph = .allToAll ∧ r < n ∧ 1 ≤ s ∧ s < n
  | .sendRecv => ph = .sendRecv ∧ n = 2 ∧ r = 0 ∧ s = 1
  | _ => ph ∈ a.phases ∧ r < n ∧ 1 ≤ s ∧ s < n

theorem legal_iff {a : Algorithm} (ha : a.standard = true) (ph : Phase) (n r s : Nat) :
    LeanGuard.Days.Collective.legalPosition (named a) (phased ph) n r s = true ↔
      Legal a n ph r s := by
  cases a <;> cases ha <;> cases ph <;>
    simp [LeanGuard.Days.Collective.legalPosition, named, phased, Legal, Algorithm.phases,
      LeanGuard.Days.Collective.Algorithm.isRecursive] <;> omega

private theorem phase_index {a : Algorithm} {ph : Phase} (h : ph ∈ a.phases) :
    a.phases.idxOf ph < a.phases.length ∧ a.phases.getD (a.phases.idxOf ph) .allGather = ph := by
  have hi := List.idxOf_lt_length_iff.mpr h
  exact ⟨hi, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    List.getElem_idxOf hi]⟩

/-- The stage at a legal position is one of the collective's stages. -/
theorem stage_mem (row : Row) {a : Algorithm} {ch : Chunk} {ph : Phase} (ha : a.standard = true)
    (hl : Legal a row.groupSize ph row.rank row.step) (hS : row.groupSize ≤ row.declaredTotalBytes) :
    stageAt (declared row a ch) ph row.rank row.step ∈ stages (declared row a ch) := by
  have go : ∀ (hn : 2 ≤ row.groupSize), stages (declared row a ch) =
      (match a with
        | .allToAll => pairStages (declared row a ch)
        | .sendRecv => [⟨⟨.sendRecv, 0, 0, 1⟩, 1, 0, row.declaredTotalBytes, .entry⟩]
        | _ => ringStages (declared row a ch)) := by
    intro hn
    rw [stages, ite_eq_right (by simp only [declared]; omega)]
    cases a <;> cases ha <;> rfl
  cases a <;> cases ha
  case allToAll =>
    obtain ⟨_, hr, h1, hs⟩ := hl
    rw [go (by omega)]
    simp only [pairStages, stageAt, declared, List.mem_flatMap, List.mem_map, List.mem_range,
      SeededSpec.sends, List.mem_filterMap, List.mem_range'_1, ↓reduceIte]
    refine ⟨row.rank, hr, (row.rank, row.step, (row.rank + row.step) % row.groupSize,
      row.declaredTotalBytes / row.groupSize), ⟨row.step, by omega, ?_⟩, rfl⟩
    have ht : (row.rank + row.step) % row.groupSize < row.groupSize := Nat.mod_lt _ (by omega)
    have hlt : row.rank * row.groupSize + (row.rank + row.step) % row.groupSize <
        row.groupSize * row.groupSize := by
      calc _ < row.rank * row.groupSize + row.groupSize := by omega
        _ = (row.rank + 1) * row.groupSize := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ hr
    have hne : row.rank ≠ (row.rank + row.step) % row.groupSize := by
      by_cases h : row.rank + row.step < row.groupSize
      · rw [Nat.mod_eq_of_lt h]; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hpos : 0 < row.declaredTotalBytes / row.groupSize := Nat.div_pos hS (by omega)
    have hval : (uniformPairs row.declaredTotalBytes row.groupSize)[row.rank * row.groupSize +
        (row.rank + row.step) % row.groupSize]! = row.declaredTotalBytes / row.groupSize := by
      rw [List.getElem!_eq_getElem?_getD, uniformPairs, List.getElem?_map, List.getElem?_range hlt]
      have hd : (row.rank * row.groupSize + (row.rank + row.step) % row.groupSize) /
          row.groupSize = row.rank := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, Nat.add_zero]
      have hm : (row.rank * row.groupSize + (row.rank + row.step) % row.groupSize) %
          row.groupSize = (row.rank + row.step) % row.groupSize := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_mod]
      simp only [Option.map_some, Option.getD_some, hd, hm, ite_eq_right hne]
    simp only [hval, ite_eq_right (Nat.ne_of_gt hpos)]
  case sendRecv =>
    obtain ⟨_, hn, hr, hs⟩ := hl
    rw [go (by omega)]
    exact List.mem_singleton.mpr rfl
  all_goals
    obtain ⟨hp, hr, h1, hs⟩ := hl
    rw [go (by omega)]
    obtain ⟨hi, _⟩ := phase_index hp
    simp only [ringStages, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_range'_1]
    exact ⟨_, hi, 0, Nat.one_pos, row.rank, hr, row.step, by simp only [declared]; omega, rfl⟩

/-- What a row records about the stage's predecessors. The log holds releases only, so a stage
that waits for the groups its collective follows must name at least one gate. -/
def Follows (row : Row) (a : Algorithm) : CollectiveSpec.Waits → Prop
  | .entry =>
    (row.localPredecessors ≠ [] ∨
      ((a.phases ≠ [] ∨ a = .allToAll) ∧ row.inboundPredecessors ≠ [])) ∧
    (row.inboundPredecessors = [] ↔ row.inboundPredecessorBytes = 0)
  | .previous _ _ bytes =>
    row.inboundPredecessorBytes = bytes ∧ row.localPredecessors.length = 1 ∧
      row.inboundPredecessors.length = 1
  | .receipt _ _ => False

/-- The row matches the spec's stage at its position. -/
def Matches (row : Row) (a : Algorithm) (ch : Chunk) (ph : Phase) : Prop :=
  let stage := stageAt (declared row a ch) ph row.rank row.step
  row.chunkOffsetBytes = stage.offset ∧ row.chunkBytes = stage.bytes ∧ Follows row a stage.waits

/-- An ACK or an arrival is a phase-0 event; a timer is a phase-1 event. -/
def EventPhase (row : Row) : Prop :=
  row.key.phase = if row.cause = .localCompletion && row.timerCause then 1 else 0

private theorem ring_waits {row : Row} {a : Algorithm} {ch : Chunk} {ph : Phase}
    (hp : ph ∈ a.phases) (h1 : 1 ≤ row.step) (hs : row.step < row.groupSize) :
    let stage := ringStage (declared row a ch) (a.phases.idxOf ph) 0 row.rank row.step
    (LeanGuard.Days.Collective.rootPosition (named a) (phased ph) row.step = true ∧
      stage.waits = .entry) ∨
    (LeanGuard.Days.Collective.rootPosition (named a) (phased ph) row.step = false ∧
      ∃ own inbound, stage.waits = .previous own inbound stage.bytes) := by
  intro stage
  by_cases hs1 : row.step = 1
  · by_cases hi : a.phases.idxOf ph = 0
    · refine Or.inl ⟨?_, ?_⟩
      · cases a <;> cases ph <;>
          simp_all [Algorithm.phases, named, phased, LeanGuard.Days.Collective.rootPosition,
            LeanGuard.Days.Collective.Algorithm.firstPhase, List.idxOf, List.findIdx,
            List.findIdx.go]
      · simp only [stage, hi, hs1]; exact ringStage_entry _ _ _
    · refine Or.inr ⟨?_, ?_⟩
      · cases a <;> cases ph <;>
          simp_all [Algorithm.phases, named, phased, LeanGuard.Days.Collective.rootPosition,
            LeanGuard.Days.Collective.Algorithm.firstPhase, List.idxOf, List.findIdx,
            List.findIdx.go]
      · have hB : a = .allReduce ∧ ph = .allGather := by
          cases a <;> cases ph <;>
            simp_all [Algorithm.phases, List.idxOf, List.findIdx, List.findIdx.go]
        obtain ⟨rfl, rfl⟩ := hB
        refine ⟨⟨.reduceScatter, 0, row.rank, row.groupSize - 1⟩, ⟨.reduceScatter, 0,
          prev (List.range row.groupSize) row.groupSize row.rank, row.groupSize - 1⟩, ?_⟩
        simp only [stage, hs1]
        exact ringStage_boundary (declared row .allReduce ch) 0 row.rank rfl (by
          simp only [declared]; omega)
  · refine Or.inr ⟨?_, _, _, ringStage_later _ _ _ _ _ (by omega)⟩
    cases a <;> cases ph <;>
      simp_all [Algorithm.phases, named, LeanGuard.Days.Collective.rootPosition]

/-- On one ring in rank order the spec's stage carries the checker's owner's block. -/
private theorem ring_fields {row : Row} {a : Algorithm} {ch : Chunk} {ph : Phase}
    (hp : ph ∈ a.phases) (hr : row.rank < row.groupSize) (h1 : 1 ≤ row.step)
    (hs : row.step < row.groupSize) :
    let stage := ringStage (declared row a ch) (a.phases.idxOf ph) 0 row.rank row.step
    let owner := LeanGuard.Days.Collective.stageOwner (named a) (phased ph) row.groupSize row.rank
      row.step
    (stage.offset, stage.bytes) = match ch with
      | .uniformFloor => (owner * (row.declaredTotalBytes / row.groupSize / 1),
          row.declaredTotalBytes / row.groupSize / 1)
      | _ => LeanGuard.Days.Collective.chunkBounds row.declaredTotalBytes row.groupSize owner := by
  intro stage o
  have hO : o = owner (List.range row.groupSize) row.groupSize a ph row.rank row.step :=
    stage_owner hp hr h1 hs
  have hph := (phase_index hp).2
  have : (stage.offset, stage.bytes) = slice (declared row a ch) 0 o := by
    rw [hO]
    simp only [stage, ringStage, declared, Collective.rings, ↓reduceIte, List.getD_cons_zero, hph]
  rw [this]
  cases ch <;> simp [slice, declared, Collective.c, Collective.rings, uniform, chunk_bounds]

/-- A standard row passes `checkPartition` exactly when it matches the spec's stage at its
position, names no seeded matrix and has the event phase of its cause. -/
theorem partition_iff (row : Row) {a : Algorithm} {ch : Chunk} {ph : Phase}
    (hStd : Standard row a ch) (hAlg : row.algorithm = some (named a))
    (hPhase : row.collectivePhase = some (phased ph))
    (hl : Legal a row.groupSize ph row.rank row.step) :
    checkPartition row (named a) (phased ph) = .ok () ↔
      row.seededMatrix = none ∧ Matches row a ch ph ∧ EventPhase row := by
  obtain ⟨ha, hSends, hChunk, hDiv, _⟩ := hStd
  have hNotSeeded : ch ≠ .seeded := by cases a <;> cases ha <;> simp_all
  have hIsSeeded : (row.chunkPolicy = some LeanGuard.Days.Collective.ChunkPolicy.seeded) = False := by
    rw [hChunk]; cases ch <;> simp_all [policy]
  have hRoot : isRoot row =
      LeanGuard.Days.Collective.rootPosition (named a) (phased ph) row.step := by
    rw [isRoot, hAlg, hPhase]
  unfold checkPartition
  rw [RecursiveGuard.require_then]
  cases hM : row.seededMatrix with
  | some _ => simp [hIsSeeded]
  | none =>
    simp only [hIsSeeded, Option.isSome_none, Bool.false_eq_true, decide_eq_true_eq, true_and]
    cases a <;> cases ha
    case none.allToAll.refl =>
      cases hDiv
      simp only [named, LeanGuard.Days.Collective.Algorithm.isRing, hSends, hChunk, policy,
        LeanGuard.Days.Collective.uniformFloorBytes, Matches, stageAt, declared, Follows, hRoot,
        LeanGuard.Days.Collective.rootPosition, LeanGuard.Days.Collective.Algorithm.isExchange,
        LeanGuard.Days.Collective.Algorithm.isRecursive, EventPhase]
      simp [RecursiveGuard.require_then, require_ok, empty_iff, Algorithm.phases, and_assoc]
      grind
    case none.sendRecv.refl =>
      cases hDiv
      simp only [named, LeanGuard.Days.Collective.Algorithm.isRing, hSends, hChunk, policy,
        Matches, stageAt, declared, Follows, hRoot,
        LeanGuard.Days.Collective.rootPosition, LeanGuard.Days.Collective.Algorithm.isExchange,
        LeanGuard.Days.Collective.Algorithm.isRecursive, EventPhase]
      simp [RecursiveGuard.require_then, require_ok, empty_iff, Algorithm.phases, and_assoc]
    all_goals
      obtain ⟨hp, hr, h1, hs⟩ := hl
      have hF := ring_fields (ch := ch) hp hr h1 hs
      have hW := ring_waits (ch := ch) hp h1 hs
      simp only [Matches, stageAt, declared] at hF hW ⊢
      generalize ringStage _ _ _ _ _ = stage at hF hW ⊢
      cases ch <;> try exact absurd rfl hNotSeeded
      all_goals
        have h1 := congrArg Prod.fst hF
        have h2 := congrArg Prod.snd hF
        dsimp only at h1 h2
        rw [h1, h2]
        rcases hW with ⟨hR, hw⟩ | ⟨hR, own, inbound, hw⟩ <;>
          rw [hw] <;>
          simp only [named] at h2 hR ⊢ <;>
          simp only [LeanGuard.Days.Collective.Algorithm.isRing, hSends, hChunk, policy,
            LeanGuard.Days.Collective.uniformFloorBytes, Follows, hRoot, named, hR,
            LeanGuard.Days.Collective.Algorithm.isExchange,
            LeanGuard.Days.Collective.Algorithm.isRecursive, EventPhase, ← h2] <;>
          simp [RecursiveGuard.require_then, require_ok, empty_iff, Algorithm.phases, and_assoc] <;>
          grind

/-- `Row`s that carry a standard stage. -/
def Carries (row : Row) (a : Algorithm) (ph : Phase) : Prop :=
  row.stageKind.isTransport = true ∧ row.algorithm = some (named a) ∧
    row.collectivePhase = some (phased ph)

/-- Every standard transport row that the checker accepts is legal and matches its spec stage. -/
theorem transport_matches (row : Row) {a : Algorithm} {ch : Chunk} {ph : Phase}
    (hStd : Standard row a ch) (hAlg : row.algorithm = some (named a))
    (hPhase : row.collectivePhase = some (phased ph)) :
    checkTransportRow row (named a) (phased ph) = .ok () ↔
      Legal a row.groupSize ph row.rank row.step ∧ row.seededMatrix = none ∧
        Matches row a ch ph ∧ EventPhase row ∧
        checkTransportFields row (named a) (phased ph) = .ok () := by
  have hShape : (named a).isRecursive = false ∧ (named a == .hierarchicalAllReduce) = false ∧
      (named a == .broadcast) = false ∧ (named a == .nvlsAllReduce) = false := by
    have := hStd.algorithm
    cases a <;> cases this <;> exact ⟨rfl, rfl, rfl, rfl⟩
  rw [checkTransportRow]
  simp only [hShape.1, hShape.2.1, hShape.2.2.1, hShape.2.2.2, Bool.false_eq_true, ↓reduceIte]
  rw [RecursiveGuard.require_then, legal_iff hStd.algorithm]
  refine and_congr_right fun hl => ⟨fun h => ?_, fun h => h.2.2.2⟩
  have hPart : checkPartition row (named a) (phased ph) = .ok () := by
    unfold checkTransportFields at h
    rw [RecursiveGuard.exists_ok] at h
    obtain ⟨_, _, h⟩ := h
    rw [RecursiveGuard.require_then, RecursiveGuard.exists_ok] at h
    obtain ⟨_, _, h, _⟩ := h
    exact h
  obtain ⟨h1, h2, h3⟩ := (partition_iff row hStd hAlg hPhase hl).mp hPart
  exact ⟨h1, h2, h3, h⟩

/-- An accepted row that carries a standard stage. -/
theorem event_matches {row : Row} {a : Algorithm} {ch : Chunk} {ph : Phase}
    (hStd : Standard row a ch) (c : Carries row a ph) (h : checkRow row = .ok ()) :
    Legal a row.groupSize ph row.rank row.step ∧ Matches row a ch ph := by
  obtain ⟨ht, ha, hp⟩ := c
  have hRow : checkTransportRow row (named a) (phased ph) = .ok () := by
    rw [checkRow, RecursiveGuard.require_then, RecursiveGuard.require_then] at h
    obtain ⟨_, _, h⟩ := h
    cases kind : row.stageKind <;> simp only [kind, LeanGuard.Days.Collective.StageKind.isTransport] at ht h <;>
      first
        | exact absurd ht (by decide)
        | (rw [ha, hp] at h
           dsimp only at h
           split at h <;> exact (RecursiveGuard.require_then.mp h).2)
  obtain ⟨hl, _, hm, _⟩ := (transport_matches row hStd ha hp).mp hRow
  exact ⟨hl, hm⟩

/-- On every trace the log checker accepts, each release of a standard collective's stage is the
spec's stage at its position. -/
theorem replay_matches {rows : List Row} (h : checkRows rows = .ok ()) :
    ∃ rs, canonicalize rows = .ok rs ∧ ∀ row ∈ rs, ∀ a ch ph, Standard row a ch →
      Carries row a ph → Legal a row.groupSize ph row.rank row.step ∧ Matches row a ch ph := by
  obtain ⟨_, rs, hC, _, _, hAll, _⟩ := (RecursiveGuard.replay_iff rows).mp h
  exact ⟨rs, hC, fun row hr a ch ph hStd c =>
    event_matches hStd c ((RecursiveGuard.replayRow_iff row).mpr (hAll row hr))⟩

/-! ## Predecessors and targets -/

theorem target {row : Row} {a : Algorithm} {ch : Chunk} {ph : Phase} (hStd : Standard row a ch)
    (hAlg : row.algorithm = some (named a)) (hl : Legal a row.groupSize ph row.rank row.step) :
    targetRank row = some (stageAt (declared row a ch) ph row.rank row.step).target := by
  obtain ⟨ha, hSends, _, _, _⟩ := hStd
  cases a <;> cases ha <;> simp only [targetRank, hAlg, named, hSends, stageAt, declared]
  all_goals
    obtain ⟨_, hr, _⟩ := hl
    simp only [ringStage, Collective.rings, ↓reduceIte, List.getD_cons_zero, next,
      range_rankAt, range_posOf hr]

def place (p : CollectiveSpec.Position) : LeanGuard.Days.CollectiveEventLog.Position :=
  ⟨phased p.phase, p.channel, p.rank, p.step⟩

/-- The two stages the checker looks up for a later ring step are the spec's predecessors. -/
theorem predecessors {row : Row} {a : Algorithm} {ch : Chunk} {ph : Phase} {own inbound : CollectiveSpec.Position}
    {bytes : Nat} (hp : ph ∈ a.phases) (hNext : row.channelPolicy = some .ringNext)
    (h0 : row.channel = 0) (hr : row.rank < row.groupSize) (h1 : 1 ≤ row.step)
    (hs : row.step < row.groupSize)
    (hW : (stageAt (declared row a ch) ph row.rank row.step).waits = .previous own inbound bytes) :
    localPredecessorPosition row (phased ph) = place own ∧
      inboundPredecessorPosition row (phased ph) = place inbound := by
  have hring : stageAt (declared row a ch) ph row.rank row.step =
      ringStage (declared row a ch) (a.phases.idxOf ph) 0 row.rank row.step := by
    cases a <;> first | rfl | cases hp
  have hprev : (if row.rank = 0 then row.groupSize - 1 else row.rank - 1) =
      prev (List.range row.groupSize) row.groupSize row.rank := by
    rw [prev, range_rankAt, range_posOf hr]
    split
    · rename_i h; rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    · rw [show row.rank + (row.groupSize - 1) = row.rank - 1 + row.groupSize by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hph := (phase_index hp).2
  rw [hring] at hW
  by_cases hs1 : row.step > 1
  · rw [ringStage_later _ _ _ _ _ hs1] at hW
    cases hW
    have hrings : (declared row a ch).rings.getD 0 [] = List.range row.groupSize := rfl
    simp only [localPredecessorPosition, inboundPredecessorPosition, predecessorPhaseStep, hs1,
      ↓reduceIte, hNext, place, phaseAt, hrings, h0]
    rw [show (declared row a ch).algorithm = a from rfl, hph]
    refine ⟨rfl, ?_⟩
    change LeanGuard.Days.CollectiveEventLog.Position.mk _ _
      (if row.rank = 0 then row.groupSize - 1 else row.rank - 1) _ = _
    rw [hprev]
    rfl
  · have hs' : row.step = 1 := by omega
    rw [hs'] at hW
    cases a <;> simp [Algorithm.phases] at hp <;> cases ph <;> simp_all [Algorithm.phases]
    all_goals first
      | (rw [ringStage_entry _ _ _] at hW; cases hW)
      | (rw [ringStage_boundary _ _ _ rfl (by simp only [declared]; omega)] at hW
         cases hW
         simp only [localPredecessorPosition, inboundPredecessorPosition, predecessorPhaseStep, hs',
           hNext, place, h0]
         refine ⟨rfl, ?_⟩
         change LeanGuard.Days.CollectiveEventLog.Position.mk _ _
           (if row.rank = 0 then row.groupSize - 1 else row.rank - 1) _ = _
         rw [hprev]
         rfl)

end CollectiveGuard
