import Proof.Spray.Spec
import LeanGuard.Days.Spray.Semantics
import LeanGuard.Days.SprayEventLog

/-!
# LeanGuard bridge for per-packet spraying (R26, decision 1110)

Proves that LeanGuard's executable per-packet spraying replay
(`LeanGuard.Days.Spray`, used by `days_mechanisms_check spray`) computes
exactly the independently committed Tier-1 specification `SpraySpec` on every
config validation, hash fold, affine permutation, ECMP hop hash, oblivious
selection, marked-feedback penalty, and feedback-aware selection step.
-/

namespace SprayProof.Guard

open SpraySpec

def modeToGuard : SpraySpec.SprayMode → LeanGuard.Days.Spray.SprayMode
  | .random => .random
  | .permute => .permute
  | .ecmp => .ecmp
  | .feedback => .feedback

def cfgToGuard (c : SpraySpec.Config) : LeanGuard.Days.Spray.Config :=
  ⟨modeToGuard c.mode, c.entropyCount, c.holdNs, c.saturatedPct⟩

def fabricToGuard : SpraySpec.Fabric → LeanGuard.Days.Spray.Fabric
  | .fatTree t => .fatTree t.k
  | .rail asws psws => .rail asws psws

def fbToGuard (s : SpraySpec.FeedbackState) : LeanGuard.Days.Spray.FeedbackState :=
  ⟨s.sendOrdinal, s.cursor, s.blockedUntil⟩

theorem mix_agrees (x : Nat) :
    LeanGuard.Days.SplitMix.mix x = SeededSpec.mix x := by
  unfold LeanGuard.Days.SplitMix.mix LeanGuard.Days.SplitMix.finish LeanGuard.Days.SplitMix.wrap
    LeanGuard.Days.SplitMix.golden LeanGuard.Days.SplitMix.modulus
    SeededSpec.mix SeededSpec.output SeededSpec.finalize SeededSpec.gamma SeededSpec.word
  rw [Nat.one_mul]

theorem hashWords_agrees (seed tag : Nat) (words : List Nat) :
    LeanGuard.Days.Spray.hashWords seed tag words = SpraySpec.hashWords seed tag words := by
  simp only [LeanGuard.Days.Spray.hashWords, SpraySpec.hashWords,
    show LeanGuard.Days.Spray.word = SeededSpec.word from rfl, mix_agrees]

theorem flowKey_agrees (seed semanticSeed direction srcHost dstHost : Nat) :
    LeanGuard.Days.Spray.flowKey seed semanticSeed direction srcHost dstHost =
      SpraySpec.flowKey seed semanticSeed direction srcHost dstHost :=
  hashWords_agrees seed SpraySpec.tagFlowKey [semanticSeed, direction, srcHost, dstHost]

theorem epochParams_agrees (seed key d epoch : Nat) :
    LeanGuard.Days.Spray.epochParams seed key d epoch =
      SpraySpec.epochParams seed key d epoch := by
  unfold LeanGuard.Days.Spray.epochParams SpraySpec.epochParams
  have h1 : LeanGuard.Days.Spray.tagOffset = SpraySpec.tagOffset := rfl
  have h2 : LeanGuard.Days.Spray.tagStride = SpraySpec.tagStride := rfl
  simp only [h1, h2, hashWords_agrees]

theorem epochStride_agrees (d : Nat) (desc : Bool) :
    LeanGuard.Days.Spray.epochStride d desc = SpraySpec.epochStride d desc := rfl

theorem permuteInEpoch_agrees (d b : Nat) (desc : Bool) (i : Nat) :
    LeanGuard.Days.Spray.permuteInEpoch d b desc i = SpraySpec.permuteInEpoch d b desc i := rfl

theorem permute_agrees (seed key d j : Nat) :
    LeanGuard.Days.Spray.permute seed key d j = SpraySpec.permute seed key d j := by
  unfold LeanGuard.Days.Spray.permute SpraySpec.permute
  simp only [epochParams_agrees, permuteInEpoch_agrees]

theorem validConfig_iff (c : SpraySpec.Config) :
    LeanGuard.Days.Spray.validConfig (cfgToGuard c) = true ↔ c.valid := by
  cases hm : c.mode <;>
    simp [LeanGuard.Days.Spray.validConfig, cfgToGuard, modeToGuard,
      SpraySpec.Config.valid, hm, LeanGuard.Days.Spray.maxEntropyCount,
      SpraySpec.maxEntropyCount, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem fabricValid_iff (f : SpraySpec.Fabric) :
    (fabricToGuard f).validBool = true ↔ f.valid := by
  cases f <;>
    simp [LeanGuard.Days.Spray.Fabric.validBool, fabricToGuard, SpraySpec.Fabric.valid,
      Bool.and_eq_true, decide_eq_true_eq]

theorem candidateCount_agrees (f : SpraySpec.Fabric) (srcSw dstSw : Nat) :
    (fabricToGuard f).candidateCount srcSw dstSw = f.candidateCount srcSw dstSw := by
  cases f with
  | fatTree t =>
    unfold LeanGuard.Days.Spray.Fabric.candidateCount SpraySpec.Fabric.candidateCount fabricToGuard
    simp only [FatTreeSpec.Tree.leaves, FatTreeSpec.Tree.width, FatTreeSpec.Tree.pod,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    by_cases h1 : srcSw < t.k * (t.k / 2) ∧ dstSw < t.k * (t.k / 2)
    · by_cases h2 : srcSw = dstSw
      · simp [h1, h2]
      · by_cases h3 : srcSw / (t.k / 2) = dstSw / (t.k / 2) <;> simp [h1, h2, h3]
    · simp [h1]
  | rail asws psws =>
    unfold LeanGuard.Days.Spray.Fabric.candidateCount SpraySpec.Fabric.candidateCount fabricToGuard
    simp [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]

theorem switchPath_agrees (f : SpraySpec.Fabric) (srcSw dstSw rank : Nat) :
    (fabricToGuard f).switchPath srcSw dstSw rank = f.switchPath srcSw dstSw rank := by
  cases f with
  | fatTree t =>
    unfold LeanGuard.Days.Spray.Fabric.switchPath SpraySpec.Fabric.switchPath fabricToGuard
    simp only [FatTreeSpec.Tree.leaves, FatTreeSpec.Tree.width, FatTreeSpec.Tree.pod,
      FatTreeSpec.Tree.agg, FatTreeSpec.Tree.core, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    by_cases h1 : srcSw < t.k * (t.k / 2) ∧ dstSw < t.k * (t.k / 2)
    · by_cases h2 : srcSw = dstSw
      · by_cases hr : rank = 0 <;> simp [h1, h2, hr]
      · by_cases h3 : srcSw / (t.k / 2) = dstSw / (t.k / 2)
        · by_cases hr : rank < t.k / 2 <;> simp [h1, h2, h3, hr]
        · by_cases hr : rank < t.k / 2 * (t.k / 2) <;> simp [h1, h2, h3, hr]
    · simp [h1]
  | rail asws psws =>
    unfold LeanGuard.Days.Spray.Fabric.switchPath SpraySpec.Fabric.switchPath fabricToGuard
    simp [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]

theorem ecmpRank_agrees (f : SpraySpec.Fabric) (seed key srcSw dstSw ev : Nat) :
    (fabricToGuard f).ecmpRank seed key srcSw dstSw ev =
      f.ecmpRank seed key srcSw dstSw ev := by
  cases f with
  | fatTree t =>
    unfold LeanGuard.Days.Spray.Fabric.ecmpRank SpraySpec.Fabric.ecmpRank fabricToGuard
    have htag : LeanGuard.Days.Spray.tagHop = SpraySpec.tagHop := rfl
    simp [htag, hashWords_agrees, FatTreeSpec.Tree.leaves, FatTreeSpec.Tree.width,
      FatTreeSpec.Tree.pod, FatTreeSpec.Tree.agg, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  | rail asws psws =>
    unfold LeanGuard.Days.Spray.Fabric.ecmpRank SpraySpec.Fabric.ecmpRank fabricToGuard
    have htag : LeanGuard.Days.Spray.tagHop = SpraySpec.tagHop := rfl
    simp [htag, hashWords_agrees, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]

theorem choiceToRank_agrees (f : SpraySpec.Fabric) (mode : SpraySpec.SprayMode)
    (seed key srcSw dstSw choice : Nat) :
    (fabricToGuard f).choiceToRank (modeToGuard mode) seed key srcSw dstSw choice =
      f.choiceToRank mode seed key srcSw dstSw choice := by
  cases mode <;>
    simp [LeanGuard.Days.Spray.Fabric.choiceToRank, SpraySpec.Fabric.choiceToRank,
      modeToGuard, candidateCount_agrees, ecmpRank_agrees]

theorem feedbackSwitchPath_agrees (f : SpraySpec.Fabric) (mode : SpraySpec.SprayMode)
    (seed key srcSw dstSw choice : Nat) :
    (fabricToGuard f).feedbackSwitchPath (modeToGuard mode) seed key srcSw dstSw choice =
      f.feedbackSwitchPath mode seed key srcSw dstSw choice := by
  unfold LeanGuard.Days.Spray.Fabric.feedbackSwitchPath SpraySpec.Fabric.feedbackSwitchPath
  rw [choiceToRank_agrees, show (fabricToGuard f).switchPath srcSw dstSw =
    f.switchPath srcSw dstSw from funext (switchPath_agrees f srcSw dstSw)]

theorem selectRandom_agrees (seed key m j : Nat) :
    LeanGuard.Days.Spray.selectRandom seed key m j = SpraySpec.selectRandom seed key m j := by
  unfold LeanGuard.Days.Spray.selectRandom SpraySpec.selectRandom
  have h1 : LeanGuard.Days.Spray.tagRandom = SpraySpec.tagRandom := rfl
  have h2 : LeanGuard.Days.Spray.word = SeededSpec.word := rfl
  simp [h1, h2, hashWords_agrees]

theorem selectPermute_agrees (seed key m j : Nat) :
    LeanGuard.Days.Spray.selectPermute seed key m j = SpraySpec.selectPermute seed key m j := by
  unfold LeanGuard.Days.Spray.selectPermute SpraySpec.selectPermute
  have h2 : LeanGuard.Days.Spray.word = SeededSpec.word := rfl
  simp [h2, permute_agrees]

theorem selectEcmp_agrees (seed key E j : Nat) :
    LeanGuard.Days.Spray.selectEcmp seed key E j = SpraySpec.selectEcmp seed key E j := by
  unfold LeanGuard.Days.Spray.selectEcmp SpraySpec.selectEcmp
  have h2 : LeanGuard.Days.Spray.word = SeededSpec.word := rfl
  simp [h2, permute_agrees]

theorem isSaturated_agrees (E saturatedPct count : Nat) :
    LeanGuard.Days.Spray.isSaturated E saturatedPct count =
      SpraySpec.isSaturated E saturatedPct count := rfl

theorem onMarkedFeedback_agrees (E holdNs now ev : Nat) (st : SpraySpec.FeedbackState) :
    LeanGuard.Days.Spray.onMarkedFeedback E holdNs now ev (fbToGuard st) =
      (SpraySpec.onMarkedFeedback E holdNs now ev st).map fbToGuard := by
  unfold LeanGuard.Days.Spray.onMarkedFeedback SpraySpec.onMarkedFeedback
    LeanGuard.Days.Spray.expirePenalties SpraySpec.expirePenalties fbToGuard
  have h2 : LeanGuard.Days.Spray.word = SeededSpec.word := rfl
  rw [h2]
  by_cases h1 : ev ≥ E
  · simp [h1]
  · by_cases h2' : holdNs = 0
    · simp [h2']
    · by_cases h3 : now + holdNs ≥ SeededSpec.word
      · simp [h3]
      · have hh : (holdNs == 0) = false := beq_eq_false_iff_ne.mpr h2'
        simp only [h1, h2', h3, hh, decide_false, Bool.false_or, Bool.false_eq_true,
          ↓reduceIte, Option.map_some, Option.some.injEq]
        congr 1
        funext x
        by_cases hxeq : x = ev <;> simp [hxeq]

private theorem findEligibleAux_agrees (E b : Nat) (desc : Bool) (startI now : Nat)
    (f : Nat → Nat) (fuel step : Nat) :
    LeanGuard.Days.Spray.findEligibleAux E b desc startI now f fuel step =
      SpraySpec.findEligibleAux E b desc startI now f fuel step := by
  induction fuel generalizing step with
  | zero => rfl
  | succ n ih =>
    unfold LeanGuard.Days.Spray.findEligibleAux SpraySpec.findEligibleAux
    dsimp only
    rw [permuteInEpoch_agrees]
    split
    · rfl
    · exact ih (step + 1)

theorem selectFeedback_agrees (seed key E saturatedPct now : Nat) (st : SpraySpec.FeedbackState) :
    LeanGuard.Days.Spray.selectFeedback seed key E saturatedPct now (fbToGuard st) =
      (SpraySpec.selectFeedback seed key E saturatedPct now st).map
        (fun p => (p.1, fbToGuard p.2)) := by
  unfold LeanGuard.Days.Spray.selectFeedback SpraySpec.selectFeedback
  have h2 : LeanGuard.Days.Spray.word = SeededSpec.word := rfl
  rw [h2]
  have hbad_eq :
      (E == 0 || saturatedPct == 0 || decide (saturatedPct > 100) ||
        decide ((fbToGuard st).sendOrdinal + 1 ≥ SeededSpec.word)) =
      (decide (E = 0) || decide (saturatedPct = 0) || decide (saturatedPct > 100) ||
        decide (st.sendOrdinal + 1 ≥ SeededSpec.word)) := by
    by_cases hE : E = 0 <;> by_cases hP : saturatedPct = 0
    · simp [hE, hP, fbToGuard]
    · simp [hE, hP, beq_eq_false_iff_ne.mpr hP, fbToGuard]
    · simp [hE, hP, beq_eq_false_iff_ne.mpr hE, fbToGuard]
    · simp [hE, hP, beq_eq_false_iff_ne.mpr hE, beq_eq_false_iff_ne.mpr hP, fbToGuard]
  rw [hbad_eq]
  split
  · rfl
  · dsimp only [fbToGuard]
    have hexp : LeanGuard.Days.Spray.expirePenalties now st.blockedUntil =
        SpraySpec.expirePenalties now st.blockedUntil := rfl
    have hbc : LeanGuard.Days.Spray.blockedCount E now (SpraySpec.expirePenalties now st.blockedUntil) =
        SpraySpec.blockedCount E now (SpraySpec.expirePenalties now st.blockedUntil) := rfl
    rw [hexp, epochParams_agrees, hbc, isSaturated_agrees]
    by_cases hsat : SpraySpec.isSaturated E saturatedPct
        (SpraySpec.blockedCount E now (SpraySpec.expirePenalties now st.blockedUntil)) = true
    · simp only [hsat, ↓reduceIte]
      by_cases hcur : st.cursor + 1 ≥ SeededSpec.word
      · simp [hcur]
      · simp [hcur, permuteInEpoch_agrees]
    · simp only [hsat]
      rw [findEligibleAux_agrees]
      cases SpraySpec.findEligibleAux E (SpraySpec.epochParams seed key E (st.cursor / E)).1
          (SpraySpec.epochParams seed key E (st.cursor / E)).2 (st.cursor % E) now
          (SpraySpec.expirePenalties now st.blockedUntil) E 0 with
      | none => rfl
      | some p =>
        dsimp only
        by_cases hcur : st.cursor + p.2 + 1 ≥ SeededSpec.word
        · simp [hcur]
        · simp [hcur]

theorem choiceDomain_agrees (c : SpraySpec.Config) (m : Nat) :
    LeanGuard.Days.Spray.choiceDomain (cfgToGuard c) m = SpraySpec.choiceDomain c m := by
  cases hc : c.mode <;>
    simp [LeanGuard.Days.Spray.choiceDomain, SpraySpec.choiceDomain, cfgToGuard, modeToGuard, hc]

def transportToGuard : SpraySpec.FlowTransport → LeanGuard.Days.Spray.FlowTransport
  | .constant => .constant
  | .tcp => .tcp
  | .roceGoBackN => .roceGoBackN
  | .roceSelective => .roceSelective

theorem transportAllowed_agrees (t : SpraySpec.FlowTransport) :
    LeanGuard.Days.Spray.transportAllowedForSpray (transportToGuard t) =
      SpraySpec.transportAllowedForSpray t := by
  cases t <;> rfl

end SprayProof.Guard
