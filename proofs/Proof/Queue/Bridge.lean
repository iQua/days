import Proof.Queue.Spec
import Proof.Queue.Row
import Proof.Queue.TailDrop
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The extracted admission decisions against the independent queue
specification. `Aqm.rampDecision` is LeanGuard's executable form, which
the AQM checker uses. On every admitted policy and every 64-bit variate it
equals the specification's rational comparison, so the shipped decision
and the checker's both refine `QueueSpec.Ramp.decide`. -/

namespace QueueProof

open Aeneas Aeneas.Std Result RustTime LeanGuard.Days Semantics QueueSpec EcnProof

/-- The policy words as the specification's ramp. -/
def ramp (c : Aqm.RampConfig) : Ramp :=
  ⟨c.capacityBytes, c.kminBytes, c.kmaxBytes, c.pmaxNumerator, c.pmaxDenominator⟩

def toAqm : QueueSpec.Action → Aqm.Action
  | .enqueue => .enqueue
  | .mark => .mark
  | .drop => .drop

def answer : QueueSpec.Action → scalar.QueueAdmissionAction
  | .enqueue => .Enqueue
  | .mark => .Mark
  | .drop => .Drop

theorem answer_eq (a : QueueSpec.Action) : admission (toAqm a) = answer a := by
  cases a <;> rfl

private theorem max_word : SplitMix.maxU64 = maxWord := rfl

/-- Lowering's checks are exactly the documented admissible ramps. -/
theorem admissible_iff (c : Aqm.RampConfig) : c.wellFormed = true ↔ (ramp c).admissible := by
  rw [well_formed]
  simp only [Ramp.admissible, ramp, span, max_word]
  constructor
  · rintro ⟨a, b, d, e, f, g, h, step, i⟩
    exact ⟨a, b, d, e, f, g, h, fun same => step.resolve_left (not_not.mpr same), i⟩
  · rintro ⟨a, b, d, e, f, g, h, step, i⟩
    refine ⟨a, b, d, e, f, g, h, ?_, i⟩
    by_cases same : c.kminBytes = c.kmaxBytes
    · exact Or.inr (step same)
    · exact Or.inl same

/-- The validator's answer for the shipped policy words. -/
theorem policy_spec (p : model.EcnRampPolicy) :
    ecn_ramp.ecn_ramp_policy_check p = ok (.Ok ()) ↔ (ramp (cfg p)).admissible := by
  rw [policy_iff, admissible_iff]

/-- The high-word test of `u · den · (kmax − kmin)` is the rational
comparison of `u / 2^64` with `Pmax · (d − kmin) / (kmax − kmin)`. -/
theorem high_word_iff (u num den width offset : Nat) (hd : 0 < den) (hw : 0 < width) :
    u * (den * width) / word < num * offset ↔
      (u : ℚ) / (word : ℚ) < (num : ℚ) / den * (offset : ℚ) / (width : ℚ) := by
  have hW : (0 : ℚ) < (word : ℚ) := by norm_num [word]
  have hdw : (0 : ℚ) < (den : ℚ) * (width : ℚ) := by positivity
  rw [Nat.div_lt_iff_lt_mul (by norm_num [word]),
    show (num : ℚ) / den * (offset : ℚ) / (width : ℚ) =
      ((num : ℚ) * offset) / ((den : ℚ) * width) by
        field_simp,
    div_lt_div_iff₀ hW hdw]
  constructor
  · intro h
    have := (Nat.cast_lt (α := ℚ)).mpr h
    push_cast at this
    linarith
  · intro h
    have : ((u * (den * width) : Nat) : ℚ) < ((num * offset * word : Nat) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast this

/-- LeanGuard's ramp equals the specification on every admitted policy,
for every depth, size and 64-bit variate. -/
theorem decide_refines (c : Aqm.RampConfig) (valid : c.wellFormed = true) (capable : Bool)
    (q n u : Nat) (hu : u < word) :
    Aqm.rampDecision c capable q n u = toAqm ((ramp c).decide capable q n u) := by
  obtain ⟨_, _, lo, _, num, den, _, _, _⟩ := (well_formed c).mp valid
  have hW : (u : ℚ) / (word : ℚ) < 1 := by
    rw [div_lt_one (by norm_num [word])]
    exact_mod_cast hu
  have hW0 : 0 ≤ (u : ℚ) / (word : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  unfold Aqm.rampDecision Ramp.decide Ramp.probability
  simp only [ramp]
  by_cases rep : q + n ≤ Aqm.maxQueueBytes
  · have nrep : ¬ maxWord < q + n := by
      simp only [maxWord, word]; simp only [Aqm.maxQueueBytes] at rep; omega
    rw [ite_eq_right (by simp [Aqm.queueByteSumRepresentable, rep])]
    by_cases over : c.capacityBytes < q + n
    · rw [ite_eq_left over]
      simp [over, toAqm]
    rw [ite_eq_right over]
    simp only [nrep, over, or_self, ite_false]
    cases capable with
    | false =>
      simp [toAqm]
    | true =>
      by_cases low : q + n < c.kminBytes
      · simp [low, toAqm, not_lt.mpr hW0]
      by_cases high : c.kmaxBytes ≤ q + n
      · simp [low, high, toAqm, hW]
      have hwidth : 0 < c.kmaxBytes - c.kminBytes := by omega
      have mid := high_word_iff u c.pmaxNumerator c.pmaxDenominator
        (c.kmaxBytes - c.kminBytes) (q + n - c.kminBytes) (by omega) hwidth
      simp only [low, high, Bool.not_true, Bool.false_or, decide_false, ite_false,
        Bool.false_eq_true, true_and, Ramp.pmax, SplitMix.modulus]
      by_cases mark : u * (c.pmaxDenominator * (c.kmaxBytes - c.kminBytes)) / 2 ^ 64 <
          c.pmaxNumerator * (q + n - c.kminBytes)
      · have m' := mid.mp (by simpa [word] using mark)
        simp only [mark, m', ite_true, toAqm]
      · have m' : ¬ ((u : ℚ) / (word : ℚ) < (c.pmaxNumerator : ℚ) / c.pmaxDenominator *
            ((q + n - c.kminBytes : Nat) : ℚ) / ((c.kmaxBytes - c.kminBytes : Nat) : ℚ)) :=
          fun h => mark (by simpa [word] using mid.mpr h)
        simp only [mark, m', ite_false, toAqm]
  · have nrep : maxWord < q + n := by
      simp only [maxWord, word]; simp only [Aqm.maxQueueBytes] at rep; omega
    rw [ite_eq_left (by simp [Aqm.queueByteSumRepresentable, rep])]
    simp [nrep, toAqm]

theorem mix_lt (x : Nat) : SplitMix.mix x < word := by
  unfold SplitMix.mix SplitMix.finish SplitMix.wrap
  apply Nat.xor_lt_two_pow
  · exact Nat.mod_lt _ (by decide)
  · exact lt_of_le_of_lt (Nat.shiftRight_le _ _) (Nat.mod_lt _ (by decide))

/-- Days' variate for the arrival, as the specification defines it. -/
theorem sample_eq (seed node queue payload : U64) :
    sample seed node queue payload = variate seed.val node.val queue.val payload.val := rfl

/-- The shipped ECN action on any admitted policy: the specification's
decision on the waiting bytes, the arrival's size, its kind's ECN
capability and the arrival's variate. -/
theorem ecn_action_spec (p : model.EcnRampPolicy)
    (valid : ecn_ramp.ecn_ramp_policy_check p = ok (.Ok ()))
    (q : U64) (pkt : image.PacketDescriptor) (seed node queue payload : U64) :
    scalar.ecn_ramp_action p q pkt seed node queue payload =
      ok (answer ((ramp (cfg p)).decide (data pkt.kind) q.val pkt.size_bytes.val
        (variate seed.val node.val queue.val payload.val))) := by
  have wf := (policy_iff p).mp valid
  obtain ⟨u, _, hu⟩ := callback_refines seed node queue payload
  rw [scalar_refines p q pkt seed node queue payload (fun _ => by
      rw [← hu]; exact draw_product_fits wf u),
    decide_refines _ wf _ _ _ _ (by rw [← hu]; exact u.hBounds), answer_eq, sample_eq]

/-- ECN-capable means plain, TCP, RoCE, Swift or HPCC data, as `switches.mdx` states, or trimmed
RoCE data, which no accepted image has yet. -/
theorem capable_iff (k : image.PacketKind) :
    data k = true ↔ k = .Data ∨ (∃ h, k = .TcpData h) ∨ (∃ h, k = .RoceData h) ∨
      (∃ h, k = .SwiftData h) ∨ (∃ h, k = .HpccData h) ∨ ∃ h, k = .RoceTrimmed h := by
  cases k <;> simp [data, kindName, AqmEventLog.dataKind, pure, Except.pure]

/-- The shipped tail drop, including the counter error and the byte limit. -/
theorem taildrop_spec (cap waiting depth bytes : U64) (node : event.NodeId) :
    scalar.taildrop_action cap waiting depth bytes node =
      ok (match QueueSpec.tailDrop cap.val waiting.val depth.val bytes.val with
        | none => .Err (.CounterOverflow node)
        | some a => .Ok (answer a)) := by
  rw [TailDropProof.taildrop_action_refines]
  simp only [QueueSpec.tailDrop, maxWord, word, Nat.reducePow, Nat.reduceSub]
  by_cases h1 : 18446744073709551616 ≤ waiting.val + 1
  · have h1' : 18446744073709551615 < waiting.val + 1 := by omega
    simp only [h1, h1', ite_true]
  have h1' : ¬ 18446744073709551615 < waiting.val + 1 := by omega
  simp only [h1, h1', ite_false]
  by_cases h2 : 18446744073709551616 ≤ depth.val + bytes.val
  · have h2' : 18446744073709551615 < depth.val + bytes.val := by omega
    simp only [h2, h2', ite_true, answer]
  have h2' : ¬ 18446744073709551615 < depth.val + bytes.val := by omega
  simp only [h2, h2', ite_false]
  split_ifs <;> rfl

/-- The AQM checker's decision on any row it accepts is the
specification's, with the row's own variate. -/
theorem checker_spec (r : AqmEventLog.Row) (valid : r.config.wellFormed = true) :
    AqmEventLog.decision r = toAqm ((ramp r.config).decide r.isData r.queuedBytesBefore
      r.packetSizeBytes (variate r.seed r.nodeId r.queueId r.payloadId)) := by
  unfold AqmEventLog.decision
  rw [decide_refines _ valid _ _ _ _ (by unfold Aqm.draw; exact mix_lt _)]
  rfl

end QueueProof
