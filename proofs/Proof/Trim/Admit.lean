import Proof.Trim.Spec
import Proof.Time.Funs
import Proof.Words

/-!
# `trim::refusal` is the list of checks of the specification

`Facts` says what each field of `TrimScenario` must tell of the scenario. `validate::trim::facts` reads the fields from an image.
-/

namespace TrimProof

open Aeneas Aeneas.Std Result Protocols RustTime

abbrev configOf (c : trim.TrimConfig) : TrimSpec.Config :=
  ⟨c.size_bytes.val, c.trimmed_capacity_bytes.val, c.control_capacity_bytes.val⟩

def refusalOf : trim.TrimRefusal → TrimSpec.Refusal
  | .LosslessLinks => .losslessLinks
  | .WeightedFairQueue => .weightedFairQueue
  | .NoSelectivePair => .noSelectivePair
  | .DcqcnPair => .dcqcnPair
  | .SizeTooSmall => .sizeTooSmall
  | .SizeNotSmaller => .sizeNotSmaller
  | .UnlimitedData => .unlimitedData
  | .DataNeverFits => .dataNeverFits
  | .TrimmedNeverFits => .trimmedNeverFits
  | .ControlTooSmall => .controlTooSmall

/-- The fields hold the facts of the scenario. -/
structure Facts (f : trim.TrimScenario) (s : TrimSpec.Scenario) : Prop where
  lossless : f.lossless = s.lossless
  weighted : f.weighted_fair = s.weightedFair
  dcqcn : f.dcqcn = s.dcqcn
  unlimited : f.unlimited_data = match s.data with | .tailDrop capacity => capacity == 0 | .ramp _ => false
  ramp : f.ramp_capacity_bytes.map (·.val) = match s.data with | .tailDrop _ => none | .ramp r => some r.capacity
  smallest : f.smallest_trimmable_bytes.map (·.val) = s.trimmableMtus.min?
  data : f.largest_data_bytes.val = s.largestData
  control : f.largest_control_bytes.val = s.largestControl

theorem any_le {l : List Nat} {m n : Nat} (h : l.min? = some m) : l.any (· ≤ n) = decide (m ≤ n) := by
  have ⟨inside, least⟩ := List.min?_eq_some_iff.mp h
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨x, hx, le⟩ => (least x hx).trans (of_decide_eq_true le), fun le => ⟨m, inside, decide_eq_true le⟩⟩

/-- **The checks**, in the order of the specification. Its last one cannot fail for a limit of 64 bits. -/
theorem refusal_refines (f : trim.TrimScenario) (s : TrimSpec.Scenario) (c : trim.TrimConfig) (h : Facts f s) :
    ∃ r, trim.refusal f c = ok r ∧ r.map refusalOf = TrimSpec.refusal s (configOf c) := by
  have least : trim.MIN_TRIM_SIZE_BYTES.val = TrimSpec.minSizeBytes := by simp [trim.MIN_TRIM_SIZE_BYTES, TrimSpec.minSizeBytes]
  have word : ¬ QueueSpec.maxWord < c.control_capacity_bytes.val := by
    have := U64.le_max c.control_capacity_bytes
    simp only [QueueSpec.maxWord, QueueSpec.word]; omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  unfold trim.refusal TrimSpec.refusal
  simp only [← h1, ← h2, ← h3, ← h7, ← h8, ← least]
  cases f.lossless
  swap; · exact ⟨_, rfl, rfl⟩
  cases f.weighted_fair
  swap; · exact ⟨_, rfl, rfl⟩
  cases small : f.smallest_trimmable_bytes with
  | none =>
    rw [small] at h6
    have none_ : s.trimmableMtus = [] := by simpa using h6.symm
    exact ⟨_, rfl, by simp [none_, refusalOf]⟩
  | some m =>
    rw [small] at h6
    have some_ : s.trimmableMtus.isEmpty = false := by
      cases e : s.trimmableMtus with
      | nil => simp [e] at h6
      | cons => rfl
    rw [any_le h6.symm]
    -- The two limits of the class `high`.
    have rest : ∃ r, (if c.trimmed_capacity_bytes < c.size_bytes then ok (some trim.TrimRefusal.TrimmedNeverFits)
        else if c.control_capacity_bytes < c.trimmed_capacity_bytes then ok (some trim.TrimRefusal.ControlTooSmall)
        else if c.control_capacity_bytes < f.largest_control_bytes then ok (some trim.TrimRefusal.ControlTooSmall)
        else ok none) = ok r ∧ r.map refusalOf =
          if c.trimmed_capacity_bytes.val < c.size_bytes.val then some .trimmedNeverFits
          else if c.control_capacity_bytes.val < max c.trimmed_capacity_bytes.val f.largest_control_bytes.val then some .controlTooSmall
          else if QueueSpec.maxWord < c.control_capacity_bytes.val then some .tooLarge
          else none := by
      simp only [UScalar.lt_equiv, word, ite_false]
      by_cases t : c.trimmed_capacity_bytes.val < c.size_bytes.val
      · exact ⟨some .TrimmedNeverFits, by simp only [t, ite_true], by simp only [t, ite_true]; rfl⟩
      by_cases l : c.control_capacity_bytes.val < c.trimmed_capacity_bytes.val
      · exact ⟨some .ControlTooSmall, by simp only [t, l, ite_true, ite_false], by
          rw [ite_eq_right t, ite_eq_left (by omega)]; rfl⟩
      by_cases o : c.control_capacity_bytes.val < f.largest_control_bytes.val
      · exact ⟨some .ControlTooSmall, by simp only [t, l, o, ite_true, ite_false], by
          rw [ite_eq_right t, ite_eq_left (by omega)]; rfl⟩
      · exact ⟨none, by simp only [t, l, o, ite_false], by
          rw [ite_eq_right t, ite_eq_right (by omega)]; rfl⟩
    dsimp only [configOf]
    simp only [some_, UScalar.lt_equiv, UScalar.le_equiv,
      Bool.false_eq_true, ite_false]
    cases f.dcqcn
    swap; · exact ⟨_, rfl, rfl⟩
    simp only [Bool.false_eq_true, ite_false]
    by_cases a : c.size_bytes.val < trim.MIN_TRIM_SIZE_BYTES.val
    · exact ⟨some .SizeTooSmall, by simp only [a, ite_true], by simp only [a, ite_true]; rfl⟩
    by_cases b : m.val ≤ c.size_bytes.val
    · exact ⟨some .SizeNotSmaller, by simp only [a, b, ite_true, ite_false], by simp only [a, b, decide_true, ite_true, ite_false]; rfl⟩
    simp only [a, b, ite_false, decide_false, Bool.false_eq_true]
    cases d : s.data with
    | tailDrop n =>
      rw [d] at h4 h5
      have none_ : f.ramp_capacity_bytes = none := by simpa using h5
      simp only [h4, none_, Bool.false_eq_true, ite_false]
      cases n == 0
      · simpa only [Bool.false_eq_true, ite_false, UScalar.lt_equiv] using rest
      · exact ⟨_, rfl, rfl⟩
    | ramp r =>
      rw [d] at h4 h5
      obtain ⟨limit, known, same⟩ := Option.map_eq_some_iff.mp h5
      simp only [h4, known, ← same, decide_eq_true_eq, Bool.false_eq_true, ite_false]
      by_cases never : limit.val < f.largest_data_bytes.val
      · exact ⟨some .DataNeverFits, by simp only [never, ite_true], by simp only [never, ite_true]; rfl⟩
      · simpa only [never, ite_false, UScalar.lt_equiv] using rest

end TrimProof
