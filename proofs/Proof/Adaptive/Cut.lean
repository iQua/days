import Proof.Adaptive.Route
import Proof.Adaptive.Invariant

/-! # Checking a cut using the first and last leaves -/

namespace AdaptiveProof

open Aeneas Aeneas.Std Result Protocols RustTime AdaptiveSpec

private theorem mem_expand (p : U32) (h : adaptive.NextHops) :
    p.val ∈ expand h ↔ h.first.val ≤ p.val ∧ p.val - h.first.val < h.count.val := by
  simp only [expand, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, eq⟩
    omega
  · rintro ⟨lo, hi⟩
    exact ⟨p.val - h.first.val, hi, by omega⟩

private theorem recorded_port {f : spray.SprayFabric} (shape : Shape f) (s p : U32)
    (first last : adaptive.NextHops)
    (h0 : expand first = nextHops (model f) s.val 0)
    (h1 : expand last = nextHops (model f) s.val (f.param_a.val - 1)) :
    let h := if 1 < first.count.val then first else last
    (1 < h.count.val ∧ h.first.val ≤ p.val ∧ p.val - h.first.val < h.count.val) ↔
      ∃ d, 1 < (nextHops (model f) s.val d).length ∧ p.val ∈ nextHops (model f) s.val d := by
  have extremes := check_extremes (model f) s.val p.val
  simp only [leaves_model shape, ← h0, ← h1, length_expand] at extremes
  split <;> rename_i test <;>
    simpa only [test, ↓reduceIte, length_expand, mem_expand] using extremes

/-- Exact test for a valid switch number and the cut invariant. No upper
bound stricter than the word itself is needed for the decision count. -/
theorem state_valid_refines (f : spray.SprayFabric) (s : U32) (arrived : U64)
    (st : adaptive.AdaptiveState) (ports : RailSpec.Node → QueueSpec.Port) (shape : Shape f) :
    ∃ b, validate.adaptive.state_valid f s arrived st = ok b ∧
      (b = true ↔ s.val < nodes f ∧ Consistent (model f) arrived.val (asSwitch s ports st)) := by
  unfold validate.adaptive.state_valid Consistent asSwitch
  by_cases excess : arrived.val < st.decisions.val
  · exact ⟨false, by simp [gt_iff_lt, UScalar.lt_equiv, excess], by simp [Nat.not_le.mpr excess]⟩
  have budget := Nat.le_of_not_gt excess
  by_cases live : s.val < nodes f
  case neg =>
    exact ⟨false, by simp [gt_iff_lt, UScalar.lt_equiv, excess, valid_on_shape shape, live],
      by simp [live]⟩
  simp only [gt_iff_lt, UScalar.lt_equiv, excess, ↓reduceIte, valid_on_shape shape, live,
    decide_true, bind_ok, budget, true_and]
  cases mem : st.memory with
  | none =>
    exact ⟨decide (st.decisions = 0#u64), rfl, by simp [UScalar.eq_equiv]⟩
  | some p =>
    have ha := shape.leaves
    obtain ⟨d, sub, vd, _⟩ := success (U32.sub_spec (x := f.param_a) (y := 1#u32) (by scalar_tac))
    simp at vd
    obtain ⟨first, runFirst, h0, _⟩ := next_hops_refines f s 0#u32 shape
    obtain ⟨last, runLast, h1, _⟩ := next_hops_refines f s d shape
    rw [vd] at h1
    let h := if 1 < first.count.val then first else last
    have port := recorded_port shape s p first last h0 h1
    refine ⟨decide (0 < st.decisions.val ∧ 1 < h.count.val ∧
      h.first.val ≤ p.val ∧ p.val - h.first.val < h.count.val), ?_, ?_⟩
    · have pick : (if 1 < first.count.val then ok first else ok last) = ok h := by
        unfold h
        split <;> rfl
      simp only [runFirst, ge_iff_le, UScalar.le_equiv, show (1#u32).val = 1 from rfl,
        show (0#u64).val = 0 from rfl, sub, runLast, bind_ok, pick]
      by_cases positive : 0 < st.decisions.val
      case neg => simp [positive]
      by_cases many : 1 < h.count.val
      case neg => simp [positive, many]
      by_cases above : h.first.val ≤ p.val
      case neg => simp [positive, many, above]
      obtain ⟨offset, diff, value, _⟩ := success
        (U32.sub_spec (x := p) (y := h.first) above)
      simp [positive, many, above, diff, value]
    · simp only [decide_eq_true_eq, Option.map_some]
      exact and_congr Iff.rfl port

/-- Conversely, on canonical wiring the successful Rust check supplies the
dimension bound needed for subsequent decisions, even on a restored image. -/
theorem accepted_cut (f : spray.SprayFabric) (s : U32) (arrived : U64)
    (st : adaptive.AdaptiveState) (ports : RailSpec.Node → QueueSpec.Port)
    (tree : f.kind = .FatTree → f.param_a.val = 2 * f.param_b.val * f.param_b.val)
    (accepted : validate.adaptive.state_valid f s arrived st = ok true) :
    Shape f ∧ s.val < nodes f ∧ Consistent (model f) arrived.val (asSwitch s ports st) := by
  have bounds : 0 < f.param_a.val ∧ 0 < f.param_b.val ∧ nodes f ≤ 2 ^ 32 ∧ s.val < nodes f := by
    by_contra bad
    unfold validate.adaptive.state_valid at accepted
    split at accepted
    · simp only [ok.injEq, Bool.false_eq_true] at accepted
    simp only [switch_valid_refines, decide_eq_false bad, bind_ok, Bool.false_eq_true,
      ↓reduceIte, ok.injEq] at accepted
  obtain ⟨ha, hb, limit, _⟩ := bounds
  have shape : Shape f := ⟨ha, hb, tree, limit⟩
  obtain ⟨b, run, valid⟩ := state_valid_refines f s arrived st ports shape
  rw [accepted, ok.injEq] at run
  exact ⟨shape, valid.mp run.symm⟩

end AdaptiveProof
