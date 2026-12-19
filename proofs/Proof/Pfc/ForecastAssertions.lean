import Proof.Pfc.ForecastContribution

namespace PfcControl.Validated.Forecast

open Aeneas Aeneas.Std Result
open RustTime.image RustTime.validate RustTime.validate.pfc.forecast

def carried (m : PfcIngressState) (p : Nat) : Bool :=
  enabled m.xoff_threshold_bytes p && flag m.pause_asserted p

theorem flag_at (a : Flags) (i : Usize) (hi : i.val < 8) :
    flag a i.val = a.val[i.val]'(by simpa using hi) := by
  simp [flag, List.getElem?_eq_getElem (show i.val < a.val.length by simpa using hi)]

private theorem final_classes {m : PfcIngressState} {b : Flags} {out : U64}
    (a : Flags) (frames : U64) (i : Usize)
    (run : assertions_loop m a frames i = ok (.Ok (), b, out)) :
    out.val = frames.val + (((List.range 8).drop i.val).filter (carried m)).length ∧
      ∀ p, p < 8 → (flag b p ↔ flag a p ∨ (i.val ≤ p ∧ carried m p)) := by
  rw [assertions_loop] at run
  simp only [UScalar.lt_equiv, show (8#usize).val = 8 by rfl] at run
  split at run
  case isFalse stop =>
    simp only [ok.injEq, Prod.mk.injEq, true_and] at run
    obtain ⟨rfl, rfl⟩ := run
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    exact ⟨rfl, fun p hp => by simp [show ¬i.val ≤ p by omega]⟩
  case isTrue hi =>
    obtain ⟨next, inc, succ⟩ := increment i (by scalar_tac)
    have inside : i.val < (List.range 8).length := by simpa using hi
    rw [List.drop_eq_getElem_cons inside, List.getElem_range, ← succ, List.filter_cons]
    have skip (idle : carried m i.val = false)
        (go : assertions_loop m a frames next = ok (.Ok (), b, out)) :
        out.val = frames.val + (((List.range 8).drop next.val).filter (carried m)).length ∧
          ∀ p, p < 8 → (flag b p ↔ flag a p ∨ (i.val ≤ p ∧ carried m p)) := by
      obtain ⟨sum, slots⟩ := final_classes a frames next go
      refine ⟨sum, ?_⟩
      intro p hp
      rw [slots p hp]
      by_cases same : i.val = p
      · subst p
        simp [idle]
      · rw [show (next.val ≤ p) = (i.val ≤ p) from propext (by omega)]
    simp only [Admission.index_slot _ i hi, bind_ok, bne_iff_ne, Array.index_mut_usize,
      bind_tc_ok, inc] at run
    have test : carried m i.val = true ↔
        (m.xoff_threshold_bytes.val[i.val]'(by simpa using hi)) ≠ 0#u64 ∧
        (m.pause_asserted.val[i.val]'(by simpa using hi)) = true := by
      simp [carried, enabled, flag_at _ i hi, Admission.word_at _ _ hi, UScalar.eq_equiv]
    split at run
    case isFalse off =>
      have idle := Bool.eq_false_iff.mpr (fun h => off (test.mp h).1)
      rw [idle, ite_eq_right Bool.false_ne_true]
      exact skip idle run
    case isTrue on =>
      split at run
      case isFalse clear =>
        have idle := Bool.eq_false_iff.mpr (fun h => clear (test.mp h).2)
        rw [idle, ite_eq_right Bool.false_ne_true]
        exact skip idle run
      case isTrue held =>
        have asserted := test.mpr ⟨on, held⟩
        rw [ite_eq_left asserted, List.length_cons]
        obtain ⟨⟨status, sum⟩, step, run⟩ := bound run
        cases status with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at run
        | Ok _ =>
          have add := packet_add step
          simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
          obtain ⟨amount, rest⟩ := final_classes (a.set i true) sum next run
          refine ⟨by rw [amount, add]; simp; omega, ?_⟩
          intro p hp
          obtain ⟨_, update, rfl⟩ := Protocols.success (Array.update_spec a i true (by simpa using hi))
          rw [rest p hp, set_flag hi update p]
          by_cases same : i.val = p
          · subst p
            simp [asserted]
          · simp [same, show (next.val ≤ p) = (i.val ≤ p) from propext (by omega)]
termination_by 8 - i.val
decreasing_by all_goals omega

/-- One extra release and one active bit per enabled assertion carried
across the checkpoint. No packet opportunity is required for this edge. -/
theorem assertions_exact {m : PfcIngressState} {a b : Flags} {frames out : U64}
    (run : assertions m a frames = ok (.Ok (), b, out)) :
    out.val = frames.val + ((List.range 8).filter (carried m)).length ∧
      ∀ p, p < 8 → (flag b p ↔ flag a p ∨ carried m p) := by
  simpa using final_classes a frames 0#usize run

end PfcControl.Validated.Forecast
