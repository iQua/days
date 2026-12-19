import Proof.Pfc.AdmissionRates
import Proof.Pfc.ThresholdView

/-! Eight concrete priorities and their checked hysteresis and space limits. -/

namespace PfcControl.Admission

open Aeneas Aeneas.Std Result RustTime.validate RustTime.validate.pfc
open RustTime.image (PfcIngressState)
open LeanGuard.Days.LinkReplay (Monitor)

abbrev Counters := Aeneas.Std.Array U64 8#usize
abbrev Status := core.result.Result Unit IngressError

/-- A Rust result always exists. Failure of the check is a Rust error. -/
def Verdict (run : Result Status) (pass : Prop) : Prop :=
  ∃ status, run = ok status ∧ (status = .Ok () ↔ pass)

@[simp] theorem verdict_success (pass : Prop) :
    Verdict (ok (.Ok ())) pass ↔ pass := by simp [Verdict]

@[simp] theorem verdict_error (e : IngressError) (pass : Prop) :
    Verdict (ok (.Err e)) pass ↔ ¬pass := by simp [Verdict]

def word (a : Counters) (p : Nat) : Nat := (a.val[p]?.getD 0#u64).val

theorem word_at (a : Counters) (p : Nat) (h : p < 8) :
    word a p = (a.val[p]'(by simpa using h)).val := by
  simp [word, List.getElem?_eq_getElem (show p < a.val.length by simpa using h)]

theorem index_slot {α : Type} (a : Aeneas.Std.Array α 8#usize) (p : Usize) (h : p.val < 8) :
    a.index_usize p = ok (a.val[p.val]'(by simpa using h)) := by
  simp only [Array.index_usize, Array.getElem?_Usize_eq,
    List.getElem?_eq_getElem (show p.val < a.val.length by simpa using h)]

def monitors (i : PfcIngressState) (p : Nat) : Monitor :=
  ⟨i.control_channel_index.val, word i.buffer_capacity_bytes p, word i.max_frame_bytes p,
    word i.xoff_threshold_bytes p, word i.xon_threshold_bytes p, word i.occupancy_bytes p,
    i.pause_asserted.val[p]?.getD false⟩

theorem monitor_at (i : PfcIngressState) (p : Usize) (h : p.val < 8) :
    monitors i p.val = Threshold.monitor i p h := by
  simp only [monitors, Threshold.monitor, word_at _ _ h,
    List.getElem?_eq_getElem (show p.val < i.pause_asserted.val.length by simpa using h),
    Option.getD_some]

private theorem headroom (p : Usize) (frame capacity xoff : U64) (line : U128)
    (fits : xoff.val ≤ capacity.val) :
    Verdict (do
      let r ← pfc_required_headroom_bytes frame line
      match r with
      | .Ok bytes =>
        let remaining ← capacity - xoff
        let space ← lift (core.convert.num.FromU128U64.from remaining)
        if space < bytes then ok (.Err (.Headroom p bytes)) else ok (.Ok ())
      | .Err message => ok (.Err (.Arithmetic message)))
      (xoff.val + reserve frame.val line.val ≤ capacity.val) := by
  have amount := required_headroom_refines frame line
  dsimp only at amount
  split_ifs at amount
  · simp only [amount, bind_ok, verdict_error]
    have cap := U64.le_max capacity
    rw [U128.max_eq] at *
    omega
  · obtain ⟨bytes, computed, eq⟩ := amount
    obtain ⟨space, sub, val, _⟩ :=
      Protocols.success (U64.sub_spec (x := capacity) (y := xoff) fits)
    simp only [computed, bind_ok, sub, lift, UScalar.lt_equiv,
      core.convert.num.FromU128U64.from_val_eq, val, eq]
    split <;> simp only [verdict_success, verdict_error] <;> omega

/-- The local check runs after queue equality has established the waiting
byte count. This lemma uses the recorded count for that argument. -/
theorem validate_priority_refines (i : PfcIngressState) (p : Usize) (h : p.val < 8)
    (reachable : U64) (line : U128) :
    let m := monitors i p.val
    Verdict (validate_priority i p reachable line)
      (validPriority m m.occupancy reachable.val line.val) := by
  dsimp only
  simp only [validate_priority, index_slot _ p h, bind_ok, monitors, word_at _ _ h,
    List.getElem?_eq_getElem (show p.val < i.pause_asserted.val.length by simpa using h),
    Option.getD_some, validPriority, UScalar.eq_equiv, show (0#u64).val = 0 from rfl,
    ge_iff_le, gt_iff_lt, UScalar.le_equiv, UScalar.lt_equiv]
  generalize i.xoff_threshold_bytes.val[p.val]'(by simpa using h) = xoff
  generalize i.xon_threshold_bytes.val[p.val]'(by simpa using h) = xon
  generalize i.buffer_capacity_bytes.val[p.val]'(by simpa using h) = cap
  generalize i.occupancy_bytes.val[p.val]'(by simpa using h) = occ
  generalize i.max_frame_bytes.val[p.val]'(by simpa using h) = frame
  generalize i.pause_asserted.val[p.val]'(by simpa using h) = asserted
  by_cases disabled : xoff.val = 0
  · simp only [disabled, ↓reduceIte, decide_eq_true_eq]
    split_ifs <;> simp only [verdict_success, verdict_error] <;> grind
  simp only [disabled, ↓reduceIte, decide_eq_true_eq, true_and]
  cases asserted <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    split_ifs <;> try rw [verdict_error]; omega
    rw [show (occ.val ≤ cap.val ∧ xon.val < xoff.val ∧
        xoff.val + reserve frame.val line.val ≤ cap.val ∧ reachable.val ≤ frame.val ∧ _) ↔
        xoff.val + reserve frame.val line.val ≤ cap.val by omega]
    exact headroom p frame cap xoff line (by omega)

private theorem check_from (i : PfcIngressState) (reachable : Counters) (line : U128)
    (p : Usize) :
    Verdict (validate_limits_loop i reachable line p)
      (∀ n : Nat, p.val ≤ n → n < 8 →
        validPriority (monitors i n) (monitors i n).occupancy (word reachable n) line.val) := by
  rw [validate_limits_loop]
  by_cases active : p.val < 8
  · simp only [ite_eq_left (show p < 8#usize from active), index_slot _ p active, bind_ok]
    obtain ⟨status, run, pass⟩ := validate_priority_refines i p active
      (reachable.val[p.val]'(by simpa using active)) line
    rw [← word_at _ _ active] at pass
    cases status with
    | Err e =>
      simp only [run, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok, verdict_error]
      exact fun all => by cases pass.mpr (all p.val le_rfl active)
    | Ok u =>
      obtain ⟨next, add, eq⟩ :=
        Protocols.success (Usize.add_spec (x := p) (y := 1#usize) (by scalar_tac))
      change next.val = p.val + 1 at eq
      simp only [run, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, add]
      obtain ⟨ans, tail, checks⟩ := check_from i reachable line next
      refine ⟨ans, tail, checks.trans ?_⟩
      constructor
      · intro rest n ge below
        rcases Nat.eq_or_lt_of_le ge with same | later
        · subst n
          exact pass.mp rfl
        · exact rest n (by omega) below
      · exact fun all n ge => all n (by omega)
  · rw [ite_eq_right (show ¬ p < 8#usize from active), verdict_success]
    intro n ge below
    omega
termination_by 8 - p.val
decreasing_by omega

theorem validate_limits_refines (i : PfcIngressState) (reachable : Counters) (line : U128) :
    Verdict (validate_limits i reachable line)
      (∀ n : Nat, n < 8 →
        validPriority (monitors i n) (monitors i n).occupancy (word reachable n) line.val) := by
  simpa only [validate_limits, show (0#usize).val = 0 from rfl,
    Nat.zero_le, forall_true_left] using check_from i reachable line 0#usize

end PfcControl.Admission
