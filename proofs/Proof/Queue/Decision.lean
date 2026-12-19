import Proof.Queue.Policy

namespace EcnProof

open Aeneas Aeneas.Std Result Protocols RustTime LeanGuard.Days Semantics
open ecn_ramp

def action : Aqm.Action → EcnRampAction
  | .enqueue => .Enqueue
  | .mark => .Mark
  | .drop => .Drop

/-- The interpreter needs a draw precisely on this half-open interval.
    Capacity is a word, so an overflowing sum is always outside it. -/
def draws (c : Aqm.RampConfig) (data : Bool) (q n : Nat) : Bool :=
  data && q + n ≤ c.capacityBytes && c.kminBytes ≤ q + n && q + n < c.kmaxBytes

def expected (c : Aqm.RampConfig) (data : Bool) (q n u : Nat) : EcnRampAction :=
  action (Aqm.rampDecision c data q n u)

/-- Run the callback once in the interior only. Even if the callback fails
    or diverges, its result is unused in every other case. -/
def withDraw (c : Aqm.RampConfig) (data : Bool) (q n : Nat) (draw : Result U64) :
    Result EcnRampAction :=
  if draws c data q n then do
    let u ← draw
    if u.val * span c ≤ U128.max then ok (expected c data q n u.val)
    else fail .integerOverflow
  else ok (expected c data q n 0)

private theorem high_product (u : U64) (s b : U128) :
    (do let x ← core.convert.num.FromU128U64.from u * s
        let y ← x >>> 64#i32
        if y.val < b.val then ok EcnRampAction.Mark else ok EcnRampAction.Enqueue) =
    if u.val * s.val ≤ U128.max then
      ok (if u.val * s.val / SplitMix.modulus < b.val then EcnRampAction.Mark
          else EcnRampAction.Enqueue)
    else fail .integerOverflow := by
  split
  · rename_i h
    have hmul : (core.convert.num.FromU128U64.from u).val * s.val ≤ U128.max := by
      rw [core.convert.num.FromU128U64.from_val_eq]
      exact h
    obtain ⟨x, hx, xv⟩ := success (U128.mul_spec hmul)
    obtain ⟨y, hy, yv, _⟩ :=
      success (U128.ShiftRight_IScalar_spec x 64#i32 (by decide) (by decide))
    rw [Nat.shiftRight_eq_div_pow, xv, core.convert.num.FromU128U64.from_val_eq] at yv
    change y.val = u.val * s.val / SplitMix.modulus at yv
    simp only [hx, hy, bind_ok, yv]
    split <;> rfl
  · rename_i h
    have hbig : ¬UScalar.check_bounds .U128 ((core.convert.num.FromU128U64.from u).val * s.val) := by
      rw [core.convert.num.FromU128U64.from_val_eq, UScalar.check_bounds_eq_inBounds, UScalar.inBounds,
        UScalarTy.U128_numBits_eq]
      rw [U128.max_eq] at h
      omega
    have hm : core.convert.num.FromU128U64.from u * s = fail .integerOverflow := by
      change UScalar.tryMk .U128 _ = _
      rw [UScalar.tryMk, UScalar.tryMkOpt, dite_eq_right hbig]
      rfl
    simp [hm]

/-- Both preliminary products fit even on an unvalidated policy. Only
    multiplication of the draw by the span needs a run-time bound. -/
theorem decision_exact {T : Type} (f : core.ops.function.FnOnce T Unit U64)
    (p : model.EcnRampPolicy) (q n : U64) (data : Bool) (d : T) :
    ecn_ramp_decision f p q n data d =
      withDraw (cfg p) data q.val n.val (f.call_once d ()) := by
  have hc : p.capacity_bytes.val ≤ Aqm.maxQueueBytes := U64.le_max _
  have h := U64.checked_add_bv_spec q n
  simp only [ecn_ramp_decision, lift, bind_ok]
  cases hd : q.checked_add n with
  | none =>
    rw [hd] at h
    have hmax : Aqm.maxQueueBytes < q.val + n.val := by
      rw [U64.max_eq] at h
      exact h
    have over := hc.trans_lt hmax
    simp [withDraw, draws, expected, Aqm.rampDecision, Aqm.queueByteSumRepresentable,
      cfg, Nat.not_le_of_gt hmax, Nat.not_le_of_gt over, action]
  | some depth =>
    rw [hd] at h
    obtain ⟨fits, hv, _⟩ := h
    rw [U64.max_eq] at fits
    have hmax : q.val + n.val ≤ Aqm.maxQueueBytes := fits
    simp only [gt_iff_lt, UScalar.lt_equiv, ge_iff_le, UScalar.le_equiv]
    by_cases over : p.capacity_bytes.val < depth.val
    · rw [ite_eq_left over]
      rw [hv] at over
      simp [withDraw, draws, expected, Aqm.rampDecision, Aqm.queueByteSumRepresentable,
        cfg, hmax, Nat.not_le_of_gt over, over, action]
    rw [ite_eq_right over]
    have cap : q.val + n.val ≤ p.capacity_bytes.val := hv ▸ Nat.le_of_not_gt over
    cases data with
    | false =>
      simp [withDraw, draws, expected, Aqm.rampDecision, Aqm.queueByteSumRepresentable,
        cfg, hmax, Nat.not_lt_of_ge cap, action]
    | true =>
      simp only [ite_true]
      by_cases low : depth.val < p.kmin_bytes.val
      · rw [ite_eq_left low]
        rw [hv] at low
        simp [withDraw, draws, expected, Aqm.rampDecision, Aqm.queueByteSumRepresentable,
          cfg, hmax, Nat.not_lt_of_ge cap, low, Nat.not_le_of_gt low, action]
      rw [ite_eq_right low]
      have hmin := Nat.le_of_not_gt low
      by_cases high : p.kmax_bytes.val ≤ depth.val
      · rw [ite_eq_left high]
        rw [hv] at high low
        simp [withDraw, draws, expected, Aqm.rampDecision, Aqm.queueByteSumRepresentable,
          cfg, hmax, Nat.not_lt_of_ge cap, low, high, Nat.not_lt_of_ge high, action]
      rw [ite_eq_right high]
      have hmax' := Nat.lt_of_not_ge high
      obtain ⟨w, hw, wv, _⟩ := success (U64.sub_spec (hmin.trans hmax'.le))
      obtain ⟨x, hx, xv, _⟩ := success (U64.sub_spec hmin)
      obtain ⟨s, hs, sv⟩ := wide_product p.pmax_denominator w
      obtain ⟨b, hb, bv⟩ := wide_product p.pmax_numerator x
      rw [wv] at sv
      rw [xv, hv] at bv
      rw [hv] at hmin hmax' high low
      simp only [hw, hx, hs, hb, bind_ok]
      have inside : draws (cfg p) true q.val n.val := by
        simp [draws, cfg, cap, hmin, hmax']
      rw [withDraw, ite_eq_left inside]
      apply congrArg (fun k : U64 → Result EcnRampAction => f.call_once d () >>= k)
      funext u
      rw [high_product, sv, bv]
      simp [expected, Aqm.rampDecision, Aqm.queueByteSumRepresentable, cfg, hmax,
        Nat.not_lt_of_ge cap, low, high, span]
      erw [apply_ite action]
      rfl

private theorem no_draw (c : Aqm.RampConfig) (data : Bool) (q n u : Nat)
    (h : ¬ draws c data q n) :
    expected c data q n 0 = expected c data q n u := by
  unfold expected Aqm.rampDecision
  cases data with
  | false => simp
  | true =>
    simp [draws] at h
    simp
    split_ifs <;> first | rfl | omega

/-- Minimal success condition for an arbitrary supplied draw. No hypothesis
    on the callback or on the policy is needed on the early-return paths. -/
theorem decision_refines {T : Type} (f : core.ops.function.FnOnce T Unit U64)
    (p : model.EcnRampPolicy) (q n : U64) (data : Bool) (d : T) (u : U64)
    (h : draws (cfg p) data q.val n.val →
      f.call_once d () = ok u ∧ u.val * span (cfg p) ≤ U128.max) :
    ecn_ramp_decision f p q n data d =
      ok (action (Aqm.rampDecision (cfg p) data q.val n.val u.val)) := by
  rw [decision_exact, withDraw]
  split
  · rename_i hdraw
    obtain ⟨hu, fits⟩ := h hdraw
    simp only [hu, bind_ok, ite_eq_left fits, expected]
  · rename_i hdraw
    exact congrArg ok (no_draw _ _ _ _ _ hdraw)

/-- A validated span makes multiplication safe for every word. -/
theorem draw_product_fits {c : Aqm.RampConfig} (valid : c.wellFormed) (u : U64) :
    u.val * span c ≤ U128.max := by
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := (well_formed c).mp valid
  apply mul_fits <;> rw [U64.max_eq]
  · exact U64.le_max u
  · exact h

end EcnProof
