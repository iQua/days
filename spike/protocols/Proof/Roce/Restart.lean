import Proof.Roce.Views

namespace RoceProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce LeanGuard.Days.Roce

/-- Every possible input to the extracted residual conversion satisfies the
    intrinsic precondition, including the paths where checked arithmetic overflows. -/
theorem residual_none (T : Type) (o : Option Never) :
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T o =
      ok (none : Option T) := by
  cases o with
  | none =>
    have tag : read_discriminant (none : Option Never) = 0#isize := rfl
    simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      core.intrinsics.assume, tag]
  | some v => cases v

def wordLimit (n : Nat) : Option Nat :=
  if n ≤ maxU64 then some n else none

theorem checked_limit (n : Nat) :
    (UScalar.tryMkOpt .U64 n).map UScalar.val = wordLimit n := by
  have h := UScalar.tryMkOpt_eq .U64 n
  cases e : UScalar.tryMkOpt .U64 n with
  | none =>
    rw [e] at h
    simp only [UScalar.inBounds, UScalarTy.U64_numBits_eq] at h
    rw [wordLimit, ite_eq_right (by unfold maxU64; omega)]
    rfl
  | some w =>
    rw [e] at h
    have hl : n ≤ maxU64 := by rw [← h.1]; exact U64.le_max _
    simp [wordLimit, hl, h.1]

private theorem checked_chain (n : Nat) (f : U64 → Result (Option U64)) (g : Nat → Nat)
    (hg : n ≤ g n)
    (hf : ∀ v, ∃ out, f v = ok out ∧ out.map UScalar.val = wordLimit (g v.val)) :
    ∃ out, (do
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch (UScalar.tryMkOpt .U64 n)
      match cf with
      | core.ops.control_flow.ControlFlow.Continue v => f v
      | core.ops.control_flow.ControlFlow.Break res =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual U64 res)
      = ok out ∧ out.map UScalar.val = wordLimit (g n) := by
  have h := UScalar.tryMkOpt_eq .U64 n
  cases e : UScalar.tryMkOpt .U64 n with
  | none =>
    rw [e] at h
    simp only [UScalar.inBounds, UScalarTy.U64_numBits_eq] at h
    have ho : ¬g n ≤ maxU64 := by unfold maxU64; omega
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, residual_none, wordLimit, ho]
  | some w =>
    rw [e] at h
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
    simpa only [h.1] using hf w

private theorem checked_add (x y : U64) :
    U64.checked_add x y = UScalar.tryMkOpt .U64 (x.val + y.val) := checked_word _

private theorem checked_mul (x y : U64) :
    U64.checked_mul x y = UScalar.tryMkOpt .U64 (x.val * y.val) := checked_word _

theorem restart_time_refines (r : RoceGenerator) (now : U64)
    (h : r.pacer.first_pacing_time_ns.val ≤ now.val → 0 < r.pacer.pacing_interval_ns.val) :
    ∃ t, restart_time_ns r now = ok t ∧
      t.map UScalar.val =
        wordLimit (restartTime (senderConfig r) r.pacer.first_pacing_time_ns.val now.val) := by
  simp only [restart_time_ns, restartTime, senderConfig, UScalar.lt_equiv]
  by_cases early : now.val < r.pacer.first_pacing_time_ns.val
  · have fit : r.pacer.first_pacing_time_ns.val ≤ maxU64 := U64.le_max _
    simp [early, wordLimit, fit]
  have he := Nat.le_of_not_lt early
  have hi := h he
  obtain ⟨d, hd, vd, _⟩ := success (U64.sub_spec (x := now)
    (y := r.pacer.first_pacing_time_ns) he)
  obtain ⟨q, hq, vq⟩ := success (U64.div_spec d (y := r.pacer.pacing_interval_ns)
    (Nat.ne_of_gt hi))
  rw [vd] at vq
  simp only [early, ite_false, hd, hq, lift, bind_ok, checked_add, checked_mul,
    show (1#u64).val = 1 by rfl, vq]
  refine checked_chain _ _ (fun k =>
    r.pacer.first_pacing_time_ns.val + k * r.pacer.pacing_interval_ns.val)
    ((Nat.le_mul_of_pos_right _ hi).trans (Nat.le_add_left _ _)) ?_
  intro k
  refine checked_chain _ _ (fun n => r.pacer.first_pacing_time_ns.val + n)
    (Nat.le_add_left _ _) ?_
  intro n
  refine ⟨_, rfl, ?_⟩
  rw [checked_limit, Nat.add_comm]

theorem restart_zero (r : RoceGenerator) (now : U64)
    (h : r.pacer.first_pacing_time_ns.val ≤ now.val) (hz : r.pacer.pacing_interval_ns.val = 0) :
    restart_time_ns r now = fail .divisionByZero := by
  obtain ⟨d, hd, _, _⟩ := success (U64.sub_spec (x := now)
    (y := r.pacer.first_pacing_time_ns) h)
  have hzero : r.pacer.pacing_interval_ns = 0#u64 := (UScalar.eq_equiv _ _).mpr hz
  have hdiv : d / 0#u64 = fail .divisionByZero := rfl
  simp only [restart_time_ns, UScalar.lt_equiv, Nat.not_lt_of_le h, ite_false, hd, bind_ok,
    hzero, hdiv, bind_fail]

end RoceProof
