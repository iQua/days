import Proof.FlowBound.Funs
import Proof.Words
import LeanGuard.Days.EcmpEventLog
import Batteries.Tactic.OpenPrivate

namespace FlowBoundProof
open Aeneas Aeneas.Std Result Protocols RustFlowBound.seq.increasing_uniform
open LeanGuard.Days.MechanismEventLog.EcmpLog
open private calcBoundU32 from LeanGuard.Days.EcmpEventLog

private def step (_ : Nat) (state : Nat × Nat) : Id (ForInStep (Nat × Nat)) :=
  if state.1 * state.2 < 2 ^ 32 then
    pure (.yield (state.1 * state.2, state.2 + 1))
  else pure (.done state)

private theorem reference (m : Nat) :
    calcBoundU32 m =
      let pc := Id.run (forIn (List.range' 0 16) (m, m + 1) step)
      (pc.1, pc.2 - m) := by
  simp only [calcBoundU32, _root_.Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

private theorem count_lt (p : U32) {n : Nat} (h : n.factorial ≤ p.val) : n < 13 := by
  by_contra! le
  exact Nat.not_le_of_gt (show 4294967295 < Nat.factorial 13 by decide)
    ((Nat.factorial_le le).trans (h.trans (U32.le_max p)))

/-- A growing product of n consecutive positive integers bounds n!.
    The first rejected multiplication therefore occurs within 12 trials. -/
private theorem loop (is : List Nat) (m : Nat) (p c : U32) (start : 0 < m)
    (ahead : m < c.val) (large : c.val ≤ p.val + 1)
    (value : p.val = Nat.ascFactorial m (c.val - m))
    (growth : Nat.factorial (c.val - m) ≤ p.val) (fuel : 13 ≤ c.val - m + is.length) :
    ∃ last k, calculate_bound_u32.inner_loop c p = ok (last, k) ∧
      Id.run (forIn is (p.val, c.val) step) = (last.val, k.val) ∧
      m < k.val ∧ k.val - m < 13 ∧ last.val = Nat.ascFactorial m (k.val - m) ∧
      2^32 ≤ last.val * k.val := by
  induction is generalizing c p with
  | nil =>
    have lt := count_lt p growth
    simp only [List.length_nil] at fuel
    omega
  | cons i is ih =>
    rw [calculate_bound_u32.inner_loop.eq_1, List.forIn_cons]
    have spec := U32.checked_mul_bv_spec p c
    rw [U32.max_eq] at spec
    split at spec
    · rename_i next mul
      have room : c.val + (1#u32).val ≤ U32.max := by
        have b : c.val < 4294967295 := by
          by_contra! big
          have prod := Nat.mul_le_mul (show 2 ≤ p.val by omega) big
          omega
        rw [U32.max_eq]
        change c.val + 1 ≤ _
        omega
      obtain ⟨c', hc, cv⟩ := success (U32.add_spec room)
      change c'.val = c.val + 1 at cv
      have valid : p.val * c.val < 2 ^ 32 := by omega
      have count : c'.val - m = c.val - m + 1 := by omega
      have eq : next.val = Nat.ascFactorial m (c'.val - m) := by
        rw [count, Nat.ascFactorial_succ, ← value, spec.2.1, Nat.add_sub_of_le ahead.le,
          Nat.mul_comm]
      have gr : Nat.factorial (c'.val - m) ≤ next.val := by
        rw [count, Nat.factorial_succ, spec.2.1, Nat.mul_comm p.val]
        exact Nat.mul_le_mul (by omega) growth
      have big : c'.val ≤ next.val + 1 := by
        have h := Nat.mul_le_mul_right c.val (show 1 ≤ p.val by omega)
        rw [one_mul] at h
        omega
      simp only [List.length_cons] at fuel
      have more := ih next c' (by omega) big eq gr (by omega)
      simp only [mul, lift, bind_ok, hc, step, ite_eq_left valid]
      rw [← cv, ← spec.2.1]
      exact more
    · rename_i mul
      have stop : ¬p.val * c.val < 2 ^ 32 := by omega
      refine ⟨p, c, ?_, ?_, ahead, count_lt p growth, value, by omega⟩
      · simp only [mul, lift, bind_ok]
      · simp only [step, ite_eq_right stop]
        rfl

private theorem inner (m : U32) (lo : 0 < m.val) (hi : m.val < U32.max) :
    ∃ p c, calculate_bound_u32.inner m = ok (p, c) ∧
      calcBoundU32 m.val = (p.val, c.val) ∧ 0 < c.val ∧ c.val < 13 ∧
      p.val = Nat.ascFactorial m.val c.val ∧ 2^32 ≤ p.val * (m.val + c.val) := by
  have room : m.val + (1#u32).val ≤ U32.max := hi
  obtain ⟨cur, hs, hv⟩ := success (U32.add_spec room)
  change cur.val = m.val + 1 at hv
  have count : cur.val - m.val = 1 := by omega
  obtain ⟨p, k, run, pc, pos, small, value, stop⟩ :=
    loop (List.range' 0 16) m.val m cur lo (by omega) hv.le (by simp [count, Nat.ascFactorial])
      (by rw [count]; exact lo) (by simp [count])
  obtain ⟨i, hi', iv, _⟩ := success (U32.sub_spec pos.le)
  have cast : (UScalar.cast .U8 i).val = k.val - m.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U8_numBits_eq, iv, Nat.mod_eq_of_lt (by omega)]
  refine ⟨p, UScalar.cast .U8 i, ?_, ?_, by omega, by omega, ?_, ?_⟩
  · simp only [calculate_bound_u32.inner, hs, bind_ok, run, lift]
    change (do let j ← k - m; ok (p, UScalar.cast .U8 j)) = _
    simp only [hi', bind_tc_ok]
  · rw [reference, ← hv, pc, cast]
  · rw [cast, value]
  · rw [cast, Nat.add_sub_of_le pos.le]
    exact stop

/-- The fast constant for a shuffle starting at two and the general
    loop both return the longest fitting consecutive product. -/
theorem bound (m : U32) (lo : 0 < m.val) (hi : m.val < U32.max) :
    ∃ p c, calculate_bound_u32 m = ok (p, c) ∧
      calcBoundU32 m.val = (p.val, c.val) ∧ 0 < c.val ∧ c.val < 13 ∧
      p.val = Nat.ascFactorial m.val c.val ∧ 2^32 ≤ p.val * (m.val + c.val) := by
  have yes : m > 0#u32 := lo
  have same : calculate_bound_u32 m = calculate_bound_u32.inner m := by
    simp only [calculate_bound_u32, massert, yes, ite_true, bind_ok]
    split
    · subst m
      rw [calculate_bound_u32.RESULT2]
    · rfl
  rw [same]
  exact inner m lo hi

/-- The fast branch of rand's partial_shuffle uses i+1 strictly below
    u32::MAX, even when the slice is as large as the branch permits. -/
theorem shuffle_bound (len i : Nat) (small : len < 2^32 - 1) (inside : i < len) :
    ∃ (m p : U32) (c : U8), m.val = i + 1 ∧
      calculate_bound_u32 m = ok (p, c) ∧ calcBoundU32 (i + 1) = (p.val, c.val) ∧
      0 < p.val ∧ 0 < c.val ∧ c.val < 13 ∧ 2^32 ≤ p.val * (i + 1 + c.val) := by
  have fit : i + 1 < 2 ^ UScalarTy.U32.numBits := by
    rw [UScalarTy.U32_numBits_eq]
    omega
  let m := U32.ofNatCore (i + 1) fit
  have mv : m.val = i + 1 := by simp [m]
  obtain ⟨p, c, run, pc, pos, lt, _, stop⟩ :=
    bound m (by omega) (by rw [U32.max_eq]; omega)
  rw [mv] at stop pc
  have positive : 0 < p.val := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at stop
    omega
  exact ⟨m, p, c, mv, run, pc, positive, pos, lt, stop⟩

theorem zero : calculate_bound_u32 0#u32 = fail .assertionFailure := by
  simp [calculate_bound_u32, massert]

theorem maximum : calculate_bound_u32 4294967295#u32 = fail .integerOverflow := by
  have yes : 4294967295#u32 > 0#u32 := by decide
  have ne : (4294967295#u32) ≠ 2#u32 := by decide
  have over : 4294967295#u32 + 1#u32 = fail .integerOverflow := by
    change UScalar.tryMk .U32 (4294967295 + 1) = _
    rfl
  simp [calculate_bound_u32, massert, yes, ne, calculate_bound_u32.inner, over]

end FlowBoundProof
