import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Proof.Wfq.Model

/-! # The shipped WFQ arithmetic is exact

`WfqProof.Exact` states what the WFQ proofs need of the arithmetic. Here it
is proved of the production adapter, `scalar::wfq::Exact`, over the
extracted source of `num-rational`. Only the natural numbers below it
(`num-bigint`) are modelled. -/

namespace DispatchProof.Rational

open Aeneas Aeneas.Std Result RustTime WfqProof

abbrev integer := num_bigint.biguint.BigUint.Insts.Num_integerIntegerParseBigIntError
abbrev clone := num_bigint.biguint.BigUint.Insts.CoreCloneClone

section
open num_bigint.biguint.BigUint.Insts
variable (a b : Nat)

private theorem eqOp : CoreCmpPartialEqBigUint.eq a b = ok (decide (a = b)) := by
  simp only [CoreCmpPartialEqBigUint.eq]; congr 1
private theorem isZero : Num_traitsIdentitiesZero.is_zero a = ok (decide (a = 0)) := by
  simp only [Num_traitsIdentitiesZero.is_zero]; congr 1
private theorem subOp (h : b ≤ a) : CoreOpsArithSubBigUintBigUint.sub a b = ok (a - b) := by
  rw [CoreOpsArithSubBigUintBigUint.sub, ite_eq_left (Nat.ble_eq.mpr h)]; rfl
private theorem divOp (h : 0 < b) : CoreOpsArithDivBigUintBigUint.div a b = ok (a / b) := by
  rw [CoreOpsArithDivBigUintBigUint.div, ite_eq_right (by simpa using h.ne')]; rfl
private theorem floorOp (h : 0 < b) :
    Num_integerIntegerParseBigIntError.div_mod_floor a b = ok (a / b, a % b) := by
  rw [Num_integerIntegerParseBigIntError.div_mod_floor, Num_integerIntegerParseBigIntError.div_rem,
    ite_eq_right (by simpa using h.ne')]; rfl
private theorem ofLess : compareOfLessAndEq a b = compare a b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · rw [Nat.compare_eq_lt.mpr h]; simp [compareOfLessAndEq, h]
  · subst h; simp [compareOfLessAndEq]
  · rw [Nat.compare_eq_gt.mpr h]; simp [compareOfLessAndEq, h.ne', Nat.not_lt.mpr h.le]
private theorem cmpOp : CoreCmpOrd.cmp a b = ok (compare a b) := by
  rw [CoreCmpOrd.cmp, ofLess]
private theorem ltOp : core.cmp.PartialOrd.lt.default CoreCmpPartialOrdBigUint.partial_cmp a b =
    ok (decide (a < b)) := by
  have some' : CoreCmpPartialOrdBigUint.partial_cmp a b = ok (some (compare a b)) := by
    rw [CoreCmpPartialOrdBigUint.partial_cmp, ofLess]
  rcases Nat.lt_trichotomy a b with h | h | h
  · simp [core.cmp.PartialOrd.lt.default, core.cmp.PartialOrd.lt_body, some', h,
      Nat.compare_eq_lt.mpr h]
  · subst h; simp [core.cmp.PartialOrd.lt.default, core.cmp.PartialOrd.lt_body, some']
  · simp [core.cmp.PartialOrd.lt.default, core.cmp.PartialOrd.lt_body, some', h.le,
      Nat.compare_eq_gt.mpr h]
end

/-- A fraction is reduced to an equal one with a positive denominator. -/
theorem new (n d : Nat) (pos : 0 < d) :
    Represents (num_rational.Ratio.new clone integer n d) ((n : Rat) / d) := by
  have dq : (d : Rat) ≠ 0 := by exact_mod_cast pos.ne'
  by_cases zero : n = 0
  · refine ⟨⟨0, 1⟩, ?_, by simp [Good], by simp [rat, zero]⟩
    simp [num_rational.Ratio.new, num_rational.Ratio.new_raw, num_rational.Ratio.reduce, zero, isZero,
      pos.ne', massert, num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.set_one]
  by_cases same : n = d
  · refine ⟨⟨1, 1⟩, ?_, by simp [Good], by simp [rat, same, dq]⟩
    simp [num_rational.Ratio.new, num_rational.Ratio.new_raw, num_rational.Ratio.reduce, same, isZero,
      eqOp, pos.ne', massert, num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.set_one,
      num_rational.Ratio.Insts.Num_traitsIdentitiesOne.set_one]
  have g : 0 < Nat.gcd n d := Nat.gcd_pos_of_pos_right _ pos
  have gq : (Nat.gcd n d : Rat) ≠ 0 := by exact_mod_cast g.ne'
  refine ⟨⟨n / Nat.gcd n d, d / Nat.gcd n d⟩, ?_, Nat.div_pos (Nat.gcd_le_right _ pos) g, ?_⟩
  · simp [num_rational.Ratio.new, num_rational.Ratio.new_raw, num_rational.Ratio.reduce, zero, same,
      isZero, eqOp, pos.ne', massert, num_rational.Ratio.reduce.replace_with, core.mem.replace, ltOp,
      num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.zero,
      num_bigint.biguint.BigUint.Insts.Num_integerIntegerParseBigIntError.gcd,
      num_rational.Ratio.reduce.closure.Insts.CoreOpsFunctionFnOnceTupleTT.call_once,
      num_rational.Ratio.reduce.closure_1.Insts.CoreOpsFunctionFnOnceTupleTT.call_once, divOp _ _ g,
      num_bigint.biguint.BigUint.Insts.CoreCloneClone.clone]
  · simp only [rat]
    rw [Nat.cast_div (Nat.gcd_dvd_left _ _) gq, Nat.cast_div (Nat.gcd_dvd_right _ _) gq]
    field_simp

private theorem scale {a b c : Nat} (pos : 0 < c) : compare (a * c) (b * c) = compare a b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · rw [Nat.compare_eq_lt.mpr h, Nat.compare_eq_lt.mpr (Nat.mul_lt_mul_of_pos_right h pos)]
  · rw [h]; simp
  · rw [Nat.compare_eq_gt.mpr h, Nat.compare_eq_gt.mpr (Nat.mul_lt_mul_of_pos_right h pos)]

private theorem shift (a b c : Nat) : compare (c + a) (c + b) = compare a b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · rw [Nat.compare_eq_lt.mpr h, Nat.compare_eq_lt.mpr (by omega)]
  · rw [h]; simp
  · rw [Nat.compare_eq_gt.mpr h, Nat.compare_eq_gt.mpr (by omega)]

/-- Cross multiplication decides the order, by the library's continued
fraction. Its denominators fall at each step. -/
theorem order (d : Nat) : ∀ (n m e : Nat), 0 < d → 0 < e →
    num_rational.Ratio.Insts.CoreCmpOrd.cmp clone integer ⟨n, d⟩ ⟨m, e⟩ =
      ok (compare (n * e) (m * d)) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro n m e dp ep
    rw [num_rational.Ratio.Insts.CoreCmpOrd.cmp]
    simp only [eqOp, isZero, cmpOp, ltOp, bind_ok, floorOp _ _ dp, floorOp _ _ ep,
      num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.zero, Nat.not_lt_zero,
      decide_false, Bool.false_eq_true, ite_false]
    by_cases same : d = e
    · subst same
      simp [scale dp]
    by_cases top : n = m
    · subst top
      by_cases zero : n = 0
      · simp [same, zero]
      · have : 0 < n := by omega
        simp [same, zero, core.cmp.Ordering.reverse, Nat.mul_comm n, scale this, Nat.compare_swap]
    simp only [same, top, decide_false, Bool.false_eq_true, ite_false]
    have nq := Nat.div_add_mod n d
    have mq := Nat.div_add_mod m e
    have nr := Nat.mod_lt n dp
    have mr := Nat.mod_lt m ep
    generalize n / d = q, n % d = r, m / e = k, m % e = t at *
    subst nq mq
    rcases Nat.lt_trichotomy q k with h | h | h
    · have : (d * q + r) * e < (e * k + t) * d := by
        have : d * q + r < d * k := by nlinarith
        nlinarith [Nat.mul_lt_mul_of_pos_right this ep, Nat.zero_le (t * d)]
      simp [Nat.compare_eq_lt.mpr h, Nat.compare_eq_lt.mpr this]
    · subst h
      have split : compare ((d * q + r) * e) ((e * q + t) * d) = compare (r * e) (t * d) := by
        rw [show (d * q + r) * e = d * q * e + r * e by ring,
          show (e * q + t) * d = d * q * e + t * d by ring, shift]
      rw [split]
      by_cases rz : r = 0 <;> by_cases tz : t = 0
      · simp [rz, tz]
      · have : 0 < t * d := Nat.mul_pos (by omega) dp
        simp [rz, tz, Nat.compare_eq_lt.mpr this]
      · have : 0 < r * e := Nat.mul_pos (by omega) ep
        simp [rz, tz, Nat.compare_eq_gt.mpr this]
      · simp [rz, tz, num_rational.Ratio.new_raw, num_bigint.biguint.BigUint.Insts.CoreCloneClone.clone,
          ih r nr d e t (by omega) (by omega), core.cmp.Ordering.reverse, Nat.compare_swap,
          Nat.mul_comm]
    · have : (e * k + t) * d < (d * q + r) * e := by
        have : e * k + t < e * q := by nlinarith
        nlinarith [Nat.mul_lt_mul_of_pos_right this dp, Nat.zero_le (r * e)]
      simp [Nat.compare_eq_gt.mpr h, Nat.compare_eq_gt.mpr this]

private theorem cross {x y : Q} (gx : Good x) (gy : Good y) :
    compare (x.numer * y.denom) (y.numer * x.denom) = compare (rat x) (rat y) := by
  have dx : (0 : Rat) < x.denom := by exact_mod_cast gx
  have dy : (0 : Rat) < y.denom := by exact_mod_cast gy
  have less : rat x < rat y ↔ x.numer * y.denom < y.numer * x.denom := by
    rw [rat, rat, div_lt_div_iff₀ dx dy]; exact_mod_cast Iff.rfl
  have more : rat y < rat x ↔ y.numer * x.denom < x.numer * y.denom := by
    rw [rat, rat, div_lt_div_iff₀ dy dx]; exact_mod_cast Iff.rfl
  rcases lt_trichotomy (rat x) (rat y) with h | h | h
  · rw [compare_lt_iff_lt.mpr h, Nat.compare_eq_lt.mpr (less.mp h)]
  · rw [compare_eq_iff_eq.mpr h, Nat.compare_eq_eq.mpr]
    exact Nat.le_antisymm (Nat.not_lt.mp (mt more.mpr h.symm.not_lt))
      (Nat.not_lt.mp (mt less.mpr h.not_lt))
  · rw [compare_gt_iff_gt.mpr h, Nat.compare_eq_gt.mpr (more.mp h)]

/-- The library's comparison is the comparison of the rational values. -/
theorem compared {x y : Q} (gx : Good x) (gy : Good y) :
    num_rational.Ratio.Insts.CoreCmpOrd.cmp clone integer x y = ok (compare (rat x) (rat y)) := by
  rw [← cross gx gy]; exact order x.denom x.numer y.numer y.denom gx gy

private theorem ran {α : Type} {r : Result α} {p : α → Prop} (h : WP.spec r p) :
    ∃ v, r = ok v ∧ p v := by
  cases r with
  | ret v => exact ⟨v, rfl, (WP.spec_ok v).mp h⟩
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

private theorem again (x : Q) : num_rational.Ratio.Insts.CoreCloneClone.clone clone x = ok x := by
  simp [num_rational.Ratio.Insts.CoreCloneClone.clone,
    num_bigint.biguint.BigUint.Insts.CoreCloneClone.clone]

private theorem combine {n d k : Nat} (dp : 0 < d) (dvd : d ∣ k) (kp : 0 < k) :
    ((n * (k / d) : Nat) : Rat) / k = (n : Rat) / d := by
  have dq : (d : Rat) ≠ 0 := by exact_mod_cast dp.ne'
  have kq : (k : Rat) ≠ 0 := by exact_mod_cast kp.ne'
  rw [Nat.cast_mul, Nat.cast_div dvd dq]; field_simp

theorem add {x y : Q} (gx : Good x) (gy : Good y) :
    Represents (SharedARatio.Insts.CoreOpsArithAddRatioRatio.add clone integer x y)
      (rat x + rat y) := by
  simp only [SharedARatio.Insts.CoreOpsArithAddRatioRatio.add, again, bind_ok,
    num_rational.Ratio.Insts.CoreOpsArithAddRatioRatio.add, eqOp]
  by_cases same : x.denom = y.denom
  · simp only [same, decide_true, ite_true, num_bigint.biguint.BigUint.Insts.CoreOpsArithAddBigUintBigUint.add,
      bind_ok]
    have := new (x.numer + y.numer) y.denom gy
    rwa [Nat.cast_add, add_div, show (x.numer : Rat) / y.denom = rat x by rw [rat, same]] at this
  · have k : 0 < Nat.lcm x.denom y.denom := Nat.lcm_pos gx gy
    simp only [same, decide_false, Bool.false_eq_true, ite_false, bind_ok, divOp _ _ gx, divOp _ _ gy,
      num_bigint.biguint.BigUint.Insts.Num_integerIntegerParseBigIntError.lcm,
      num_bigint.biguint.BigUint.Insts.CoreCloneClone.clone,
      num_bigint.biguint.BigUint.Insts.CoreOpsArithMulBigUintBigUint.mul,
      num_bigint.biguint.BigUint.Insts.CoreOpsArithAddBigUintBigUint.add]
    have := new (x.numer * (Nat.lcm x.denom y.denom / x.denom) +
      y.numer * (Nat.lcm x.denom y.denom / y.denom)) _ k
    rwa [Nat.cast_add, add_div, combine gx (Nat.dvd_lcm_left _ _) k,
      combine gy (Nat.dvd_lcm_right _ _) k] at this

theorem sub {x y : Q} (gx : Good x) (gy : Good y) (le : rat y ≤ rat x) :
    Represents (SharedARatio.Insts.CoreOpsArithSubSharedBRatioRatio.sub clone integer x y)
      (rat x - rat y) := by
  have dx : (0 : Rat) < x.denom := by exact_mod_cast gx
  have dy : (0 : Rat) < y.denom := by exact_mod_cast gy
  simp only [SharedARatio.Insts.CoreOpsArithSubSharedBRatioRatio.sub, again, bind_ok,
    num_rational.Ratio.Insts.CoreOpsArithSubRatioRatio.sub, eqOp]
  by_cases same : x.denom = y.denom
  · have fits : y.numer ≤ x.numer := by
      rw [rat, rat, ← same, div_le_div_iff_of_pos_right dx] at le; exact_mod_cast le
    simp only [same, decide_true, ite_true, subOp _ _ fits, bind_ok]
    have := new (x.numer - y.numer) y.denom gy
    rwa [Nat.cast_sub fits, sub_div, show (x.numer : Rat) / y.denom = rat x by rw [rat, same]] at this
  · have k : 0 < Nat.lcm x.denom y.denom := Nat.lcm_pos gx gy
    have kq : (0 : Rat) < Nat.lcm x.denom y.denom := by exact_mod_cast k
    have fits : y.numer * (Nat.lcm x.denom y.denom / y.denom) ≤
        x.numer * (Nat.lcm x.denom y.denom / x.denom) := by
      rw [rat, rat, ← combine gx (Nat.dvd_lcm_left _ y.denom) k,
        ← combine gy (Nat.dvd_lcm_right x.denom _) k, div_le_div_iff_of_pos_right kq] at le
      exact_mod_cast le
    simp only [same, decide_false, Bool.false_eq_true, ite_false, bind_ok, divOp _ _ gx, divOp _ _ gy,
      num_bigint.biguint.BigUint.Insts.Num_integerIntegerParseBigIntError.lcm,
      num_bigint.biguint.BigUint.Insts.CoreCloneClone.clone,
      num_bigint.biguint.BigUint.Insts.CoreOpsArithMulBigUintBigUint.mul]
    rw [show num_bigint.biguint.BigUint.Insts.CoreOpsArithSubBigUintBigUint.sub (Nat.mul _ _) (Nat.mul _ _) = _ from subOp _ _ fits, bind_ok]
    have := new (x.numer * (Nat.lcm x.denom y.denom / x.denom) -
      y.numer * (Nat.lcm x.denom y.denom / y.denom)) _ k
    rwa [Nat.cast_sub fits, sub_div, combine gx (Nat.dvd_lcm_left _ _) k,
      combine gy (Nat.dvd_lcm_right _ _) k] at this

theorem mul {x : Q} (gx : Good x) (n : Nat) :
    Represents (num_rational.Ratio.Insts.CoreOpsArithMulSharedATRatio.mul clone integer x n)
      (rat x * n) := by
  have g : 0 < Nat.gcd x.denom n := Nat.gcd_pos_of_pos_left _ gx
  have gq : (Nat.gcd x.denom n : Rat) ≠ 0 := by exact_mod_cast g.ne'
  have dq : (x.denom : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt gx)
  simp only [num_rational.Ratio.Insts.CoreOpsArithMulSharedATRatio.mul, bind_ok,
    num_bigint.biguint.BigUint.Insts.CoreCloneClone.clone,
    num_rational.Ratio.Insts.CoreOpsArithMulTRatio.mul,
    num_bigint.biguint.BigUint.Insts.Num_integerIntegerParseBigIntError.gcd, divOp _ _ g,
    num_bigint.biguint.BigUint.Insts.CoreOpsArithMulBigUintBigUint.mul]
  have := new (x.numer * (n / Nat.gcd x.denom n)) (x.denom / Nat.gcd x.denom n)
    (Nat.div_pos (Nat.gcd_le_left _ gx) g)
  rw [Nat.cast_mul, Nat.cast_div (Nat.gcd_dvd_left _ _) gq, Nat.cast_div (Nat.gcd_dvd_right _ _) gq] at this
  convert this using 1
  simp only [rat]; field_simp

theorem div {x : Q} {n : Nat} (gx : Good x) (np : 0 < n) :
    Represents (num_rational.Ratio.Insts.CoreOpsArithDivTRatio.div clone integer x n) (rat x / n) := by
  have g : 0 < Nat.gcd x.numer n := Nat.gcd_pos_of_pos_right _ np
  have gq : (Nat.gcd x.numer n : Rat) ≠ 0 := by exact_mod_cast g.ne'
  have dq : (x.denom : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt gx)
  have nq : (n : Rat) ≠ 0 := by exact_mod_cast np.ne'
  simp only [num_rational.Ratio.Insts.CoreOpsArithDivTRatio.div, bind_ok,
    num_bigint.biguint.BigUint.Insts.CoreCloneClone.clone,
    num_bigint.biguint.BigUint.Insts.Num_integerIntegerParseBigIntError.gcd, divOp _ _ g,
    num_bigint.biguint.BigUint.Insts.CoreOpsArithMulBigUintBigUint.mul]
  have := new (x.numer / Nat.gcd x.numer n) (x.denom * (n / Nat.gcd x.numer n))
    (Nat.mul_pos gx (Nat.div_pos (Nat.gcd_le_right _ np) g))
  rw [Nat.cast_mul, Nat.cast_div (Nat.gcd_dvd_left _ _) gq, Nat.cast_div (Nat.gcd_dvd_right _ _) gq] at this
  convert this using 1
  simp only [rat]; field_simp

abbrev arithmetic := scalar.wfq.Exact.Insts.Days_executorScalarWfqArithmeticRatioBigUintBigUint

/-- The shipped adapter meets the whole contract of the WFQ proofs. -/
theorem exact : WfqProof.Exact arithmetic where
  zero := by
    refine ⟨⟨0, 1⟩, ?_, by simp [Good], by simp [rat]⟩
    simp [scalar.wfq.Exact.Insts.Days_executorScalarWfqArithmeticRatioBigUintBigUint.zero,
      core.convert.IntoFrom.into, num_bigint.biguint.BigUint.Insts.CoreConvertFromU8.from,
      num_rational.Ratio.from_integer, num_rational.Ratio.new_raw,
      num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.one]
  copy := again
  repeated x n := by
    obtain ⟨v, done, eq, _⟩ := ran
      (alloc.vec.from_elem_global_spec (num_rational.Ratio.Insts.CoreCloneClone clone) x n (again x))
    exact ⟨v, done, eq⟩
  fill xs x := by
    obtain ⟨v, done, _, eq⟩ := ran
      (core.slice.Slice.fill.spec (num_rational.Ratio.Insts.CoreCloneClone clone) xs x (by simp [again]))
    exact ⟨v, done, by simpa using eq⟩
  copy_slice xs := by
    obtain ⟨v, done, eq⟩ := ran
      (alloc.slice.Slice.to_vec_spec (num_rational.Ratio.Insts.CoreCloneClone clone) xs fun x _ => again x)
    exact ⟨v, done, by rw [eq]; rfl⟩
  fraction x y d pos := by
    simpa [scalar.wfq.Exact.Insts.Days_executorScalarWfqArithmeticRatioBigUintBigUint.fraction,
      num_bigint.biguint.BigUint.Insts.CoreConvertFromU64.from,
      num_bigint.biguint.BigUint.Insts.CoreOpsArithMulBigUintBigUint.mul] using new (x.val * y.val) d.val pos
  less gx gy := by
    show core.cmp.PartialOrd.lt.default
      (num_rational.Ratio.Insts.CoreCmpPartialOrdRatio.partial_cmp clone integer) _ _ = _
    simp only [core.cmp.PartialOrd.lt.default, core.cmp.PartialOrd.lt_body,
      num_rational.Ratio.Insts.CoreCmpPartialOrdRatio.partial_cmp, compared gx gy, bind_ok]
    simp [compare_lt_iff_lt]
  equal gx gy := by
    simp only [scalar.wfq.Exact.Insts.Days_executorScalarWfqArithmeticRatioBigUintBigUint.equal,
      num_rational.Ratio.Insts.CoreCmpPartialEqRatio.eq, compared gx gy, bind_ok,
      core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq, compare_eq_iff_eq]
  add gx gy := add gx gy
  sub gx gy le := sub gx gy le
  mul gx n := mul gx n
  div gx pos := div gx pos
  natural n := ⟨n.val, rfl, rfl⟩
  increase n w := ⟨n + w.val, rfl, rfl⟩

end DispatchProof.Rational
