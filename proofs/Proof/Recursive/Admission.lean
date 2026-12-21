import Proof.Recursive.Layout

namespace RecursiveProof

open Aeneas Aeneas.Std Result Protocols RustRecursive RecursiveSpec

/-! ## Rank halving and stage limits

The loop maintains n = size × 2^k. A non-unit odd factor witnesses a
non-power of two. Otherwise the rank bound alone suffices for the two
checked intermediate products, before testing the narrower stage limit. -/

theorem max32 : core.num.U32.MAX.val = 2^32-1 := by
  simp [core.num.U32.MAX]
  decide

private theorem count_product (n : U64) (k : U32) (hn : n.val < 2^32) (hk : k.val < 32) :
    ∃ z, n * (UScalar.cast .U64 k) = ok z ∧ z.val = n.val * k.val ∧ z.val ≤ 2^32 * 32 := by
  have small := Nat.mul_le_mul hn.le hk.le
  obtain ⟨z,eq,val⟩ := success (U64.mul_spec (x := n) (y := UScalar.cast .U64 k)
    (by rw [widen, U64.max_eq]; omega))
  rw [widen] at val
  exact ⟨z,eq,val,val.symm ▸ small⟩

private theorem count_limit (op : Op) (n : U64) (k : U32)
    (hn : n.val < 2^32) (hk : k.val < 32) :
    (do
      let phases ← if op == .allReduce then ok 2#u64 else ok 1#u64
      let i ← lift (UScalar.cast .U64 k)
      let i1 ← n * i
      let i2 ← i1 * phases
      let i3 ← lift (UScalar.cast .U64 core.num.U32.MAX)
      if i2 > i3 then ok none else ok (some k)) =
    ok (if op.phases.length * n.val * k.val < 2^32 then some k else none) := by
  obtain ⟨z,eq,val,small⟩ := count_product n k hn hk
  let phases := if op == .allReduce then 2#u64 else 1#u64
  have np : phases.val = op.phases.length := by cases op <;> rfl
  have bp : phases.val ≤ 2 := by rw [np]; cases op <;> decide
  obtain ⟨w,mul,wv⟩ := success (U64.mul_spec (x := z) (y := phases) (by
    have := Nat.mul_le_mul small bp
    rw [U64.max_eq]; omega))
  have cmp : w > UScalar.cast .U64 core.num.U32.MAX ↔
      ¬ op.phases.length * n.val * k.val < 2^32 := by
    change w.val > (UScalar.cast .U64 core.num.U32.MAX).val ↔ _
    rw [widen, max32, wv, np, val, Nat.mul_comm (n.val * k.val), ← Nat.mul_assoc]
    omega
  have hp : (if op == .allReduce then ok 2#u64 else ok 1#u64) = ok phases := by
    cases op <;> rfl
  simp only [hp, lift, bind_ok, eq, mul, cmp]
  split <;> simp_all

private theorem odd_factor {size n k : Nat} (hs : 1 < size) (ho : size % 2 ≠ 0)
    (inv : n = size * 2^k) : n ≠ 2^n.log2 := by
  intro pow
  have lt : k < n.log2 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [← pow, inv]
    simpa using Nat.mul_lt_mul_of_pos_right hs (Nat.two_pow_pos k)
  have eq : size = 2^(n.log2-k) :=
    Nat.mul_right_cancel (Nat.two_pow_pos k)
      (inv.symm.trans (pow.trans (Nat.pow_sub_mul_pow 2 lt.le).symm))
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show n.log2-k ≠ 0 by omega)
  exact ho (by rw [eq, hm, Nat.pow_succ', Nat.mul_mod_right])

theorem depth_loop_refines (op : Op) (n size : U64) (k : U32) (hn : n.val < 2^32)
    (hs : 0 < size.val) (inv : n.val = size.val * 2^k.val) :
    ∃ out, recursive.depth_loop n (op == .allReduce) size k = ok out ∧
      out.map (·.val) = if n.val = 2^n.val.log2 ∧ op.phases.length * n.val * n.val.log2 < 2^32
        then some n.val.log2 else none := by
  have kb : k.val < 32 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    apply Nat.lt_of_le_of_lt _ hn
    rw [inv]
    exact Nat.le_mul_of_pos_left _ hs
  rw [recursive.depth_loop.eq_def]
  by_cases more : 1 < size.val
  · rw [ite_eq_left (show size > 1#u64 from more)]
    obtain ⟨r,rem,rv⟩ := success (U64.rem_spec size (y := 2#u64) (by decide))
    change r.val = size.val % 2 at rv
    simp only [rem, bind_ok]
    by_cases even : r = 0#u64
    · have he : size.val % 2 = 0 := by rw [← rv, even]; rfl
      obtain ⟨q,div,qv⟩ := UScalar.div_spec size (y := 2#u64) (by decide)
      obtain ⟨j,add,jv⟩ := success (U32.add_spec (x := k) (y := 1#u32) (by scalar_tac))
      change q.val = size.val / 2 at qv
      change j.val = k.val + 1 at jv
      have next : n.val = q.val * 2^j.val := by
        rw [jv, Nat.pow_succ', ← Nat.mul_assoc, show q.val * 2 = size.val by omega, ← inv]
      simp only [even, div, add, bind_ok]
      exact depth_loop_refines op n q j hn (by omega) next
    · have ho : size.val % 2 ≠ 0 := fun eq => even (UScalar.eq_of_val_eq (rv.trans eq))
      exact ⟨none, by simp [even], by simp [odd_factor more ho inv]⟩
  · rw [ite_eq_right (show ¬size > 1#u64 from more), count_limit op n k hn kb]
    rw [show size.val = 1 by omega, Nat.one_mul] at inv
    have log : n.val.log2 = k.val := by rw [inv,Nat.log2_two_pow]
    refine ⟨_,rfl,?_⟩
    rw [log]
    simp only [and_iff_right inv]
    split <;> rfl
termination_by size.val
decreasing_by omega

/-- Exact admission, including zero, bounds, non-power-of-two count,
non-integral block size and stage count overflow, before any allocation. -/
theorem depth_refines (op : Op) (n total : U64) :
    ∃ out, recursive.depth n total (op == .allReduce) = ok out ∧
      out.map (·.val) = if (Profile.mk op n.val total.val).fits
        then some n.val.log2 else none := by
  have ht : total.val < 2^64 := by scalar_tac
  have hn : n = 0#u64 ↔ n.val = 0 := by scalar_tac
  have hb : n > UScalar.cast .U64 core.num.U32.MAX ↔ ¬n.val < 2^32 := by
    change n.val > (UScalar.cast .U64 core.num.U32.MAX).val ↔ _
    rw [widen,max32]; omega
  have hz : total = 0#u64 ↔ total.val = 0 := by scalar_tac
  simp only [recursive.depth, lift, bind_ok, hn, hb, hz, fits_iff, Profile.count, Profile.depth]
  by_cases zero : n.val = 0
  · simp [zero]
  by_cases big : n.val < 2^32
  · have pos := Nat.pos_of_ne_zero zero
    by_cases empty : total.val = 0
    · simp only [zero,big,empty,not_true_eq_false,↓reduceIte]; simp
    obtain ⟨r,rem,rv⟩ := success (U64.rem_spec total (y := n) zero)
    have div : r = 0#u64 ↔ n.val ∣ total.val := by
      rw [UScalar.eq_equiv, rv, Nat.dvd_iff_mod_eq_zero]; rfl
    simp only [zero,big,not_true_eq_false,empty,↓reduceIte,rem,bind_ok,pos,
      Nat.pos_of_ne_zero empty,ht,true_and,bne_iff_ne,ne_eq,div]
    by_cases divides : n.val ∣ total.val
    · simp only [divides,true_and,not_true_eq_false,↓reduceIte]
      exact depth_loop_refines op n n 0#u32 big pos (by simp)
    · simp [divides]
  · simp only [zero,big,not_false_eq_true,↓reduceIte]; simp

private theorem expected_count (op : Op) (z : U64) (small : z.val ≤ 2^32 * 32) :
    ∃ c, (if op == .allReduce then 2#u64 * z else ok z) = ok c ∧
      c.val = op.phases.length * z.val := by
  cases op with
  | allReduce => exact success (U64.mul_spec (x := 2#u64) (y := z) (by scalar_tac))
  | reduceScatter | allGather => exact ⟨z,rfl,Nat.one_mul z.val |>.symm⟩

/-- A stored schedule must have at least one round and exactly its
declared number of positions. A singleton leaves no rows to import. -/
theorem judge_refines (op : Op) (n : U32) (total stages : U64) :
    let p := Profile.mk op n.val total.val
    ∃ out, validate.recursive.judge n total (op == .allReduce) stages = ok out ∧
      out.map (·.val) = if p.fits = true ∧ 0 < p.depth ∧ stages.val = p.count
        then some p.depth else none := by
  intro p
  let wide := UScalar.cast .U64 n
  have wn : wide.val = n.val := widen n
  obtain ⟨out,depth,verdict⟩ := depth_refines op wide total
  rw [wn] at verdict
  change out.map (·.val) = if p.fits then some p.depth else none at verdict
  unfold wide at depth
  simp only [validate.recursive.judge, lift, bind_ok, depth]
  cases out with
  | none =>
    have hf : p.fits = false := by simpa using verdict
    simp [hf]
  | some k =>
    have hf : p.fits = true := by
      cases hf : p.fits <;> simp [hf] at verdict ⊢
    have hk : k.val = p.depth := by simpa [hf] using verdict
    have kb : k.val < 32 := hk ▸ depth_bound hf
    obtain ⟨z,mul,zv,small⟩ := count_product wide k (by rw [wn]; scalar_tac) kb
    obtain ⟨c,expected,cv⟩ := expected_count op z small
    have pos : k > 0#u32 ↔ 0 < p.depth := by rw [← hk]; scalar_tac
    have count : stages = c ↔ stages.val = p.count := by
      rw [UScalar.eq_equiv,cv,zv,wn,hk,← Nat.mul_assoc]
      rfl
    unfold wide at mul
    simp only [mul,bind_ok,pos,hf,true_and]
    by_cases hp : 0 < p.depth
    · simp only [hp,↓reduceIte,expected,bind_ok,count,true_and]
      split <;> simp [hk]
    · simp [hp]

end RecursiveProof
