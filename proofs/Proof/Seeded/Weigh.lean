import Proof.Seeded.Model

namespace SeededProof

open Aeneas Aeneas.Std Result Protocols RustSeeded SeededSpec

/-- `ZIPF_SCALE` is `2^40`. -/
theorem zipf_scale : ∃ z, seeded_matrix.ZIPF_SCALE = ok z ∧ z.val = zipfScale := by
  unfold seeded_matrix.ZIPF_SCALE
  obtain ⟨z, hz, zv, _⟩ := success (U64.ShiftLeft_IScalar_spec 1#u64 40#i32 (by decide) (by decide))
  exact ⟨z, hz, by rw [zv]; simp [U64.size, U64.numBits, zipfScale]⟩

/-- The weights by expert of a popularity order. -/
def weightsOf (self : seeded_matrix.SeededAllToAll) (order : Slice U64) : List Nat :=
  (vals order.val).map (weight (skewOf self.skew))

private theorem with_skew (self : seeded_matrix.SeededAllToAll) (r : seeded_matrix.RoutingSkew)
    (h : self.skew = r) : { self with skew := r } = self := by
  subst h
  rfl

private theorem weightsOf_length (self : seeded_matrix.SeededAllToAll) (order : Slice U64) :
    (weightsOf self order).length = order.length := by
  simp [weightsOf, vals, Slice.length]

private theorem weightsOf_get (self : seeded_matrix.SeededAllToAll) (order : Slice U64) (i : Nat)
    (h : i < order.length) :
    (weightsOf self order)[i]'(by rw [weightsOf_length]; exact h) =
      weight (skewOf self.skew) (order.val[i]'h).val := by
  simp [weightsOf, vals]

private theorem pre_le_sum (ws : List Nat) (k : Nat) : pre ws k ≤ ws.sum :=
  (List.take_sublist k ws).sum_le_sum (fun a _ => Nat.zero_le a)

private theorem pre_succ (ws : List Nat) (k : Nat) (h : k < ws.length) :
    pre ws (k + 1) = pre ws k + ws[k] := List.sum_take_succ ws k h

private theorem weigh_loop_refines (self : seeded_matrix.SeededAllToAll) (order : Slice U64)
    (bounded : ∀ x ∈ order.val, x.val + 1 < word)
    (cum : alloc.vec.Vec U64) (total : U64) (index : Usize)
    (hi : index.val ≤ order.length)
    (ht : total.val = pre (weightsOf self order) index.val)
    (hc : vals cum.val = (List.range index.val).map fun e => pre (weightsOf self order) (e + 1)) :
    ∃ res c, seeded_matrix.SeededAllToAll.weigh_loop self order cum total index = ok (res, c) ∧
      (word ≤ (weightsOf self order).sum → res = .Err ()) ∧
      ((weightsOf self order).sum < word → ∃ t, res = .Ok t ∧
        t.val = (weightsOf self order).sum ∧ vals c.val = cumulative (weightsOf self order)) := by
  rw [seeded_matrix.SeededAllToAll.weigh_loop.eq_def]
  have wlen := weightsOf_length self order
  by_cases h : index.val < order.length
  · have lt : index < Slice.len order := (UScalar.lt_equiv _ _).mpr (by simpa [Slice.length] using h)
    have next := pre_succ (weightsOf self order) index.val (by rw [wlen]; exact h)
    have get := weightsOf_get self order index.val h
    simp only [lt, ↓reduceIte]
    cases hs : self.skew
    -- Uniform: the weight is one.
    have wv : (1#u64).val = (weightsOf self order)[index.val]'(by rw [wlen]; exact h) := by
      rw [get, hs]
      rfl
    simp only [bind_ok, uncurry_apply_pair]
    rw [with_skew self _ hs]
    generalize (1#u64) = w at wv ⊢
    -- Zipf1: the integer Zipf weight of the expert's popularity.
    rotate_left
    obtain ⟨p, hp, pv⟩ := success (Slice.index_usize_spec order index h)
    have pb : p.val + 1 < word := bounded p (by rw [pv]; exact List.getElem_mem _)
    obtain ⟨q, hq, qv⟩ := success (U64.add_spec (x := p) (y := 1#u64)
      (by simp only [U64.max, U64.numBits, UScalarTy.U64_numBits_eq]; unfold word at pb; simp; omega))
    obtain ⟨z, hz, zv⟩ := zipf_scale
    obtain ⟨w, hw, wdiv⟩ := success (U64.div_spec z (y := q) (by simp at qv; omega))
    have wv : w.val = (weightsOf self order)[index.val]'(by rw [wlen]; exact h) := by
      simp at qv
      rw [get, hs, wdiv, zv, qv, ← pv]
      rfl
    simp only [hp, bind_ok, hq, hz, hw, uncurry_apply_pair]
    rw [with_skew self _ hs]
    all_goals
      have hcheck := U64.checked_add_bv_spec total w
      cases hsum : U64.checked_add total w with
      | none =>
        rw [hsum] at hcheck
        refine ⟨.Err (), cum, ?_, fun _ => rfl, fun small => ?_⟩
        · simp only [lift, bind_ok, core.option.Option.ok_or_none,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          simp
        · exfalso
          have := pre_le_sum (weightsOf self order) (index.val + 1)
          simp only [U64.max, U64.numBits, UScalarTy.U64_numBits_eq] at hcheck
          unfold word at small
          omega
      | some z =>
        rw [hsum] at hcheck
        obtain ⟨_, zv, _⟩ := hcheck
        have room : cum.val.length < Usize.max := by
          have := congrArg List.length hc
          simp [vals] at this
          have := order.property
          unfold Slice.length at h
          omega
        obtain ⟨c1, hpush, cv⟩ := success (alloc.vec.Vec.push_spec cum z room)
        obtain ⟨i1, hi1, i1v⟩ := success (Usize.add_spec (x := index) (y := 1#usize)
          (by have := order.property; unfold Slice.length at h; simp; omega))
        simp at i1v
        obtain ⟨res, c, run, bad, good⟩ := weigh_loop_refines self order bounded c1 z i1
          (by omega) (by rw [zv, i1v, next, ← ht, wv])
          (by rw [cv, i1v, List.range_succ, List.map_append, ← hc]
              simp [vals, zv, ht, wv, next])
        refine ⟨res, c, ?_, bad, good⟩
        simp only [lift, bind_ok, core.option.Option.ok_or_some,
          core.result.Result.Insts.CoreOpsTry.branch, hpush, hi1, run]
  · have nlt : ¬ index < Slice.len order := fun l =>
      h (by simpa [Slice.length] using (UScalar.lt_equiv _ _).mp l)
    have eq : index.val = (weightsOf self order).length := by omega
    refine ⟨.Ok total, cum, by simp only [nlt, ↓reduceIte], fun big => ?_, fun _ => ?_⟩
    · exfalso
      have := total.hmax
      rw [ht, eq, pre, List.take_length] at this
      simp only [UScalarTy.U64_numBits_eq] at this
      unfold word at big
      omega
    · refine ⟨total, rfl, by rw [ht, eq, pre, List.take_length], ?_⟩
      rw [hc, eq]
      rfl
termination_by order.length - index.val
decreasing_by all_goals (have one : (1#usize).val = 1 := rfl; omega)

/-- The extracted weights: cumulative sums, and a refusal exactly when the
total weight reaches `2^64`. -/
theorem weigh_refines (self : seeded_matrix.SeededAllToAll) (order : Slice U64)
    (cum : alloc.vec.Vec U64) (empty : cum.length = 0) (bounded : ∀ x ∈ order.val, x.val + 1 < word) :
    let ws := (vals order.val).map (weight (skewOf self.skew))
    ∃ res c, seeded_matrix.SeededAllToAll.weigh self order cum = ok (res, c) ∧
      (word ≤ ws.sum → res = .Err ()) ∧
      (ws.sum < word → ∃ total, res = .Ok total ∧ total.val = ws.sum ∧ vals c.val = cumulative ws) := by
  intro ws
  have hcv : vals cum.val = [] := by
    simp [vals]
    simpa [alloc.vec.Vec.length] using empty
  obtain ⟨res, c, run, bad, good⟩ := weigh_loop_refines self order bounded cum 0#u64 0#usize
    (by simp) (by simp [pre]) (by simp [hcv])
  exact ⟨res, c, by simpa only [seeded_matrix.SeededAllToAll.weigh] using run, bad, good⟩

end SeededProof
