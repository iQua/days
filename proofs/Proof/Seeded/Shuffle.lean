import Proof.Seeded.Model

namespace SeededProof

open Aeneas Aeneas.Std Result Protocols RustSeeded SeededSpec

theorem exchange_length (xs : List Nat) (j k : Nat) : (exchange xs j k).length = xs.length := by
  simp [exchange]

theorem exchange_perm (xs : List Nat) (j k : Nat) (hj : j < xs.length) (hk : k < xs.length) :
    (exchange xs j k).Perm xs := by
  unfold exchange
  rw [getElem!_pos xs k hk, getElem!_pos xs j hj]
  exact List.set_set_perm hj hk

theorem usize_lt_word (x : Usize) : x.val < 2 ^ 64 := by
  have hx := x.hmax
  rw [UScalarTy.Usize_numBits_eq] at hx
  rcases System.Platform.numBits_eq with h | h <;> rw [h] at hx <;> omega

/-- One step of Algorithm P on a list of length `t`. -/
def step (seed t : Nat) (acc : List Nat) (d : Nat) : List Nat :=
  let j := t - 1 - d
  exchange acc j (draw seed (d + 1) (j + 1))

theorem step_def (seed t : Nat) (acc : List Nat) (d : Nat) :
    step seed t acc d = exchange acc (t - 1 - d) (draw seed (d + 1) (t - 1 - d + 1)) := rfl

theorem shuffle_eq (seed : Nat) (xs : List Nat) :
    SeededSpec.shuffle seed xs = (List.range (xs.length - 1)).foldl (step seed xs.length) xs := rfl

private theorem fold_perm (seed t : Nat) (ht : 0 < t) :
    ∀ (L acc : List Nat), acc.length = t →
      (L.foldl (step seed t) acc).Perm acc ∧ (L.foldl (step seed t) acc).length = t
  | [], acc, h => ⟨List.Perm.refl _, h⟩
  | d :: L, acc, h => by
    simp only [List.foldl_cons]
    have hj : t - 1 - d < acc.length := by omega
    have hk : draw seed (d + 1) (t - 1 - d + 1) < acc.length := by
      unfold draw
      have := Nat.mod_lt (output seed (d + 1)) (show 0 < t - 1 - d + 1 by omega)
      omega
    have perm := exchange_perm acc _ _ hj hk
    have len : (step seed t acc d).length = t := by
      unfold step
      rw [exchange_length, h]
    obtain ⟨p, l⟩ := fold_perm seed t ht L (step seed t acc d) len
    exact ⟨p.trans perm, l⟩

theorem shuffle_perm (seed : Nat) (xs : List Nat) : (SeededSpec.shuffle seed xs).Perm xs := by
  rw [shuffle_eq]
  rcases Nat.eq_zero_or_pos xs.length with h | h
  · rw [h]
    exact List.Perm.refl _
  · exact (fold_perm seed xs.length h _ xs rfl).1

theorem shuffle_length (seed : Nat) (xs : List Nat) : (SeededSpec.shuffle seed xs).length = xs.length :=
  (shuffle_perm seed xs).length_eq

@[simp] theorem vals_length (l : List U64) : (vals l).length = l.length := by
  simp [vals]

theorem vals_getElem (l : List U64) (i : Nat) (h : i < (vals l).length) :
    (vals l)[i] = (l[i]'(by simpa using h)).val := by
  simp [vals]

theorem vals_get (l : List U64) (i : Nat) (h : i < l.length) : (vals l)[i]! = l[i]!.val := by
  rw [getElem!_pos (vals l) i (by simpa using h), getElem!_pos l i h, vals_getElem]

theorem exchange_getElem (xs : List Nat) (j k i : Nat) (h : i < (exchange xs j k).length) :
    (exchange xs j k)[i] =
      if k = i then xs[j]! else if j = i then xs[k]! else xs[i]'(by simpa [exchange] using h) := by
  simp [exchange, List.getElem_set]

/-- A swap of two in-range positions exchanges their values. -/
theorem vals_swap (s s' : Slice U64) (a b : Usize) (ha : a.val < s.length) (hb : b.val < s.length)
    (len : s'.length = s.length) (atA : s'.val[a.val]! = s.val[b.val]!)
    (atB : s'.val[b.val]! = s.val[a.val]!)
    (rest : ∀ i, i ≠ a.val → i ≠ b.val → s'.val[i]! = s.val[i]!) :
    vals s'.val = exchange (vals s.val) a.val b.val := by
  unfold Slice.length at ha hb len
  apply List.ext_getElem
  · simp [exchange, len]
  · intro i h1 h2
    have hi : i < s.val.length := by simpa [exchange] using h2
    have hi' : i < s'.val.length := by omega
    rw [vals_getElem, exchange_getElem]
    have own : s'.val[i] = s'.val[i]! := (getElem!_pos s'.val i hi').symm
    split
    · rename_i ib
      rw [vals_get s.val a.val ha, own, ← ib, atB]
    · rename_i ib
      split
      · rename_i ia
        rw [vals_get s.val b.val hb, own, ← ia, atA]
      · rename_i ia
        rw [own, rest i (Ne.symm ia) (Ne.symm ib), vals_getElem, getElem!_pos s.val i hi]

private theorem shuffle_loop_refines (seed t : Nat) (xs : List Nat)
    (order : Slice U64) (x : U64) (index : Usize)
    (hlen : order.length = t) (hi : index.val ≤ t) (hpos : 1 ≤ index.val ∨ t = 0)
    (hval : vals order.val = (List.range (t - index.val)).foldl (step seed t) xs)
    (hat : At seed (t - index.val) x) :
    ∃ out y, seeded_matrix.shuffle_loop order x index = ok (out, y) ∧
      vals out.val = (List.range (t - 1)).foldl (step seed t) xs := by
  rw [seeded_matrix.shuffle_loop.eq_def]
  by_cases h : 1 < index.val
  · have gt : index > 1#usize := (UScalar.lt_equiv _ _).mpr (by simpa using h)
    obtain ⟨j, hj, jv, _⟩ := success (Usize.sub_spec (x := index) (y := 1#usize) (by simp; omega))
    simp at jv
    have jw : (UScalar.cast .U64 j).val = j.val := by
      rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
      exact Nat.mod_eq_of_lt (usize_lt_word j)
    obtain ⟨b, hb, bv⟩ := success (U64.add_spec (x := UScalar.cast .U64 j) (y := 1#u64)
      (by
        have := usize_lt_word index
        have one : (1#u64).val = 1 := rfl
        rw [jw, one]
        simp only [U64.max, U64.numBits, UScalarTy.U64_numBits_eq]
        omega))
    change b.val = (UScalar.cast .U64 j).val + 1 at bv
    obtain ⟨k, y, hk, kv, hat'⟩ := below_at hat b (by omega)
    have klt : k.val < index.val := by
      rw [kv]
      unfold draw
      have := Nat.mod_lt (output seed (t - index.val + 1)) (show 0 < b.val by omega)
      omega
    have kw : (UScalar.cast .Usize k).val = k.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (Nat.lt_trans klt index.hmax)
    have ja : j.val < order.length := by omega
    have kb : (UScalar.cast .Usize k).val < order.length := by omega
    obtain ⟨o1, hswap, l1, a1, b1, r1⟩ := success (core.slice.Slice.swap_spec order j
      (UScalar.cast .Usize k) ja kb)
    have v1 := vals_swap order o1 j (UScalar.cast .Usize k) ja kb l1 a1 b1 r1
    have hsub : t - j.val = t - index.val + 1 := by omega
    have hval' : vals o1.val = (List.range (t - j.val)).foldl (step seed t) xs := by
      rw [v1, hval, hsub, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        step_def, kw, kv]
      have e1 : t - 1 - (t - index.val) = j.val := by omega
      have e2 : j.val + 1 = b.val := by rw [bv, jw]
      rw [e1, e2]
    obtain ⟨out, z, run, done⟩ := shuffle_loop_refines seed t xs o1 y j
      (by unfold Slice.length at l1 hlen ⊢; omega) (by omega) (Or.inl (by omega)) hval'
      (by rw [hsub]; exact hat')
    refine ⟨out, z, ?_, done⟩
    simp [gt, hj, lift, hb, hk, hswap, run]
  · have ngt : ¬ index > 1#usize := fun g => h (by simpa using (UScalar.lt_equiv _ _).mp g)
    refine ⟨order, x, by simp only [ngt, ↓reduceIte], ?_⟩
    rw [hval]
    congr 2
    omega
termination_by index.val
decreasing_by omega

/-- The extracted shuffle is Algorithm P on the stream's draws. -/
theorem shuffle_refines (seed : Nat) (order : Slice U64) (x : U64) (h : At seed 0 x) :
    ∃ out y, seeded_matrix.shuffle order x = ok (out, y) ∧
      vals out.val = SeededSpec.shuffle seed (vals order.val) := by
  have len : (vals order.val).length = order.length := by simp [vals, Slice.length]
  obtain ⟨out, y, run, done⟩ := shuffle_loop_refines seed order.length (vals order.val) order x
    (Slice.len order) rfl (by simp [Slice.length]) (by
      rcases Nat.eq_zero_or_pos order.length with z | p
      · exact Or.inr z
      · left; simp [Slice.length] at p ⊢; omega)
    (by simp [Slice.length]) (by simpa [Slice.length] using h)
  refine ⟨out, y, by simpa only [seeded_matrix.shuffle] using run, ?_⟩
  rw [done, shuffle_eq, len]

end SeededProof
