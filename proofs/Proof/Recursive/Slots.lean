import Proof.Recursive.Layout

namespace RecursiveProof

open Aeneas Aeneas.Std Result Protocols RustRecursive RecursiveSpec

/-! The actual vector is filled in rank order. The rank/2 index always
addresses a previously stored word. Its value determines the new slot. -/

abbrev Slots := alloc.vec.Vec U32

structure SlotsOk (p : Profile) (v : Slots) : Prop where
  size : v.val.length = p.ranks
  atRank : ∀ r < p.ranks, ∃ x, v.val[r]? = some x ∧ x.val = rev p.depth r

variable {p : Profile} {v w : Slots} {n r : U32}

private def PrefixOk (k : Nat) (v : Slots) : Prop :=
  ∀ r < v.val.length, ∃ x, v.val[r]? = some x ∧ x.val = rev k r

private theorem extend {k : Nat} (hv : PrefixOk k v) {z : U32}
    (hz : z.val = rev k v.val.length) (hw : w.val = v.val ++ [z]) : PrefixOk k w := by
  intro i hi
  rw [hw, List.length_append, List.length_singleton] at hi
  by_cases done : i < v.val.length
  · rw [hw, List.getElem?_append_left done]
    exact hv i done
  · rw [hw, show i = v.val.length by omega]
    exact ⟨z,by simp,hz⟩

theorem rev_zero (k : Nat) : rev k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rev,bit,ih]

theorem rev_step (h : p.fits = true) (r : Nat) :
    rev p.depth r = rev p.depth (r/2) / 2 + (r%2) * (p.ranks/2) := by
  rw [ranks_eq h]
  cases p.depth with
  | zero => simp [rev]
  | succ k =>
    rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
    exact rev_successor k r

private theorem read_slot (h : PrefixOk p.depth v) (i : U32) (hi : i.val < v.val.length) :
    ∃ x, alloc.vec.Vec.index_usize v (UScalar.cast .Usize i) = ok x ∧
      x.val = rev p.depth i.val := by
  obtain ⟨x,eq,xv⟩ := h _ hi
  have ib : (UScalar.cast .Usize i).val < v.val.length := by rw [U32.cast_Usize_val_eq]; exact hi
  obtain ⟨y,index,yv⟩ := success (alloc.vec.Vec.index_usize_spec v _ ib)
  refine ⟨x,?_,xv⟩
  rw [← U32.cast_Usize_val_eq i, List.getElem?_eq_getElem ib] at eq
  rw [index, yv, Option.some.inj eq]

private theorem fill (h : p.fits = true) (hn : n.val = p.ranks) (v : Slots) (r : U32)
    (lo : 1 ≤ r.val) (hi : r.val ≤ n.val) (len : v.val.length = r.val)
    (hv : PrefixOk p.depth v) :
    ∃ w, recursive.slots_loop n v r = ok w ∧ SlotsOk p w := by
  rw [recursive.slots_loop.eq_def]
  by_cases more : r < n
  · rw [ite_eq_left more]
    change r.val < n.val at more
    obtain ⟨i,div,iv⟩ := UScalar.div_spec r (y := 2#u32) (by decide)
    change i.val = r.val / 2 at iv
    obtain ⟨x,read,xv⟩ := read_slot (p := p) hv i (by omega)
    obtain ⟨a,half,av⟩ := UScalar.div_spec x (y := 2#u32) (by decide)
    obtain ⟨b,rem,bv⟩ := success (U32.rem_spec r (y := 2#u32) (by decide))
    obtain ⟨c,scale,cv⟩ := UScalar.div_spec n (y := 2#u32) (by decide)
    have value : a.val + b.val * c.val = rev p.depth r.val := by
      simp only [av,xv,iv,bv,cv,hn,UScalar.ofNatCore_val_eq]
      exact (rev_step h r.val).symm
    have small : a.val + b.val * c.val ≤ U32.max := by
      have bound : rev p.depth r.val < p.ranks := by rw [ranks_eq h]; exact rev_lt _ _
      have := (fits_iff p).mp h
      rw [value,U32.max_eq]; omega
    obtain ⟨m,mul,mv⟩ := success (U32.mul_spec (x := b) (y := c) (by omega))
    obtain ⟨z,add,zv⟩ := success (U32.add_spec (x := a) (y := m) (by omega))
    have lim : n.val ≤ Usize.max := by scalar_tac
    obtain ⟨w,push,wv⟩ := success (alloc.vec.Vec.push_spec v z (by omega))
    obtain ⟨j,next,jv⟩ := success (U32.add_spec (x := r) (y := 1#u32) (by scalar_tac))
    change j.val = r.val+1 at jv
    simp only [div,lift,bind_ok,alloc.vec.Vec.index_slice_index,read,half,rem,scale,mul,add,push,next]
    exact fill h hn w j (by omega) (by omega) (by simp [wv,len,jv])
      (extend hv (by rw [zv,mv,value,len]) wv)
  · change ¬r.val < n.val at more
    have size : v.val.length = p.ranks := by omega
    exact ⟨v,by rw [ite_eq_right (show ¬r < n from more)],size,by rw [← size]; exact hv⟩
termination_by n.val - r.val
decreasing_by omega

/-- A single allocation, followed by the seed and one push per nonzero
rank. At n = 1 the seed already constitutes the complete permutation. -/
theorem slots_refines (h : p.fits = true) (n : U32) (hn : n.val = p.ranks) :
    ∃ v, recursive.slots n = ok v ∧ SlotsOk p v := by
  let v := alloc.vec.Vec.with_capacity U32 (UScalar.cast .Usize n)
  have empty : v.val = [] := rfl
  obtain ⟨w,push,wv⟩ := success (alloc.vec.Vec.push_spec v 0#u32 (by rw [empty]; scalar_tac))
  have seed : PrefixOk p.depth w := by
    apply extend (v := v) _ _ wv
    · simp [PrefixOk, empty]
    · simp [empty, rev_zero]
  have bound : 1 ≤ n.val := hn ▸ ((fits_iff p).mp h).1
  rw [recursive.slots]
  unfold v at push
  simp only [lift,bind_ok,push]
  exact fill h hn w 1#u32 (by decide) bound (by simp [wv,empty]) seed

end RecursiveProof
