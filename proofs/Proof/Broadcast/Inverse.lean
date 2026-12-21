import Proof.Broadcast.Permutation
import Proof.Broadcast.Funs
import Proof.Words

/-!
# Inverse positions of an explicit broadcast channel

A written position is the exact index of an earlier entry. Unwritten slots
retain a sentinel that cannot be a position, even at the largest legal
length. An out-of-range or repeated rank therefore proves that the channel
is not a permutation. A full scan supplies all positions with no second pass.
-/

namespace BroadcastProof

open Aeneas Aeneas.Std Result Protocols RustBroadcast BroadcastSpec

private abbrev Vector := alloc.vec.Vec U32

private def readPos (v : Vector) (r : Nat) := v.val[r]!.val

private structure Filled (xs : List Nat) (v : Vector) (i : Nat) : Prop where
  next : i ≤ xs.length
  len : v.val.length = xs.length
  written : ∀ j < i, xs[j]! < xs.length ∧ readPos v xs[j]! = j
  empty : ∀ r < xs.length, (∀ j < i, xs[j]! ≠ r) → readPos v r = 2^32-1

variable {xs : List Nat} {v w : Vector} {i : Nat}

private theorem write_same (v : List U32) (x : U32) {i : Nat} (hi : i < v.length) :
    (v.set i x)[i]! = x := by simp [hi]

private theorem write_other (v : List U32) (x : U32) {i j : Nat} (ne : i ≠ j) :
    (v.set i x)[j]! = v[j]! := by simp [ne]

private theorem Filled.advance (h : Filled xs v i) (size : xs.length < 2^32) (more : i < xs.length)
    (bounded : xs[i]! < xs.length) (fresh : readPos v xs[i]! = 2^32-1)
    {pos : U32} (px : pos.val = i) (update : w.val = v.val.set xs[i]! pos) :
    Filled xs w (i+1) := by
  have valid : xs[i]! < v.val.length := by rw [h.len]; exact bounded
  refine ⟨more,by rw [update,List.length_set,h.len],?_,?_⟩
  · intro j hj
    by_cases same : j = i
    · subst j
      exact ⟨bounded,by rw [readPos,update,write_same _ _ valid,px]⟩
    obtain ⟨bound,old⟩ := h.written j (by omega)
    have ne : xs[i]! ≠ xs[j]! := by
      intro eq
      rw [eq] at fresh
      omega
    exact ⟨bound,by rw [readPos,update,write_other _ _ ne]; exact old⟩
  · intro r hr unused
    have ne := unused i (Nat.lt_succ_self _)
    have empty := h.empty r hr fun j hj => unused j (by omega)
    rw [readPos,update,write_other _ _ ne]; exact empty

private theorem Filled.done (h : Filled xs v xs.length) :
    xs.Perm (List.range xs.length) ∧ v.val.length = xs.length ∧
      ∀ r < xs.length, v.val[r]!.val = xs.idxOf r := by
  have perm : xs.Perm (List.range xs.length) := by
    have nd : xs.Nodup := by
      rw [List.Nodup,List.pairwise_iff_getElem]
      intro i j hi hj lt eq
      have stored := (h.written i hi).2
      have stored' := (h.written j hj).2
      simp [hi,hj,eq] at stored stored'
      omega
    apply full_list nd List.nodup_range _ (by simp)
    intro r mem
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
    exact List.mem_range.mpr (by simpa [hi] using (h.written i hi).1)
  refine ⟨perm,h.len,?_⟩
  intro r hr
  have idx := index_lt perm hr
  simpa [readPos,idx,List.getElem_idxOf idx] using (h.written _ idx).2

private theorem Filled.free (h : Filled xs v i) (perm : xs.Perm (List.range xs.length))
    (more : i < xs.length) : xs[i]! < xs.length ∧ readPos v xs[i]! = 2^32 - 1 := by
  have bound : xs[i]! < xs.length := by
    simpa [more] using List.mem_range.mp (perm.mem_iff.mp (List.getElem_mem more))
  refine ⟨bound,h.empty _ bound ?_⟩
  intro j hj
  have hj' : j < xs.length := Nat.lt_trans hj more
  have nd := perm.nodup_iff.mpr List.nodup_range
  have ne := nd.rel_getElem_of_lt hj' more hj
  simpa [hj',more] using ne

private def Answer (xs : List Nat) : Option Vector → Prop
  | none => ¬ (xs.length < 2^32 ∧ xs.Perm (List.range xs.length))
  | some out => xs.length < 2^32 ∧ xs.Perm (List.range xs.length) ∧
      out.val.length = xs.length ∧ ∀ r < xs.length, out.val[r]!.val = xs.idxOf r

private theorem fill (ranks : Slice U32) (xs : List Nat)
    (order : ranks.val.map (·.val) = xs) (size : xs.length < 2^32) (n : Usize)
    (len : n.val = xs.length) :
    ∀ (v : Vector) (i : Usize), Filled xs v i.val →
      ∃ out j, broadcast.inverse_loop ranks n v i = ok (out,j) ∧
        Answer xs (if j = n then some out else none) := by
  intro v i h
  have length : ranks.val.length = xs.length := by rw [← order,List.length_map]
  rw [broadcast.inverse_loop.eq_def]
  by_cases more : i < n
  · have lt : i.val < xs.length := by rw [← len]; exact more
    have ne : i ≠ n := by rw [Ne,UScalar.eq_equiv]; omega
    have valid : i.val < ranks.val.length := by omega
    obtain ⟨x,read,valx⟩ := success (Slice.index_usize_spec ranks i valid)
    have rank : (UScalar.cast .Usize x).val = xs[i.val]! := by
      rw [U32.cast_Usize_val_eq,valx,← order]
      simp [valid]
    simp only [more,↓reduceIte,read,lift,bind_ok]
    by_cases high : UScalar.cast .Usize x ≥ n
    · refine ⟨v,i,by simp [high],?_⟩
      rw [ite_eq_right ne]
      rintro ⟨_,perm⟩
      have low := (h.free perm lt).1
      change n.val ≤ (UScalar.cast .Usize x).val at high
      omega
    have low : (UScalar.cast .Usize x).val < n.val := Nat.lt_of_not_ge high
    have bound : (UScalar.cast .Usize x).val < v.length := by
      rw [alloc.vec.Vec.length,h.len,← len]
      exact low
    obtain ⟨old,lookup,oldEq⟩ := success (alloc.vec.Vec.index_usize_spec v _ bound)
    have oldVal : old.val = readPos v xs[i.val]! := by
      rw [oldEq,readPos,← rank]
      rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem bound,Option.getD_some]
    simp only [high,↓reduceIte,alloc.vec.Vec.index_slice_index,lookup,bind_ok]
    by_cases vacant : old = core.num.U32.MAX
    · have fresh : readPos v xs[i.val]! = 2^32 - 1 := by rw [← oldVal,vacant]; rfl
      obtain ⟨next,add,inc⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      change next.val = i.val + 1 at inc
      let result := alloc.vec.Vec.set v (UScalar.cast .Usize x) (UScalar.cast .U32 i)
      have cast : (UScalar.cast .U32 i).val = i.val := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; scalar_tac
      have filled : Filled xs result next.val := by
        rw [inc]
        apply h.advance size lt (by omega) fresh cast
        simp only [result,alloc.vec.Vec.set_val_eq,rank]
      obtain ⟨out,j,loop,post⟩ := fill ranks xs order size n len result next filled
      refine ⟨out,j,?_,post⟩
      simp [vacant,alloc.vec.Vec.index_mut_slice_index,alloc.vec.Vec.index_mut_usize,lookup,add]
      exact loop
    · refine ⟨v,i,by simp [vacant],?_⟩
      rw [ite_eq_right ne]
      rintro ⟨_,perm⟩
      apply vacant
      exact UScalar.eq_of_val_eq (oldVal.trans (h.free perm lt).2)
  · have last : i.val = xs.length := by
      change ¬i.val < n.val at more
      have := h.next
      omega
    have done : i = n := UScalar.eq_of_val_eq (last.trans len.symm)
    refine ⟨v,i,by simp [more],?_⟩
    rw [ite_eq_left done]
    exact ⟨size,(last ▸ h : Filled xs v xs.length).done⟩
termination_by _ i => xs.length - i.val
decreasing_by omega

private theorem inverse_refines (ranks : Slice U32) :
    ∃ answer, broadcast.inverse ranks = ok answer ∧ Answer (ranks.val.map (·.val)) answer := by
  have length : (Slice.len ranks).val = ranks.val.length := rfl
  have limit : (UScalar.cast .Usize core.num.U32.MAX).val = 2^32-1 := by
    rw [U32.cast_Usize_val_eq]; rfl
  by_cases big : Slice.len ranks > UScalar.cast .Usize core.num.U32.MAX
  · refine ⟨none,by simp only [broadcast.inverse,lift,bind_ok,big,↓reduceIte],?_⟩
    change (UScalar.cast .Usize core.num.U32.MAX).val < (Slice.len ranks).val at big
    simp only [Answer,List.length_map]
    omega
  · have bound : ranks.val.length < 2^32 := by
      change ¬ (UScalar.cast .Usize core.num.U32.MAX).val < (Slice.len ranks).val at big
      omega
    obtain ⟨v,make,init,_⟩ := success (alloc.vec.from_elem_global_spec core.clone.CloneU32
      core.num.U32.MAX (Slice.len ranks) rfl)
    let xs := ranks.val.map (·.val)
    have val : (Slice.len ranks).val = xs.length := by simp [xs,length]
    have start : Filled xs v (0#usize).val := by
      refine ⟨Nat.zero_le _,by rw [init,List.length_replicate,val],by simp,?_⟩
      intro r hr _
      have lt : r < (Slice.len ranks).val := by omega
      rw [readPos,init,List.getElem!_eq_getElem?_getD,List.getElem?_replicate,ite_eq_left lt,Option.getD_some]; rfl
    obtain ⟨out,j,loop,post⟩ := fill ranks xs rfl (by rw [show xs.length = ranks.val.length by simp [xs]]; exact bound) (Slice.len ranks) val v 0#usize start
    refine ⟨_,?_,post⟩
    simp only [broadcast.inverse,lift,bind_ok,big,↓reduceIte,make,loop,uncurry_apply_pair]
    split <;> rfl

theorem inverse_iff (ranks : Slice U32) :
    (∃ out, broadcast.inverse ranks = ok (some out)) ↔
    ranks.val.length < 2^32 ∧ (ranks.val.map (·.val)).Perm (List.range ranks.val.length) := by
  obtain ⟨answer,eq,h⟩ := inverse_refines ranks
  cases answer with
  | none =>
    simp only [Answer,List.length_map] at h
    simp only [eq,Result.ok.injEq,reduceCtorEq,exists_false,false_iff]
    exact h
  | some out =>
    simp only [Answer,List.length_map] at h
    exact ⟨fun _ => ⟨h.1,h.2.1⟩,fun _ => ⟨out,eq⟩⟩

theorem inverse_none (ranks : Slice U32) :
    broadcast.inverse ranks = ok none ↔
      ¬ (ranks.val.length < 2^32 ∧ (ranks.val.map (·.val)).Perm (List.range ranks.val.length)) := by
  obtain ⟨answer,eq,h⟩ := inverse_refines ranks
  cases answer with
  | none =>
    simp only [Answer,List.length_map] at h
    exact ⟨fun _ => h,fun _ => eq⟩
  | some out =>
    simp only [Answer,List.length_map] at h
    exact ⟨fun run => by simp only [eq,Result.ok.injEq,reduceCtorEq] at run,fun bad => (bad ⟨h.1,h.2.1⟩).elim⟩

theorem inverse_ok {ranks : Slice U32} {out : alloc.vec.Vec U32}
    (run : broadcast.inverse ranks = ok (some out)) :
    out.val.length = ranks.val.length ∧
      ∀ r < ranks.val.length, out.val[r]!.val = (ranks.val.map (·.val)).idxOf r := by
  obtain ⟨answer,eq,h⟩ := inverse_refines ranks
  rw [run,Result.ok.injEq] at eq
  subst answer
  simp only [Answer,List.length_map] at h
  exact h.2.2

end BroadcastProof
