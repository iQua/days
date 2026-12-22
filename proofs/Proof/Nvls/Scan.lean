import Proof.Nvls.Admission

/-! Head uniqueness and host co-location. Both scans are proved over the
actual rust slices. The head bitmap records exactly the accepted prefix. -/

namespace NvlsProof

open Aeneas Aeneas.Std Result Protocols RustNvls NvlsSpec

private abbrev Bits := alloc.vec.Vec Bool

private structure Marked (xs : List Nat) (n i : Nat) (v : Bits) : Prop where
  len : v.val.length = n
  unique : (xs.take i).Nodup
  valid : ∀ x ∈ xs.take i, x < n
  seen : ∀ x < n, v.val[x]! = true ↔ x ∈ xs.take i

private theorem fresh {xs : List Nat} {i : Nat} (nd : xs.Nodup) (hi : i < xs.length) :
    xs[i] ∉ xs.take i := by
  have ok : (xs.take (i+1)).Nodup := List.Pairwise.take nd
  rw [List.take_succ_eq_append_getElem hi,List.Nodup,List.pairwise_append] at ok
  exact fun mem => ok.2.2 _ mem _ (List.mem_singleton.mpr rfl) rfl

private theorem mark {xs : List Nat} {n i : Nat} {v w : Bits} (old : Marked xs n i v)
    (hi : i < xs.length) (bound : xs[i] < n) (unused : xs[i] ∉ xs.take i)
    (update : w.val = v.val.set xs[i] true) : Marked xs n (i+1) w := by
  refine ⟨by rw [update,List.length_set,old.len],?_,?_,?_⟩
  · rw [List.take_succ_eq_append_getElem hi,List.Nodup,List.pairwise_append]
    refine ⟨old.unique,by simp,?_⟩
    rintro x hx y hy rfl
    exact unused ((List.mem_singleton.mp hy) ▸ hx)
  · rw [List.take_succ_eq_append_getElem hi]
    intro x hx
    rcases List.mem_append.mp hx with mem | mem
    · exact old.valid _ mem
    · rwa [List.mem_singleton.mp mem]
  · intro x hx
    rw [List.take_succ_eq_append_getElem hi,update,List.mem_append,List.mem_singleton]
    by_cases eq : xs[i] = x
    · have hit : x < v.val.length := by rw [old.len]; exact hx
      simp [eq,hit]
    · simpa [eq,Ne.symm eq] using old.seen _ hx

private theorem scan_heads (heads : Slice U32) (xs : List Nat)
    (order : heads.val.map (·.val) = xs) (n : U32) (v : Bits) (i : Usize)
    (old : Marked xs n.val i.val v) :
    ∃ b, nvls.distinct_loop heads n v i = ok b ∧
      (b = true ↔ xs.Nodup ∧ ∀ x ∈ xs, x < n.val) := by
  have len : heads.length = xs.length := by rw [← order,List.length_map]
  rw [nvls.distinct_loop.eq_def]
  by_cases more : i < heads.len
  · have hi : i.val < heads.length := more
    have inside : i.val < xs.length := by omega
    obtain ⟨x,read,xv⟩ := success (Slice.index_usize_spec heads i hi)
    have val : x.val = xs[i.val] := by
      subst xs
      rw [xv,List.getElem_map]
    simp only [more,↓reduceIte,read,lift,bind_ok]
    by_cases high : x ≥ n
    · refine ⟨false,by simp only [high,↓reduceIte],?_⟩
      simp only [Bool.false_eq_true,false_iff]
      rintro ⟨_,all⟩
      exact Nat.not_lt_of_ge high (by rw [val];exact all _ (List.getElem_mem inside))
    have small : x.val < n.val := Nat.lt_of_not_ge high
    have idx : (UScalar.cast .Usize x).val < v.length := by
      rw [U32.cast_Usize_val_eq,alloc.vec.Vec.length,old.len]
      exact small
    obtain ⟨flag,lookup,flagEq⟩ := success (alloc.vec.Vec.index_usize_spec v _ idx)
    have prior : flag = true ↔ xs[i.val] ∈ xs.take i.val := by
      rw [← old.seen _ (val ▸ small),flagEq,← val]
      simp [show x.val < v.val.length by rw [old.len];exact small]
    simp only [high,↓reduceIte,alloc.vec.Vec.index_slice_index,lookup,bind_ok]
    by_cases used : flag = true
    · exact ⟨false,by simp only [used,↓reduceIte],⟨by simp,
        fun good => (fresh good.1 inside (prior.mp used)).elim⟩⟩
    · obtain ⟨next,add,inc⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      change next.val = i.val + 1 at inc
      let w := alloc.vec.Vec.set v (UScalar.cast .Usize x) true
      have written : Marked xs n.val next.val w := by
        rw [inc]
        apply mark old inside (val ▸ small) (fun mem => used (prior.mpr mem))
        simp only [w,alloc.vec.Vec.set_val_eq,U32.cast_Usize_val_eq,val]
      obtain ⟨b,loop,result⟩ := scan_heads heads xs order n w next written
      refine ⟨b,?_,result⟩
      simp [used,alloc.vec.Vec.index_mut_slice_index,alloc.vec.Vec.index_mut_usize,lookup,add]
      exact loop
  · have past : xs.length ≤ i.val := by
      rw [← len]
      exact Nat.le_of_not_lt more
    have valid := old.valid
    have nd := old.unique
    rw [List.take_of_length_le past] at valid nd
    exact ⟨true,by simp only [more,↓reduceIte],⟨fun _ => ⟨nd,valid⟩,fun _ => rfl⟩⟩
termination_by xs.length - i.val
decreasing_by omega

theorem distinct_refines (heads : Slice U32) (n : U32) :
    let xs := heads.val.map (·.val)
    nvls.distinct heads n = ok (decide xs.Nodup && xs.all (· < n.val)) := by
  let xs := heads.val.map (·.val)
  obtain ⟨v,make,init,_⟩ := success (alloc.vec.from_elem_global_spec core.clone.CloneBool
    false (UScalar.cast .Usize n) rfl)
  have zero : Marked xs n.val (0#usize).val v := by
    change Marked xs n.val 0 v
    refine ⟨by rw [init,List.length_replicate,U32.cast_Usize_val_eq],by simp,by simp,?_⟩
    intro x hx
    simp [init,hx]
  obtain ⟨b,hb,answer⟩ := scan_heads heads xs rfl n v 0#usize zero
  simp only [nvls.distinct,lift,make,bind_ok,hb,Result.ok.injEq]
  apply Bool.eq_iff_iff.mpr
  simpa only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using answer

/-! ## The placement scan compares every quotient to the first one. -/

private theorem scan_hosts (hosts : Slice U64) (width : U32) (server : U64)
    (pos : 0 < width.val) (i : Usize) :
    ∃ b, nvls.placed_loop hosts width server i = ok b ∧
      (b = true ↔ ∀ j, i.val ≤ j → ∀ hj : j < hosts.length, hosts.val[j].val / width.val = server.val) := by
  rw [nvls.placed_loop.eq_def]
  by_cases more : i < hosts.len
  · have hi : i.val < hosts.length := more
    obtain ⟨x,read,xv⟩ := success (Slice.index_usize_spec hosts i hi)
    obtain ⟨s,div,sv⟩ := success (U64.div_spec x (y := UScalar.cast .U64 width)
      (by rw [widen];omega))
    rw [widen,xv] at sv
    simp only [more,↓reduceIte,read,div,lift,bind_ok,bne_iff_ne]
    by_cases diff : s ≠ server
    · refine ⟨false,by rw [ite_eq_left diff],⟨by simp,fun all => ?_⟩⟩
      exact (diff (UScalar.eq_of_val_eq (sv.trans (all _ (Nat.le_refl _) hi)))).elim
    · have eq := not_ne_iff.mp diff
      obtain ⟨next,add,inc⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      change next.val = i.val+1 at inc
      obtain ⟨b,loop,result⟩ := scan_hosts hosts width server pos next
      refine ⟨b,by simp only [diff,↓reduceIte,add,bind_ok,loop],result.trans ?_⟩
      constructor
      · intro all j hj bound
        rcases Nat.eq_or_lt_of_le hj with rfl | lt
        · exact sv.symm.trans (congrArg (·.val) eq)
        · exact all j (by omega) bound
      · exact fun all j hj bound => all j (by omega) bound
  · exact ⟨true,by simp only [more,↓reduceIte],⟨fun _ _ after hi =>
      (more (Nat.lt_of_le_of_lt after hi)).elim,fun _ => rfl⟩⟩
termination_by hosts.length - i.val
decreasing_by omega

theorem placed_refines (hosts : Slice U64) (width : U32) :
    nvls.placed hosts width = ok (!hosts.val.isEmpty && placed (hosts.val.map (·.val)) width.val) := by
  have zero : width = 0#u32 ↔ width.val = 0 := by scalar_tac
  simp only [nvls.placed,zero,core.slice.Slice.is_empty,Slice.length,bind_ok,decide_eq_true_eq]
  by_cases none : width.val = 0
  · simp [none,placed]
  by_cases empty : hosts.val.length = 0
  · simp [none,List.length_eq_zero_iff.mp empty]
  have hi : (0#usize).val < hosts.length := Nat.pos_of_ne_zero empty
  obtain ⟨x,read,xv⟩ := success (Slice.index_usize_spec hosts 0#usize hi)
  obtain ⟨s,div,sv⟩ := success (U64.div_spec x (y := UScalar.cast .U64 width)
    (by rw [widen];omega))
  rw [widen,xv] at sv
  obtain ⟨b,loop,result⟩ := scan_hosts hosts width s (Nat.pos_of_ne_zero none) 1#usize
  have head : (hosts.val.map (·.val)).headD 0 / width.val = s.val := by
    rw [sv,List.headD_eq_head?_getD,List.head?_eq_getElem?,List.getElem?_map,
      List.getElem?_eq_getElem (Nat.pos_of_ne_zero empty)]
    rfl
  have active : hosts.val.isEmpty = false := by simpa using List.ne_nil_of_length_pos (Nat.pos_of_ne_zero empty)
  simp only [none,empty,↓reduceIte,read,lift,div,bind_ok,loop,active,Bool.not_false,
    Bool.true_and,Result.ok.injEq]
  apply Bool.eq_iff_iff.mpr
  rw [result,placed_iff,head]
  constructor
  · intro all
    refine ⟨Nat.pos_of_ne_zero none,?_⟩
    intro g hg
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hg
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hy
    by_cases eq : j = 0
    · subst j
      exact sv.symm
    · exact all j (Nat.pos_of_ne_zero eq) hj
  · rintro ⟨_,all⟩ j _ hj
    exact all _ (List.mem_map_of_mem (List.getElem_mem hj))

end NvlsProof
