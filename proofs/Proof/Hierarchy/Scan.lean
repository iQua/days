import Proof.Hierarchy.Admission

/-! Relate the single indexed loop over physical source LPs to the ordered
rectangle. The same check runs on the host map reconstructed at import. -/

namespace HierarchyProof

open Aeneas Aeneas.Std Result Protocols RustHierarchy HierarchySpec

private def suffix (h : List Nat) (g stride r : Nat) : Prop :=
  ∀ i, r ≤ i → i < h.length → cell stride i (hostAt h i) (hostAt h (i-1))
    (hostAt h (i-i%g)) (hostAt h (i%g)) = true

private theorem access (xs : Slice U64) (i : Usize) (hi : i.val < xs.length) :
    ∃ x, Slice.index_usize xs i = ok x ∧ x.val = hostAt (xs.val.map (·.val)) i.val := by
  obtain ⟨x,read,eq⟩ := success (Slice.index_usize_spec xs i hi)
  exact ⟨x,read,by simp [hostAt,eq,List.getElem?_eq_getElem hi]⟩

private theorem scan (xs : Slice U64) (g stride : U32)
    (pg : 0 < g.val) (ps : 0 < stride.val) (r : Usize) :
    ∃ b, hierarchy.placed_loop xs g stride r = ok b ∧
      (b = true ↔ suffix (xs.val.map (·.val)) g.val stride.val r.val) := by
  have len : (xs.val.map (·.val)).length = xs.length := List.length_map _
  by_cases hi : r.val < xs.length
  · have lt : r < xs.len := by rwa [UScalar.lt_equiv, Slice.len_val]
    have cast : (UScalar.cast .Usize g).val = g.val := by
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
      scalar_tac
    obtain ⟨lane,modl,lv⟩ := success (UScalar.rem_spec r (y := UScalar.cast .Usize g)
      (by rw [cast]; omega))
    rw [cast] at lv
    have le : lane.val ≤ r.val := lv ▸ Nat.mod_le _ _
    obtain ⟨prev,back,pv⟩ : ∃ p : Usize,
        (if r = 0#usize then ok 0#usize else r - 1#usize) = ok p ∧ p.val = r.val - 1 := by
      split
      · next h => exact ⟨_,rfl,by subst r; rfl⟩
      · obtain ⟨p,sub,v,-⟩ := success (Usize.sub_spec (x := r) (y := 1#usize) (by scalar_tac))
        exact ⟨p,sub,v⟩
    obtain ⟨base,sub,bv,-⟩ := success (Usize.sub_spec le)
    obtain ⟨a,ra,av⟩ := access xs r hi
    obtain ⟨b,rb,bval⟩ := access xs prev (by omega)
    obtain ⟨c,rc,cv⟩ := access xs base (by omega)
    obtain ⟨d,rd,dv⟩ := access xs lane (by omega)
    have cur := cell_refines stride r a b c d ps
    rw [av,bval,cv,dv,pv,bv,lv] at cur
    have bound : xs.length ≤ Usize.max := by simp [Slice.length]
    obtain ⟨j,next,jv⟩ := success (Usize.add_spec (x := r) (y := 1#usize) (by scalar_tac))
    change j.val = r.val + 1 at jv
    obtain ⟨endVal,run,res⟩ := scan xs g stride pg ps j
    rw [hierarchy.placed_loop]
    simp only [lt,↓reduceIte,lift,bind_ok,modl,back,ra,rb,sub,rc,rd,cur,next]
    split
    · rename_i yes
      exact ⟨_,run,res.trans ⟨fun tail i h ih => by
        rcases Nat.eq_or_lt_of_le h with eq|after
        · exact eq ▸ yes
        · exact tail i (by omega) ih,
        fun all i h ih => all i (by omega) ih⟩⟩
    · rename_i no
      exact ⟨_,rfl,⟨by simp,fun h => False.elim (no (h r.val le_rfl (by omega)))⟩⟩
  · have stop : ¬r < xs.len := by rwa [UScalar.lt_equiv, Slice.len_val]
    exact ⟨true,by rw [hierarchy.placed_loop];simp [stop],by simp only [true_iff, suffix, len]; intro i a b; omega⟩
termination_by xs.length - r.val
decreasing_by omega

theorem placed_refines (hosts : Slice U64) (g stride : U32) :
    hierarchy.placed hosts g stride =
      ok (placement stride.val g.val (hosts.val.map (·.val))) := by
  have zero : g = 0#u32 ↔ g.val = 0 := by scalar_tac
  have le : g > stride ↔ g.val > stride.val := by scalar_tac
  have hi : stride ≥ 65536#u32 ↔ stride.val ≥ 65536 := by scalar_tac
  simp only [hierarchy.placed,zero,le,hi]
  split
  · next h => simp [placement,h]
  · split
    · next h => simp [placement,Nat.not_le.mpr h]
    · split
      · next h => simp [placement,Nat.not_lt.mpr h]
      · obtain ⟨b,run,res⟩ := scan hosts g stride (by omega) (by omega) 0#usize
        rw [run,Result.ok.injEq]
        apply Bool.eq_iff_iff.mpr
        rw [res,placement_iff_cells]
        simp only [suffix,show (0#usize).val = 0 from rfl,Nat.zero_le,forall_const]
        exact ⟨fun h => ⟨by omega,by omega,by omega,h⟩,fun h => h.2.2.2⟩

end HierarchyProof
