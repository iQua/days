import Proof.Time.Funs
import Proof.Words

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result

/-- A wrapped ring has one physical split and a single logical order. -/
def keys (s : RustTime.scalar.pfc.Keys) : List U64 := s.1.val ++ s.2.val

theorem at_refines {T : Type _} (inst : core.marker.Copy T)
    (left right : Slice T) (i : Usize) (h : i.val < (left.val ++ right.val).length) :
    RustTime.scalar.pfc.at inst left right i = ok ((left.val ++ right.val)[i.val]'h) := by
  simp only [RustTime.scalar.pfc.at, UScalar.lt_equiv, Slice.len_val, Slice.length]
  split
  · rename_i first
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem first,
      List.getElem_append_left first]
  · rename_i second
    have le := Nat.le_of_not_lt second
    obtain ⟨j, sub, eq, _⟩ := Protocols.success (Usize.sub_spec (x := i) (y := left.len)
      (by simpa only [Slice.len_val, Slice.length] using le))
    rw [Slice.len_val, Slice.length] at eq
    have bound : i.val - left.val.length < right.val.length := by
      rw [List.length_append] at h
      omega
    simp only [sub, bind_ok, Slice.index_usize, Slice.getElem?_Usize_eq, eq,
      List.getElem?_eq_getElem bound, List.getElem_append_right le]

end PfcControl.Switch
