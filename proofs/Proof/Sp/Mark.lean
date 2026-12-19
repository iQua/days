import Proof.Sp.Class

/-! M4 uses a scratch membership table for the directed forward route.
Both passes are checked, so the next flow starts with no marks. -/
namespace SpProof

open Aeneas Aeneas.Std Result RustTime.event RustTime.validate.sp

theorem link_cast {n : Nat} (fits : n ≤ Usize.max) {link : LinkId} (ok : link.val < n) :
    (UScalar.cast .Usize link).val = link.val := by
  rw [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq, Nat.mod_eq_of_lt]
  have bound : Usize.max = 2 ^ System.Platform.numBits - 1 := by simp [Usize.max, Usize.numBits]
  omega

private theorem mark_from (bits : Slice Bool) (route : Slice LinkId) (value : Bool)
    (bound : ∀ link ∈ route.val, link.val < bits.val.length) (i : Usize) :
    ∃ out, mark_loop bits route value i = ok out ∧ out.val.length = bits.val.length ∧
      ∀ j, out.val[j]? = if j ∈ (route.val.drop i.val).map UScalar.val then some value
        else bits.val[j]? := by
  rw [mark_loop.eq_def]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  split
  case isFalse done =>
    exact ⟨_, rfl, rfl, fun j => by simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt done)]⟩
  case isTrue inside =>
    let link := route.val[i.val]
    have hlink := bound link (List.getElem_mem inside)
    have cast := link_cast bits.length_ineq hlink
    obtain ⟨s, upd, eq⟩ := Protocols.success (Slice.update_spec bits
      (UScalar.cast .Usize link) value (by rw [cast]; exact hlink))
    have change : s.val = bits.val.set link.val value := by rw [eq, Slice.set_val_eq, cast]
    have len : s.val.length = bits.val.length := by simp [change]
    obtain ⟨next, add, pos⟩ :=
      Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by
        have := route.length_ineq
        scalar_tac))
    change next.val = i.val + 1 at pos
    obtain ⟨out, run, size, marks⟩ := mark_from s route value (by rwa [len]) next
    refine ⟨out, ?_, size.trans len, fun j => ?_⟩
    · simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem inside,
        lift, bind_ok, show route.val[i.val] = link by rfl, upd, add, run]
    · rw [marks, change, pos, List.drop_eq_getElem_cons inside]
      simp only [List.map_cons, List.mem_cons, List.getElem?_set, hlink, ↓reduceIte]
      change _ = if j = link.val ∨ _ then _ else _
      by_cases same : link.val = j
      · subst j; simp
      · simp [same, Ne.symm same]
termination_by route.val.length - i.val
decreasing_by omega

/-- A scratch array of the declared link count. Repeated links are allowed. -/
def Marks (bits : Slice Bool) (path : List LinkId) : Prop :=
  ∀ j, j < bits.val.length →
    bits.val[j]? = some (decide (j ∈ path.map UScalar.val))

theorem mark_refines (bits : Slice Bool) (route : Slice LinkId)
    (bound : ∀ link ∈ route.val, link.val < bits.val.length) (empty : Marks bits []) :
    ∃ set reset, mark bits route true = ok set ∧ Marks set route.val ∧
      set.val.length = bits.val.length ∧ mark set route false = ok reset ∧ reset.val = bits.val := by
  obtain ⟨set, run, size, table⟩ := mark_from bits route true bound 0#usize
  obtain ⟨reset, done, len, clear⟩ := mark_from set route false (by rwa [size]) 0#usize
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero] at table clear
  refine ⟨set, reset, run, ?_, size, done, ?_⟩
  · intro j hj
    rw [table, empty j (by rwa [← size])]
    split <;> simp_all only [List.map_nil, List.not_mem_nil, decide_true, decide_false]
  · apply List.ext_getElem?
    intro j
    rw [clear, table]
    split
    · rename_i mem
      obtain ⟨link, hx, rfl⟩ := List.mem_map.mp mem
      simp [empty _ (bound _ hx)]
    · rfl

end SpProof
