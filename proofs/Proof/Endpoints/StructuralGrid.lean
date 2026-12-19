import Proof.Endpoints.StructuralTypes
import Proof.Endpoints.StructuralShape

namespace EndpointProof

open Aeneas Aeneas.Std Result RustEndpoints.topos.build RustEndpoints.topos.build.grid GridSpec

theorem read_slice {α : Type} (v : Slice α) (i : Usize) (hi : i.val < v.length) :
    v.index_usize i = ok v.val[i.val] := by
  obtain ⟨_, run, rfl⟩ := Protocols.success (Slice.index_usize_spec v i hi)
  exact run

theorem grid_length (grid : Slice HostAttachment) :
    (attachments grid.val).length = grid.length := List.length_map _

private theorem first_scan (grid : Slice HostAttachment) (i : Usize)
    (pos : 0 < i.val)
    (lower : ∀ s w, Rectangle (attachments grid.val) s w → i.val ≤ w) :
    ∃ width, first_width_loop grid i = ok width ∧ 0 < width.val ∧
      ∀ s w, Rectangle (attachments grid.val) s w → width.val = w := by
  rw [first_width_loop.eq_def]
  simp only [UScalar.lt_equiv, Slice.len_val]
  by_cases hi : i.val < grid.length
  · have zero : (0#usize).val < grid.length := by change 0 < _; omega
    simp only [hi, ↓reduceIte, read_slice _ _ hi, read_slice _ _ zero, bind_ok]
    have within : ∀ s w, Rectangle (attachments grid.val) s w →
        (grid.val[i.val].switch_id = grid.val[0].switch_id ↔ i.val < w) := by
      intro s w rect
      have h := row_zero rect (i := i.val) (by rw [grid_length]; exact hi)
      simpa only [attachments, List.getElem_map, UScalar.eq_equiv] using h
    split
    · rename_i same
      obtain ⟨next, add, val⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      change next.val = i.val + 1 at val
      rw [add, bind_ok]
      apply first_scan grid next (by omega)
      intro s w rect
      rw [val]
      exact (within s w rect).mp same
    · rename_i ne
      refine ⟨i, rfl, pos, ?_⟩
      intro s w rect
      exact Nat.le_antisymm (lower s w rect) (Nat.le_of_not_lt (ne ∘ (within s w rect).mpr))
  · refine ⟨i, by simp [hi], pos, ?_⟩
    intro s w rect
    have len := rect.size
    rw [grid_length] at len
    have := Nat.le_mul_of_pos_left w rect.rows
    have := lower s w rect
    omega
termination_by grid.length - i.val
decreasing_by omega

private theorem uniform_scan (grid : Slice HostAttachment) (width : Usize)
    (valid : Bool) (i : Usize) (pos : 0 < i.val) :
    ∃ b, uniform_loop grid width valid i = ok b ∧
      (b = true ↔ valid = true ∧ ∀ j (p : 0 < j) (h : j < (attachments grid.val).length),
        i.val ≤ j → Boundary (attachments grid.val) width.val j p h) := by
  rw [uniform_loop.eq_def]
  cases valid with
  | false => exact ⟨false, rfl, by simp⟩
  | true =>
    simp only [UScalar.lt_equiv, Slice.len_val, ↓reduceIte, true_and]
    by_cases hi : i.val < grid.length
    · obtain ⟨prev, sub, pv, _⟩ := Protocols.success
        (Usize.sub_spec (x := i) (y := 1#usize) pos)
      obtain ⟨next, add, nv⟩ := Protocols.success
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      change prev.val = i.val - 1 at pv
      change next.val = i.val + 1 at nv
      have lt : prev.val < grid.length := by omega
      obtain ⟨mult, test, mv⟩ := Protocols.success (core.num.Usize.is_multiple_of.spec i width)
      simp only [hi, ↓reduceIte, read_slice _ _ hi, sub, read_slice _ _ lt, test, add, bind_ok]
      let check := decide ((grid.val[i.val].switch_id != grid.val[prev.val].switch_id) = mult)
      obtain ⟨b, run, iff⟩ := uniform_scan grid width check next (by omega)
      have bound : i.val < (attachments grid.val).length := by rw [grid_length]; exact hi
      have here : check = true ↔ Boundary (attachments grid.val) width.val i.val pos bound := by
        simp only [check, decide_eq_true_eq, Bool.eq_iff_iff (b := mult), mv,
          bne_iff_ne, ne_eq, UScalar.eq_equiv, Boundary, attachments, List.getElem_map, pv]
      refine ⟨b, run, ?_⟩
      rw [iff, here, nv]
      constructor
      · rintro ⟨this, rest⟩ j p h ge
        rcases Nat.eq_or_lt_of_le ge with rfl | gt
        · exact this
        · exact rest j p h gt
      · exact fun all => ⟨all _ pos bound (by omega), fun j p h ge => all j p h (by omega)⟩
    · refine ⟨true, by simp [hi], ?_⟩
      exact iff_of_true rfl (fun j p h ge => by rw [grid_length] at h; omega)
termination_by grid.length - i.val
decreasing_by omega

/-- The width scan and the boundary check decide the global rectangularity condition. -/
theorem grid_shape (grid : Slice HostAttachment) {entries : List Entry}
    (ranked : Ranked entries (attachments grid.val)) (nonempty : 0 < grid.length) :
    ∃ width b, first_width grid = ok width ∧ uniform grid width = ok b ∧
      if b then Rectangle (attachments grid.val) (grid.length / width.val) width.val
      else ¬ ∃ s w, Rectangle (attachments grid.val) s w := by
  obtain ⟨width, first, pos, unique⟩ := first_scan grid 1#usize (by decide)
    (fun _ _ rect => rect.cols)
  obtain ⟨mult, test, mv⟩ := Protocols.success (core.num.Usize.is_multiple_of.spec grid.len width)
  obtain ⟨b, run, check⟩ := uniform_scan grid width mult 1#usize (by decide)
  refine ⟨width, b, first, by rw [uniform, test, bind_ok, run], ?_⟩
  have len := grid_length grid
  have rect := rectangle_iff ranked (by omega) pos
  rw [mv, Slice.len_val, ← len] at check
  have good : b = true ↔ Rectangle (attachments grid.val) (grid.length / width.val) width.val := by
    rw [← len, rect, check]
    exact and_congr_right fun _ => ⟨fun all i p h => all i p h p, fun all i p h _ => all i p h⟩
  split
  · exact good.mp ‹_›
  · rintro ⟨s, w, full⟩
    have size := full.size
    rw [len] at size
    obtain rfl := unique s w full
    have rows : grid.length / width.val = s := by rw [size, Nat.mul_div_cancel _ pos]
    exact ‹b ≠ true› (good.mpr (rows.symm ▸ full))

end EndpointProof
