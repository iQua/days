import Proof.Pfc.PortStateControllers

/-! A control frame at a host. The host keeps its controller sets like a
switch egress. The call returns the row and the release edge. Whether the
port wakes is decided by the card, from the state after this edit. -/

namespace PfcControl.Reception

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar

variable {S : Type} {ops : pfc.reception.Controllers S} {ids : S → List NodeId}
  {sets : Sets S} {parent : Event} {header : PfcHeader} {p : Port} {f : Frame}

private theorem bound {A B : Type} {x : Result A} {g : A → Result B} {y : B}
    (run : (do let a ← x; g a) = ok y) : ∃ a, x = ok a ∧ g a = ok y := by
  cases x <;> simp_all

/-- The sets of the host after the frame hold the assigned controllers. The
row and the release edge are those of `step`. The sets do not depend on the
other fields of the port. -/
theorem host_refines (lib : Ordered ops ids) (frame : Control parent header f)
    (held : Holds ids sets p.mask)
    (room : (p.mask.getD f.header.priority []).length < Usize.max) :
    ∃ r after, pfc.reception.host ops parent header sets = ok ((r, released p f), after) ∧
      Switch.RecordView r (step p f).record ∧ Holds ids after (f.maskAfter p.mask) := by
  let q : Port := ⟨p.mask, [], none, false, 0⟩
  obtain ⟨port, run, inp⟩ := snapshot_refines (service := none) (ready := false) (cursor := 0#u64)
    (p := q) lib frame ⟨held, rfl, rfl, rfl⟩ room
  obtain ⟨edit, applied, record, edge, _⟩ := Switch.apply_refines inp
  have row : Switch.RecordView edit.record (step p f).record := record
  obtain ⟨s, t, at_slot, commit, _, after⟩ := commit_refines lib held row frame.bound room
  have same : core.convert.num.FromUsizeU8.from edit.record.priority =
      core.convert.num.FromUsizeU8.from header.priority := by
    apply UScalar.eq_of_val_eq
    rw [core.convert.num.FromUsizeU8.from_val_eq, frame.slot]
    exact row.priority
  rw [same] at at_slot after
  refine ⟨edit.record, _, ?_, row, after⟩
  have get : Array.index_usize sets (core.convert.num.FromUsizeU8.from header.priority) = ok s := by
    simp only [Array.index_usize, Array.getElem?_Usize_eq, at_slot]
  simp only [pfc.reception.snapshot, get, bind_ok] at run
  obtain ⟨v, members, run⟩ := bound run
  obtain ⟨a, mask, run⟩ := bound run
  obtain rfl := ok.injEq .. ▸ run
  have released' : edit.released = released p f := edge
  simp only [pfc.reception.host, lift, bind_ok, get, members, mask, applied, Array.index_mut_usize,
    released']
  simp [commit]

end PfcControl.Reception
