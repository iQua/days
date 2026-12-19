import Proof.Pfc.PortStateOrdered
import Proof.Pfc.ReceptionStore

/-! The position set uses the same bounded collection as controller IDs.
The iterator returns its stored positions in ascending order. -/

namespace PfcControl.Reception

open Aeneas Aeneas.Std Result RustTime.scalar

abbrev PositionSet := BoundedSet .Usize

namespace PositionSet

def entries (s : PositionSet) : List Nat := s.values.map (·.val)

def ops : pfc.reception.Parked PositionSet where
  insert := BoundedSet.insert
  remove := BoundedSet.remove
  clear _ := ok BoundedSet.empty

theorem sorted (s : PositionSet) : (entries s).Pairwise (· < ·) := s.strict

theorem insert_mem (s : PositionSet) (i : Usize) (room : (entries s).length < Usize.max) :
    ∃ t, ops.insert s i = ok t ∧ ∀ j, j ∈ entries t ↔ j ∈ entries s ∨ i.val = j := by
  obtain ⟨t, run, mem⟩ := BoundedSet.insert_mem s i (by simpa [entries] using room)
  refine ⟨t, run, ?_⟩
  intro j
  simp only [entries, List.mem_map, mem]
  constructor
  · rintro ⟨x, hx | hx, eq⟩
    · exact Or.inr (hx ▸ eq)
    · exact Or.inl ⟨x, hx, eq⟩
  · rintro (⟨x, hx, eq⟩ | eq)
    · exact ⟨x, Or.inr hx, eq⟩
    · exact ⟨i, Or.inl rfl, eq⟩

theorem remove_mem (s : PositionSet) (i : Usize) :
    ∃ t, ops.remove s i = ok t ∧ ∀ j, j ∈ entries t ↔ j ∈ entries s ∧ i.val ≠ j := by
  obtain ⟨t, run, mem⟩ := BoundedSet.remove_mem s i
  refine ⟨t, run, ?_⟩
  intro j
  simp only [entries, List.mem_map, mem]
  constructor
  · rintro ⟨x, ⟨ne, hx⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, fun eq => ne ((UScalar.eq_equiv _ _).mpr eq.symm)⟩
  · rintro ⟨⟨x, hx, rfl⟩, ne⟩
    exact ⟨x, ⟨fun eq => ne (by rw [eq]), hx⟩, rfl⟩

def start : Start Unit PositionSet (List Usize) := ⟨fun _ s => ok s.values⟩

def next : Host.Positions (List Usize) :=
  ⟨⟨fun xs _ => ok xs.head?⟩, fun xs _ => ok (xs.head?, xs.tail)⟩

private theorem iter (xs : List Usize) : Host.GetPositions next xs (xs.map (·.val)) := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih => exact ⟨x, xs, rfl, rfl, ih⟩

theorem parked : ParkedOps ops entries start () next :=
  ⟨sorted, fun s => ⟨s.values, rfl, iter s.values⟩, fun _ => ⟨BoundedSet.empty, rfl, rfl⟩⟩

end PositionSet

end PfcControl.Reception
