import Proof.Pfc.PortStateControllers

/-! A bounded ordered collection for concrete witnesses. Its operations
have the same contracts for every machine ID and every stored list. -/

namespace PfcControl.Reception

open Aeneas Aeneas.Std Result RustTime.event RustTime.scalar

structure BoundedSet (ty : UScalarTy) where
  values : List (UScalar ty)
  strict : (values.map (·.val)).Pairwise (· < ·)
  fits : values.length ≤ Usize.max

namespace BoundedSet

variable {ty : UScalarTy}

def empty : BoundedSet ty := ⟨[], by simp, Nat.zero_le _⟩

private def sort (xs : List (UScalar ty)) := xs.mergeSort fun x y => x.val ≤ y.val

private theorem sorted {xs : List (UScalar ty)}
    (unique : xs.Nodup) : ((sort xs).map (·.val)).Pairwise (· < ·) := by
  have le := List.pairwise_mergeSort (le := fun x y : UScalar ty => x.val ≤ y.val)
    (by simp; omega) (by simp; omega) xs
  have nodup : (sort xs).Nodup := (List.mergeSort_perm xs _).nodup_iff.mpr unique
  apply List.pairwise_map.mpr
  exact le.imp₂ (fun a b h ne => Nat.lt_of_le_of_ne (of_decide_eq_true h)
    (mt (UScalar.eq_equiv a b).mpr ne)) nodup

def insert (s : BoundedSet ty) (x : UScalar ty) : Result (BoundedSet ty) :=
  if h : x ∈ s.values then ok s
  else if room : s.values.length < Usize.max then
    ok ⟨sort (x :: s.values), sorted (List.nodup_cons.mpr ⟨h, s.strict.nodup.of_map _⟩),
      by simpa [sort] using room⟩
  else fail .maximumSizeExceeded

def remove (s : BoundedSet ty) (x : UScalar ty) : Result (BoundedSet ty) :=
  let ys := s.values.filter (· != x)
  have sub : ys.Sublist s.values := List.filter_sublist
  ok ⟨ys, s.strict.sublist (sub.map _), sub.length_le.trans s.fits⟩

theorem insert_mem (s : BoundedSet ty) (x : UScalar ty) (room : s.values.length < Usize.max) :
    ∃ t, insert s x = ok t ∧ ∀ y, y ∈ t.values ↔ y = x ∨ y ∈ s.values := by
  unfold insert
  split
  · rename_i mem
    exact ⟨_, rfl, fun y => ⟨Or.inr, fun h => h.elim (fun eq => eq.symm ▸ mem) id⟩⟩
  · exact ⟨_, rfl, by simp [sort]⟩

theorem remove_mem (s : BoundedSet ty) (x : UScalar ty) :
    ∃ t, remove s x = ok t ∧ ∀ y, y ∈ t.values ↔ y ≠ x ∧ y ∈ s.values := by
  exact ⟨_, rfl, by simp [and_comm]⟩

end BoundedSet

abbrev OrderedSet := BoundedSet .U64

namespace OrderedSet

def ids (s : OrderedSet) : List NodeId := s.values

def ofList (xs : List NodeId) (strict : (xs.map (·.val)).Pairwise (· < ·))
    (fits : xs.length ≤ Usize.max) : OrderedSet := ⟨xs, strict, fits⟩

def ops : pfc.reception.Controllers OrderedSet where
  len s := ok ((Slice.from s.values s.fits).len)
  members s := ok (alloc.vec.Vec.from s.values s.fits)
  «matches» s xs := ok (s.values = xs.val)
  insert := BoundedSet.insert
  remove := BoundedSet.remove

theorem model : Ordered ops ids := by
  refine ⟨BoundedSet.strict, fun s => ⟨_, rfl, ?_⟩, fun s => ⟨_, rfl, alloc.vec.Vec.from_val _ _⟩,
    BoundedSet.insert_mem, BoundedSet.remove_mem, ?_⟩
  · simp [ids, Slice.from_val]
  · intro s xs eq
    simp [ops, ← eq, ids]

end OrderedSet

end PfcControl.Reception
