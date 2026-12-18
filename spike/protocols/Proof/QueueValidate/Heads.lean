import Proof.QueueValidate.Class
import Batteries.Tactic.OpenPrivate

namespace QueueValidateProof

open Aeneas Aeneas.Std Result
open RustQueueValidate.image
open LeanGuard.Days
open private LeanGuard.Days.Semantics.classHeads from LeanGuard.Days.Semantics

/-- The predicate tests a single extracted class result. The traversal
    below is a Lean composition, since the enclosing Rust selector does
    not translate through its nested loops. -/
def inClass (count : Usize) (i : Nat) (p : PacketDescriptor) : Result Bool := do
  let k ← RustQueueValidate.scalar.scheduler_class p.flow count
  ok (k.any (fun x => x.val = i))

private theorem heads_size (count : Nat) (ps : List Semantics.Packet) :
    (LeanGuard.Days.Semantics.classHeads count ps).size = count := by
  unfold LeanGuard.Days.Semantics.classHeads
  induction ps with
  | nil => simp
  | cons p ps ih => simp only [List.foldr_cons, _root_.Array.size_setIfInBounds, ih]

private theorem inClass_refines (count : Usize) (i : Nat) (p : PacketDescriptor) :
    inClass count i p = ok (decide
      (Semantics.packetClass (packet p) count.val = i ∧ i < count.val)) := by
  have cls := runtime_class p count
  unfold inClass
  split at cls
  · rename_i zero
    simp [cls, zero]
  · obtain ⟨k, run, small, eq⟩ := cls
    rw [run, bind_ok, ← eq]
    simp only [Option.any_some]
    by_cases found : k.val = i
    · subst i
      simp [small]
    · simp [found]

/-- DRR and WRR both use this private reference to take the first eligible
    packet of a class in physical order. The predicate works on arbitrary
    candidate lists, including zero classes and out-of-range queries. -/
theorem class_heads_refines (count : Usize) (i : Nat) (eligible : List PacketDescriptor) :
    (do let head ← eligible.findM? (inClass count i); ok (head.map packet)) =
    ok ((LeanGuard.Days.Semantics.classHeads count.val (eligible.map packet))[i]?.join) := by
  induction eligible with
  | nil =>
    simp only [List.findM?, List.map_nil, LeanGuard.Days.Semantics.classHeads, List.foldr_nil,
      _root_.Array.getElem?_replicate]
    rw [show (pure (none : Option PacketDescriptor) : Result _) = ok none from rfl, bind_ok]
    split <;> rfl
  | cons p ps ih =>
    have step : LeanGuard.Days.Semantics.classHeads count.val (packet p :: ps.map packet) =
        (LeanGuard.Days.Semantics.classHeads count.val (ps.map packet)).setIfInBounds
          (Semantics.packetClass (packet p) count.val) (some (packet p)) := by
      rfl
    rw [List.map_cons, step, _root_.Array.getElem?_setIfInBounds, heads_size]
    rw [List.findM?, inClass_refines]
    by_cases same : Semantics.packetClass (packet p) count.val = i
    · by_cases valid : i < count.val
      · simp [same, valid, show (pure (some p) : Result _) = ok (some p) from rfl]
      · rw [_root_.Array.getElem?_eq_none (show
          (LeanGuard.Days.Semantics.classHeads count.val (ps.map packet)).size ≤ i by
            rw [heads_size]; omega)] at ih
        simpa [same, valid] using ih
    · simpa [same] using ih

end QueueValidateProof
