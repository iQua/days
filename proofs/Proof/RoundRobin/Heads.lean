import Proof.RoundRobin.Spec
import Batteries.Tactic.OpenPrivate
import Proof.Words

/-! Identify the first eligible packet with the head array in LeanGuard.
The visit arithmetic in this group builds on the Round proofs from the
protocol campaign (97493f6f). It does not depend on a Rust extraction. -/

namespace RoundProof

open LeanGuard.Days.Semantics
open private LeanGuard.Days.Semantics.classHeads from LeanGuard.Days.Semantics

abbrev Head := Nat → Option Packet

def heads (n : Nat) (xs : List Packet) : Head :=
  fun i => (LeanGuard.Days.Semantics.classHeads n xs)[i]!

theorem heads_size (n : Nat) (xs : List Packet) :
    (LeanGuard.Days.Semantics.classHeads n xs).size = n := by
  unfold LeanGuard.Days.Semantics.classHeads
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons, _root_.Array.size_setIfInBounds, ih]

theorem first_eligible (n i : Nat) (inside : i < n) (xs : List Packet) :
    heads n xs i = xs.find? (fun p => packetClass p n == i) := by
  have h : (LeanGuard.Days.Semantics.classHeads n xs)[i]?.join =
      xs.find? (fun p => packetClass p n == i) := by
    induction xs with
    | nil =>
      simp [LeanGuard.Days.Semantics.classHeads, inside]
    | cons p xs ih =>
      have step : LeanGuard.Days.Semantics.classHeads n (p :: xs) =
          (LeanGuard.Days.Semantics.classHeads n xs).setIfInBounds
            (packetClass p n) (some p) := rfl
      rw [step, _root_.Array.getElem?_setIfInBounds, heads_size, List.find?_cons]
      by_cases same : packetClass p n = i
      · simp [same, inside]
      · simpa [same, beq_eq_false_iff_ne.mpr same] using ih
  have bound : i < (LeanGuard.Days.Semantics.classHeads n xs).size := by rwa [heads_size]
  rw [← h, getElem?_pos _ i bound, heads, getElem!_pos _ i bound]
  rfl

theorem class_available {xs : List Packet} {n : Nat} (positive : 0 < n) (somePacket : xs ≠ []) :
    ∃ i, i < n ∧ ∃ p, heads n xs i = some p := by
  obtain ⟨x, m⟩ := List.exists_mem_of_ne_nil xs somePacket
  have lt : packetClass x n < n := Nat.mod_lt _ positive
  refine ⟨_, lt, ?_⟩
  rw [first_eligible _ _ lt]
  exact Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨x, m, by simp⟩)

end RoundProof
