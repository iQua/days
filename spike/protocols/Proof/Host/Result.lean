import Proof.Host.Replay

namespace HostProof

open Aeneas Aeneas.Std Result RustHost.image RustHost.scalar
open LeanGuard.Days.LinkReplay
open LeanGuard.Shared.Witness (Packet)
open private LeanGuard.Days.LinkReplay.isControl LeanGuard.Days.LinkReplay.insertHost
  from LeanGuard.Days.LinkReplay

/-- All restored residents of the same rank are equivalent for subsequent
    insertions. Their internal flow order need not survive a checkpoint. -/
def sortKey (x : Entry) : DaysExecutor.EventKey :=
  let rank := if LeanGuard.Days.LinkReplay.isControl x.packet then 0 else 1
  match x.resident.source_time_ns with
  | none => ⟨rank, 0, 0, 0⟩
  | some s => ⟨rank, s.val + 1, x.packet.flow, x.packet.payload⟩

def Sorted (xs : List Entry) : Prop :=
  xs.Pairwise (fun x y => sortKey x ≤ sortKey y)

def restore (x : Entry) : Entry :=
  {x with resident := {x.resident with source_time_ns := none}}

theorem restore_sorted {xs : List Entry} (ordered : Sorted xs) :
    Sorted (xs.map restore) := by
  unfold Sorted
  rw [List.pairwise_map]
  refine List.Pairwise.imp ?_ ordered
  intro a b
  change (sortKey a).lexLE (sortKey b) → (sortKey (restore a)).lexLE (sortKey (restore b))
  have cleared (x : Entry) : sortKey (restore x) = ⟨(sortKey x).timeNs, 0, 0, 0⟩ := by
    simp only [sortKey, restore]
    cases x.resident.source_time_ns <;> rfl
  rw [cleared, cleared]
  unfold DaysExecutor.EventKey.lexLE
  rintro (h | ⟨h, _⟩)
  · exact .inl h
  · exact .inr ⟨h, .inr ⟨rfl, .inr ⟨rfl, le_rfl⟩⟩⟩

theorem service_sorted {xs ys : List Entry} (ordered : Sorted xs) (removed : ys.Sublist xs) :
    Sorted ys :=
  List.Pairwise.sublist removed ordered

variable {packets : Packets} {t : Times} {xs : List Entry} {a : Entry} {now : U64}

private theorem sort_key_iff (x : Entry) (row : Present packets t x)
    (stamp : a.resident.source_time_ns = some now) (arrived : t.getD a.packet.payload 0 = now.val)
    (tie : Aligned now a.packet x.packet x.resident) :
    before t a.packet x.packet = true ↔ sortKey x ≤ sortKey a := by
  rw [before_iff]
  change _ ↔ (sortKey x).lexLE (sortKey a)
  simp only [sortKey, stamp, DaysExecutor.EventKey.lexLE, replayKey, arrived, row.2.2]
  unfold Aligned at tie
  cases h : x.resident.source_time_ns <;>
    cases hp : LeanGuard.Days.LinkReplay.isControl a.packet <;>
    cases hq : LeanGuard.Days.LinkReplay.isControl x.packet <;>
    simp [h, hp, hq, show (0#u64).val = 0 from rfl] at tie ⊢ <;> omega

private theorem flags_sorted (ordered : Sorted xs)
    (test : ∀ x ∈ xs, before t a.packet x.packet = true ↔ sortKey x ≤ sortKey a) :
    (flags t a.packet xs).Pairwise (fun x y => y = true → x = true) := by
  rw [flags, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ ordered
  intro x y hx hy le next
  exact (test x hx).mpr (DaysExecutor.EventKey.le_trans le ((test y hy).mp next))

private theorem front_le (t : Times) (p : Packet) (xs : List Entry) :
    front (flags t p xs) ≤ xs.length := by
  simpa [flags, front] using List.idxOf_le_length (a := false) (l := flags t p xs)

private theorem insertion_sorted (ordered : Sorted xs)
    (test : ∀ x ∈ xs, before t a.packet x.packet = true ↔ sortKey x ≤ sortKey a) :
    Sorted (xs.insertIdx (front (flags t a.packet xs)) a) := by
  induction xs with
  | nil => simp [front, flags, Sorted]
  | cons x xs ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp ordered
    have head := test x (by simp)
    have rest := ih tail (fun y m => test y (List.mem_cons_of_mem x m))
    have split : front (flags t a.packet (x :: xs)) =
        if before t a.packet x.packet then front (flags t a.packet xs) + 1 else 0 := by
      simp [front, flags, List.idxOf_cons]
      cases before t a.packet x.packet <;> rfl
    rw [split]
    split
    next yes =>
      rw [List.insertIdx_succ_cons, Sorted, List.pairwise_cons]
      refine ⟨?_, rest⟩
      intro y m
      rcases (List.mem_insertIdx (front_le _ _ _)).mp m with rfl | old
      · exact head.mp yes
      · exact first y old
    next no =>
      have rev := (DaysExecutor.EventKey.le_total _ _).resolve_left (mt head.mpr no)
      rw [List.insertIdx_zero, Sorted, List.pairwise_cons]
      refine ⟨?_, ordered⟩
      intro y m
      rcases List.mem_cons.mp m with rfl | mem
      · exact rev
      · exact DaysExecutor.EventKey.le_trans rev (first y mem)

private theorem project (xs : List Entry) (i : Nat) (a : Entry) :
    (xs.insertIdx i a).map Entry.pos = (xs.map Entry.pos).insertIdx i a.pos := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih => cases i <;> simp [List.insertIdx_succ_cons, ih]

/-- Composition of the extracted functions with the two inline scan models.
    Includes the whole private reference update and the induction invariant. -/
theorem enqueue_refines (q : Queue) (ordered : Sorted xs) (waiting : q.waiting = xs.map Entry.pos)
    (rows : ∀ x ∈ xs, Present packets t x)
    (fresh : Matches a.resident.descriptor a.packet) (hop : a.hop = 0)
    (stamp : a.resident.source_time_ns = some now) (arrived : t.getD a.packet.payload 0 = now.val)
    (tie : ∀ x ∈ xs, Aligned now a.packet x.packet x.resident) :
    ∃ i, position a.resident.descriptor now (xs.map Entry.resident) = ok i ∧ i ≤ xs.length ∧
      LeanGuard.Days.LinkReplay.insertHost packets t a.packet q =
        .ok {q with waiting := (xs.insertIdx i a).map Entry.pos} ∧
      Sorted (xs.insertIdx i a) := by
  have test := fun x m => sort_key_iff x (rows x m) stamp arrived (tie x m)
  refine ⟨_, (position_refines_iff _ _ fresh arrived rows tie).mpr
    (.inr (flags_sorted ordered test)), front_le _ _ _, ?_, insertion_sorted ordered test⟩
  rw [insert_host_refines q waiting rows, project, waiting, Entry.pos, hop, fresh.2.2]

theorem aligned_of_epoch (p : Packet)
    (epoch : 0 < now.val ∨ ∀ x ∈ xs, x.resident.source_time_ns ≠ none) :
    ∀ x ∈ xs, Aligned now p x.packet x.resident := by
  intro x m cleared zero
  rcases epoch with positive | known
  · omega
  · exact (known x m cleared).elim

end HostProof
