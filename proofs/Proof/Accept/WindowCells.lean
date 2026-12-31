import Proof.Dispatch.FalconWindow

/-! # Counting the occupied cells of a saved Falcon window

The validator traverses each unwrapped packet number once. Each positive
test points to a distinct cell. Equality with the physical population
therefore excludes stray bits and departure times, including at wrap. -/

namespace DispatchProof.Accept.WindowRows

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.falcon_window
open FalconSpec FalconProof SelectiveProof
open CardProof (ran same)

variable {w v : falcon_window.FalconWindow} {k base i : Nat} {ps : List Packet}

/-- An injection into the occupied cells with the same count is onto. -/
theorem accounted {α : Type} {xs : List α} {live : α → Bool} {used : List Nat} {n : Nat}
    (fits : xs.length ≤ n) (size : used.length = xs.countP live)
    (points : ∀ i x, xs[i]? = some x → live x = true → (base + i) % n ∈ used) :
    ∀ j ∈ used, ∃ i x, xs[i]? = some x ∧ live x = true ∧ (base + i) % n = j := by
  let picks := xs.zipIdx.filter (live ∘ Prod.fst)
  let cell (p : α × Nat) := (base + p.2) % n
  have index {p} (mem : p ∈ picks) : xs[p.2]? = some p.1 :=
    List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp mem).1
  have unique : (picks.map cell).Nodup := by
    have once : (xs.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd, ← List.range_eq_range']
      exact List.nodup_range
    refine List.Nodup.map_on (fun p mp q mq eq => ?_) ((once.of_map _).filter _)
    apply List.inj_on_of_nodup_map once (List.mem_filter.mp mp).1 (List.mem_filter.mp mq).1
    exact place_inj (base := base) (P := n)
      (lt_of_lt_of_le (List.getElem?_eq_some_iff.mp (index mp)).1 fits)
      (lt_of_lt_of_le (List.getElem?_eq_some_iff.mp (index mq)).1 fits) eq
  have sub : picks.map cell ⊆ used := by
    intro j mem
    obtain ⟨p, mp, rfl⟩ := List.mem_map.mp mem
    exact points _ _ (index mp) (List.mem_filter.mp mp).2
  have length : used.length = (picks.map cell).length := by
    rw [List.length_map, size]
    unfold picks
    rw [← List.countP_eq_length_filter, ← List.countP_map, List.zipIdx_map_fst]
  have perm := (List.subperm_of_subset unique sub).perm_of_length_le length.le
  intro j mem
  obtain ⟨p, mp, eq⟩ := List.mem_map.mp (perm.mem_iff.mpr mem)
  exact ⟨_, _, index mp, (List.mem_filter.mp mp).2, eq⟩

private theorem location (x m : Nat) :
    (x % (m * 64)) / 64 = x / 64 % m ∧ (x % (m * 64)) % 64 = x % 64 := by
  constructor
  · rw [Nat.mul_comm m 64, Nat.mod_mul_right_div_self]
  · exact Nat.mod_mod_of_dvd x (dvd_mul_left 64 m)

private theorem full {ws : Slice U64} (pos : 0 < ws.length) (small : ws.length ≤ 510) :
    RingInv ws 0 (ws.length * 64) := by
  refine ⟨pos, small, Nat.zero_le _, by simp, fun a ha b hb _ => ?_⟩
  exact ⟨a * 64 + b, Nat.zero_le _, by omega, by rw [show (a * 64 + b) / 64 = a by omega, Nat.mod_eq_of_lt ha], by omega⟩

/-- All set bits of either ring occur in the logical interval, and every
    set bit there belongs to a packet counted in the traversal. -/
theorem bitmap {α : Type} {xs : List α} {live : α → Bool} {ws : Slice U64}
    (pos : 0 < ws.length) (small : ws.length ≤ 510) (fits : xs.length ≤ ws.length * 64)
    (size : slicePopcount ws = xs.countP live)
    (points : ∀ i x, xs[i]? = some x → live x = true → bit ws (base + i) = true) :
    RingInv ws base (base + xs.length) ∧ ∀ i x, xs[i]? = some x → bit ws (base + i) = live x := by
  let width := ws.length * 64
  let used := sliceSet ws 0 width
  have pop : used.length = xs.countP live := (slicePopcount_eq_card _ _ _ (full pos small)).symm.trans size
  have cell (x : Nat) : x % width ∈ used ↔ bit ws x = true := by
    rw [← mem_iff_in, mem_sliceSet _ _ _ _ pos]
    obtain ⟨a, b⟩ := location x ws.length
    simp [width, bit, Nat.mod_lt x (by unfold width; omega : 0 < width), a, b]
  have all := accounted (base := base) fits pop fun i x at' yes => (cell _).mpr (points i x at' yes)
  constructor
  · refine ⟨pos, small, Nat.le_add_right .., by omega, fun a ha b hb liveBit => ?_⟩
    have set : bit ws (a * 64 + b) = true := by
      rw [bit, show (a * 64 + b) / 64 = a by omega, Nat.mod_eq_of_lt ha, show (a * 64 + b) % 64 = b by omega]
      exact liveBit
    obtain ⟨i, x, at', _, eq⟩ := all _ ((cell _).mpr set)
    have := (List.getElem?_eq_some_iff.mp at').1
    obtain ⟨l, r⟩ := location (base + i) ws.length
    have low : a * 64 + b < width := by unfold width; omega
    rw [Nat.mod_eq_of_lt low] at eq
    rw [eq] at l r
    exact ⟨base + i, by omega, by omega, by omega, by omega⟩
  · intro i x at'
    apply Bool.eq_iff_iff.mpr
    refine ⟨fun yes => ?_, points _ _ at'⟩
    obtain ⟨j, y, there, live', eq⟩ := all _ ((cell _).mpr yes)
    have same' := place_inj (base := base) (P := width)
      (lt_of_lt_of_le (List.getElem?_eq_some_iff.mp there).1 fits)
      (lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at').1 fits) eq
    subst j
    cases Option.some.inj (at'.symm.trans there)
    exact live'

end DispatchProof.Accept.WindowRows
