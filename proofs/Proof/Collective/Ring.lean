import Proof.Collective.Spec

/-! Facts about the spec's rings: positions on a ring that orders `0 … n − 1`, and the closed
form of the forwarding recursion `carried`, which lowering computes as an owner offset. -/

namespace CollectiveProof

open CollectiveSpec

variable {ring : List Nat} {n : Nat}

theorem orders_length (h : orders n ring) : ring.length = n := by
  simpa using h.length_eq

theorem orders_nodup (h : orders n ring) : ring.Nodup :=
  h.nodup_iff.mpr (List.nodup_range)

theorem orders_mem (h : orders n ring) (r : Nat) : r ∈ ring ↔ r < n := by
  rw [h.mem_iff, List.mem_range]

theorem posOf_lt (h : orders n ring) {r : Nat} (hr : r < n) : posOf ring r < n := by
  rw [← orders_length h]
  exact List.idxOf_lt_length_iff.mpr ((orders_mem h r).mpr hr)

theorem rankAt_eq (h : orders n ring) {p : Nat} (hp : p < n) :
    rankAt ring p = ring[p]'(by rw [orders_length h]; exact hp) := by
  simp [rankAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [orders_length h]; exact hp)]

theorem rankAt_lt (h : orders n ring) {p : Nat} (hp : p < n) : rankAt ring p < n := by
  rw [rankAt_eq h hp]
  exact (orders_mem h _).mp (List.getElem_mem _)

theorem rankAt_posOf (h : orders n ring) {r : Nat} (hr : r < n) :
    rankAt ring (posOf ring r) = r := by
  rw [rankAt_eq h (posOf_lt h hr)]
  exact List.getElem_idxOf ((List.idxOf_lt_length_iff).mpr ((orders_mem h r).mpr hr))

theorem posOf_rankAt (h : orders n ring) {p : Nat} (hp : p < n) :
    posOf ring (rankAt ring p) = p := by
  rw [rankAt_eq h hp]
  exact (orders_nodup h).idxOf_getElem p _

theorem prev_lt (h : orders n ring) {r : Nat} (hr : r < n) : prev ring n r < n :=
  rankAt_lt h (Nat.mod_lt _ (by omega))

theorem next_lt (h : orders n ring) {r : Nat} (hr : r < n) : next ring n r < n :=
  rankAt_lt h (Nat.mod_lt _ (by omega))

theorem posOf_prev (h : orders n ring) {r : Nat} (hr : r < n) :
    posOf ring (prev ring n r) = (posOf ring r + (n - 1)) % n :=
  posOf_rankAt h (Nat.mod_lt _ (by omega))

/-- The rank `j` predecessors back from `r`. -/
def back (ring : List Nat) (n : Nat) : Nat → Nat → Nat
  | 0, r => r
  | j + 1, r => prev ring n (back ring n j r)

theorem back_succ' (j r : Nat) : back ring n (j + 1) r = back ring n j (prev ring n r) := by
  induction j generalizing r with
  | zero => rfl
  | succ j ih => simp only [back] at ih ⊢; rw [ih]

/-- `j ≤ n` predecessors back from position `p` is position `p + n − j (mod n)`. -/
theorem posOf_iterate (h : orders n ring) {r : Nat} (hr : r < n) :
    ∀ j, j ≤ n → back ring n j r < n ∧
      posOf ring (back ring n j r) = (posOf ring r + n - j) % n
  | 0, _ => by
    refine ⟨hr, ?_⟩
    simp only [back, Nat.sub_zero, Nat.add_mod_right]
    exact (Nat.mod_eq_of_lt (posOf_lt h hr)).symm
  | j + 1, hj => by
    obtain ⟨lt, eq⟩ := posOf_iterate h hr j (by omega)
    simp only [back]
    refine ⟨prev_lt h lt, ?_⟩
    rw [posOf_prev h lt, eq, Nat.mod_add_mod]
    have : posOf ring r + n - j + (n - 1) = (posOf ring r + n - (j + 1)) + n := by omega
    rw [this, Nat.add_mod_right]

/-- A step `s ≥ 1` forwards the starting block of the rank `s − 1` positions back. -/
theorem carried_iterate (st : Nat → Nat) (r : Nat) :
    ∀ s, 1 ≤ s → carried ring n st r s = st (back ring n (s - 1) r)
  | 1, _ => rfl
  | s + 2, _ => by
    rw [carried, carried_iterate st (prev ring n r) (s + 1) (by omega)]
    simp only [Nat.add_sub_cancel, show s + 2 - 1 = s + 1 by omega, back_succ']

/-- The owner offset: two in an all-reduce's all-gather, one otherwise. -/
def offset : Algorithm → Phase → Nat
  | .allReduce, .allGather => 2
  | _, _ => 1

/-- The closed form lowering computes: in step `s` the rank at position `p` sends the block of
the rank at position `p + n − s + offset (mod n)`. -/
theorem owner_closed (h : orders n ring) (a : Algorithm) (ph : Phase) (ha : a.phases ≠ [])
    (hph : ph ∈ a.phases) {r s : Nat} (hr : r < n) (hs1 : 1 ≤ s) (hs : s < n) :
    owner ring n a ph r s = rankAt ring ((posOf ring r + n - s + offset a ph) % n) := by
  obtain ⟨lt, eq⟩ := posOf_iterate h hr (s - 1) (by omega)
  have hback : posOf ring r + n - (s - 1) = posOf ring r + n - s + 1 := by omega
  rw [hback] at eq
  by_cases special : a = .allReduce ∧ ph = .allGather
  · obtain ⟨rfl, rfl⟩ := special
    -- The all-gather starts with the block finished `n − 1` positions back, one position ahead.
    rw [owner, carried_iterate _ r s hs1]
    simp only [start]
    have n2 : 2 ≤ n := by omega
    rw [carried_iterate _ _ (n - 1) (by omega)]
    obtain ⟨lt2, eq2⟩ := posOf_iterate h (prev_lt h lt) (n - 1 - 1) (by omega)
    rw [posOf_prev h lt, eq, Nat.mod_add_mod,
      show posOf ring r + n - s + 1 + (n - 1) = posOf ring r + n - s + n by omega] at eq2
    have hp : posOf ring (back ring n (n - 1 - 1) (prev ring n (back ring n (s - 1) r))) =
        (posOf ring r + n - s + 2) % n := by
      rw [eq2, Nat.add_mod_right,
        show (posOf ring r + n - s) % n + n - (n - 1 - 1) = (posOf ring r + n - s) % n + 2 by
          omega,
        Nat.mod_add_mod]
    simp only [offset]
    rw [← hp, rankAt_posOf h lt2]
  · have plain : owner ring n a ph r s = back ring n (s - 1) r := by
      cases a <;> cases ph <;> simp_all [owner, start, Algorithm.phases, carried_iterate _ r s hs1]
    have : offset a ph = 1 := by
      cases a <;> cases ph <;> simp_all [offset]
    rw [plain, this, ← eq, rankAt_posOf h lt]

end CollectiveProof

namespace CollectiveProof

open CollectiveSpec

theorem owner_lt {ring : List Nat} {n : Nat} (h : orders n ring) (a : Algorithm) (ph : Phase)
    (hph : ph ∈ a.phases) {r s : Nat} (hr : r < n) (hs1 : 1 ≤ s) (hs : s < n) :
    owner ring n a ph r s < n := by
  rw [owner_closed h a ph (List.ne_nil_of_mem hph) hph hr hs1 hs]
  exact rankAt_lt h (Nat.mod_lt _ (by omega))

end CollectiveProof
