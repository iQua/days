import Proof.RoundRobin.Wrr

namespace RoundProof.Wrr

open LeanGuard.Days.Semantics

/-- Visits still needed to reach a particular nonempty class. If it
    cannot pay now it must leave once, resetting the counter. -/
def distance (n : Nat) (weights sent : Counters) (i j : Nat) : Nat :=
  (if j < i then (n - i) + j else j - i) +
    if sent[j]! < weights[j]! then 0 else n

private theorem next_index {i n : Nat} (current : i < n) :
    (i + 1) % n = if i + 1 = n then 0 else i + 1 := by
  split
  · rename_i h; rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem distance_decreases (n : Nat) (weights sent : Counters) (i j : Nat)
    (current : i < n) (target : j < n) (size : sent.size = n) (positive : 0 < weights[j]!)
    (miss : i = j → ¬ sent[j]! < weights[j]!) :
    distance n weights (sent.set! i 0) ((i + 1) % n) j < distance n weights sent i j := by
  rw [next_index current]
  by_cases eq : i = j
  · subst i
    simp only [distance, Array.getElem!_set!_self sent j 0 (by omega),
      ite_eq_left positive, ite_eq_right (miss rfl)]
    split_ifs <;> omega
  · simp only [distance, Array.getElem!_set!_ne _ _ _ _ eq]
    split_ifs <;> omega

private theorem reaches {head : Head} {weights : Counters} {n j : Nat} {p : Packet}
    (live : head j = some p) (target : j < n) (positive : 0 < weights[j]!)
    (fuel : Nat) (sent : Counters) (i : Nat) (current : i < n) (size : sent.size = n)
    (enough : distance n weights sent i j < fuel) :
    ∃ r, visit head weights n fuel sent i = some r := by
  induction fuel generalizing sent i with
  | zero => omega
  | succ fuel ih =>
    have next (miss : i = j → ¬ sent[j]! < weights[j]!) :
        ∃ r, visit head weights n fuel (sent.set! i 0) ((i + 1) % n) = some r := by
      have lt := distance_decreases n weights sent i j current target size positive miss
      apply ih _ _ (Nat.mod_lt _ (by omega)) _ (by omega)
      rw [Array.size_set!, size]
    rw [visit]
    split
    next allowed =>
      cases h : head i with
      | some q => exact ⟨_, rfl⟩
      | none =>
        apply next
        intro eq
        subst i
        rw [h] at live
        contradiction
    next spent =>
      exact next (by rintro rfl; exact spent)

/-- A nonempty opportunity always wins within two cycles. The first
can reset an exhausted quota, the second must encounter a live class. -/
theorem two_cycles (weights counts : List Nat) (cursor : Nat)
    (xs : List Packet) (valid : Valid weights counts cursor) (nonempty : xs ≠ []) :
    ∃ result, visit (heads weights.length xs) weights.toArray weights.length (2 * weights.length)
      counts.toArray cursor = some result := by
  obtain ⟨current, width, pos⟩ := valid
  obtain ⟨j, lt, p, live⟩ := class_available (Nat.zero_lt_of_lt current) nonempty
  have positive : 0 < weights.toArray[j]! := by
    rw [List.getElem!_toArray, getElem!_pos weights j lt]
    exact pos _ (List.getElem_mem _)
  apply reaches live lt positive _ _ _ current (by simp [width])
  unfold distance
  split_ifs <;> omega

end RoundProof.Wrr
