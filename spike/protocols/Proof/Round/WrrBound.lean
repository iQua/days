import Proof.Round.Wrr

namespace RoundProof.Wrr

open LeanGuard.Days.Semantics
open Aeneas.Std (Usize Slice)
open RustRound.image (PacketDescriptor)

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

theorem two_cycles (weights counts : List Nat) (cursor : Nat)
    (xs : Slice PacketDescriptor) (n : Usize) (head : Head)
    (size : weights.length = n.val) (heads : Heads xs n head)
    (valid : Valid weights counts cursor) (nonempty : xs.val ≠ []) :
    ∃ result, visit head weights.toArray n.val (2 * n.val) counts.toArray cursor = some result := by
  obtain ⟨current, width, pos⟩ := valid
  obtain ⟨j, lt, p, live⟩ := class_available heads (by omega) nonempty
  have positive : 0 < weights.toArray[j]! := by
    rw [List.getElem!_toArray, getElem!_pos weights j (by omega)]
    exact pos _ (List.getElem_mem _)
  apply reaches live lt positive _ _ _ (by omega) (by simp [width, size])
  unfold distance
  split_ifs <;> omega

theorem stable {head : Head} {weights : Counters} {n i fuel : Nat}
    {sent : Counters} {result : Pick}
    (service : visit head weights n fuel sent i = some result)
    (more : Nat) (le : fuel ≤ more) :
    visit head weights n more sent i = some result := by
  induction fuel generalizing i sent more with
  | zero => contradiction
  | succ fuel ih =>
    cases more with
    | zero => omega
    | succ more =>
      rw [visit] at service ⊢
      by_cases quota : sent[i]! < weights[i]!
      · cases h : head i
        · simp only [ite_eq_left quota, h] at service ⊢
          exact ih service _ (by omega)
        · simpa only [ite_eq_left quota, h] using service
      · rw [ite_eq_right quota] at service ⊢
        exact ih service _ (by omega)

/-- No arbitrary loop limit is assumed. Every larger fuel yields exactly
    the same choice, updated cursor and counter vector as LeanGuard. -/
theorem winner (line cursor : Nat) (weights counts : List Nat)
    (xs : Slice PacketDescriptor) (n : Usize) (head : Head)
    (size : weights.length = n.val) (heads : Heads xs n head)
    (valid : Valid weights counts cursor) (nonempty : xs.val ≠ []) :
    ∃ result, LeanGuard.Days.Semantics.Wrr.schedule line weights counts cursor (xs.val.map packet) =
        .ok result ∧ ∀ fuel ≥ 2 * n.val,
      visit head weights.toArray n.val fuel counts.toArray cursor = some result := by
  obtain ⟨result, done⟩ := two_cycles weights counts cursor xs n head size heads valid nonempty
  refine ⟨result, ?_, stable done⟩
  rw [schedule_refines line cursor weights counts xs n head size heads valid, done]
  rfl

end RoundProof.Wrr
