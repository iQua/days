import Proof.Host.Key

namespace HostProof

/-- The head scan stops at the first greater key. The tail scan inserts
    immediately after the last key at most the new key, defaulting to 0. -/
def front (xs : List Bool) : Nat := xs.idxOf false
def back (xs : List Bool) : Nat := xs.length - xs.reverse.idxOf true

def choose (control : Bool) (xs : List Bool) : Nat :=
  if control then front xs
  else if xs.getLast?.getD true then xs.length
  else back xs

theorem choose_eq (control : Bool) (xs : List Bool) :
    choose control xs = if control then front xs else back xs := by
  unfold choose
  cases control
  · simp only [Bool.false_eq_true, ↓reduceIte, back, List.getLast?_eq_head?_reverse,
      ← show xs.reverse.length = xs.length from List.length_reverse]
    cases xs.reverse with
    | nil => rfl
    | cons b ys => cases b <;> simp
  · rfl

/-- Exact domain of equality of the two scans. The data scan needs no
    global sortedness assumption beyond this partition for the new key. -/
theorem scan_iff (xs : List Bool) :
    back xs = front xs ↔ xs.Pairwise (fun x y => y = true → x = true) := by
  induction xs with
  | nil => simp [front, back]
  | cons b xs ih =>
    rw [List.pairwise_cons, ← ih]
    have le := List.idxOf_le_length (a := true) (l := xs.reverse)
    rw [List.length_reverse] at le
    cases b
    · by_cases h : true ∈ xs
      · have lt := List.idxOf_lt_length_of_mem (List.mem_reverse.mpr h)
        rw [List.length_reverse] at lt
        simp [front, back, List.idxOf_append, h]
        omega
      · have none (y : Bool) (m : y ∈ xs) : y ≠ true := by rintro rfl; contradiction
        have sorted : back xs = front xs := ih.mpr
          (List.pairwise_of_forall_mem_list fun _ _ y m eq => (none y m eq).elim)
        have z : back (false :: xs) = 0 := by
          unfold back
          rw [List.idxOf_eq_length (by simp [h]), List.length_reverse, Nat.sub_self]
        rw [z]
        simp [sorted, front, h]
    · by_cases h : true ∈ xs
      · simp [front, back, List.idxOf_append, h]
        omega
      · simp [front, back, List.idxOf_append, h]

theorem choose_refines_iff (control : Bool) (xs : List Bool) :
    choose control xs = front xs ↔
      control = true ∨ xs.Pairwise (fun x y => y = true → x = true) := by
  cases control <;> simp [choose_eq, scan_iff]

end HostProof
