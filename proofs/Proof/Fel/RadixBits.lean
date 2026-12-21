module
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-!
# Geometry of the monotone radix queue

A bucket is the first binary prefix that differs from the floor, counting
from the most significant end. Division by powers of two lets us reason
about all 64 buckets without enumerating timestamps or bit positions.
-/

namespace FelProof

def bucket (floor time : Nat) : Nat := Nat.log 2 (time ^^^ floor)

private theorem xor_zero_iff {x y : Nat} : x ^^^ y = 0 ↔ x = y := by
  constructor
  · intro h
    calc
      x = (x ^^^ y) ^^^ y := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      _ = y := by rw [h, Nat.zero_xor]
  · rintro rfl
    exact Nat.xor_self x

theorem bucket_lt {f t : Nat} (h : f < t) (b : Nat) :
    bucket f t < b ↔ t / 2^b = f / 2^b := by
  have ne : t ^^^ f ≠ 0 := mt xor_zero_iff.mp (Nat.ne_of_gt h)
  rw [bucket, Nat.log_lt_iff_lt_pow (by decide) ne, ← xor_zero_iff, ← Nat.xor_div_two_pow]
  simp [Nat.div_eq_zero_iff]

theorem bucket_range {f t : Nat} (h : f < t) (fit : t < 2^64) : bucket f t < 64 := by
  rw [bucket_lt h, Nat.div_eq_of_lt fit, Nat.div_eq_of_lt (Nat.lt_trans h fit)]

/-- Each nonempty bucket precedes every bucket of larger index. -/
theorem bucket_mono {f s t : Nat} (hs : f < s) (le : s ≤ t) :
    bucket f s ≤ bucket f t := by
  have ht := Nat.lt_of_lt_of_le hs le
  apply Nat.le_of_lt_succ
  rw [bucket_lt hs]
  have e := (bucket_lt ht (bucket f t + 1)).mp (Nat.lt_succ_self _)
  exact Nat.le_antisymm ((Nat.div_le_div_right le).trans e.le) (Nat.div_le_div_right hs.le)

/-- At the differing bit, a later time occupies the other half of the same block. -/
theorem bucket_half {f t b : Nat} (h : f < t) (hb : bucket f t = b) :
    t / 2^b = f / 2^b + 1 := by
  have same := (bucket_lt h (b+1)).mp (by omega)
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at same
  have diff : t / 2^b ≠ f / 2^b := mt (bucket_lt h b).mpr (by omega)
  have ord : f / 2^b ≤ t / 2^b := Nat.div_le_div_right h.le
  omega

/-- Pulling the minimum moves every later member strictly down. -/
theorem pull_down {f s t : Nat} (hs : f < s) (ht : s < t)
    (same : bucket f t = bucket f s) : bucket s t < bucket f s := by
  rw [bucket_lt ht, bucket_half (Nat.lt_trans hs ht) same, bucket_half hs rfl]

/-- Advancing the floor leaves all higher buckets at exactly their old index. -/
theorem pull_stable {f s t : Nat} (hs : f < s) (ht : f < t)
    (higher : bucket f s < bucket f t) : s < t ∧ bucket s t = bucket f t := by
  have st : s < t := Nat.lt_of_not_ge (fun le => Nat.not_le_of_lt higher (bucket_mono ht le))
  refine ⟨st, Nat.le_antisymm (Nat.le_of_lt_succ ?_) (Nat.le_of_not_gt ?_)⟩
  · rw [bucket_lt st, (bucket_lt hs _).mp (Nat.lt_succ_of_lt higher)]
    exact (bucket_lt ht _).mp (Nat.lt_succ_self _)
  · intro lt
    have e := (bucket_lt st _).mp lt
    rw [(bucket_lt hs _).mp higher] at e
    exact Nat.lt_irrefl _ ((bucket_lt ht _).mpr e)

end FelProof
