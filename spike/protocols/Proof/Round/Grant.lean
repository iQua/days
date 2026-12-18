import Proof.Round.Class

namespace RoundProof.Drr

/-- One class, with a fixed first eligible packet up to service. -/
def grants (bytes initial quantum : Nat) : Nat :=
  (bytes - initial + quantum - 1) / quantum

def grant (bytes quantum credit : Nat) : Nat :=
  if credit < bytes then credit + quantum else credit

def funding (bytes initial quantum : Nat) : Nat → Nat
  | 0 => initial
  | n + 1 => grant bytes quantum (funding bytes initial quantum n)

theorem needed_iff {q : Nat} (positive : 0 < q) (b d k : Nat) :
    grants b d q ≤ k ↔ b ≤ d + k * q := by
  unfold grants
  rw [Nat.div_le_iff_le_mul positive]
  omega

theorem funding_mono (b d q n : Nat) :
    funding b d q n ≤ funding b d q (n + 1) := by
  rw [funding, grant]
  split <;> omega

theorem funding_closed {q : Nat} (positive : 0 < q) (b d n : Nat) :
    funding b d q n = d + min n (grants b d q) * q := by
  induction n with
  | zero => simp [funding]
  | succ n ih =>
    rw [funding, grant, ih]
    by_cases h : grants b d q ≤ n
    · have enough := (needed_iff positive b d (grants b d q)).mp le_rfl
      rw [Nat.min_eq_right h, Nat.min_eq_right (Nat.le_succ_of_le h), ite_eq_right (by omega)]
    · have short := mt (needed_iff positive b d n).mpr h
      rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega),
        ite_eq_left (by omega), Nat.succ_mul]
      omega

theorem funded_iff {q : Nat} (positive : 0 < q) (b d n : Nat) :
    b ≤ funding b d q n ↔ grants b d q ≤ n := by
  rw [funding_closed positive, ← needed_iff positive, le_min_iff]
  simp

theorem stops_at_fit {q : Nat} (positive : 0 < q) (b d n : Nat)
    (last : n ≤ max (grants b d q) 1) :
    funding b d q n = if d < b then d + n * q else d := by
  rw [funding_closed positive]
  have zero : grants b d q ≤ 0 ↔ b ≤ d := by simpa using needed_iff positive b d 0
  split
  · rw [Nat.min_eq_left (by omega)]
  · rw [show grants b d q = 0 from by omega]
    simp

open Aeneas.Std

/-- The inline guard and word operation at scalar.rs:8830–8835. A class
    with no eligible head is skipped entirely by the caller. -/
def checked (bytes initial quantum : U64) : Nat → Option U64
  | 0 => some initial
  | n + 1 => do
    let credit ← checked bytes initial quantum n
    if credit.val < bytes.val then U64.checked_add credit quantum else some credit

theorem checked_refines (b d q : U64) (n : Nat) :
    (checked b d q n).map (·.val) =
      if funding b.val d.val q.val n < 2^64 then some (funding b.val d.val q.val n) else none := by
  induction n with
  | zero =>
    have fit : d.val < 2^64 := BitVec.isLt d.bv
    simp only [checked, funding, fit, ↓reduceIte, Option.map_some]
  | succ n ih =>
    have larger := funding_mono b.val d.val q.val n
    cases prev : checked b d q n with
    | none =>
      rw [prev] at ih
      split at ih
      · contradiction
      · rw [checked, prev, ite_eq_right (by omega)]; rfl
    | some c =>
      rw [prev, Option.map_some] at ih
      split at ih
      · have eq := Option.some.inj ih
        simp only [checked, prev, Bind.bind, Option.bind, funding, grant, ← eq]
        split
        next low =>
          have op := U64.checked_add_bv_spec c q
          cases sum : U64.checked_add c q <;> simp only [sum, U64.max_eq] at op
          · rw [ite_eq_right (by omega)]; rfl
          · rw [ite_eq_left (by omega), Option.map_some]; congr; omega
        next high =>
          rw [ite_eq_left (by omega), Option.map_some]
      · contradiction

end RoundProof.Drr
