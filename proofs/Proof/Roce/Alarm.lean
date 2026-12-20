import Proof.Roce.Slots

/-! Timer accounting between arbitrary cuts. A disarming reply can
fund the next send-side installation, because that reply issues no
replacement. The first send uses the first slot of an idle chain. -/

namespace RoceProof

open LeanGuard.Days.Roce
open RoceSpec (slots packets)

def earliest (rto now : Nat) : Option Nat → Nat
  | none => now
  | some d => min d (now + rto)

def reserve (stop rto now ticks : Nat) (due : Option Nat) : Nat :=
  if rto = 0 ∨ (due = none ∧ ticks = 0) then 0 else slots (earliest rto now due) stop rto

inductive Alarm (rto now : Nat) : Option Nat → Option Nat → Nat → Nat → Nat → Prop where
  | idle {d sent replies} : Alarm rto now d d sent replies 0
  | first (on : 0 < rto) : Alarm rto now none (some (now + rto)) 1 0 1
  | disarm {d} : Alarm rto now (some d) none 0 1 0
  | replace {d} (on : 0 < rto) : Alarm rto now (some d) (some (now + rto)) 0 1 1
  | fire (on : 0 < rto) : Alarm rto now (some now) (some (now + rto)) 0 0 1

variable {t n stop rto k m sent replies cost : Nat} {old due : Option Nat}

theorem reserve_mono (time : t ≤ n) (remaining : m ≤ k) :
    reserve stop rto n m old ≤ reserve stop rto t k old := by
  unfold reserve
  split
  · exact Nat.zero_le _
  split
  · grind
  · apply slots_mono
    cases old <;> simp only [earliest] <;> omega

/-- The caller can leave every per-send timer credit available for
other host wakeups. No future count of firings is supplied. -/
theorem Alarm.spent (step : Alarm rto n old due sent replies cost) (time : t ≤ n)
    (inside : n ≤ stop) (slotsLeft : m + sent ≤ k) :
    cost + reserve stop rto n m due ≤ replies + reserve stop rto t k old := by
  have move := reserve_mono (old := old) (stop := stop) (rto := rto) time
    (show m ≤ k by omega)
  cases step with
  | idle => omega
  | first on =>
    have room : k ≠ 0 := by omega
    have h := slots_spend on time inside
    simp only [reserve, Nat.ne_of_gt on, room, false_or, reduceCtorEq, false_and, ite_false,
      and_false, earliest, min_self, Nat.zero_add]
    omega
  | @disarm d =>
    by_cases off : rto = 0
    · simp [reserve, off]
    have loose := slots_move (stop := stop) (i := n) (p := rto) (Nat.pos_of_ne_zero off)
      (min_le_right d (n + rto))
    simp only [reserve, off, false_or, reduceCtorEq, false_and, ite_false, earliest] at move ⊢
    split <;> omega
  | @replace d on =>
    have h := slots_mono (stop := stop) (p := rto) (min_le_right d (n + rto))
    simp only [reserve, Nat.ne_of_gt on, false_or, reduceCtorEq, false_and, ite_false,
      earliest, min_self] at move ⊢
    omega
  | fire on =>
    have h := slots_step on inside
    simp only [reserve, Nat.ne_of_gt on, false_or, reduceCtorEq, false_and, ite_false,
      earliest, min_self, min_eq_left (Nat.le_add_right _ _)] at move ⊢
    omega

def idleChain (rto k : Nat) (old : Option Nat) := rto = 0 ∨ (old = none ∧ k = 0)

theorem Alarm.silent (step : Alarm rto n old due sent replies cost) (slotsLeft : m + sent ≤ k)
    (off : idleChain rto k old) : idleChain rto m due ∧ cost = 0 := by
  cases step <;> simp [idleChain] at off ⊢ <;> grind

theorem initial_reserve (rto stop t k replies : Nat) (old : Option Nat)
    (live : ¬idleChain rto k old) :
    k + replies + reserve stop rto t k old ≤
      RoceSpec.installations (some t) old stop rto k replies := by
  unfold idleChain at live
  simp only [reserve, RoceSpec.installations, ite_eq_right live]
  apply Nat.add_le_add_left
  apply slots_mono
  cases old <;> simp only [earliest] <;> omega

end RoceProof
