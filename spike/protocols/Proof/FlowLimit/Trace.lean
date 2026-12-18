import Proof.FlowLimit.Cost

namespace FlowLimitProof
open LeanGuard.Days.Semantics.Rate

/-- Count tick opportunities, at the configured interval, without
    intervening feedback, back pressure or an early stop. -/
def run (s : State) (now : Nat) : Nat → State
  | 0 => s
  | k + 1 =>
    if s.totalBytes ≤ s.emittedBytes then s else
    let p := min s.packetSizeBytes (s.totalBytes - s.emittedBytes)
    let out := tick s p now (now + (k + 1) * s.pacingIntervalNs)
    run out.state (now + s.pacingIntervalNs) k

def price (s : State) := packetCost s s.packetSizeBytes

def paid (s : State) (n r : Nat) : Prop :=
  funded (n * price s + packetCost s r) s.creditQuanta (tickCredit s)

def count (s : State) (n r : Nat) :=
  rounds n r (price s) (packetCost s r) s.creditQuanta (tickCredit s)

theorem tick_state (s : State) (p now stop : Nat) :
    (tick s p now stop).state =
    if packetCost s p ≤ s.creditQuanta + tickCredit s then
      { s with emittedBytes := s.emittedBytes + p,
               creditQuanta := s.creditQuanta + tickCredit s - packetCost s p }
    else { s with creditQuanta := s.creditQuanta + tickCredit s } := by
  by_cases hp : p = 0
  · subst p
    simp only [tick, packetCost, Nat.zero_mul, Nat.zero_le, ite_true, Nat.add_zero, Nat.sub_zero]
    split <;> first | rfl | split <;> rfl
  · unfold tick
    by_cases h : packetCost s p ≤ s.creditQuanta + tickCredit s
    · simp only [h, hp, ite_true, ite_false]
      split <;> first | rfl | split <;> rfl
    · simp only [h, ite_true, ite_false, Nat.add_zero]
      split <;> first | rfl | split <;> rfl

theorem done_run (s : State) (now k : Nat) (done : s.totalBytes ≤ s.emittedBytes) :
    run s now k = s := by
  cases k <;> simp only [run, done, ite_true]

theorem count_zero (s : State) : count s 0 0 = 0 := by simp [count, rounds, full_zero]

theorem count_pos (s : State) (n r : Nat) (left : 0 < n ∨ 0 < r) : 0 < count s n r := by
  simp only [count, rounds, fullTicks]
  split <;> omega

private theorem last_step (s : State) (now k r : Nat)
    (small : r < s.packetSizeBytes) (pos : 0 < r)
    (rem : s.totalBytes - s.emittedBytes = r) (pay : paid s 0 r)
    (ih : ∀ (u : State) (time : Nat), r < u.packetSizeBytes → u.totalBytes - u.emittedBytes = r →
      paid u 0 r → (u.totalBytes ≤ (run u time k).emittedBytes ↔ count u 0 r ≤ k)) :
    s.totalBytes ≤ (run s now (k + 1)).emittedBytes ↔ count s 0 r ≤ k + 1 := by
  have enough : funded (1 * packetCost s r) s.creditQuanta (tickCredit s) := by
    simpa [paid] using pay
  rw [run, ite_eq_right (by omega), rem, Nat.min_eq_right (Nat.le_of_lt small)]
  dsimp only
  rw [tick_state, count,
    rounds_last (Nat.ne_of_gt pos)]
  split
  next ready =>
    rw [done_run _ _ _ (by dsimp; omega), full_iff enough]
    have h := Nat.mul_le_mul_right (tickCredit s) (show 1 ≤ k + 1 by omega)
    simp only [Nat.one_mul] at *
    omega
  next blocked =>
    rw [full_block (n := 0) enough (by omega)]
    simp only [Nat.add_le_add_iff_right]
    have step := ih {s with creditQuanta := s.creditQuanta + tickCredit s}
      (now + s.pacingIntervalNs) small rem (by
        unfold paid funded at *
        change 0 < tickCredit s ∨ 0 * price s + packetCost s r ≤ s.creditQuanta + tickCredit s
        omega)
    rw [count, rounds_last (Nat.ne_of_gt pos)] at step
    exact step

theorem run_iff (s : State) (now k n r : Nat)
    (small : r < s.packetSizeBytes)
    (rem : s.totalBytes - s.emittedBytes = n * s.packetSizeBytes + r)
    (pay : paid s n r) :
    s.totalBytes ≤ (run s now k).emittedBytes ↔ count s n r ≤ k := by
  induction k generalizing s now n with
  | zero =>
    by_cases left : 0 < n ∨ 0 < r
    · have hp := count_pos s n r left
      have h : 0 < n * s.packetSizeBytes + r := by
        rcases left with hn|hr
        · exact Nat.add_pos_left (Nat.mul_pos hn (by omega)) _
        · omega
      rw [run]
      omega
    · obtain ⟨rfl, rfl⟩ : n = 0 ∧ r = 0 := by omega
      simp only [Nat.zero_mul, Nat.add_zero] at rem
      rw [run, count_zero]
      omega
  | succ k ih =>
    cases n with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add] at rem
      by_cases zero : r = 0
      · rw [zero]
        rw [done_run _ _ _ (by omega), count_zero]
        omega
      · exact last_step s now k r small (by omega) rem pay fun u t smaller h =>
          ih u t 0 smaller (by simpa using h)
    | succ n =>
      rw [Nat.succ_mul] at rem
      have enough : funded ((n + 1) * price s) s.creditQuanta (tickCredit s) := by
        unfold paid funded at *
        omega
      rw [run, ite_eq_right (by omega), Nat.min_eq_left (by omega)]
      dsimp only
      rw [tick_state]
      split
      next ready =>
        rw [count, rounds_send enough ready, Nat.add_le_add_iff_right]
        apply ih {s with emittedBytes := s.emittedBytes + s.packetSizeBytes,
                         creditQuanta := s.creditQuanta + tickCredit s - price s} _ n small
        · dsimp; omega
        · unfold paid funded at *
          rw [Nat.succ_mul] at pay
          change 0 < tickCredit s ∨ n * price s + packetCost s r ≤ s.creditQuanta + tickCredit s - price s
          change price s ≤ _ at ready
          omega
      next blocked =>
        rw [count, rounds_block enough (by exact Nat.lt_of_not_ge blocked), Nat.add_le_add_iff_right]
        apply ih {s with creditQuanta := s.creditQuanta + tickCredit s} _ (n + 1) small
        · dsimp; rw [Nat.succ_mul]; exact rem
        · unfold paid funded at *
          change 0 < tickCredit s ∨ (n + 1) * price s + packetCost s r ≤ s.creditQuanta + tickCredit s
          omega

end FlowLimitProof
