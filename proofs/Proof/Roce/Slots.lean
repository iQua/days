import Proof.Roce.Ticks

/-! Inclusive grids. A point on the grid and the first point strictly
after it are a full period apart. Moving the initial time by at most a
period can only lose one point. -/

namespace RoceProof

open LeanGuard.Days.Roce
open RoceSpec (slots packets)

variable {c : SenderConfig} {i j k p stop : Nat}

theorem slots_mono (h : i ≤ j) : slots j stop p ≤ slots i stop p := by
  simp only [slots]
  split_ifs
  · exact Nat.succ_le_succ (Nat.div_le_div_right (by omega))
  all_goals first | exact Nat.zero_le _ | omega

theorem slots_positive (hp : 0 < p) : 0 < slots i stop p ↔ i ≤ stop := by
  simp only [slots, hp, true_and]
  split <;> simp_all

theorem slots_step (hp : 0 < p) (h : i ≤ stop) :
    slots (i + p) stop p + 1 = slots i stop p := by
  simp only [slots, hp, h, true_and, ite_true]
  split
  · rename_i ge
    have e : stop - i = (stop - (i + p)) + p := by omega
    rw [e, Nat.add_div_right _ hp]
  · rw [Nat.div_eq_of_lt (show stop - i < p by omega)]

theorem slots_move (hp : 0 < p) (h : j ≤ i + p) :
    slots i stop p ≤ slots j stop p + 1 := by
  by_cases active : i ≤ stop
  · rw [← slots_step hp active]
    exact Nat.succ_le_succ (slots_mono h)
  · simp [slots, active]

theorem slots_spend (hp : 0 < p) (a : i ≤ j) (h : j ≤ stop) :
    slots (j + p) stop p + 1 ≤ slots i stop p :=
  (slots_step hp h).le.trans (slots_mono a)

theorem grid_least (hp : 0 < c.pacingIntervalNs) (a n : Nat) :
    n < restartTime c a n ∧ onGrid c a (restartTime c a n) = true ∧
      ∀ t, onGrid c a t = true → n < t → restartTime c a n ≤ t := by
  let q : PfcControl.Parked := ⟨0, 0, 0, a, c.pacingIntervalNs⟩
  have h := PfcControl.restart_grid q n 0 c rfl hp
  rw [PfcControl.restart_time q n 0 c rfl hp] at h
  exact h

theorem grid_mono (hp : 0 < c.pacingIntervalNs) (a : Nat) (h : i ≤ j) :
    restartTime c a i ≤ restartTime c a j :=
  (grid_least hp a i).2.2 _ (grid_least hp a j).2.1 (h.trans_lt (grid_least hp a j).1)

theorem grid_next {a t : Nat} (h : onGrid c a t = true) :
    restartTime c a t = t + c.pacingIntervalNs := by
  simp only [onGrid, Bool.and_eq_true, decide_eq_true_eq] at h
  have eq := Nat.mod_add_div' (t - a) c.pacingIntervalNs
  rw [h.2, Nat.zero_add] at eq
  rw [restartTime, ite_eq_right (by omega), Nat.succ_mul, eq]
  omega

theorem next_grid {a t : Nat} (hp : 0 < c.pacingIntervalNs) (h : onGrid c a t = true) :
    onGrid c a (t + c.pacingIntervalNs) = true := by
  rw [← grid_next h]
  exact (grid_least hp a t).2.1

/-- A strict move of the cumulative frontier eliminates at least one
packet from the unsatisfied prefix, even for a short final packet. -/
theorem advance_cost (hp : 0 < c.mtuBytes) (h : i < j) (hj : j ≤ c.totalBytes)
    (a : boundary c i = true) (b : boundary c j = true) :
    packets (c.totalBytes - j) c.mtuBytes + 1 ≤ packets (c.totalBytes - i) c.mtuBytes := by
  simp only [boundary, Bool.or_eq_true, decide_eq_true_eq] at a b
  unfold packets
  have hi := a.resolve_right (by omega)
  rcases b with hb | rfl
  · have x := Nat.mod_add_div' i c.mtuBytes
    have y := Nat.mod_add_div' j c.mtuBytes
    rw [hi, Nat.zero_add] at x
    rw [hb, Nat.zero_add] at y
    have gap : i + c.mtuBytes ≤ j := by
      have lt : i / c.mtuBytes < j / c.mtuBytes := by
        apply (Nat.mul_lt_mul_right hp).mp
        rwa [x, y]
      have g := Nat.mul_le_mul_right c.mtuBytes lt
      rwa [Nat.succ_mul, x, y] at g
    rw [← Nat.add_div_right _ hp]
    exact Nat.div_le_div_right (by omega)
  · rw [Nat.sub_self, Nat.zero_add, Nat.div_eq_of_lt (by omega)]
    exact (Nat.le_div_iff_mul_le hp).mpr (by simp; omega)

end RoceProof
