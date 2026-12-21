import Proof.Dcqcn.Bounds
import Proof.Dcqcn.Guard

/-! Why the maximum-rate packet count also covers a changing rate.
Compare two senders starting at the same cut. At equal packet counts
they have sent the same bytes, so the one that earned more bits can
also afford any packet the other can send. At unequal counts a single
tick can at most close the gap. -/

namespace DcqcnProof

open DcqcnHostSpec SourceSpec LeanGuard.Days.Dcqcn

/-- Keep the pacer and the number of ticks. CNPs may occur anywhere. -/
inductive Paced (p : Pacing) (maximum : ℕ) (start : Rate.Sender) : ℕ → Rate.Sender → Prop
  | initial : Paced p maximum start 0 start
  | step {k : ℕ} {s : Rate.Sender} (prev : Paced p maximum start k s)
      (remaining : s.sent < p.total) (rate : ℕ) (ceiling : rate ≤ maximum) :
      Paced p maximum start (k + 1) (((p.at rate).tick s).1)

namespace Paced

variable {p : Pacing} {start : Rate.Sender} {k : ℕ}

theorem feedback {c : Config} {s : Source} (h : Paced p c.maximumRateBps start k s.pacer)
    (now : ℕ) : Paced p c.maximumRateBps start k (DcqcnHostSpec.feedback c p s now).1.pacer := by
  cases live : pending s.next
  · rw [spec_frozen _ _ _ _ live]; exact h
  · rcases eq : onFeedback c s.controller now with ⟨ct, counts⟩
    rw [spec_pending _ _ _ _ live _ _ eq]; exact h

theorem tick {c : Config} {s : Source} (h : Paced p c.maximumRateBps start k s.pacer)
    (hc : validConfig c) (hs : validState c s.controller) (left : s.pacer.sent < p.total)
    (now stop : ℕ) :
    Paced p c.maximumRateBps start (k+1) (DcqcnHostSpec.tick c p s now stop).source.pacer := by
  obtain ⟨ctrl, pacer, nx, arr⟩ := s
  have valid := (successors_valid (tickBound now) hc hs).1
  rcases m : materialize c ctrl (tickBound now) with ⟨ct, counts⟩
  rw [m] at valid
  rw [spec_tick _ _ _ _ _ _ _ _ _ _ m]
  exact h.step left ct.currentRateBps (valid_rate valid)

private def Shape (p : Pacing) (start s : Rate.Sender) : Prop :=
  start.packets ≤ s.packets ∧
    s.sent = min p.total (start.sent + (s.packets - start.packets) * p.size)

private theorem next_shape {s : Rate.Sender} (h : Shape p start s) (rate : ℕ) :
    Shape p start ((p.at rate).tick s).1 := by
  obtain ⟨num, sent⟩ := h
  simp only [Rate.tick]
  split
  · have add : s.packets + 1 - start.packets = s.packets - start.packets + 1 := by omega
    simp only [Shape, Rate.head, Pacing.at, add, Nat.succ_mul]
    omega
  · exact ⟨num, sent⟩

private def earned (s : Rate.Sender) : ℚ := s.bucket + 8 * s.sent

private theorem deposit (r : Rate) (s : Rate.Sender) :
    earned (r.tick s).1 = earned s + r.gain := by
  simp only [Rate.tick]
  split <;> simp only [earned, Nat.cast_add] <;> ring

private theorem last_tick (r : Rate) (i : ℕ) (s : Rate.Sender) :
    r.run (i + 1) s = (r.tick (r.run i s)).1 := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih => exact ih (r.tick s).1

private theorem progress (r : Rate) (s : Rate.Sender) :
    s.packets ≤ (r.tick s).1.packets ∧ (r.tick s).1.packets ≤ s.packets + 1 := by
  simp only [Rate.tick]; split <;> simp

private theorem compare_counts {a b : Rate.Sender} {v m : ℕ}
    (sa : Shape p start a) (sb : Shape p start b)
    (le : a.packets ≤ b.packets) (paid : earned a ≤ earned b)
    (gain : (p.at v).gain ≤ (p.at m).gain) :
    ((p.at v).tick a).1.packets ≤ ((p.at m).tick b).1.packets := by
  have small := progress (p.at v) a
  have big := progress (p.at m) b
  by_cases tie : a.packets = b.packets
  · have same : a.sent = b.sent := by rw [sa.2, sb.2, tie]
    simp only [earned, same, add_le_add_iff_right] at paid
    have sum := add_le_add paid gain
    have eq : (p.at v).head a.sent = (p.at m).head b.sent := by rw [same]; rfl
    simp only [Rate.tick, eq]
    split
    · rename_i ready
      rw [ite_eq_left (ready.trans sum)]
      exact le_of_eq (congrArg (· + 1) tie)
    · exact le.trans big.1
  · omega

private theorem compare_run {s : Rate.Sender} {m time : ℕ} (h : Paced p m start k s)
    (bytes : start.sent ≤ p.total) (finish : (p.at m).RemainingTicks start time) :
    let fast := (p.at m).run (min k time) start
    Shape p start s ∧ Shape p start fast ∧ s.packets ≤ fast.packets ∧
      (k < time → earned s ≤ earned fast) := by
  induction h with
  | initial =>
    have init : Shape p start start := by simp [Shape, min_eq_right bytes]
    exact ⟨init, init, le_rfl, fun _ => le_rfl⟩
  | @step i a _ left rate ceiling ih =>
    dsimp only at ih ⊢
    by_cases endTime : time ≤ i
    · rw [min_eq_right endTime] at ih
      rw [min_eq_right (show time ≤ i + 1 by omega)]
      have less : a.packets < ((p.at m).run time start).packets := by
        refine lt_of_le_of_ne ih.2.2.1 fun eq => ?_
        have same : a.sent = ((p.at m).run time start).sent := by rw [ih.1.2, ih.2.1.2, eq]
        exact (not_lt_of_ge finish.1) (same ▸ left)
      exact ⟨next_shape ih.1 rate, ih.2.1, (progress _ a).2.trans less, by intro; omega⟩
    · have before := Nat.lt_of_not_ge endTime
      rw [min_eq_left before.le] at ih
      rw [min_eq_left before, last_tick]
      have gain : (p.at rate).gain ≤ (p.at m).gain := by
        simp only [Pacing.at, Rate.gain]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ceiling) (by positivity)) (by norm_num)
      have paid := ih.2.2.2 before
      refine ⟨next_shape ih.1 rate, next_shape ih.2.1 m,
        compare_counts ih.1 ih.2.1 ih.2.2.1 paid gain, fun _ => ?_⟩
      rw [deposit, deposit]
      exact add_le_add paid gain

/-- The executable packet forecast bounds all distinct new data sends
from this cut, even if feedback changes the rate at every tick. -/
theorem generated {s : Rate.Sender} {m count window : ℕ} (h : Paced p m start k s)
    (bytes : start.sent ≤ p.total) (ticks : k ≤ window)
    (slots : Packets (p.at m) start window count) :
    s.packets - start.packets ≤ count := by
  obtain ⟨time, finish, eq⟩ := slots
  have mono : Monotone (fun i => ((p.at m).run i start).packets) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [last_tick]
    exact (progress _ _).1
  have le := (compare_run h bytes finish).2.2.1.trans (mono (min_le_min_right time ticks))
  dsimp only at le
  rw [eq] at le
  omega

/-- A send that issues a successor has both bytes and time left.
Even if the maximum-rate sender finished earlier, this prefix has
strictly fewer sends than that sender's complete run. -/
theorem successors {s : Rate.Sender} {m count stop : ℕ} {next : Next}
    (h : Paced p m start k s) (bytes : start.sent ≤ p.total)
    (ticks : k < future next p.interval stop) (left : s.sent < p.total)
    (slots : Allocations (p.at m) start next stop count) :
    s.packets - start.packets ≤ count := by
  obtain ⟨time, finish, eq⟩ := slots
  let window := future next p.interval stop
  change ((p.at m).run (min window time - 1) start).packets = start.packets + count at eq
  change k < window at ticks
  by_cases early : k < time
  · apply h.generated bytes (window := min window time - 1) (by omega)
    exact ⟨time, finish, by rw [min_eq_left (by omega)]; exact eq⟩
  have cmp := compare_run h bytes finish
  dsimp only at cmp
  rw [min_eq_right (le_of_not_gt early)] at cmp
  have less : s.packets < ((p.at m).run time start).packets := by
    refine lt_of_le_of_ne cmp.2.2.1 fun same => ?_
    have sent : s.sent = ((p.at m).run time start).sent := by rw [cmp.1.2, cmp.2.1.2, same]
    exact (not_lt_of_ge finish.1) (sent ▸ left)
  rw [min_eq_right (by omega)] at eq
  have last : ((p.at m).run time start).packets ≤
      ((p.at m).run (time - 1) start).packets + 1 := by
    cases time with
    | zero => exact Nat.le_succ _
    | succ t => rw [last_tick]; exact (progress _ _).2
  omega

end Paced
end DcqcnProof
