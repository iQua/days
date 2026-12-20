import Proof.Source.Spec
import Mathlib.Tactic.Linarith

/-! Each emission keeps a consistent generator consistent, so the
admission premises of the next step hold again: the constant source moves
to packet `k + 1` with one packet fewer to send, and the rate source's tick
keeps its counters, bucket, grid and status rule. -/

namespace SourceSpec

theorem Constant.emit_consistent (c : Constant) (stop k : ℕ) :
    let e := c.emit stop k
    c.Consistent stop e.packets e.bytes e.next := by
  refine ⟨rfl, ?_⟩
  simp only [Constant.emit, Constant.after]
  by_cases h : c.sends (k + 1)
  · by_cases hs : c.departure (k + 1) ≤ stop
    · simp [h, hs]
    · simp [h, hs]; omega
  · simp [h]

theorem Constant.remaining_step (c : Constant) (k r : ℕ) (h : c.Remaining k r) :
    c.Remaining (k + 1) (r - 1) := by
  intro j
  have := h (j + 1)
  rw [show k + (j + 1) = k + 1 + j by omega] at this
  rw [this]; omega

theorem Rate.tick_pos (r : Rate) (s : Sender)
    (h : (8 : ℚ) * r.head s.sent ≤ s.bucket + r.gain) :
    r.tick s = (⟨s.sent + r.head s.sent, s.packets + 1,
      s.bucket + r.gain - 8 * r.head s.sent⟩, true) := by
  simp [Rate.tick, h]

theorem Rate.tick_neg (r : Rate) (s : Sender)
    (h : ¬ (8 : ℚ) * r.head s.sent ≤ s.bucket + r.gain) :
    r.tick s = (⟨s.sent, s.packets, s.bucket + r.gain⟩, false) := by
  simp [Rate.tick, h]

theorem Rate.tick_consistent (r : Rate) (stop now : ℕ) (s : Sender) (n : Next)
    (hc : r.Consistent stop s n) (hpend : n.status = .scheduled ∨ n.status = .blocked)
    (hnow : n.time = now) (hgain : 0 ≤ r.gain) :
    r.Consistent stop (r.tick s).1 (r.after stop now (r.tick s).1) := by
  obtain ⟨hsent, hb, hst⟩ := hc
  have hact : s.sent < r.total ∧ (∃ j, n.time = r.first + j * r.interval) := by
    rcases hpend with h | h <;> rw [h] at hst <;> exact ⟨hst.1, hst.2.1⟩
  obtain ⟨hlt, j, hj⟩ := hact
  have hfull : s.sent = s.packets * r.size := by
    rw [hsent] at hlt ⊢; omega
  have hhead : r.head s.sent = min r.size (r.total - s.sent) := rfl
  have key : (r.tick s).1.sent = min ((r.tick s).1.packets * r.size) r.total ∧
      0 ≤ (r.tick s).1.bucket := by
    by_cases he : (8 : ℚ) * r.head s.sent ≤ s.bucket + r.gain
    · rw [Rate.tick_pos r s he]
      refine ⟨?_, by simp only; linarith⟩
      simp only
      rw [hhead, hfull, Nat.add_mul, Nat.one_mul]
      omega
    · rw [Rate.tick_neg r s he]
      exact ⟨by simp only; rw [hsent], by simp only; linarith⟩
  refine ⟨key.1, key.2, ?_⟩
  unfold Rate.after
  by_cases h1 : r.total ≤ (r.tick s).1.sent
  · simp only [h1, ↓reduceIte]
  · by_cases h2 : stop < now + r.interval
    · simp only [h1, h2, ↓reduceIte]
    · simp only [h1, h2, ↓reduceIte]
      have hgrid : ∃ j, now + r.interval = r.first + j * r.interval :=
        ⟨j + 1, by rw [← hnow, hj, Nat.add_mul, Nat.one_mul]; omega⟩
      have hl : (r.tick s).1.sent < r.total := by omega
      cases hr : r.ready (r.tick s).1 <;> simp [hl, hgrid]

end SourceSpec
