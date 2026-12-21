import Proof.Roce.WitnessBinding

/-! A paused first tick does not reveal a rate. LeanGuard can still
validate the armed status of a later resume. Every such status narrows
the feasible rates, including the variable-window threshold. -/

namespace RoceProof.Guard

open LeanGuard.Days.Roce LeanGuard.Days.RoceEventLog

private theorem credit_cut (cost saved period rate : Nat) (positive : 0 < period) :
    (if cost ≤ saved then 0 else (cost - saved + period - 1) / period) ≤ rate ↔
      cost ≤ saved + rate * period := by
  split
  · omega
  · rw [Nat.div_le_iff_le_mul positive]
    omega

private theorem room_cut (debt width limit rate : Nat)
    (live : 0 < debt) (window : 0 < width) (top : 0 < limit) :
    ((debt + 1) * limit + width - 1) / width ≤ rate ↔
      debt < max 1 (width * rate / limit) := by
  have openWindow : debt < max 1 (width * rate / limit) ↔
      debt + 1 ≤ width * rate / limit := by omega
  rw [openWindow, Nat.le_div_iff_mul_le top, Nat.div_le_iff_le_mul window, Nat.mul_comm width rate]
  omega

theorem threshold_iff (c : SenderConfig) (s : SenderState) (rate t : Nat)
    (period : 0 < c.pacingIntervalNs) (top : c.variableWindow → 0 < c.maximumRateBps)
    (room : s.creditQuanta + tickCredit c rate ≤ maxU128)
    (threshold : statusThreshold c s = some t) :
    armedStatus c rate s = if t ≤ rate then .scheduled else .blocked := by
  unfold statusThreshold at threshold
  split at threshold
  · rename_i live
    have data : s.nextPsn < c.totalBytes := by simp at live; exact live.2.2
    let cost := packetCost (packetSize c s.nextPsn)
    let cut := if cost ≤ s.creditQuanta then 0 else
      (cost - s.creditQuanta + c.pacingIntervalNs - 1) / c.pacingIntervalNs
    have price : cut ≤ rate ↔ cost ≤ s.creditQuanta + tickCredit c rate :=
      credit_cut _ _ _ _ period
    have enabled : t ≤ rate ↔
        windowBound c rate s = false ∧ cost ≤ s.creditQuanta + tickCredit c rate := by
      rw [← price]
      by_cases width : c.windowBytes = 0
      · simp [width] at threshold
        simp [← threshold, cut, cost, width, windowBound, window]
      by_cases paid : s.nextPsn - s.sndUna = 0
      · simp [paid] at threshold
        cases mode : c.variableWindow <;>
          simp [← threshold, cut, cost, paid, width, windowBound, window, mode]
      cases mode : c.variableWindow
      · simp [paid, width, mode] at threshold
        simp [← threshold.2, cut, cost, width, windowBound, window, mode, threshold.1]
      · have eq := room_cut (s.nextPsn - s.sndUna) c.windowBytes c.maximumRateBps rate
          (Nat.pos_of_ne_zero paid) (Nat.pos_of_ne_zero width) (top mode)
        simp [width, paid, mode] at threshold
        rw [← threshold, max_le_iff, eq]
        simp [cut, cost, windowBound, window, mode, width, paid, and_comm]
    simp only [enabled]
    simp [armedStatus, room, Nat.not_le.mpr data, cost]
    split_ifs <;> simp_all
  · contradiction

/-- The status at a hidden rate, followed by the later disclosure,
is accepted exactly for the rates still in the original interval
that predict that status. -/
theorem bound_reveal_iff (line : Nat) (src : Nat × Nat) (threshold rate low : Nat)
    (high : Option Nat) (st : Status) :
    (∃ bounds, boundRate line src threshold st low high = .ok bounds ∧
      revealRate "sender" line src rate bounds.1 bounds.2 = .ok ()) ↔
    low ≤ rate ∧ high.all (rate < ·) ∧ st = (if threshold ≤ rate then .scheduled else .blocked) := by
  cases st <;> cases high <;>
    simp [boundRate, revealRate, requireAt, pure, Except.pure, Bind.bind, Except.bind, throw,
      throwThe] <;>
    split_ifs <;> simp <;> omega

theorem hidden_rate_replayed (r : SenderRow) (rate low t : Nat) (high : Option Nat)
    (period : 0 < r.config.pacingIntervalNs)
    (maximum : r.config.variableWindow → 0 < r.config.maximumRateBps)
    (room : r.after.creditQuanta + tickCredit r.config rate ≤ maxU128)
    (threshold : statusThreshold r.config r.after = some t) :
    let src := (r.nodeId, r.flowId)
    (∃ bounds, boundRate r.srcLine src t r.after.status low high = .ok bounds ∧
      revealRate "sender" r.srcLine src rate bounds.1 bounds.2 = .ok ()) ↔
    low ≤ rate ∧ high.all (rate < ·) ∧ r.after.status = armedStatus r.config rate r.after := by
  intro src
  rw [bound_reveal_iff, threshold_iff r.config r.after rate t period maximum room threshold]

end RoceProof.Guard
