import Proof.RoceTick.Trace

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof
open LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row)
open LeanGuard.Days

/-- With zero credit and no outstanding data, the first packet's cost
    alone determines whether an armed tick predicts transmission. -/
def firstThreshold (c : SenderConfig) : Nat :=
  packetCost (packetSize c 0) ⌈/⌉ c.pacingIntervalNs

def firstBounds (c : SenderConfig) (rate : Nat) : Nat × Option Nat :=
  if firstThreshold c ≤ rate then (firstThreshold c, none)
  else (0, some (firstThreshold c))

theorem first_window (c : SenderConfig) (rate : Nat) (s : SenderState) (hp : s.nextPsn = 0) :
    windowBound c rate s = false := by
  by_cases empty : c.windowBytes = 0
  · simp [windowBound, window, empty]
  cases hv : c.variableWindow <;> simp [windowBound, window, empty, hv, hp]

theorem first_threshold (c : SenderConfig) (t : Nat) (hc : validSenderConfig c) :
    statusThreshold c (initialSender c t 0) = some (firstThreshold c) := by
  simp only [validSenderConfig, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hc
  obtain ⟨mtu, _, total, _⟩ := hc
  have cost : 0 < packetCost (packetSize c 0) := by
    simp [packetCost, packetSize, creditScale, mtu, total]
  simp [statusThreshold, initialSender, total, Nat.ne_of_gt cost, firstThreshold,
    Nat.ceilDiv_eq_add_pred_div]

theorem first_status (c : SenderConfig) (t rate : Nat)
    (hc : validSenderConfig c) (hr : rate ≤ maxU64) :
    (initialSender c t rate).status =
      (if firstThreshold c ≤ rate then .scheduled else .blocked) := by
  simp only [validSenderConfig, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hc
  obtain ⟨_, _, total, _, interval, width, _⟩ := hc
  have product : rate * c.pacingIntervalNs ≤ maxU128 := by
    rw [show maxU128 = U128.max by rw [U128.max_eq]; rfl]
    apply mul_fits <;> rw [U64.max_eq] <;> assumption
  have eq : firstThreshold c ≤ rate ↔ packetCost (packetSize c 0) ≤ rate * c.pacingIntervalNs := by
    rw [firstThreshold, ceilDiv_le_iff_le_mul interval, Nat.mul_comm c.pacingIntervalNs]
  change armedStatus c rate (initialSender c t 0) = _
  unfold armedStatus
  rw [first_window _ _ _ rfl]
  simp [initialSender, tickCredit, product, Nat.ne_of_gt total, eq]

private theorem bound_initial (x rate line : Nat) (source : Nat × Nat) (s : Status)
    (hs : s = if x ≤ rate then .scheduled else .blocked) :
    let limits : Nat × Option Nat := if x ≤ rate then (x, none) else (0, some x)
    boundRate line source x s 0 none = .ok limits ∧ limits.1 ≤ rate ∧ limits.2.all (rate < ·) := by
  rw [hs]
  dsimp only
  by_cases enough : x ≤ rate
  · rw [ite_eq_left enough, ite_eq_left enough]
    refine ⟨?_, enough, rfl⟩
    simp only [boundRate, pure_bind, Nat.zero_max, requireAt, Option.all_none, ite_true]
    rfl
  · have high : rate < x := Nat.lt_of_not_ge enough
    have nonempty : 0 < x := by omega
    rw [ite_eq_right enough, ite_eq_right enough]
    refine ⟨?_, Nat.zero_le _, decide_eq_true high⟩
    simp only [boundRate, pure_bind, requireAt, Option.all_some, decide_eq_true nonempty, ite_true]
    rfl

/-- A first-ever paused tick reveals no rate, but records a status. The
    checker's narrowed interval always contains the actual word rate. -/
theorem first_pause_bounds (w : SenderRow) (rate : Nat) (hc : validSenderConfig w.config)
    (hr : rate ≤ maxU64) (init : w.before = initialSender w.config w.before.gridAnchorNs rate) :
    let threshold := firstThreshold w.config
    let limits := firstBounds w.config rate
    boundRate w.srcLine (w.nodeId, w.flowId) threshold w.before.status 0 none = .ok limits ∧
      limits.1 ≤ rate ∧ limits.2.all (rate < ·) := by
  have h : w.before.status = (if firstThreshold w.config ≤ rate then .scheduled else .blocked) :=
    (congrArg SenderState.status init).trans (first_status _ _ _ hc hr)
  exact bound_initial (firstThreshold w.config) rate w.srcLine (w.nodeId, w.flowId) _ h

end RoceTickProof
