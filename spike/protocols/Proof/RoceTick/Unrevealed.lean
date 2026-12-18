import Proof.RoceTick.Threshold

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof
open LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row)
open LeanGuard.Days

/-- The controller has never produced a row and the rate is still hidden.
    An earlier flow, if present, already has an interval containing it. -/
def unpricedPrior (p : SenderTrack) (w : SenderRow) (rate : Nat) (f : FlowTrack) : Prop :=
  match p.flows.get? (w.nodeId, w.flowId) with
  | none => f.pauseParked = false ∧ (f.rateLow, f.rateHigh) = firstBounds w.config rate ∧
      w.before = initialSender w.config w.before.gridAnchorNs rate
  | some prev => prev = f ∧ f.config = w.config ∧ f.dataClass = w.dataClass ∧ f.state = w.before ∧
      f.rateBps = none ∧ f.controller = none ∧ f.rateLow ≤ rate ∧ f.rateHigh.all (rate < ·)

def unpricedUpdate (p : SenderTrack) (w : SenderRow) (f : FlowTrack) : SenderTrack :=
  {p with
    flows := p.flows.insert (w.nodeId, w.flowId) {savedFlow w f 0 none with rateBps := none}
    pauseParkedIndex := pauseIndex p w f}

structure Silent (w : SenderRow) (stopNs : Nat) : Prop where
  config : validSenderConfig w.config
  checks : Local w 0 stopNs
  paused : w.classPaused = true
  next : w.before.nextTickNs = some w.key.timeNs
  unpriced : w.rateBps = none
  payload : w.emittedPayload = none
  due : w.controllerDueNs = maxU64
  pending : w.before.rtoDeadlineNs.all (w.key.timeNs ≤ ·)
  headroom : w.key.timeNs + w.config.rtoNs ≤ maxU64

theorem Local.paused_zero {w : SenderRow} {rate stopNs : Nat}
    (h : Local w rate stopNs) (hp : w.classPaused = true) (hr : w.rateBps = none) :
    Local w 0 stopNs := by
  have eq : inferred w 0 = inferred w rate := by
    simp [inferred, hp, onPausedTick, settle]
  refine ⟨h.tag, h.shape, by simp [hr], ?_, h.credit, ?_, ?_, ?_, ?_⟩
  · have win := h.window
    simpa [hp] using win
  · rw [eq]; exact h.query
  · rw [eq]; exact h.sent
  · rw [eq]; exact h.state
  · rw [eq]; exact h.stop

theorem Silent.join {w : SenderRow} {stopNs : Nat} (s : Silent w stopNs)
    (low : Nat) (high : Option Nat) :
    checkControllerJoin w none none none low high = .ok (none, none) := by
  have same : w.after.sndUna = w.before.sndUna := by
    rw [s.checks.state]
    simp only [inferred, s.paused, ite_true, onPausedTick, settle]
  cases mode : w.config.congestionControl <;>
    simp [checkControllerJoin, s.checks.tag, mode, same, requireAt] <;> rfl

theorem Silent.estimate {w : SenderRow} {stopNs : Nat} (s : Silent w stopNs) :
    w.after = (inferred w 0).state ∧ statusThreshold w.config (inferred w 0).state = none ∧
      (inferred w 0).stopQuery = none := by
  have pp : (inferred w 0).state.pacer = .parked := by
    simp only [inferred, s.paused, ite_true]
    exact park_state _ _ _
  refine ⟨s.checks.state, ?_, ?_⟩
  · simp [statusThreshold, pp]
  · simp only [inferred, s.paused, ite_true, onPausedTick]

theorem initial_hidden (c : SenderConfig) (t rate : Nat) (s : SenderState)
    (hs : s = initialSender c t rate) :
    {initialSender c t 0 with status := s.status} = s := by
  subst s
  rfl

theorem silent_record (i : Input) (g : FlowGeneratorState) (r : RoceGenerator)
    (key : event.EventKey) (dataClass : U8) (o : Output) (line : Nat) (ready : Ready i g r key)
    (h : Faithful i g r true o) (due : controllerDue r.controller = maxU64)
    (pending : (senderState g r).rtoDeadlineNs.all (i.now.val ≤ ·))
    (room : i.now.val + r.rto_ns.val ≤ maxU64) :
    Silent (row i g r key dataClass o line) i.stop.val := by
  have hp : (row i g r key dataClass o line).classPaused = true := by
    simp only [row, h.reasonEq]; rfl
  have hr : (row i g r key dataClass o line).rateBps = none := by
    simp only [row, h.rate]; rfl
  have chk := record_local i g r key dataClass true o line ready h rfl
  refine ⟨ready.config, chk.paused_zero hp hr, hp, ?_, hr, ?_, due, ?_, ?_⟩
  · simp only [row, rowKey, ready.clock, ready.next.2]
  · exact h.payload
  · simp only [row, rowKey, ready.clock]
    exact pending
  · simp only [row, rowKey, ready.clock]
    exact room

end RoceTickProof
