import Proof.RoceTick.Local

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof
open LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row)
open LeanGuard.Days

def initialFlow (w : SenderRow) : FlowTrack where
  config := w.config
  state := w.before
  rateBps := w.rateBps
  rateLow := 0
  rateHigh := none
  controller := none
  pauseParked := false
  dataClass := w.dataClass
  windowParkFloor := none

/-- The first crediting tick starts at the initial state. A later tick
    continues a saved flow. The first-ever paused tick is a separate case. -/
def continuity (p : SenderTrack) (w : SenderRow) (f : FlowTrack) : Prop :=
  match p.flows.get? (w.nodeId, w.flowId) with
  | none => f = initialFlow w ∧ ∃ r, w.rateBps = some r ∧
      w.before = initialSender w.config w.before.gridAnchorNs r
  | some prev => prev = f ∧ f.config = w.config ∧ f.dataClass = w.dataClass ∧ f.state = w.before

def dueTime : Option Dcqcn.State → Nat
  | none => maxU64
  | some c => min (LeanGuard.Days.Dcqcn.increaseDue c) (LeanGuard.Days.Dcqcn.decreaseDue c)

/-- The rate is either already available after the controller join or
    disclosed by this tick, within any bounds from earlier paused ticks. -/
def available (w : SenderRow) (f : FlowTrack) (rate : Nat) : Option Nat → Prop
  | some n => n = rate
  | none => w.rateBps = some rate ∧ f.rateLow ≤ rate ∧ f.rateHigh.all (rate < ·)

/-- Conditions involving the stream, prior controller, timer headroom or
    shared payload order rather than the sender step alone. -/
structure Context (p : SenderTrack) (w : SenderRow) (d : Option Row) (f : FlowTrack)
    (rate : Nat) (ctrl : Option Dcqcn.State) : Prop where
  prior : continuity p w f
  pending : w.before.rtoDeadlineNs.all (w.key.timeNs ≤ ·)
  join : ∃ known, checkControllerJoin w d f.controller f.rateBps f.rateLow f.rateHigh =
    .ok (known, ctrl) ∧ available w f rate known
  due : w.controllerDueNs = dueTime ctrl
  initial : ctrl = none → rate = w.config.initialRateBps
  headroom : w.key.timeNs + w.config.rtoNs ≤ maxU64
  payload : ∀ id previous, w.emittedPayload = some id →
    p.lastPayload.get? w.nodeId = some previous → previous < id

def restartFloor (w : SenderRow) : Option Nat :=
  if w.windowBlocked then some w.key.timeNs
  else if !w.classPaused && w.emitted && w.after.pacer = .parked &&
      w.after.nextPsn < w.config.totalBytes then some (w.key.timeNs + w.config.pacingIntervalNs)
  else none

def savedFlow (w : SenderRow) (f : FlowTrack) (rate : Nat) (ctrl : Option Dcqcn.State) : FlowTrack where
  config := w.config
  state := w.after
  rateBps := some rate
  rateLow := f.rateLow
  rateHigh := f.rateHigh
  controller := ctrl
  pauseParked := w.classPaused || (f.pauseParked && w.after.pacer = .parked)
  dataClass := w.dataClass
  windowParkFloor := restartFloor w

def nextPayload (p : SenderTrack) (w : SenderRow) : Std.HashMap Nat Nat :=
  match w.emittedPayload with
  | none => p.lastPayload
  | some n => p.lastPayload.insert w.nodeId n

def pauseIndex (p : SenderTrack) (w : SenderRow) (f : FlowTrack) :
    Std.HashMap (Nat × Nat) (Std.HashSet Nat) :=
  let after := w.classPaused || (f.pauseParked && w.after.pacer = .parked)
  if after == f.pauseParked then p.pauseParkedIndex
  else
    let k := (w.nodeId, w.dataClass)
    let members := p.pauseParkedIndex.getD k ∅
    p.pauseParkedIndex.insert k
      (if after then members.insert w.flowId else members.erase w.flowId)

structure Saved (p : SenderTrack) (w : SenderRow) (f : FlowTrack) (rate : Nat)
    (ctrl : Option Dcqcn.State) (q : SenderTrack) : Prop where
  flows : q.flows = p.flows.insert (w.nodeId, w.flowId) (savedFlow w f rate ctrl)
  payload : q.lastPayload = nextPayload p w
  stop : q.stop = p.stop
  asserted : q.hostAsserted = p.hostAsserted
  paused : q.hostPausedLinks = p.hostPausedLinks
  index : q.pauseParkedIndex = pauseIndex p w f
  expectation : q.expectation = p.expectation

theorem no_late_timer (f : FlowTrack) (w : SenderRow)
    (hs : f.state = w.before) (ht : w.before.nextTickNs = some w.key.timeNs)
    (hr : w.before.rtoDeadlineNs.all (w.key.timeNs ≤ ·)) :
    checkPending "sender" w.srcLine (w.nodeId, w.flowId) f w.key.timeNs = .ok () := by
  simp only [checkPending, pendingEvents, hs, ht]
  cases hrto : w.before.rtoDeadlineNs
  · split <;> simp [requireAt] <;> rfl
  · rw [hrto, Option.all_some] at hr
    split <;> simp [requireAt, of_decide_eq_true hr] <;> rfl

theorem Local.check_stop {w : SenderRow} {rate stopNs : Nat}
    (h : Local w rate stopNs) (bounds : StopBounds) :
    checkStop (some stopNs) w (inferred w rate).stopQuery (w.after.pacer != .stopped) bounds =
      .ok bounds := by
  cases hq : (inferred w rate).stopQuery with
  | none => rfl
  | some q =>
    simp only [checkStop, require_at_iff, decide_eq_true_eq, h.stop q hq, true_and]
    rfl

end RoceTickProof
