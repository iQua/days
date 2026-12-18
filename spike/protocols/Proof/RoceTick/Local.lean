import Proof.RoceTick.Record

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof
open LeanGuard.Days.RoceEventLog

/-- Tick arm of the sender checker's expected transition. -/
def inferred (w : SenderRow) (rate : Nat) : SenderResult :=
  if w.classPaused then onPausedTick w.config rate w.before
  else if w.windowBlocked then onWindowBlockedTick w.config rate w.before
  else onTick w.config rate rate w.key.timeNs w.controllerDueNs (w.after.pacer != .stopped) w.before

structure Local (w : SenderRow) (rate stopNs : Nat) : Prop where
  tag : w.kind = .tick
  shape : checkSenderShape w = .ok ()
  rateEq : w.rateBps.all (· = rate)
  window : w.windowBlocked =
    (!w.classPaused && w.before.nextPsn < w.config.totalBytes && windowBound w.config rate w.before)
  credit : w.before.creditQuanta + tickCredit w.config (w.rateBps.getD 0) ≤ maxU128
  query : (inferred w rate).stopQuery.all (· ≤ maxU64)
  sent : w.emission = (inferred w rate).emission
  state : w.after = (inferred w rate).state
  stop : ∀ q, (inferred w rate).stopQuery = some q → (w.after.pacer != .stopped) = decide (q ≤ stopNs)

theorem policy_window (paused : Bool) (c : SenderConfig) (rate : Nat) (s : SenderState) :
    let gate := parkFlags (policy paused c rate s)
    gate.1 = paused ∧
      gate.2 = (!gate.1 && s.nextPsn < c.totalBytes && windowBound c rate s) := by
  cases paused <;> by_cases p : s.nextPsn < c.totalBytes <;> cases b : windowBound c rate s <;>
    simp [policy, parkFlags, p, b]

theorem report_credit (i : Input) (g : FlowGeneratorState) (r : RoceGenerator)
    (why : Option TickPark) (h : tickCheck i g r why = none) :
    (senderState g r).creditQuanta +
      tickCredit (senderConfig r) (((reportedRate r why).map UScalar.val).getD 0) ≤ maxU128 := by
  have bound : r.pacer.credit_quanta.val ≤ maxU128 := U128.le_max _
  cases why with
  | some _ => simpa [reportedRate, senderState, tickCredit] using bound
  | none =>
    by_cases hp : r.next_psn.val < r.pacer.total_bytes.val
    case neg => simpa [reportedRate, senderState, tickCredit, hp] using bound
    simp only [tickCheck, ordinaryCheck, chargeCheck, disarm, senderState, senderConfig,
      tickCredit, hp, ite_true] at h
    simp [reportedRate, hp, senderState, senderConfig, tickCredit]
    by_contra bad
    erw [ite_eq_right bad] at h
    contradiction

theorem predicted_stop (i : Input) (g : FlowGeneratorState) (r : RoceGenerator) (paused : Bool)
    (h : Domain (senderConfig r) (senderState g r)) :
    let out := predicted i g r paused
    reference (senderConfig r) r.controller.current_rate_bps.val i.now.val
      (controllerDue r.controller) (out.state.pacer != .stopped)
      (senderState g r) (reason g r paused) = out ∧
    ∀ q, out.stopQuery = some q → (out.state.pacer != .stopped) = decide (q ≤ i.stop.val) := by
  simp only [predicted]
  match reason g r paused with
  | some .ClassPaused | some .WindowBlocked => exact ⟨rfl, fun _ h => by contradiction⟩
  | none =>
    rw [reference, reference, factor, factor]
    have o := (debit_ordered (senderConfig r) r.controller.current_rate_bps.val i.now.val
      (senderState g r) h.mtu h.ordered).1
    exact finish_stop _ _ _ _ _ _ o

theorem record_inferred (i : Input) (g : FlowGeneratorState) (r : RoceGenerator)
    (key : event.EventKey) (dataClass : U8) (paused : Bool) (o : Output) (line : Nat)
    (ready : Ready i g r key) (h : Faithful i g r paused o) :
    inferred (row i g r key dataClass o line) r.controller.current_rate_bps.val =
      predicted i g r paused := by
  have prior := (predicted_stop i g r paused (domain_valid _ _ ready.config ready.state)).1
  simp only [inferred, row, h.reasonEq, h.scheduled.observed.state, rowKey, ready.clock]
  exact Eq.trans (by match reason g r paused with
    | none | some .ClassPaused | some .WindowBlocked => rfl) prior

/-- All row-local and stop checks for a known rate, including the validity
    of the after-state. The unconditional RTO headroom test is a separate
    condition on the run horizon, even on ticks which start no timer. -/
theorem record_local (i : Input) (g : FlowGeneratorState) (r : RoceGenerator)
    (key : event.EventKey) (dataClass : U8) (paused : Bool) (o : Output) (line : Nat)
    (ready : Ready i g r key) (h : Faithful i g r paused o)
    (ok : tickCheck i g r (reason g r paused) = none) :
    Local (row i g r key dataClass o line) r.controller.current_rate_bps.val i.stop.val := by
  have eq := record_inferred i g r key dataClass paused o line ready h
  refine ⟨rfl, record_shape _ _ _ _ _ _ _ _ ready h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [row, h.rate, reportedRate]
    split <;> simp
  · simp only [row, h.reasonEq]
    exact (policy_window paused _ _ _).2
  · simp only [row, h.rate]
    exact report_credit _ _ _ _ ok
  · rw [eq, ← h.scheduled.queryTime]
    cases o.landing.query
    · rfl
    · simp only [Option.map_some, Option.all_some, decide_eq_true_eq]
      exact U64.le_max _
  · rw [eq]; exact h.emissionEq
  · rw [eq]; exact h.scheduled.observed.state
  · rw [eq]
    simp only [row, h.scheduled.observed.state]
    exact (predicted_stop i g r paused (domain_valid _ _ ready.config ready.state)).2

end RoceTickProof
