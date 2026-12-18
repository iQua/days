import Proof.RoceTick.Unrevealed
import Batteries.Tactic.OpenPrivate

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof
open LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row)
open LeanGuard.Days

open private RoceTickProof.except_ok_bind from Proof.RoceTick.Checker

private theorem starting (w : SenderRow) (rate : Nat) (f : FlowTrack)
    (first : f.pauseParked = false) (eq : (f.rateLow, f.rateHigh) = firstBounds w.config rate)
    (init : w.before = initialSender w.config w.before.gridAnchorNs rate)
    (hc : validSenderConfig w.config) (hr : rate ≤ maxU64) :
    f.pauseParked = false ∧ f.rateLow ≤ rate ∧ f.rateHigh.all (rate < ·) ∧
      ∃ t, statusThreshold w.config (initialSender w.config w.before.gridAnchorNs 0) = some t ∧
        boundRate w.srcLine (w.nodeId, w.flowId) t w.before.status 0 none =
          .ok (f.rateLow, f.rateHigh) := by
  have h := first_pause_bounds w rate hc hr init
  dsimp only at h
  rw [← eq] at h
  exact ⟨first, h.2.1, h.2.2, _, first_threshold _ _ hc, h.1⟩

/-- A first or continuing class-paused tick before the rate is known
    requires no controller companion, parks the flow and still leaves the
    actual word rate in the checker's interval. -/
theorem check_unpriced (p : SenderTrack) (w : SenderRow) (f : FlowTrack) (rate stopNs : Nat)
    (s : Silent w stopNs) (hr : rate ≤ maxU64) (prev : unpricedPrior p w rate f) :
    checkSenderItem (some stopNs) p w none = .ok (unpricedUpdate p w f) ∧
      f.rateLow ≤ rate ∧ f.rateHigh.all (rate < ·) := by
  generalize run : checkSenderItem (some stopNs) p w none = output
  unfold checkSenderItem at run
  extract_lets req source prior wasPaused inside oldFloor pauseAfter closing floor
    slot parked index first initial at run
  have aligned : prior.bind (·.controller) = none ∧ wasPaused = f.pauseParked ∧
      first (none, f.rateLow, f.rateHigh) = output ∧ f.rateLow ≤ rate ∧
      f.rateHigh.all (rate < ·) := by
    clear_value first
    unfold unpricedPrior at prev
    cases hp : p.flows.get? (w.nodeId, w.flowId) with
    | none =>
      rw [hp] at prev
      obtain ⟨fresh, eq, init⟩ := prev
      have hn : prior = none := hp
      obtain ⟨np, lo, hi, t, th, b⟩ := starting w rate f fresh eq init s.config hr
      have bound : boundRate w.srcLine source t w.before.status 0 none =
          .ok (f.rateLow, f.rateHigh) := b
      have hidden : {initial with status := w.before.status} = w.before :=
        initial_hidden w.config w.before.gridAnchorNs rate w.before init
      have threshold : statusThreshold w.config initial = some t := th
      simp only [hn, s.unpriced, req, s.checks.tag, s.paused, decide_true, Bool.true_and,
        requireAt, decide_eq_true hidden, ite_true, pure_bind, threshold, bound,
        RoceTickProof.except_ok_bind] at run
      exact ⟨by rw [hn]; rfl, by simp [wasPaused, hn, np], run, lo, hi⟩
    | some old =>
      rw [hp] at prev
      obtain ⟨rfl, cfg, cls, st, unknown, noCtrl, low, high⟩ := prev
      have he : prior = some old := hp
      simp only [he, req, cfg, cls, st, unknown, decide_true, requireAt, ite_true, pure_bind] at run
      exact ⟨by simp [he, noCtrl], by simp [wasPaused, he], run, low, high⟩
  clear run
  obtain ⟨priorCtrl, pause, run, limits⟩ := aligned
  refine ⟨?_, limits⟩
  unfold first at run
  simp (config := {zeta := false}) only [s.checks.shape, RoceTickProof.except_ok_bind] at run
  extract_lets joined verified at run
  have reach : joined () = output := by
    clear_value joined
    have go : verified () = joined () := by simp [verified, s.checks.tag]
    cases hp : prior with
    | none =>
      have onTime := no_late_timer
        {initialFlow w with rateBps := none, rateLow := f.rateLow, rateHigh := f.rateHigh}
        w rfl s.next s.pending
      simp only [initialFlow] at onTime
      simp only [hp, source, onTime, RoceTickProof.except_ok_bind, go] at run
      exact run
    | some old =>
      unfold unpricedPrior at prev
      rw [show p.flows.get? (w.nodeId, w.flowId) = some old from hp] at prev
      obtain ⟨rfl, _, _, st, _⟩ := prev
      have onTime := no_late_timer old w st s.next s.pending
      simp only [hp, source, onTime, RoceTickProof.except_ok_bind, go] at run
      exact run
  clear run verified first
  unfold joined at reach
  rw [priorCtrl, s.join, RoceTickProof.except_ok_bind] at reach
  extract_lets expectedDue resumed at reach
  have step : resumed none = output := by
    clear_value resumed
    have due : w.controllerDueNs = expectedDue := s.due
    simp only [req, requireAt, decide_eq_true due, ite_true, s.unpriced, pure_bind] at reach
    exact reach
  clear reach joined
  unfold resumed at step
  extract_lets current expected write find validate check verify at step
  have clearWin : w.windowBlocked = false := by simp [s.checks.window, s.paused]
  have checked : validate () = output := by
    clear_value validate
    simp [req, requireAt, verify, s.unpriced, s.paused, clearWin] at step
    exact step
  clear step resumed verify
  have he : expected = inferred w 0 := by unfold expected; rw [s.checks.tag]; rfl
  have written : write (f.rateLow, f.rateHigh) = output := by
    clear_value write
    unfold validate at checked
    simp [he, req, requireAt, s.checks.tag, s.checks.credit, s.checks.query, s.headroom,
      s.checks.sent, s.checks.state, s.estimate.2.1] at checked
    exact checked
  clear checked validate
  unfold write at written
  rw [he] at written
  have stopCheck : checkStop (some stopNs) w (inferred w 0).stopQuery inside p.stop =
      .ok p.stop := s.checks.check_stop _
  rw [stopCheck, RoceTickProof.except_ok_bind] at written
  have floorEq : floor = restartFloor w := by
    simp [floor, closing, restartFloor, s.checks.tag, clearWin, s.paused]
  simp only [s.payload, pure_bind] at written
  rw [← written]
  simp only [unpricedUpdate, source, savedFlow, floorEq, pauseAfter, pause, pauseIndex,
    index, parked, slot]
  rfl

end RoceTickProof
