import Proof.RoceTick.Context

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof
open LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row)
open LeanGuard.Days

private theorem except_ok_bind {α β : Type} (x : α) (k : α → Except String β) :
    (Except.ok x >>= k) = k x := rfl

/-- Acceptance by the actual track update for a first crediting tick or
    a continuing flow with a known or newly revealed rate. -/
theorem check_tick (p : SenderTrack) (w : SenderRow) (d : Option Row) (f : FlowTrack)
    (rate stopNs : Nat) (ctrl : Option Dcqcn.State) (h : Local w rate stopNs)
    (ht : w.before.nextTickNs = some w.key.timeNs) (ctx : Context p w d f rate ctrl) :
    ∃ q, checkSenderItem (some stopNs) p w d = .ok q ∧ Saved p w f rate ctrl q := by
  generalize run : checkSenderItem (some stopNs) p w d = output
  unfold checkSenderItem at run
  extract_lets req source prior wasPaused inside oldFloor pauseAfter closing floor
    slot parked index first at run
  have aligned : f.state = w.before ∧ (prior.bind (·.controller)) = f.controller ∧
      wasPaused = f.pauseParked ∧ first (f.rateBps, f.rateLow, f.rateHigh) = output := by
    clear_value first
    have prev := ctx.prior
    unfold continuity at prev
    cases hp : p.flows.get? (w.nodeId, w.flowId) with
    | none =>
      rw [hp] at prev
      obtain ⟨rfl, r, hr, hi⟩ := prev
      have hn : prior = none := hp
      simp only [hn, hr, req, h.tag, decide_eq_true hi, decide_true, Bool.true_and, requireAt, ite_true,
        pure_bind] at run
      simp only [wasPaused, hn, initialFlow, hr]
      exact ⟨trivial, rfl, rfl, run⟩
    | some old =>
      rw [hp] at prev
      obtain ⟨rfl, cfg, cls, st⟩ := prev
      have he : prior = some old := hp
      simp only [he, req, cfg, cls, st, decide_true, requireAt, ite_true, pure_bind] at run
      simp only [wasPaused, he]
      exact ⟨st, rfl, rfl, run⟩
  clear run
  obtain ⟨before, prev, pause, run⟩ := aligned
  unfold first at run
  simp (config := {zeta := false}) only [h.shape, except_ok_bind] at run
  extract_lets joined verified at run
  have reach : joined () = output := by
    clear_value joined
    have go : verified () = joined () := by simp [verified, h.tag]
    cases hp : prior with
    | none =>
      have onTime := no_late_timer
        {initialFlow w with rateBps := f.rateBps, rateLow := f.rateLow, rateHigh := f.rateHigh}
        w rfl ht ctx.pending
      simp only [initialFlow] at onTime
      simp only [hp, source, onTime, except_ok_bind, go] at run
      exact run
    | some old =>
      have cont := ctx.prior
      unfold continuity at cont
      rw [show p.flows.get? (w.nodeId, w.flowId) = some old from hp] at cont
      have onTime := no_late_timer old w (cont.1.symm ▸ before) ht ctx.pending
      simp only [hp, source, onTime, except_ok_bind, go] at run
      exact run
  clear run verified first
  have passed (b : Bool) (hb : b) (msg : String) : req b msg = .ok () := by
    subst b; rfl
  obtain ⟨known, joinedOK, avail⟩ := ctx.join
  unfold joined at reach
  rw [prev, joinedOK, except_ok_bind] at reach
  extract_lets expectedDue resumed at reach
  have due : w.controllerDueNs = expectedDue := by
    unfold expectedDue
    rw [ctx.due]
    cases ctrl <;> rfl
  rw [passed _ (decide_eq_true due), except_ok_bind] at reach
  have step : resumed (some rate) = output := by
    clear_value resumed
    cases known with
    | some n =>
      change n = rate at avail
      subst n
      exact reach
    | none =>
      obtain ⟨disclosed, low, high⟩ := avail
      have reveal : revealRate "sender" w.srcLine source rate f.rateLow f.rateHigh = .ok () := by
        apply (require_at_end ..).mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq, low, high, and_self]
      simp only [disclosed, reveal, except_ok_bind, pure_bind] at reach
      exact reach
  clear reach joined
  unfold resumed at step
  extract_lets current expected write find validate check verify at step
  have checked : validate () = output := by
    clear_value validate
    have hv : verify () = output := by
      clear_value verify
      cases hc : ctrl with
      | some c => simp only [hc, Option.isNone_some, Bool.false_eq_true, ite_false] at step; exact step
      | none =>
        simp [hc, req, requireAt, ctx.initial hc] at step
        exact step
    unfold verify at hv
    have r : w.rateBps.all (fun x => decide (x = current)) := h.rateEq
    rw [passed _ r, except_ok_bind] at hv
    simp only [h.tag, h.window, decide_true, Bool.true_and, check, current, Option.getD_some,
      Option.isSome_some] at hv
    cases e : (!w.classPaused && decide (w.before.nextPsn < w.config.totalBytes)) <;>
      cases win : windowBound w.config rate w.before <;>
      simp [e, win, req, requireAt] at hv <;> exact hv
  clear step resumed verify
  have he : expected = inferred w rate := by unfold expected; rw [h.tag]; rfl
  have written : write (f.rateLow, f.rateHigh) = output := by
    clear_value write
    unfold validate at checked
    simp [he, req, requireAt, h.tag, h.credit, h.query, ctx.headroom, h.sent, h.state] at checked
    exact checked
  clear checked validate
  unfold write at written
  rw [he] at written
  have stopCheck : checkStop (some stopNs) w (inferred w rate).stopQuery inside p.stop =
      .ok p.stop := h.check_stop _
  rw [stopCheck, except_ok_bind] at written
  extract_lets save at written
  have saved : save (nextPayload p w) = output := by
    clear_value save
    cases hp : w.emittedPayload with
    | none =>
      simp only [hp, pure_bind] at written
      simpa only [nextPayload, hp] using written
    | some payload =>
      cases previous : p.lastPayload.get? w.nodeId with
      | none =>
        simp only [hp, previous, pure_bind] at written
        simpa only [nextPayload, hp] using written
      | some prevId =>
        have order := ctx.payload payload prevId hp previous
        simp only [hp, previous, req, requireAt, decide_eq_true order, ite_true, pure_bind] at written
        simpa only [nextPayload, hp] using written
  have floorEq : floor = restartFloor w := by
    cases hw : w.windowBlocked <;> simp [floor, closing, restartFloor, h.tag, hw]
    split_ifs <;> rfl
  rw [← saved]
  unfold save
  refine ⟨_, rfl, ?_, rfl, rfl, rfl, rfl, ?_, rfl⟩
  · simp only [source, savedFlow, floorEq, pauseAfter, pause]
  · simp only [pauseIndex, index, pauseAfter, pause, slot, parked]

end RoceTickProof
