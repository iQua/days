import Proof.RoceTick.Fresh

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof
open LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row)
open LeanGuard.Days

/-- Stream conditions for a first tick whose controller is still pristine.
    Only an actual emission must follow any previous payload at this node. -/
structure Opening (p : SenderTrack) (i : Input) (g : FlowGeneratorState)
    (r : RoceGenerator) (o : Output) : Prop where
  fresh : p.flows.get? (i.node.val, g.flow.val) = none
  initial : senderState g r = initialSender (senderConfig r) (senderState g r).gridAnchorNs
    r.controller.current_rate_bps.val
  rate : r.controller.current_rate_bps.val = (senderConfig r).initialRateBps
  due : controllerDue r.controller = maxU64
  room : i.now.val + r.rto_ns.val ≤ maxU64
  unparked : r.window_parked = false
  payload : o.sent.isSome → ∀ prev, p.lastPayload.get? i.node.val = some prev →
    prev < i.node.val + i.count.val * i.seq.val

structure InitialTrack (p : SenderTrack) (i : Input) (g : FlowGeneratorState) (r : RoceGenerator)
    (o : Output) (paused : Bool) (w : SenderRow) (q : SenderTrack) (f : FlowTrack) : Prop where
  accepted : checkSenderItem (some i.stop.val) p w none = .ok q
  tracked : q.flows.get? (i.node.val, g.flow.val) = some f
  config : f.config = senderConfig r
  state : f.state = senderState o.landing.g o.landing.r
  parked : f.pauseParked = paused
  floor : f.windowParkFloor = storedFloor o.landing
  rate : f.rateBps = if paused then none else some r.controller.current_rate_bps.val
  low : f.rateLow ≤ r.controller.current_rate_bps.val
  high : f.rateHigh.all (r.controller.current_rate_bps.val < ·)

theorem opening_payload (p : SenderTrack) (i : Input) (g : FlowGeneratorState) (r : RoceGenerator)
    (key : event.EventKey) (dataClass : U8) (o : Output) (line : Nat) (paused : Bool)
    (h : Faithful i g r paused o) (first : Opening p i g r o) :
    payloadOrder p (row i g r key dataClass o line) := by
  intro id prev issued prior
  have pay := h.payload
  rw [← h.emissionEq] at pay
  simp only [row] at issued
  cases hs : o.sent
  · simp [hs] at issued
  · simp only [hs, Option.map_some, Option.some.injEq] at issued pay
    rw [← issued, pay]
    exact first.payload (by simp [hs]) prev prior

theorem first_checked (p : SenderTrack) (i : Input) (g : FlowGeneratorState) (r : RoceGenerator)
    (key : event.EventKey) (dataClass : U8) (o : Output) (line : Nat) (paused : Bool)
    (ready : Ready i g r key) (h : Faithful i g r paused o) (first : Opening p i g r o)
    (w : SenderRow) (rec : Logged i g r key dataClass o line w) :
    ∃ q f, InitialTrack p i g r o paused w q f := by
  have fresh : p.flows.get? (w.nodeId, w.flowId) = none := by rw [rec.fields]; exact first.fresh
  have init : w.before = initialSender w.config w.before.gridAnchorNs
      r.controller.current_rate_bps.val := by rw [rec.fields]; exact first.initial
  have flag : w.classPaused = paused := by
    rw [rec.fields]
    simp only [row, h.reasonEq]
    exact (policy_window paused _ _ _).1
  cases paused with
  | false =>
    have priced : w.rateBps = some r.controller.current_rate_bps.val := by
      rw [rec.fields]
      exact first_priced _ _ _ _ _ _ _ ready h first.initial
    have ctx := first_context p w _ _ rec.checked fresh init (by rw [rec.fields]; exact first.rate)
      priced (by rw [rec.fields]; exact first.due)
      (by simp only [rec.fields, row, rowKey, ready.clock]; exact first.room)
      (by rw [rec.fields]; exact opening_payload _ _ _ _ _ _ _ _ _ h first)
    obtain ⟨q, ok, saved⟩ := rec.update p none (initialFlow w) none ctx
    refine ⟨q, savedFlow w (initialFlow w) r.controller.current_rate_bps.val none,
      ok, ?_, ?_, ?_, ?_, rec.floor first.unparked, rfl, Nat.zero_le _, rfl⟩
    · rw [saved.flows]
      simp [rec.fields, row]
    · rw [rec.fields]; rfl
    · rw [rec.fields]; rfl
    · simp [savedFlow, initialFlow, flag]
  | true =>
    have noTimer : (senderState g r).rtoDeadlineNs = none :=
      congrArg SenderState.rtoDeadlineNs first.initial
    have silent : Silent w i.stop.val := by
      rw [rec.fields]
      exact silent_record _ _ _ _ _ _ _ ready h first.due (by rw [noTimer]; rfl) first.room
    obtain ⟨f, hf⟩ := first_unpriced p w _ fresh init
    obtain ⟨ok, low, high⟩ := check_unpriced p w f _ _ silent (U64.le_max _) hf
    refine ⟨unpricedUpdate p w f, {savedFlow w f 0 none with rateBps := none},
      ok, ?_, ?_, ?_, ?_, rec.floor first.unparked, rfl, low, high⟩
    · simp [unpricedUpdate, rec.fields, row]
    · rw [rec.fields]; rfl
    · rw [rec.fields]; rfl
    · simp [savedFlow, flag]

/-- No controller-join hypothesis for the first tick. The actual checker
    accepts the extracted record, stores the projected sender, and either
    learns the rate or retains a valid interval containing it. -/
theorem initial_tick (p : SenderTrack) (i : Input) (g : FlowGeneratorState) (r : RoceGenerator)
    (old : dcqcn.DcqcnController) (key : event.EventKey) (dataClass : U8) (paused : Bool)
    (ready : Ready i g r key) (o : Output) (run : tick i g r paused = ok (.Ok o))
    (first : Opening p i g r o) :
    ∃ rec, record i g r old key dataClass o = ok (.Roce (.Sender rec)) ∧
      ∀ line, ∃ q f, InitialTrack p i g r o paused (senderRow rec line) q f := by
  obtain ⟨h, rec, recordEq, parsed⟩ := tick_record i g r old key dataClass paused ready o run
  exact ⟨rec, recordEq, fun line => first_checked p i g r key dataClass o line paused
    ready h first _ (parsed line)⟩

end RoceTickProof
