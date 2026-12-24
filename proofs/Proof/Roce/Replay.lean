import Proof.Card.Stop
import Proof.Roce.Spec
import LeanGuard.Days.RoceEventLog

/-!
# What the checker of a trace accepts

`checkSenderItem` of LeanGuard goes through the rows of a trace. **`accepts_iff`** says exactly when it accepts the row of a
sender: the row goes on where the sender stood, and its new state and its packet are those of the step in the specification.
The proofs use only the checker, not the simulator. That the rows of the simulator pass is in `Rows.lean`.
-/

namespace RoceProof.Guard

open LeanGuard.Days LeanGuard.Days.Roce LeanGuard.Days.RoceEventLog

/-! ## Reading the checks -/

theorem at_then {α : Type} (role : String) (line : Nat) (b : Bool) (msg : String)
    (f : Unit → Except String α) (out : α) :
    (requireAt role line b msg >>= f) = .ok out ↔ b = true ∧ f () = .ok out := by
  cases b <;> simp [requireAt, Bind.bind, Except.bind, throw, throwThe]
  rfl

theorem at_last (role : String) (line : Nat) (b : Bool) (msg : String) :
    requireAt role line b msg = .ok () ↔ b = true := by
  cases b <;> constructor <;> intro <;> first | rfl | contradiction

theorem then_ok {α β : Type} (m : Except String α) (k : α → Except String β) (y : β) :
    (m >>= k) = .ok y ↔ ∃ x, m = .ok x ∧ k x = .ok y := by
  cases m with
  | ok x => exact ⟨fun h => ⟨x, rfl, h⟩, fun ⟨_, same, h⟩ => by cases same; exact h⟩
  | error e => exact ⟨nofun, fun ⟨_, same, _⟩ => nomatch same⟩

/-! ## The row of a sender -/

/-- The row goes on where the sender stood. The first row of a sender is its first tick. -/
def Continues (r : SenderRow) : Option FlowTrack → Prop
  | none => r.kind = .tick ∧ r.before = initialSender r.key.timeNs
  | some flow => flow.config = r.config ∧ flow.dataClass = r.dataClass ∧ flow.state = r.before ∧
      checkPending "sender" r.srcLine (r.nodeId, r.flowId) flow r.key = .ok ()

/-- A frame begins when the card has sent the one before it. `busy` then holds the end of the new one. -/
def Sends (r : SenderRow) (before after : Std.HashMap Nat Nat) : Prop :=
  match r.endNs with
  | none => after = before
  | some end_ => before.getD r.nodeId 0 ≤ r.key.timeNs ∧ after = before.insert r.nodeId end_

/-- The payloads of a node grow. -/
def Names (r : SenderRow) (before after : Std.HashMap Nat Nat) : Prop :=
  match r.emittedPayload with
  | none => after = before
  | some payload => (∀ previous, before.get? r.nodeId = some previous → previous < payload) ∧
      after = before.insert r.nodeId payload

/-- **What the checker has compared when it accepts a row.** `old` and `new` are the controller before and after the row. -/
structure Accepts (stop : Option Nat) (track : SenderTrack) (r : SenderRow) (d : Option DcqcnEventLog.Row) (after : SenderTrack)
    (old new : Option Dcqcn.State) : Prop where
  prior : old = (track.flows.get? (r.nodeId, r.flowId)).bind (·.controller)
  continues : Continues r (track.flows.get? (r.nodeId, r.flowId))
  shape : checkSenderShape r = .ok ()
  controller : checkControllerJoin r d old = .ok new
  rate : r.rateBps = rateOf r.config new
  /-- The new state and the packet are those of the step in the specification. -/
  step : replaySender r (rateOf r.config new) (stopFor stop r.after.pacer) = some (r.after, r.emission)
  status : r.beforeStatus = Roce.status r.config (rateOf r.config old) r.before ∧
    r.afterStatus = Roce.status r.config (rateOf r.config new) r.after
  stop : checkStop stop r.srcLine r.after.pacer track.stop = .ok after.stop
  sends : Sends r track.busyUntil after.busyUntil
  names : Names r track.lastPayload after.lastPayload
  flows : after.flows = track.flows.insert (r.nodeId, r.flowId) ⟨r.config, r.after, new, r.dataClass⟩

/-- The checker after it has seen that the row goes on where the sender stood. -/
private def checked (stop : Option Nat) (track : SenderTrack) (r : SenderRow) (d : Option DcqcnEventLog.Row)
    (old : Option Dcqcn.State) : Except String SenderTrack := do
  let at_ := requireAt "sender" r.srcLine
  checkSenderShape r
  at_ (r.beforeStatus = Roce.status r.config (rateOf r.config old) r.before)
    "RoCE sender before-status disagrees with its state"
  let controller ← checkControllerJoin r d old
  let rate := rateOf r.config controller
  at_ (r.rateBps = rate) "RoCE rate differs from the DCQCN controller's current rate"
  match replaySender r rate (stopFor stop r.after.pacer) with
  | none => throw s!"sender: line {r.srcLine}: RoCE row lacks an input"
  | some (state, emission) => do
      at_ (r.emission = emission) "RoCE emission mismatch"
      at_ (r.after = state) "RoCE sender after-state mismatch"
  at_ (r.afterStatus = Roce.status r.config rate r.after)
    "RoCE sender after-status disagrees with its state"
  let stop ← checkStop stop r.srcLine r.after.pacer track.stop
  let busyUntil ←
    match r.endNs with
    | none => pure track.busyUntil
    | some end_ => do
        at_ (track.busyUntil.getD r.nodeId 0 ≤ r.key.timeNs)
          s!"RoCE frame leaves while the card still sends another one (node_id={r.nodeId})"
        pure (track.busyUntil.insert r.nodeId end_)
  let lastPayload ←
    match r.emittedPayload with
    | none => pure track.lastPayload
    | some payload => do
        match track.lastPayload.get? r.nodeId with
        | some previous =>
            at_ (previous < payload)
              s!"RoCE sender payloads out of allocation order (node_id={r.nodeId})"
        | none => pure ()
        pure (track.lastPayload.insert r.nodeId payload)
  pure
    { flows := track.flows.insert (r.nodeId, r.flowId)
        { config := r.config, state := r.after, controller := controller, dataClass := r.dataClass }
      busyUntil := busyUntil
      lastPayload := lastPayload
      stop := stop }

private theorem unit_ {p : Unit → Prop} : (∃ x, p x) ↔ p () := ⟨fun ⟨_, h⟩ => h, fun h => ⟨_, h⟩⟩

private theorem same {α : Type} {a b : α} : (pure a : Except String α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

private theorem checked_iff (stop : Option Nat) (track after : SenderTrack) (r : SenderRow)
    (d : Option DcqcnEventLog.Row) (old : Option Dcqcn.State) :
    checked stop track r d old = .ok after ↔ checkSenderShape r = .ok () ∧
      r.beforeStatus = Roce.status r.config (rateOf r.config old) r.before ∧
      ∃ new, checkControllerJoin r d old = .ok new ∧ r.rateBps = rateOf r.config new ∧
        replaySender r (rateOf r.config new) (stopFor stop r.after.pacer) = some (r.after, r.emission) ∧
        r.afterStatus = Roce.status r.config (rateOf r.config new) r.after ∧
        ∃ bounds, checkStop stop r.srcLine r.after.pacer track.stop = .ok bounds ∧
          ∃ busy, Sends r track.busyUntil busy ∧ ∃ last, Names r track.lastPayload last ∧
            after = ⟨track.flows.insert (r.nodeId, r.flowId) ⟨r.config, r.after, new, r.dataClass⟩, last, busy, bounds⟩ := by
  unfold checked
  simp only [then_ok, unit_, at_last, decide_eq_true_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun new => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  cases replay : replaySender r (rateOf r.config new) (stopFor stop r.after.pacer) with
  | none => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
  | some out =>
    obtain ⟨state, emission⟩ := out
    simp only [then_ok, unit_, at_last, decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, status, bounds, limits, run⟩
      refine ⟨⟨rfl, rfl⟩, status, bounds, limits, ?_⟩
      cases ends : r.endNs <;> cases names : r.emittedPayload <;> cases last : track.lastPayload.get? r.nodeId <;>
        simp only [ends, names, last, then_ok, unit_, at_last, decide_eq_true_eq, same, exists_eq_left'] at run <;>
        simp only [Sends, Names, ends, names, last] <;> grind
    · rintro ⟨⟨a, b⟩, status, bounds, limits, busy, sends, last, named, e⟩
      refine ⟨b.symm, a.symm, status, bounds, limits, ?_⟩
      cases ends : r.endNs <;> cases names : r.emittedPayload <;> cases last : track.lastPayload.get? r.nodeId <;>
        simp only [Sends, Names, ends, names, last] at sends named <;>
        simp only [then_ok, unit_, at_last, decide_eq_true_eq, same, exists_eq_left'] <;> grind

private theorem checked_accepts {stop : Option Nat} {track after : SenderTrack} {r : SenderRow}
    {d : Option DcqcnEventLog.Row} {old : Option Dcqcn.State}
    (prior_ : old = (track.flows.get? (r.nodeId, r.flowId)).bind (·.controller))
    (continues : Continues r (track.flows.get? (r.nodeId, r.flowId))) (run : checked stop track r d old = .ok after) :
    ∃ old new, Accepts stop track r d after old new := by
  obtain ⟨shape, status, new, join, rate, step, status', bounds, limits, busy, sends, last, names, rfl⟩ :=
    (checked_iff ..).mp run
  exact ⟨old, new, prior_, continues, shape, join, rate, step, ⟨status, status'⟩, limits, sends, names, rfl⟩

private theorem Accepts.checked {stop : Option Nat} {track after : SenderTrack} {r : SenderRow}
    {d : Option DcqcnEventLog.Row} {old new : Option Dcqcn.State} (h : Accepts stop track r d after old new) :
    checked stop track r d old = .ok after :=
  (checked_iff ..).mpr ⟨h.shape, h.status.1, new, h.controller, h.rate, h.step, h.status.2, after.stop, h.stop,
    after.busyUntil, h.sends, after.lastPayload, h.names, by rw [← h.flows]⟩

/-- **The checker accepts a row exactly if it is the step of the specification**, from the state in which the row before it
left the sender. -/
theorem accepts_iff (stop : Option Nat) (track after : SenderTrack) (r : SenderRow) (d : Option DcqcnEventLog.Row) :
    checkSenderItem stop track r d = .ok after ↔ ∃ old new, Accepts stop track r d after old new := by
  unfold checkSenderItem
  constructor
  · intro run
    cases prior : track.flows.get? (r.nodeId, r.flowId) with
    | none =>
      simp only [prior] at run
      rw [at_then, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at run
      exact checked_accepts (old := none) (by rw [prior]; rfl) (by rw [prior]; exact run.1) run.2
    | some flow =>
      simp only [prior] at run
      rw [at_then, at_then, at_then, then_ok, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at run
      obtain ⟨config, data, state, ⟨⟩, pending, run⟩ := run
      exact checked_accepts (old := flow.controller) (by rw [prior]; rfl)
        (by rw [prior]; exact ⟨config, data, state, pending⟩) run
  · rintro ⟨old, new, h⟩
    have run := h.checked
    have old_ := h.prior
    have continues := h.continues
    cases prior : track.flows.get? (r.nodeId, r.flowId) with
    | none =>
      rw [prior] at old_ continues
      subst old_
      simp only [prior]
      rw [at_then, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨continues, run⟩
    | some flow =>
      rw [prior] at old_ continues
      subst old_
      simp only [prior]
      rw [at_then, at_then, at_then, then_ok, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨continues.1, continues.2.1, continues.2.2.1, (), continues.2.2.2, run⟩

end RoceProof.Guard
