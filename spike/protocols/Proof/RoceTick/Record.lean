import Proof.RoceTick.Validity

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof
open LeanGuard.Days.RoceEventLog

def reason (g : FlowGeneratorState) (r : RoceGenerator) (paused : Bool) :=
  policy paused (senderConfig r) r.controller.current_rate_bps.val (senderState g r)

def predicted (i : Input) (g : FlowGeneratorState) (r : RoceGenerator) (paused : Bool) :=
  reference (senderConfig r) r.controller.current_rate_bps.val i.now.val
    (controllerDue r.controller) (within i (senderConfig r)) (senderState g r) (reason g r paused)

abbrev Faithful (i : Input) (g : FlowGeneratorState) (r : RoceGenerator)
    (paused : Bool) (o : Output) : Prop :=
  Matches i g r (reason g r paused) (predicted i g r paused) o

structure Ready (i : Input) (g : FlowGeneratorState) (r : RoceGenerator) (key : event.EventKey) :
    Prop where
  config : validSenderConfig (senderConfig r)
  state : validSenderState (senderConfig r) (senderState g r)
  armed : r.pacer_armed = true
  departure : g.next_emission.departure_time_ns = i.now
  clock : key.time_ns = i.now
  phase : key.phase.val = 1

theorem Ready.next {i : Input} {g : FlowGeneratorState} {r : RoceGenerator} {key : event.EventKey}
    (h : Ready i g r key) : (senderState g r).pacer = .armed ∧
      (senderState g r).nextTickNs = some i.now.val := by
  simp [senderState, h.armed, h.departure, pacerFor]

/-- Scalar builds the first view before the controller is advanced. The
    view excludes the controller, so this works for any prior controller. -/
def record (i : Input) (g : FlowGeneratorState) (r : RoceGenerator) (old : dcqcn.DcqcnController)
    (key : event.EventKey) (dataClass : U8) (o : Output) :
    Result mechanism_trace.MechanismTransitionRecord := do
  let before ← RoceSenderView.of g {r with controller := old}
  let after ← RoceSenderView.of o.landing.g o.landing.r
  scalar.roce_sender_record key i.node g.flow .Tick o.reason dataClass o.landing.r
    o.rate none o.sent before after

def row (i : Input) (g : FlowGeneratorState) (r : RoceGenerator)
    (key : event.EventKey) (dataClass : U8) (o : Output) (line : Nat) : SenderRow where
  key := rowKey key
  nodeId := i.node.val
  flowId := g.flow.val
  kind := .tick
  classPaused := (parkFlags o.reason).1
  windowBlocked := (parkFlags o.reason).2
  dataClass := dataClass.val
  config := senderConfig r
  rateBps := o.rate.map UScalar.val
  inputAcknowledgment := none
  inputCeEcho := none
  emitted := o.sent.isSome
  emission := o.sent.map emission
  emittedPayload := o.sent.map (·.payload.val)
  before := senderState g r
  after := senderState o.landing.g o.landing.r
  controllerDueNs := controllerDue r.controller
  srcLine := line

theorem record_refines (i : Input) (g : FlowGeneratorState) (r : RoceGenerator)
    (old : dcqcn.DcqcnController) (key : event.EventKey) (dataClass : U8)
    (paused : Bool) (o : Output) (h : Faithful i g r paused o) :
    ∃ rec, record i g r old key dataClass o = ok (.Roce (.Sender rec)) ∧
      ∀ line, senderRow rec line = row i g r key dataClass o line := by
  obtain ⟨b, hb, vb⟩ := sender_view_refines g {r with controller := old}
  obtain ⟨a, ha, va⟩ := sender_view_refines o.landing.g o.landing.r
  obtain ⟨rec, hr, vr⟩ := sender_record_refines key i.node g.flow .Tick o.reason dataClass
    o.landing.r o.rate none o.sent b a
  refine ⟨rec, by simp only [record, hb, ha, hr, bind_ok], ?_⟩
  intro line
  rw [vr, vb, va, h.scheduled.config, h.scheduled.controller]
  match reason g r paused with | none | some .ClassPaused | some .WindowBlocked => rfl

theorem require_at_iff {α : Type} (role : String) (line : Nat) (b : Bool) (msg : String)
    (f : Unit → Except String α) (out : α) :
    (requireAt role line b msg >>= f) = .ok out ↔ b = true ∧ f () = .ok out := by
  cases b <;> constructor <;> intro h
  · contradiction
  · cases h.1
  · exact ⟨rfl, h⟩
  · exact h.2

theorem require_at_end (role : String) (line : Nat) (b : Bool) (msg : String) :
    requireAt role line b msg = .ok () ↔ b = true := by
  cases b <;> constructor <;> intro <;> first | rfl | contradiction

theorem record_shape (i : Input) (g : FlowGeneratorState) (r : RoceGenerator)
    (key : event.EventKey) (dataClass : U8) (paused : Bool) (o : Output) (line : Nat)
    (ready : Ready i g r key) (h : Faithful i g r paused o) :
    checkSenderShape (row i g r key dataClass o line) = .ok () := by
  have after := Matches.valid h (domain_valid _ _ ready.config ready.state).mtu
    ready.state ready.next.2
  have sent : o.sent.isSome = (predicted i g r paused).emission.isSome := by
    rw [← h.emissionEq, Option.isSome_map]
  simp only [checkSenderShape, row, require_at_iff, ready.config,
    ready.state, after, true_and, decide_eq_true_eq, h.reasonEq, h.rate, sent,
    rowKey, ready.phase, ready.clock, ready.next.1, ready.next.2]
  unfold predicted
  match reason g r paused with
  | none | some .ClassPaused | some .WindowBlocked =>
    simp [parkFlags, reportedRate, reference, onPausedTick, onWindowBlockedTick, require_at_iff,
      require_at_end, senderConfig, senderState]

end RoceTickProof
