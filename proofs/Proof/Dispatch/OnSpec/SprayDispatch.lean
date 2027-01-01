import Proof.Dispatch.OnSpec.SprayCalls
import Proof.Dispatch.OnSpec.SprayImage

/-! # Sprayer effects of the shared dispatcher -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime

namespace Moved.scalar.host.falcon.TransitionState

variable (x : RustTime.scalar.TransitionState) (now : U64) (asks : Asks) (SPRAY : Bool)
  (self : RustTime.scalar.TransitionState) (node : image.NodeDescriptor) (parent : event.Event)

/-- Both ways through the bitmap store pass precisely the answer's label to `send_reply`. -/
theorem falcon_answer (answer : Option RustTime.scalar.host.falcon.Answer) (children : alloc.vec.Vec event.Event)
    (before : SprayMoves now asks x self) (eq : parent.key.time_ns = now)
    (asked : SPRAY = true → ∀ a, answer = some a → x.has_label a.packet.flow = ok true → asks a.packet a.label) :
    Yields (RustTime.scalar.host.falcon.TransitionState.falcon_answer SPRAY self node parent answer children)
      fun a => SprayMoves now asks x a.2.1 := by
  unfold RustTime.scalar.host.falcon.TransitionState.falcon_answer
  cases answer with
  | none => exact .ret before
  | some a =>
    cases is : a.row <;> simp only [is]
    all_goals walk x now asks
    all_goals
      rename_i left right read on value used
      rw [ite_eq_left on] at read
      obtain ⟨b, has, read⟩ := Completion.bound read
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, bind_ok] at read <;>
        cases Completion.same read <;> cases used
      exact asked on a rfl (SprayMoves.labelled .refl (by assumption) has)

/-- Immediate answers use the value returned by the receiver that saw the data packet. -/
theorem host_falcon_data (packet : image.PacketDescriptor) (header : RustTime.falcon.FalconDataHeader) (children : alloc.vec.Vec event.Event)
    (may : asks.drop) (before : SprayMoves now asks x self) (eq : parent.key.time_ns = now)
    (asked : SPRAY = true → ∀ (reply : image.PacketDescriptor) v, self.has_label reply.flow = ok true →
      (packet.kind = .FalconData header → FalconCopy self node parent.payload packet reply v) → asks reply v) :
    Yields (RustTime.scalar.host.falcon.TransitionState.host_falcon_data SPRAY self node parent packet header children)
      fun a => SprayMoves now asks x a.2.1 := by
  unfold RustTime.scalar.host.falcon.TransitionState.host_falcon_data
  walk x now asks
  case asked =>
    rename_i spray a is labelled
    subst spray is
    exact asked rfl _ _ (before.labelled .refl labelled) fun kind => .data rfl kind ‹_› (Moved.passed_run ‹_› ‹_›)

/-- Delayed answers use the label saved with the held ACK. -/
theorem host_falcon_ack_due (flow : event.FlowId) (children : alloc.vec.Vec event.Event)
    (before : SprayMoves now asks x self) (eq : parent.key.time_ns = now)
    (asked : SPRAY = true → ∀ (reply : image.PacketDescriptor) v, self.has_label reply.flow = ok true →
      (∀ p : image.PacketDescriptor, p.flow = flow → p.kind = .FalconAckTimer →
        FalconCopy self node parent.payload p reply v) → asks reply v) :
    Yields (RustTime.scalar.host.falcon.TransitionState.host_falcon_ack_due SPRAY self node parent flow children)
      fun a => SprayMoves now asks x a.2.1 := by
  unfold RustTime.scalar.host.falcon.TransitionState.host_falcon_ack_due
  walk x now asks
  case asked =>
    rename_i spray a is labelled
    subst is
    exact asked spray _ _ (before.labelled .refl labelled) fun p flow' kind => .timer rfl kind (by rw [flow']; exact Moved.passed_run ‹_› ‹_›)

set_option maxHeartbeats 2000000 in
/-- The label update follows the exact reply and consumes the extension when it is present. -/
theorem host_falcon_reply (packet : image.PacketDescriptor) (reply : RustTime.falcon.FalconReplyKind × image.SwiftAckHeader)
    (children : alloc.vec.Vec event.Event)
    (may : asks.drop) (before : SprayMoves now asks x self) (eq : parent.key.time_ns = now)
    (labels : SPRAY = true → ∀ event, FalconEvent self node parent packet reply event → asks.label packet.flow event) :
    Yields (RustTime.scalar.host.falcon.TransitionState.host_falcon_reply SPRAY self node parent packet reply children)
      fun a => SprayMoves now asks x a.2.1 := by
  unfold RustTime.scalar.host.falcon.TransitionState.host_falcon_reply
  obtain ⟨kind, header⟩ := reply
  walk x now asks
  all_goals
    have on : SPRAY = true := by assumption
    subst SPRAY
    apply labels rfl
    refine .heard ?_ (Moved.passed_run ‹_› ‹_›) (Moved.passed_run ‹_› ‹_›) ‹_›
    first
      | exact .took (by simp_all only) (Moved.passed_run ‹_› ‹_›) ‹_›
      | exact .empty (by simp_all only [Bool.not_eq_true])

end Moved.scalar.host.falcon.TransitionState

set_option maxHeartbeats 3000000 in
/-- The dispatcher of a Swift run. A Swift data packet gets its reply here, and every other event goes to the common dispatcher. -/
theorem Moved.scalar.TransitionState.dispatch_swift_selected (x : RustTime.scalar.TransitionState) (now : U64) (asks : Asks) (SPRAY TRIM_OR_DEPARTURE : Bool)
    (self : RustTime.scalar.TransitionState) (node : image.NodeDescriptor) (handler : model.TransitionHandler) (parent : event.Event)
    (children : alloc.vec.Vec event.Event)
    (may : asks.drop) (before : SprayMoves now asks x self) (eq : parent.key.time_ns = now)
    (away : handler = .SwitchRemoteArrival → AdaptiveProof.Without self)
    (weaker : SPRAY = true → (Echo self node parent.payload).Weaker asks) :
    Yields (RustTime.scalar.TransitionState.dispatch_swift_selected SPRAY TRIM_OR_DEPARTURE self node handler parent children)
      fun a => SprayMoves now asks x a.2.1 := by
  unfold RustTime.scalar.TransitionState.dispatch_swift_selected
  walk x now asks
  all_goals try exact away
  all_goals
    try
      have probe := ‹stage_index.StageScanProbe.note_dispatch _ = _›
      unfold stage_index.StageScanProbe.note_dispatch at probe
      cases Completion.same probe
    have read := Moved.read ‹RustTime.scalar.TransitionState.packet _ _ = _› ‹_›
    first
      | exact (weaker ‹_›).copy _ _ ⟨_, read, .inl ⟨by rw [‹image.PacketDescriptor.kind _ = _›]; rfl,
          ‹RustTime.scalar.host.TransitionState.echoed_choice true _ _ = _›, ‹ReplyTo _ _›, ‹NextNumber _ _ _›⟩⟩
      | exact (weaker ‹_›).copy _ _ ⟨_, read, .inr ⟨‹_ → FalconCopy _ _ _ _ _ _› ‹_›, ‹_›⟩⟩
      | (rename_i rule
         exact (weaker ‹_›).copy _ _ ⟨_, read, .inr ⟨rule _ rfl ‹_›, ‹_›⟩⟩)
      | (have made := ‹SwiftEvent _ _ _ _ _ _›
         exact (weaker ‹_›).label _ _ ⟨_, read, rfl, .inl ⟨_, _, by rw [‹image.PacketDescriptor.kind _ = _›]; rfl, made⟩⟩)
      | (have made := ‹FalconEvent _ _ _ _ _ _›
         refine (weaker ‹_›).label _ _ ⟨_, read, rfl, .inr ⟨_, _, rfl, ?_, made⟩⟩
         first | assumption | (rw [‹image.PacketDescriptor.kind _ = _›]; assumption))

/-- **Outside an adaptive switch arrival only the five shipped functions change the sprayer**. Each injection and each note has the time
    of the event. `Echo` says which reply gets which choice, which flow hears of congestion on which path, and which acknowledgment event
    reaches the PLB step of a labelled flow. -/
theorem dispatch_moves {HPCC SPRAY SWIFT TRIM_OR_DEPARTURE : Bool} {x y : RustTime.scalar.TransitionState} {node : image.NodeDescriptor}
    {handler : model.TransitionHandler} {a : event.Event} {old children : alloc.vec.Vec event.Event} {r}
    (away : handler = .SwitchRemoteArrival → AdaptiveProof.Without x)
    (run : (RustTime.scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM_OR_DEPARTURE).dispatch_into x node handler a old =
      ok (r, y, children)) : SprayMoves a.key.time_ns (Echo x node a.payload) x y := by
  have ends : Yields ((RustTime.scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM_OR_DEPARTURE).dispatch_into x node handler a old)
      fun a' => SprayMoves a.key.time_ns (Echo x node a.payload) x a'.2.1 := by
    change Yields (Std.bind _ _) _
    refine .skip fun _ => .branch ?_ ?_
    · refine .bind _ (Moved.scalar.TransitionState.dispatch_swift_selected x _ (Echo x node a.payload) _ _ _ _ _ _ _ trivial .refl rfl away fun _ => ⟨fun _ _ => id, fun _ _ => id, fun _ _ => id, id⟩) ?_
      rintro ⟨r, y, c⟩ h; exact .ret h
    · refine .bind _ (Moved.scalar.TransitionState.dispatch_selected x _ _ _ _ _ _ _ _ _ _ _ trivial .refl rfl away fun _ => ⟨fun _ _ => id, fun _ _ => id, fun _ _ => id, id⟩) ?_
      rintro ⟨r, y, c, _⟩ h; exact .ret h
  exact ends _ run

/-- To take the timers of a call changes neither the image nor the sprayer. -/
theorem taken_still {HPCC SPRAY SWIFT TRIM_OR_DEPARTURE : Bool} {x y : RustTime.scalar.TransitionState} {old new : alloc.vec.Vec scalar.SupersededTimer}
    (run : (RustTime.scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM_OR_DEPARTURE).take_timers_into x old = ok (y, new)) :
    y.image = x.image ∧ y.spray = x.spray := by
  have ends : Yields ((RustTime.scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM_OR_DEPARTURE).take_timers_into x old)
      fun a => a.1.image = x.image ∧ a.1.spray = x.spray := by
    refine .skip fun _ => .bind _ (?_ : Yields (RustTime.scalar.TransitionState.take_superseded_timers x _) fun a =>
      a.1.image = x.image ∧ a.1.spray = x.spray) ?_
    · refine .skip ?_
      rintro ⟨_, _⟩; exact .ret ⟨rfl, rfl⟩
    · rintro ⟨_, _⟩ h; exact .ret h
  exact ends _ run

end DispatchProof.OnSpec
