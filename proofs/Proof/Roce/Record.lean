import Proof.Roce.Tick
import Proof.Pfc.HostRoleObservation

/-! Full observations use the final controller's next due time. The
input comes only from feedback. Class and window parks are disjoint. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce RustTime.mechanism_trace LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState senderView sender_view_refines resumeRecord)

def senderRecord (key : EventKey) (node : NodeId) (flow : FlowId) (kind : RoceSenderKind)
    (park : Option TickPark) (priority : U8) (r : RoceGenerator) (rate : Option U64)
    (input : Option RoceAckHeader) (e : Option RoceEmission)
    (before after : RoceSenderView) (due : U64) : RoceSenderRecord :=
  {resumeRecord key node flow priority r before after due with
    kind
    class_paused := match park with | some .ClassPaused => true | _ => false
    window_blocked := match park with | some .WindowBlocked => true | _ => false
    rate_bps := rate
    input_acknowledgment := input.map RoceAckHeader.acknowledgment
    input_ce_echo := input.map RoceAckHeader.ce_echo
    emitted := e}

theorem sender_record_refines (key : EventKey) (node : NodeId) (flow : FlowId)
    (kind : RoceSenderKind) (park : Option TickPark) (priority : U8) (r : RoceGenerator)
    (rate : Option U64) (input : Option RoceAckHeader) (e : Option RoceEmission)
    (before after : RoceSenderView) :
    ∃ due, roce_sender_record key node flow kind park priority r rate input e before after =
      ok (.Roce (.Sender (senderRecord key node flow kind park priority r rate input e
        before after due))) ∧ due.val = controllerDue r.controller := by
  obtain ⟨d, hd, vd⟩ := due_refines r.controller
  refine ⟨d, ?_, vd⟩
  rcases park with _ | (_ | _) <;> cases input <;>
    simp [roce_sender_record, core.option.Option.map, hd, senderRecord, resumeRecord,
      roce_sender_record.closure.Insts.CoreOpsFunctionFnOnceTupleRoceAckHeaderU64.call_once,
      roce_sender_record.closure_1.Insts.CoreOpsFunctionFnOnceTupleRoceAckHeaderBool.call_once]

def tickPark (tick : qp.Tick) : Option TickPark :=
  tick.blocked_class.map fun _ => .WindowBlocked

theorem tick_record_refines {P : Type} (lookup : ClassRead P) (ctx : P) (tick : qp.Tick)
    (parent : Event) (node : NodeId) (flow : FlowId) (post : FlowGeneratorState)
    (a : RoceGenerator) (before : RoceSenderView) (priority : U8)
    (read : tick.blocked_class = none → lookup.call_once ctx () = ok (.Ok priority))
    (stored : ∀ k, tick.blocked_class = some k → k = priority) :
    ∃ after due, qp.Tick.record lookup tick parent node flow post a before ctx =
      ok (.Ok (.Roce (.Sender (senderRecord parent.key node flow .Tick (tickPark tick)
        priority a tick.rate none tick.emission before after due)))) ∧
      senderView after = senderState post a ∧ due.val = controllerDue a.controller := by
  obtain ⟨after, ha, va⟩ := sender_view_refines post a
  obtain ⟨d, hd, vd⟩ := sender_record_refines parent.key node flow .Tick (tickPark tick)
    priority a tick.rate none tick.emission before after
  refine ⟨after, d, ?_, va, vd⟩
  cases hp : tick.blocked_class with
  | none =>
    simp only [tickPark, hp, Option.map_none] at hd ⊢
    simp [qp.Tick.record, hp, read hp, core.result.Result.Insts.CoreOpsTry.branch, ha, hd]
  | some k =>
    have same := stored k hp
    subst k
    simp only [tickPark, hp, Option.map_some] at hd ⊢
    simp [qp.Tick.record, hp, ha, hd]

end RoceProof
