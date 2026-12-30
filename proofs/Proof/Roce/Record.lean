import Proof.Roce.View
import Proof.Roce.Send

/-!
# The rows of a sender in a full trace

With a full trace, each step of a sender writes one row. It shows the sender before and after the step.
-/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image LeanGuard.Days.Roce
open CardProof (ran)

/-- **What a row says.** `before` and `after` are the sender of the specification, with the status that Rust shows. -/
structure Shows (x : roce.RoceSenderRecord) (key : EventKey) (node : NodeId) (flow : FlowId) (kind : roce.RoceSenderKind)
    (priority : U8) (g : FlowGeneratorState) (r : RoceGenerator) (g' : FlowGeneratorState) (r' : RoceGenerator)
    (input : Option RoceAckHeader) (emitted : Option roce.RoceEmission) (end_ : Option U64) : Prop where
  key : x.key = key
  node : x.node = node
  flow : x.flow = flow
  kind : x.kind = kind
  priority : x.data_class = priority
  config : (⟨x.mtu_bytes.val, x.total_bytes.val, x.rto_ns.val, x.window_bytes.val, x.variable_window, x.maximum_rate_bps.val,
    x.initial_rate_bps.val, match x.congestion_control with | .Dcqcn => .dcqcn | .None | .Nscc => .none⟩ : SenderConfig) = senderConfig r'
  rate : x.rate_bps.val = rate r'
  ack : x.input_acknowledgment = input.map (·.acknowledgment)
  echo : x.input_ce_echo = input.map (·.ce_echo)
  emitted : x.emitted = emitted
  leaves : x.end_ns = end_
  before : senderView x.before = senderState g r ∧ x.before.status = g.next_emission.status ∧
    ((x.before.pacer = .Armed ∨ x.before.pacer = .Stopped) ↔ x.before.next_tick_ns.isSome)
  after : senderView x.after = senderState g' r' ∧ x.after.status = g'.next_emission.status ∧
    ((x.after.pacer = .Armed ∨ x.after.pacer = .Stopped) ↔ x.after.next_tick_ns.isSome)

/-- One row with a full trace, and none without. -/
def Rowed (full : Bool) (row : Option mechanism_trace.MechanismTransitionRecord) (shown : roce.RoceSenderRecord → Prop) : Prop :=
  if full then ∃ x, row = some (.Roce (.Sender x)) ∧ shown x else row = none

/-- `pfc::host::snapshot` before the step and `roce_sender_record` after it. -/
theorem record_spec {full : Bool} {g g' : FlowGeneratorState} {r r' : RoceGenerator} {before : Option roce.RoceSenderView}
    {key : EventKey} {node : NodeId} {flow : FlowId} {kind : roce.RoceSenderKind} {priority : U8}
    {input : Option RoceAckHeader} {emitted : Option roce.RoceEmission} {end_ : Option U64}
    {row : Option mechanism_trace.MechanismTransitionRecord}
    (seen : scalar.pfc.host.snapshot full g r = ok before)
    (run : scalar.roce_sender_record key node flow kind priority r' end_ input emitted before g' = ok row) :
    Rowed full row fun x => Shows x key node flow kind priority g r g' r' input emitted end_ := by
  unfold scalar.pfc.host.snapshot at seen
  unfold scalar.roce_sender_record at run
  obtain ⟨v, read, view, status, tick⟩ := sender_view_refines g r
  obtain ⟨v', read', view', status', tick'⟩ := sender_view_refines g' r'
  cases full
  · cases CardProof.same seen
    simpa [Rowed, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, eq_comm] using run
  · simp only [ite_true, read, bind_ok] at seen
    cases CardProof.same seen
    have line : ∃ x, row = some (.Roce (.Sender x)) ∧ x = ⟨key, node, flow, kind, priority, r'.pacer.mtu_bytes,
        r'.pacer.total_bytes, r'.rto_ns, r'.window_bytes, r'.variable_window, r'.controller.config.maximum_rate_bps,
        r'.controller.config.initial_rate_bps, r'.congestion_control, r'.controller.current_rate_bps,
        input.map (·.acknowledgment), input.map (·.ce_echo), emitted, end_, v, v'⟩ := by
      cases input <;>
        simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, read', core.option.Option.map,
          scalar.roce_sender_record.closure.Insts.CoreOpsFunctionFnOnceTupleRoceAckHeaderU64.call_once,
          scalar.roce_sender_record.closure_1.Insts.CoreOpsFunctionFnOnceTupleRoceAckHeaderBool.call_once] at run ⊢ <;>
        exact run.symm
    obtain ⟨x, rfl, rfl⟩ := line
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨view, status, tick⟩, ⟨view', status', tick'⟩⟩

end RoceProof
