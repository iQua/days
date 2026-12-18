import Proof.Roce.Labels
import Proof.Roce.Due

namespace RoceProof

open Aeneas Aeneas.Std Result RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce LeanGuard.Days.RoceEventLog

def rowKey (k : event.EventKey) : DaysExecutor.EventKey :=
  ⟨k.time_ns.val, k.phase.val, k.origin_node.val, k.origin_seq.val⟩

def emission (e : RoceEmission) : Emission :=
  ⟨e.psn.val, e.bytes.val, e.retransmission⟩

def senderRow (rec : RoceSenderRecord) (line : Nat) : SenderRow where
  key := rowKey rec.key
  nodeId := rec.node.val
  flowId := rec.flow.val
  kind := kind rec.kind
  classPaused := rec.class_paused
  windowBlocked := rec.window_blocked
  dataClass := rec.data_class.val
  config := {
    mtuBytes := rec.mtu_bytes.val
    totalBytes := rec.total_bytes.val
    pacingIntervalNs := rec.pacing_interval_ns.val
    rtoNs := rec.rto_ns.val
    windowBytes := rec.window_bytes.val
    variableWindow := rec.variable_window
    maximumRateBps := rec.maximum_rate_bps.val
    initialRateBps := rec.initial_rate_bps.val
    congestionControl := match rec.congestion_control with
      | .Dcqcn => .dcqcn
      | .None => .none
  }
  rateBps := rec.rate_bps.map UScalar.val
  inputAcknowledgment := rec.input_acknowledgment.map UScalar.val
  inputCeEcho := rec.input_ce_echo
  emitted := rec.emitted.isSome
  emission := rec.emitted.map emission
  emittedPayload := rec.emitted.map (·.payload.val)
  before := senderView rec.before
  after := senderView rec.after
  controllerDueNs := rec.controller_due_ns.val
  srcLine := line

def parkFlags : Option TickPark → Bool × Bool
  | none => (false, false)
  | some .ClassPaused => (true, false)
  | some .WindowBlocked => (false, true)

private theorem park_eq (p : Option TickPark) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq TickPark.Insts.CoreCmpPartialEqTickPark
      p (some .ClassPaused) = ok (parkFlags p).1 ∧
    core.option.Option.Insts.CoreCmpPartialEqOption.eq TickPark.Insts.CoreCmpPartialEqTickPark
      p (some .WindowBlocked) = ok (parkFlags p).2 := by
  have present (x : TickPark) : read_discriminant (some x) = 1#isize := rfl
  have paused : TickPark.ClassPaused.read_discriminant = 0#isize := rfl
  have blocked : TickPark.WindowBlocked.read_discriminant = 1#isize := rfl
  match p with
  | none | some .ClassPaused | some .WindowBlocked =>
    simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, parkFlags,
      TickPark.Insts.CoreCmpPartialEqTickPark.eq, present, paused, blocked]

/-- The generated host record constructor carries all the columns of LeanGuard's
    sender row. The source line number belongs to the parser. -/
theorem sender_record_refines (key : event.EventKey) (node : event.NodeId) (flow : event.FlowId)
    (k : RoceSenderKind) (park : Option TickPark) (dataClass : U8) (r : RoceGenerator)
    (rate : Option U64) (input : Option RoceAckHeader) (sent : Option RoceEmission)
    (before after : RoceSenderView) :
    ∃ rec, scalar.roce_sender_record key node flow k park dataClass r rate input sent before after =
      ok (.Roce (.Sender rec)) ∧ ∀ line, senderRow rec line = {
        key := rowKey key
        nodeId := node.val
        flowId := flow.val
        kind := kind k
        classPaused := (parkFlags park).1
        windowBlocked := (parkFlags park).2
        dataClass := dataClass.val
        config := senderConfig r
        rateBps := rate.map UScalar.val
        inputAcknowledgment := input.map (·.acknowledgment.val)
        inputCeEcho := input.map (·.ce_echo)
        emitted := sent.isSome
        emission := sent.map emission
        emittedPayload := sent.map (·.payload.val)
        before := senderView before
        after := senderView after
        controllerDueNs := controllerDue r.controller
        srcLine := line
      } := by
  obtain ⟨t, he, hv⟩ := due_refines r.controller
  simp only [scalar.roce_sender_record, (park_eq park).1, (park_eq park).2, he, bind_ok]
  cases input <;> simp [core.option.Option.map,
    scalar.roce_sender_record.closure.Insts.CoreOpsFunctionFnOnceTupleRoceAckHeaderU64.call_once,
    scalar.roce_sender_record.closure_1.Insts.CoreOpsFunctionFnOnceTupleRoceAckHeaderBool.call_once]
  all_goals intro line; rw [← hv]; rfl

end RoceProof
