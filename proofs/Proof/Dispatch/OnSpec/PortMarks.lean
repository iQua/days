import Proof.Dispatch.OnSpec.State

/-! # CE at the selected link

The random variate on departure uses the outgoing port and the
departing packet id, even if the wake named a different packet. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly
open scoped HostArm

/-- A port marking on departure reads the remaining bytes and draws with the selected packet id.
    A header in a trimming port bypasses the data policy. -/
def departureMarkAt (tag : U64) (net : image.SimulationImage) (node : event.NodeId) (q : image.SwitchQueueState)
    (packet : image.PacketDescriptor) (left : Option U64) : Bool :=
  match atDeparture q.drop_mark, left with
  | some policy, some behind =>
    ((trimOf q.pfc).isNone || EcnProof.data packet.kind) &&
      decide (DepartureProof.chosen net node tag behind packet policy = .mark)
  | _, _ => false

/-- At a single port the draw uses index zero. -/
def departureMark := departureMarkAt 0#u64

theorem departureMarkAt_one : departureMarkAt 0#u64 = departureMark := rfl

open SwitchReady in
private theorem marks_at (tag : U64) (net : image.SimulationImage) (node : event.NodeId) (behind : U64)
    (packet : image.PacketDescriptor) (p : model.EcnRampPolicy) (valid : QueueRole.Admitted (.EcnRampAtDeparture p)) :
    marksAt net node behind packet p tag = decide (DepartureProof.chosen net node tag behind packet p = .mark) := by
  obtain ⟨u, draw, value⟩ := EcnProof.callback_refines net.seed node tag packet.id
  have call := (DepartureProof.leaving_refines
    scalar.switch.TransitionState.mark_leaving.closure.Insts.CoreOpsFunctionFnOnceTupleU64
    p ((QueueProof.policy_spec p).mp valid) behind (EcnProof.data packet.kind)
    (net, node, tag, packet.id) u (fun _ => draw)).1
  rw [QueueProof.sample_eq] at value
  rw [value] at call
  unfold marksAt
  rw [call, ControlFrame.result_ok]
  unfold DepartureProof.chosen
  cases (QueueProof.ramp (EcnProof.cfg p)).leaving (EcnProof.data packet.kind) behind.val
    (QueueSpec.variate net.seed.val node.val (tag).val packet.id.val) <;> rfl

open SwitchReady in
theorem leaves_mark (tag : U64) {kept : SwitchArm.Kept} {waiting : List Seen} {i : Nat} {a : Raw}
    {stamp : Option Nat} {packet : image.PacketDescriptor} {q : image.SwitchQueueState}
    (policy : Policy) (one : kept.queues = [q]) (valid : QueueRole.Admitted q.drop_mark)
    (seen : waiting[i]? = some (some (stamp, packet))) :
    marksLeaving policy kept waiting i a tag = departureMarkAt tag kept.net a.target q packet
      ((policy.start kept waiting i a).bytes.bind (·.val[0]?)) := by
  simp only [marksLeaving, leavesBy, one, seen, Option.join_some, departureMarkAt]
  cases can : ((trimOf q.pfc).isNone || EcnProof.data packet.kind) with
  | false =>
    cases atDeparture q.drop_mark <;> cases (policy.start kept waiting i a).bytes.bind (·.val[0]?) <;> rfl
  | true =>
    cases rule : q.drop_mark with
    | EcnRampAtDeparture p =>
      rw [rule] at valid
      cases (policy.start kept waiting i a).bytes.bind (·.val[0]?) with
      | none => rfl
      | some behind => exact marks_at tag kept.net a.target behind packet p valid
    | _ => rfl

end DispatchProof.OnSpec
