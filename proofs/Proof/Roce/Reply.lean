import Proof.Roce.Arrival

/-! The first missing byte is carried by both reply kinds. The echo
identifies the incoming packet even if it was a gap or a duplicate. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce LeanGuard.Days.Roce

def replyView (p : PacketDescriptor) : Option RoceSpec.Reply :=
  let read := fun (nack : Bool) (h : RoceAckHeader) =>
    some (RoceSpec.Reply.mk nack h.acknowledgment.val h.ce_echo h.echoed_sent_time_ns.val
      h.acknowledged_bytes.val)
  match p.kind with
  | .RoceAck h => read false h
  | .RoceNack h => read true h
  | _ => none

def echo (p : PacketDescriptor) (d : RoceDataHeader) (f : qp.Feedback) : RoceSpec.Reply :=
  ⟨f.nack, f.frontier.val, f.echo, d.sent_time_ns.val, p.size_bytes.val⟩

def Returned (p : PacketDescriptor) (d : RoceDataHeader) (f : qp.Feedback)
    (reply : PacketDescriptor) : Prop :=
  reply.id = f.payload ∧ reply.flow = p.flow ∧ reply.size_bytes = f.bytes ∧
    reply.ecn_marked = false ∧ replyView reply = some (echo p d f)

theorem reply_refines (p : PacketDescriptor) (d : RoceDataHeader) (f : qp.Feedback) :
    if p.size_bytes.val < 2 ^ 32 then
      ∃ reply, qp.reply p d f = ok (.Ok reply) ∧ Returned p d f reply
    else qp.reply p d f = ok (.Err (.InconsistentRocePacket p.flow p.id)) := by
  simp only [qp.reply, RustTime.U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
    gt_iff_lt, UScalar.lt_equiv, show (4294967295#u64).val = 4294967295 by rfl, lift, bind_ok]
  split
  · rename_i fit
    have size : (UScalar.cast .U32 p.size_bytes).val = p.size_bytes.val := by
      rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt fit]
    cases nack : f.nack <;>
      simp [Nat.not_lt.mpr (show p.size_bytes.val ≤ 4294967295 by omega), core.result.Result.map_err,
        core.result.Result.Insts.CoreOpsTry.branch, Returned, replyView, echo, size, nack]
  · rename_i over
    simp [show 4294967295 < p.size_bytes.val by omega, core.result.Result.map_err,
      qp.reply.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorExecutionError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem data_ce (p : PacketDescriptor) (d : RoceDataHeader) (kind : p.kind = .RoceData d) :
    ∃ ec, p.ecn_codepoint = ok ec ∧
      EcnCodepoint.Insts.CoreCmpPartialEqEcnCodepoint.eq ec .Ce = ok p.ecn_marked := by
  cases marked : p.ecn_marked <;>
    simp only [PacketDescriptor.ecn_codepoint, kind, PacketKind.travels_forward, PacketKind.is_data, bind_ok,
      marked, Bool.false_eq_true, ite_false, ite_true] <;> exact ⟨_, rfl, rfl⟩

theorem is_nack (a : RoceReceiverAction) :
    RoceReceiverAction.Insts.CoreCmpPartialEqRoceReceiverAction.eq a .Nack =
      ok (decide (action a = .nack)) := by
  cases a <;> rfl

def answerTo (t : RoceReceiverState) (a : qp.Arrival) (ce : Bool) (id : PayloadId) : qp.Feedback :=
  ⟨id, t.ack_size_bytes, decide (action a.action = .nack), t.expected_psn, ce⟩

def receiveRecord (node : NodeId) (key : EventKey) (p : PacketDescriptor) (d : RoceDataHeader)
    (t : RoceReceiverState) (a : qp.Arrival) (id : Option PayloadId) : RoceReceiverRecord where
  key := key
  node := node
  flow := p.flow
  total_bytes := t.total_bytes
  ack_every_packets := t.ack_every_packets
  nack_interval_ns := t.nack_interval_ns
  duplicate_ack := t.duplicate_ack
  ack_size_bytes := t.ack_size_bytes
  packet_psn := d.psn
  packet_bytes := p.size_bytes
  packet_sent_time_ns := d.sent_time_ns
  packet_retransmission := d.retransmission
  packet_ce := p.ecn_marked
  action := a.action
  feedback_acknowledgment := id.map fun _ => t.expected_psn
  feedback_payload := id
  feedback_ce_echo := id.map fun _ => p.ecn_marked
  before := a.before
  after := snapshot t

end RoceProof
