import Proof.Dispatch.FalconReceiveState

/-! # Allocating the reply of a Falcon receiver

Both calls allocate at most one packet. Its wake-up uses the occupancy of
the port before the answer, irrespective of the size of the reply. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open CardProof (ran)

def IssuesAck (node : event.NodeId) (nodes : Nat) (flow : event.FlowId) (busy pending : Bool)
    (next sourced : U64) (label : U32) (reply : Option falcon.FalconReply)
    (next' sourced' : U64) (wake : Bool) (ack : Option Ack) : Prop :=
  match reply with
  | none => next' = next ∧ sourced' = sourced ∧ wake = pending ∧ ack = none
  | some b => ∃ (id : event.PayloadId) (a : Ack), id.val = idOf nodes node.val next.val ∧ next'.val = next.val + 1 ∧
      sourced'.val = sourced.val + 1 ∧ wake = (pending || FalconProof.wakes busy pending) ∧
      ack = some a ∧ scalar.host.falcon.answer id flow b label (FalconProof.wakes busy pending) = ok a

variable {node : event.NodeId} {nodes : Nat} {flow : event.FlowId} {busy pending wake : Bool}
  {next sourced next' sourced' : U64} {label : U32} {reply : Option falcon.FalconReply} {ack : Option Ack}

theorem IssuesAck.sent {b : falcon.FalconReply} {id : event.PayloadId} {count : U64} {a : Ack}
    (number : count.val = nodes) (fresh : RoceProof.freshPayload node count next sourced id next' sourced')
    (made : scalar.host.falcon.answer id flow b label (FalconProof.wakes busy pending) = ok a) :
    IssuesAck node nodes flow busy pending next sourced label (some b) next' sourced'
      (pending || FalconProof.wakes busy pending) (some a) :=
  ⟨id, a, by rw [fresh.1, number, idOf, Nat.mul_comm, Nat.add_comm], fresh.2.1, fresh.2.2, rfl, rfl, made⟩

theorem IssuesAck.once {next₂ sourced₂ : U64} {wake₂ : Bool} {ack₂ : Option Ack}
    (one : IssuesAck node nodes flow busy pending next sourced label reply next' sourced' wake ack)
    (two : IssuesAck node nodes flow busy pending next sourced label reply next₂ sourced₂ wake₂ ack₂) :
    next' = next₂ ∧ sourced' = sourced₂ ∧ wake = wake₂ ∧ ack = ack₂ := by
  cases reply with
  | none =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := one
    obtain ⟨rfl, rfl, rfl, rfl⟩ := two
    exact ⟨rfl, rfl, rfl, rfl⟩
  | some b =>
    obtain ⟨id, a, n, l, m, rfl, rfl, ran⟩ := one
    obtain ⟨id₂, a₂, n₂, l₂, m₂, rfl, rfl, ran₂⟩ := two
    obtain rfl : id = id₂ := UScalar.eq_of_val_eq (n.trans n₂.symm)
    exact ⟨UScalar.eq_of_val_eq (l.trans l₂.symm), UScalar.eq_of_val_eq (m.trans m₂.symm), rfl,
      congrArg some (same (ran.symm.trans ran₂))⟩

structure AckFields (node : event.NodeId) (nodes : Nat) (flow : event.FlowId) (next next' : U64)
    (ready : Bool) (a : Ack) : Prop where
  id : a.packet.id.val = idOf nodes node.val next.val
  grows : next'.val = next.val + 1
  port : a.ready = ready
  unmarked : a.packet.ecn_marked = false
  replies : ReverseAck a.packet.kind
  sent : a.packet.flow = flow
  size : (flow, a.packet.size_bytes) ∈ falconReplies flow
  tag : ∀ row ∈ a.row, row.acknowledged_bytes = 0#u64

private theorem wire {id : event.PayloadId} {a : Ack} {b : falcon.FalconReply} {ready : Bool}
    (n : id.val = idOf nodes node.val next.val) (g : next'.val = next.val + 1)
    (run : scalar.host.falcon.answer id flow b label ready = ok a) :
    AckFields node nodes flow next next' ready a := by
  unfold scalar.host.falcon.answer at run
  obtain ⟨⟨frk, kind, row⟩, made, run⟩ := ran run
  obtain ⟨size, counted, run⟩ := ran run
  cases same run
  unfold falcon.reply_bytes at counted
  cases say : b.kind with
  | Ack =>
    rw [say] at made
    cases same made
    simp only [bind_ok] at counted
    refine ⟨n, g, rfl, rfl, .inl ⟨_, rfl⟩, rfl, ?_, fun _ h => nomatch h⟩
    have eq : size = 94#u64 := UScalar.eq_of_val_eq (by
      rw [CardProof.more counted]; simp [falcon.FALCON_ACK_BYTES, falcon.FALCON_LOWER_LAYER_BYTES])
    exact eq.symm ▸ List.Mem.head _
  | Nack =>
    rw [say] at made
    cases same made
    simp only [bind_ok] at counted
    refine ⟨n, g, rfl, rfl, .inr (.inr ⟨_, rfl⟩), rfl, ?_, fun _ h => nomatch h⟩
    have eq : size = 102#u64 := UScalar.eq_of_val_eq (by
      rw [CardProof.more counted]; simp [falcon.FALCON_NACK_BYTES, falcon.FALCON_LOWER_LAYER_BYTES])
    exact eq.symm ▸ List.Mem.tail _ (.head _)
  | ExtendedAck =>
    rw [say] at made
    obtain ⟨row, stored, made⟩ := ran made
    cases same made
    simp only [bind_ok] at counted
    refine ⟨n, g, rfl, rfl, .inr (.inl ⟨_, rfl⟩), rfl, ?_, ?_⟩
    · have eq : size = 134#u64 := UScalar.eq_of_val_eq (by
        rw [CardProof.more counted]; simp [falcon.FALCON_EXTENDED_ACK_BYTES, falcon.FALCON_LOWER_LAYER_BYTES])
      exact eq.symm ▸ List.Mem.tail _ (.tail _ (.head _))
    · unfold image.SackReply.of_bitmap at stored
      obtain ⟨_, _, stored⟩ := ran stored
      obtain ⟨_, _, stored⟩ := ran stored
      cases same stored
      intro _ mem
      cases mem
      rfl

theorem IssuesAck.fields (run : IssuesAck node nodes flow busy pending next sourced label reply next' sourced' wake ack) :
    (ack = none → next' = next ∧ wake = pending) ∧
    ∀ a ∈ ack, AckFields node nodes flow next next' (FalconProof.wakes busy pending) a ∧
      wake = (pending || a.ready) := by
  cases reply with
  | none =>
    obtain ⟨rfl, _, rfl, rfl⟩ := run
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ h => nomatch h⟩
  | some b =>
    obtain ⟨id, a, n, g, _, rfl, rfl, made⟩ := run
    have h := wire n g made
    refine ⟨(fun no => nomatch no), ?_⟩
    intro a' mem
    cases mem
    exact ⟨h, by rw [h.port]⟩

end DispatchProof.HostArm
