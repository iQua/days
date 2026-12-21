import Proof.Roce.WitnessEntry
import Proof.Roce.Trace

/-! At each arrival the receiver proof obtains its packet bounds from
the validated state, including the u32 bound on the echoed length. -/

namespace RoceProof.Witness

open Aeneas Aeneas.Std Result RustTime.scalar RustTime.event RustTime.image
open LeanGuard.Days.Roce

def linked (p : Pair) (x : PacketDescriptor) :=
  packetOk x p.g p.r (some (p.peer.expected_psn, p.peer.ack_size_bytes))

def Received (p q : Pair) (e : Event) (x : PacketDescriptor) (d : RoceDataHeader)
    (reply : PacketDescriptor) : Prop :=
  let out := delivery p.peer x d e.key.time_ns
  linked p x ∧ x.kind = .RoceData d ∧ x.id = e.payload ∧
  freshPayload e.target nodes p.dst.next p.dst.sourced reply.id q.dst.next q.dst.sourced ∧
  q.dst.received.val = p.dst.received.val + 1 ∧
  out.state = receiverState q.peer ∧ out.action = .ack ∧
  replyView reply = RoceSpec.reply (incoming x d) d.sent_time_ns.val out ∧
  ∃ a t id r n s,
    qp.arrive p.peer x d e.key.time_ns = ok (.Ok a, t) ∧ Arrived p.peer x d e.key.time_ns a t ∧
    answered e.target nodes e.key x d t a p.dst.received p.dst.next p.dst.sourced true false
      id r n s ∧ Issued x d t a id out

theorem delivered {p q : Pair} {e : Event} {x : PacketDescriptor} {d : RoceDataHeader}
    {reply : PacketDescriptor}
    (entry : Good p) (input : linked p x) (data : x.kind = .RoceData d) (payload : x.id = e.payload)
    (room : p.dst.received.val < maxU64) (capacity : space e.target nodes p.dst.next p.dst.sourced)
    (fresh : freshPayload e.target nodes p.dst.next p.dst.sourced reply.id q.dst.next q.dst.sourced)
    (bump : q.dst.received.val = p.dst.received.val + 1)
    (state : (delivery p.peer x d e.key.time_ns).state = receiverState q.peer)
    (action : (delivery p.peer x d e.key.time_ns).action = .ack)
    (wire : replyView reply = RoceSpec.reply (incoming x d) d.sent_time_ns.val
      (delivery p.peer x d e.key.time_ns)) : Received p q e x d reply := by
  obtain ⟨valid, bound, _, width⟩ := admitted_data entry.state entry.peer data input
  obtain ⟨a, t, id, r, n, s, run, arr, send, issued, _⟩ :=
    data_arrival_refines e.target nodes e.key x d p.peer p.dst.received p.dst.next p.dst.sourced
      true false data valid bound width room (fun _ => capacity)
  exact ⟨input, data, payload, fresh, bump, state, action, wire, a, t, id, r, n, s,
    run, arr, send, issued⟩

theorem first_data : Received rewound received arrive1 markedData1 firstData ack1 :=
  delivered (checkpoints _ (by simp [states])) rfl rfl rfl (by decide)
    (by unfold space; decide) ⟨rfl,rfl,rfl⟩ rfl rfl rfl rfl

theorem last_data : Received lastSent lastReceived arrive2 markedData2 lastData ack2 :=
  delivered (checkpoints _ (by simp [states])) rfl rfl rfl (by decide)
    (by unfold space; decide) ⟨rfl,rfl,rfl⟩ rfl rfl rfl rfl

end RoceProof.Witness
