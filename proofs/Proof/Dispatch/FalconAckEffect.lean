import Proof.Dispatch.FalconAckFits

/-! # The timer call, with its receiver, placement and queue effects -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open CardProof (ran)

variable {S : Bool} {x y : Rust} {h h' : image.HostState} {n : image.NodeDescriptor}
  {a : Raw} {slot : Nat} {ack : Option Ack} {due : Option U64} {blank mid out : Children}
  {flow : event.FlowId} {net : image.SimulationImage}

theorem ack_member {p : image.PacketDescriptor} :
    p ∈ (ackPacket ack).toList ↔ ∃ q ∈ ack, p = q.packet := by
  simp only [Option.mem_toList, ackPacket, Option.map_eq_some_iff, Option.mem_def]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem ack_id {p : Nat} : p ∈ (ackPacket ack).toList.map (·.id.val) ↔ ∃ q ∈ ack, p = q.packet.id.val := by
  rw [List.mem_map]
  constructor
  · rintro ⟨d, mem, rfl⟩
    obtain ⟨q, some', rfl⟩ := ack_member.mp mem
    exact ⟨_, some', rfl⟩
  · rintro ⟨q, some', rfl⟩
    exact ⟨_, ack_member.mpr ⟨_, some', rfl⟩, rfl⟩

/-- Data needed by the common timer rule. -/
structure AckEffect (S : Bool) (x y : Rust) (slot : Nat) (a : Raw) (h h' : image.HostState)
    (flow : event.FlowId) (ack : Option Ack) (due : Option U64) (blank out : Children) : Prop where
  port : AckPort S x y slot a h h' (ackPacket ack)
  shape : h' = { h with
    queue := h'.queue, next_origin_seq := h'.next_origin_seq, tx_ready_pending := h'.tx_ready_pending
    next_payload_seq := h'.next_payload_seq, sourced_packets := h'.sourced_packets, swift_receivers := h'.swift_receivers }
  wake : h'.tx_ready_pending = (h.tx_ready_pending || (ackOps a ack a.payload due).any waking)
  bits : AddsReply (bitmapsOf h.swift_receivers) (bitmapsOf h'.swift_receivers) ((ackPacket ack).map (·.id.val)) (ackBits ack)
  sent : ∃ cursor mid, cursor.val = h.next_origin_seq.val + (wakes a (ackWake ack)).length ∧
    Sends a h.next_origin_seq cursor blank mid (ackWake ack) ∧
    Pulse a.target a a.payload mid out cursor h'.next_origin_seq due
  grows : h.next_payload_seq.val ≤ h'.next_payload_seq.val
  fields : ∀ q ∈ ack, AckFields a.target x.image.nodes.val.length flow h.next_payload_seq h'.next_payload_seq
    (FalconProof.wakes h.in_service.isSome h.tx_ready_pending) q

variable {sentBits : SentBits}

def ackResult (sentBits : SentBits) (x : Rust) (slot : Nat) (a : Raw) (h h' : image.HostState)
    (ack : Option Ack) (due : Option U64) : Born :=
  ackBorn (rowOf sentBits x slot h).rest a (withoutBitmaps h'.swift_receivers) h'.next_payload_seq h'.sourced_packets ack due

theorem ack_result {e : StoreSpec.Entry image.PacketDescriptor}
    (real : Real (hostStorage sentBits) x) (host : n.kind = .Host) (own : n.id = a.target)
    (here : (states x.hosts)[n.state_slot.val]? = some h)
    (still : Still net x) (steers : Steers S x) (small : a.target.val < x.image.nodes.val.length)
    (stored : packets x a.payload.val = some e) (kind : e.descriptor.kind = .FalconAckTimer)
    (time : a.key.time_ns.val ≤ net.stop_time_ns.val)
    (source : ∀ r, FalconProof.receiverAt h.swift_receivers e.descriptor.flow = some r →
      AckOrigin net a.target.val e.descriptor.flow r)
    (bare : ∀ {p}, p % x.image.nodes.val.length = a.target.val → h.next_payload_seq.val ≤ p / x.image.nodes.val.length → ¬Noted x p)
    (run : scalar.host.falcon.TransitionState.host_falcon_ack_due S x n a e.descriptor.flow blank = ok (.Ok (), y, out)) :
    ∃ h' ack due, AckEffect S x y n.state_slot.val a h h' e.descriptor.flow ack due blank out ∧
      AckTicks e.descriptor.flow (hostOf sentBits x n.state_slot.val h) a
        (ackResult sentBits x n.state_slot.val a h h' ack due) (ackBits ack) ∧
      (∃ f, flowOf net e.descriptor.flow = some f ∧ f.target.val = a.target.val) ∧
      ∀ q ∈ ack, Edges.Fits net (factsOf q.packet) := by
  obtain ⟨ack, u, z, mid, read, call, timer⟩ := falcon_held_call run
  obtain ⟨s, back, r, reply, r', rows, next, sourced, wake, lend, token, armed, step, put, issue, rfl⟩ := falcon_held read
  obtain ⟨at', write⟩ := state_lent real.whole lend
  obtain rfl : s = h := Option.some.inj (at'.symm.trans here)
  let s₀ : image.HostState := { s with
    swift_receivers := rows, next_payload_seq := next, sourced_packets := sourced, tx_ready_pending := wake }
  obtain ⟨hs, eq, layout, states'⟩ := write s₀
  rw [show back _ = _ from eq] at call
  have seated : (states hs)[n.state_slot.val]? = some s₀ := by
    rw [states', List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1]
  have start : Rehomed x { x with hosts := hs } n.state_slot.val s₀ := ⟨_, rfl, layout, states'⟩
  have fields := fun q mem => (issue.fields.2 q mem).1
  have fresh : ∀ q ∈ ack, drawnFor x q.packet.id = none := by
    intro q mem
    apply unnoted
    apply bare
    · rw [(fields q mem).id, own, idOf_mod small]
    · rw [(fields q mem).id, own, idOf_div small]
  obtain ⟨w, ends, t, post⟩ := call.posted (x := x) (u := { x with hosts := hs }) real.whole host own seated real.store rfl steers
    (.of rfl rfl) stored (.inl kind) fields fresh
  have was : FalconProof.receiverAt s₀.swift_receivers e.descriptor.flow = some r' := by
    change FalconProof.receiverAt rows _ = _
    rw [put.changed.2.receivers, ite_eq_left rfl]
  obtain ⟨last, cursor, arm, finish, pulse⟩ := post.rearm was timer
  have port := post.port (h := s) real.store start rfl finish
  have origin := source _ put.changed.1
  have tag : r'.ack_timer_payload = a.payload := (held_token _ step).trans token
  rw [own, tag] at pulse
  rw [own] at issue fields
  let h' : image.HostState := { t with swift_receivers := last, next_origin_seq := cursor }
  refine ⟨h', ack, ackDue r' x.image.stop_time_ns.val, ?_, ?_, origin.1, fun q mem =>
    (fields q mem).fits still at' put (issue.cause step time origin mem)⟩
  · have b := post.bits
    rw [arm.private_part.1.symm] at b
    have next' : h'.next_payload_seq = next := congrArg (·.next_payload_seq) post.row
    have wake' : h'.tx_ready_pending = wake := congrArg (·.tx_ready_pending) post.row
    refine ⟨port, ?_, wake'.trans issue.wake, ?_, ⟨_, mid, post.cursor, post.sends, pulse⟩, ?_, ?_⟩
    · dsimp only [h']
      rw [post.row]
    · rw [put.private_part.1.symm]
      exact b
    · rw [next']
      cases is : ack with
      | none => rw [(issue.fields.1 is).1]
      | some q => rw [(fields q is).grows]; exact Nat.le_succ _
    · rw [next']; exact fields
  · refine ⟨r, r', reply, withoutBitmaps last, next, sourced, wake, ack,
      RxUpdate.private_part put post.same arm, token, armed, step, ?_, ?_, rfl⟩
    · rw [occupied_host]; exact issue
    · dsimp only [ackResult, h']
      rw [post.row]
      rfl

end DispatchProof.HostArm
