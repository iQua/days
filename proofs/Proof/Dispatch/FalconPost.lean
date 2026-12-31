import Proof.Dispatch.FalconRearm

/-! # From an optional Falcon answer to a queue entry and a pacing child

Both receiver handlers use this step. The live bitmap update is before
the queue entry. The private map update that sets the ACK timer follows it. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open CardProof (ran)

def ackPacket (o : Option Ack) := o.map (·.packet)
def ackWake (o : Option Ack) := o.map fun a => (a.packet, a.ready)
def ackBits (o : Option Ack) := o.bind (·.row)

/-- `x` is the beginning of the event, `w` the state after the bitmap
    write, and `z` the state just before the timer check. -/
def QueuedAck (x w z : Rust) (slot : Nat) (a : Raw) (s t : image.HostState) : Option Ack → Prop
  | none => z = w ∧ t = s
  | some q => ∃ chosen, Replied w z slot a q.packet chosen s t ∧ (chosen → Echoes x a.payload q.packet)

structure Posted (S : Bool) (x u w z : Rust) (n : image.NodeDescriptor) (a : Raw) (s t : image.HostState)
    (blank mid : Children) (ends : Option image.SwiftHostReceivers) (ack : Option Ack) : Prop where
  added : Rehomed u w n.state_slot.val { s with swift_receivers := ends }
  bits : AddsReply (bitmapsOf s.swift_receivers) (bitmapsOf ends) ((ackPacket ack).map (·.id.val)) (ackBits ack)
  same : withoutBitmaps ends = withoutBitmaps s.swift_receivers
  queued : QueuedAck x w z n.state_slot.val a { s with swift_receivers := ends } t ack
  row : t = { s with swift_receivers := ends, queue := t.queue, next_origin_seq := t.next_origin_seq }
  host : (states z.hosts)[n.state_slot.val]? = some t
  whole : z.local_node = none
  net : z.image = x.image
  path : ∀ p ∈ ackPacket ack, HasPath S x z p
  sends : Sends a s.next_origin_seq t.next_origin_seq blank mid (ackWake ack)
  cursor : t.next_origin_seq.val = s.next_origin_seq.val + (wakes a (ackWake ack)).length
  books : Completion.Wrote ((ackPacket ack).toList.map .sourced) u z

variable {S : Bool} {x u w z y : Rust} {n : image.NodeDescriptor} {a : Raw} {s t : image.HostState}
  {ends : Option image.SwiftHostReceivers} {blank mid out : Children} {ack : Option Ack}

theorem AnswerCall.posted {entry} {next : U64} {ready : Bool}
    (whole : u.local_node = none) (host : n.kind = .Host) (own : n.id = a.target)
    (here : (states u.hosts)[n.state_slot.val]? = some s)
    (inv : StoreProof.StoreInv StoreProof.payloadOf u.packets)
    (net : u.image = x.image) (steers : Steers S x) (paths : KeepsPaths x u)
    (stored : packets x a.payload.val = some entry)
    (kind : entry.descriptor.kind = .FalconAckTimer ∨ ∃ h, entry.descriptor.kind = .FalconData h)
    (fields : ∀ q ∈ ack, AckFields n.id x.image.nodes.val.length entry.descriptor.flow next s.next_payload_seq ready q)
    (bare : ∀ q ∈ ack, drawnFor x q.packet.id = none)
    (call : AnswerCall S u z n a blank mid ack) :
    ∃ w ends t, Posted S x u w z n a s t blank mid ends ack := by
  cases ack with
  | none =>
    obtain ⟨rfl, rfl⟩ := call
    refine ⟨_, s.swift_receivers, s, ⟨⟨_, rfl, rfl, ?_⟩, rfl, rfl, ⟨rfl, rfl⟩, rfl, here, whole, net,
      (fun _ mem => nomatch mem), rfl, rfl, .silent rfl⟩⟩
    obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp here
    exact ((congrArg _ eq.symm).trans (List.set_getElem_self inside)).symm
  | some q =>
    obtain ⟨w, val, put, label, sent⟩ := call
    have f := fields q rfl
    obtain ⟨ends, eq, layout, states', bits, same'⟩ := put.attached whole host here f.tag
    have re : Rehomed u w n.state_slot.val { s with swift_receivers := ends } := ⟨w.hosts, eq, layout, states'⟩
    have still : w.local_node = none := by rw [eq]; exact whole
    have store : StoreProof.StoreInv StoreProof.payloadOf w.packets := by rw [eq]; exact inv
    have keep : KeepsPaths x w := paths.around rfl rfl (by rw [eq]) (by rw [eq]) (by rw [eq])
    have image' : w.image = x.image := by rw [eq]; exact net
    obtain ⟨s₀, t, R, copy, emit⟩ := replied still store sent
    have at' : (states w.hosts)[n.state_slot.val]? = some { s with swift_receivers := ends } := by
      rw [states', List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1]
    obtain rfl : s₀ = { s with swift_receivers := ends } := Option.some.inj (R.host.symm.trans at')
    have image'' := R.aside.2.2.2.2.1.trans image'
    refine ⟨w, ends, t, re, bits, same', ⟨_, R, label.echoes image' stored kind f.sent f.replies⟩,
      R.row, ?_, R.aside.2.2.2.1.trans still, image'', ?_, ?_, ?_,
      (HostReply.replied_wrote still store sent).frame (by rw [eq]; rfl) rfl⟩
    · rw [R.hosts, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1]
    · intro p mem
      cases mem
      exact label.reverse image' image'' steers keep R.paths copy f.replies (bare q rfl)
    · rw [own] at emit
      simp only [ackWake, Option.map_some]
      cases on : q.ready <;> rw [on] at emit
      · exact emit.2
      · exact emit
    · rw [own] at emit
      simp only [ackWake, Option.map_some]
      cases on : q.ready <;> rw [on] at emit
      · simp only [Bool.false_eq_true, ite_false] at emit
        rw [emit.1]; rfl
      · simp only [ite_true] at emit
        obtain ⟨_, _, _, _, _, cursor, _⟩ := woken emit
        exact cursor

theorem Posted.rearm {flow : event.FlowId} {r : falcon.FalconReceiver}
    (post : Posted S x u w z n a s t blank mid ends ack)
    (was : FalconProof.receiverAt s.swift_receivers flow = some r)
    (call : scalar.host.falcon.TransitionState.falcon_ack_timer z n a flow mid = ok (.Ok (), y, out)) :
    ∃ final cursor, PutRx flow r (armedReceiver r x.image.stop_time_ns.val) ends final ∧
      Rehomed z y n.state_slot.val { t with swift_receivers := final, next_origin_seq := cursor } ∧
      Pulse n.id a r.ack_timer_payload mid out t.next_origin_seq cursor (ackDue r x.image.stop_time_ns.val) := by
  have now : t.swift_receivers = ends := congrArg (·.swift_receivers) post.row
  have here : FalconProof.receiverAt t.swift_receivers flow = some r := by
    rw [now, ← receiverAt_withoutBitmaps, post.same, receiverAt_withoutBitmaps, was]
  obtain ⟨final, cursor, put, changed, pulse⟩ := ack_armed post.whole post.host here call
  rw [now, post.net] at put
  rw [post.net] at pulse
  exact ⟨final, cursor, put, changed, pulse⟩

end DispatchProof.HostArm
