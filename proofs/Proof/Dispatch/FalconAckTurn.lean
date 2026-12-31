import Proof.Dispatch.FalconAckEffect

/-! # A delayed ACK as a pacing turn -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open CardProof (ran)

variable {sentBits : SentBits} {S : Bool} {x y : Rust} {h h' : image.HostState}
  {a : Raw} {slot : Nat} {ack : Option Ack} {due : Option U64} {blank out : Children}
  {flow : event.FlowId} {net : image.SimulationImage}

theorem ack_ids (sentBits : SentBits) (x : Rust) (slot : Nat) (a : Raw) (h h' : image.HostState)
    (ack : Option Ack) (due : Option U64) :
    (ackResult sentBits x slot a h h' ack due).ids = (ackPacket ack).toList.map (·.id.val) :=
  List.append_nil _

theorem AckEffect.numbered (eff : AckEffect S x y slot a h h' flow ack due blank out)
    (small : a.target.val < x.image.nodes.val.length) {q : Ack} (mem : q ∈ ack) :
    q.packet.id.val % x.image.nodes.val.length = a.target.val ∧
    h.next_payload_seq.val ≤ q.packet.id.val / x.image.nodes.val.length ∧
    q.packet.id.val / x.image.nodes.val.length < h'.next_payload_seq.val := by
  have f := eff.fields q mem
  rw [f.id, f.grows, idOf_mod small, idOf_div small]
  exact ⟨rfl, le_rfl, Nat.lt_succ_self _⟩

theorem AckEffect.turn {token : Nat → Prop} {goes : List Recorded → Recorded → Prop}
    {e : StoreSpec.Entry image.PacketDescriptor}
    (eff : AckEffect S x y slot a h h' flow ack due blank out)
    (host : (states x.hosts)[slot]? = some h) (choosing : Choosing x)
    (small : a.target.val < x.image.nodes.val.length) (older : Older x a h)
    (stored : packets x a.payload.val = some e) (kind : e.descriptor.kind = .FalconAckTimer) :
    Turn S x y slot a h h' none (ackResult sentBits x slot a h h' ack due)
      blank out none token goes true (ackBits ack) := by
  have P := eff.port
  have apart : ∀ o ∈ h.queue.contents, ∀ d ∈ (ackPacket ack).toList, o.val ≠ d.id.val := by
    intro o waits d inside eq
    obtain ⟨q, mem, rfl⟩ := ack_member.mp inside
    obtain ⟨one, two, _⟩ := eff.numbered small mem
    rw [← eq] at one two
    exact Nat.not_lt_of_le two (older o waits one)
  have free : ∀ d ∈ (ackPacket ack).toList, d.id.val ≠ a.payload.val := by
    intro d mem eq
    have absent := (P.stock.fresh d mem).1
    rw [eq, stored] at absent
    cases absent
  have reply : ∀ d ∈ (ackPacket ack).toList, kindOf d.kind = .feedback := by
    intro d inside
    obtain ⟨q, mem, rfl⟩ := ack_member.mp inside
    exact (eff.fields q mem).replies.fields.1
  obtain ⟨sw, bytes, orders, local', net', ledger, timers, flag⟩ := P.aside
  obtain ⟨cursor, mid, number, sent, pulse⟩ := eff.sent
  obtain ⟨rows, batch, wires, count, brought, sends', few⟩ :=
    ack_sends (x := x) (token := token) (goes := goes) rfl number sent pulse
  refine
    { old := host, states := P.states, index := P.layout, other := ⟨local', net', sw, timers⟩, tables := ⟨bytes, orders⟩
      calm := Calm.wrote ⟨flag, ledger, congrArg Prod.snd P.layout⟩ rfl
      erased := ?_, flows := congrArg (fun v => v.generators.val.map (·.flow)) eff.shape
      line := P.lined apart, wake := eff.wake
      busy := congrArg (·.in_service) eff.shape
      departed := congrArg (·.departed_packets) eff.shape
      records := congrArg (fun v => recordsOf v.pfc) eff.shape
      options := congrArg (fun v => optionsOf v.tcp_receivers) eff.shape
      bitmaps := eff.bits.tick
      sends := ⟨rows, _, batch, wires, count, brought, sends', few,
        .same (P.stock.kept _ free) fun e' here deferred => ?_⟩
      due := ack_due, names := P.names, lengths := fun p _ => congrFun P.lengths p
      mine := nofun, inv := P.inv, distinct := by rw [ack_ids]; exact P.stock.distinct
      absent := ?_, enters := ?_, kept := ?_, grows := eff.grows, numbered := ?_
      paths := PreservesPaths.kept P.paths P.inv, noted := P.noted choosing, chosen := ?_
      booked := P.books, drives := .none P.paths (fun _ => id) reply, fresh := ?_ }
  · rw [eff.shape]
    rfl
  · cases Option.some.inj (here.symm.trans stored)
    simp [kind, kindOf, Deferred] at deferred
  · rw [ack_ids]
    intro p inside
    obtain ⟨d, mem, rfl⟩ := List.mem_map.mp inside
    exact ⟨(P.stock.fresh d mem).1, free d mem⟩
  · rw [ack_ids]
    intro p inside
    obtain ⟨q, mem, rfl⟩ := ack_id.mp inside
    have f := eff.fields _ mem
    exact ⟨_, _, (P.stock.fresh _ (ack_member.mpr ⟨q, mem, rfl⟩)).2, f.replies.fields.1, nofun, f.unmarked⟩
  · rw [ack_ids]
    exact fun p away _ => P.stock.kept _ fun d inside eq => away (List.mem_map.mpr ⟨_, inside, eq⟩)
  · rw [ack_ids]
    intro p inside
    obtain ⟨q, mem, rfl⟩ := ack_id.mp inside
    exact eff.numbered small mem
  · change ∀ p ∈ (ackPacket ack).toList.map (·.id.val), chosenPath S y p ≠ none
    intro p inside
    obtain ⟨d, mem, rfl⟩ := List.mem_map.mp inside
    exact HasPath.chosen (P.path _ (Option.mem_toList.mp mem)) net' (P.stock.fresh _ mem).2
  · exact fun d mem => ⟨_, (P.stock.fresh d mem).2⟩

end DispatchProof.HostArm
