import Proof.Dispatch.FalconPost
import Proof.Dispatch.Turn

/-! # A deterministic host plan for a delayed ACK

There are two writes to the private receiver maps, with an optional
update to the live bitmap table between them. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open CardProof (ran)

def RxUpdate (flow : event.FlowId) (stop : Nat) (r r' : falcon.FalconReceiver)
    (before after : Option image.SwiftHostReceivers) : Prop :=
  ∃ mid, PutRx flow r r' before mid ∧ PutRx flow r' (armedReceiver r' stop) mid after

variable {flow : event.FlowId} {stop : Nat} {r r' : falcon.FalconReceiver} {x y : Option image.SwiftHostReceivers}

theorem RxUpdate.private_part {u v : Option image.SwiftHostReceivers}
    (first : PutRx flow r r' x u) (write : withoutBitmaps v = withoutBitmaps u)
    (last : PutRx flow r' (armedReceiver r' stop) v y) :
    RxUpdate flow stop r r' (withoutBitmaps x) (withoutBitmaps y) :=
  ⟨_, first.private_part.2, write ▸ last.private_part.2⟩

theorem RxUpdate.once {t t' : falcon.FalconReceiver} {z : Option image.SwiftHostReceivers}
    (one : RxUpdate flow stop r r' x y) (two : RxUpdate flow stop t t' x z) :
    r = t ∧ (r' = t' → y = z) := by
  obtain ⟨_, first, last⟩ := one
  obtain ⟨_, first', last'⟩ := two
  obtain ⟨rfl, eq⟩ := first.once first'
  refine ⟨rfl, ?_⟩
  rintro rfl
  cases eq rfl
  exact (last.once last').2 rfl

theorem RxUpdate.fixed (one : RxUpdate flow stop r r' x y)
    (token : r'.ack_timer_payload = r.ack_timer_payload)
    (s : image.HostState) (init : s.swift_receivers = x) :
    (receiversOf { s with swift_receivers := y }).fixed = (receiversOf s).fixed := by
  obtain ⟨_, first, last⟩ := one
  obtain ⟨replies, tokens⟩ := first.fixed token
  obtain ⟨replies', tokens'⟩ := last.fixed (armedReceiver.token _ _)
  have swift := congrArg (Option.map (·.val)) (last.changed.2.swift.trans first.changed.2.swift)
  simp only [Option.map_map, Function.comp_def] at swift
  simp only [Receivers.fixed, receiversOf, init, swift, replies', tokens', replies, tokens]

def ackOps (a : Raw) (o : Option Ack) (token : event.PayloadId) (due : Option U64) :=
  wakes a (ackWake o) ++ drainOps a.target token due

def ackBorn (k : Kept) (a : Raw) (ends : Option image.SwiftHostReceivers) (next sourced : U64)
    (o : Option Ack) (due : Option U64) : Born :=
  ⟨{ k.state with swift_receivers := ends, next_payload_seq := next, sourced_packets := sourced },
    k.segments, (ackPacket o).toList, [], ackOps a o a.payload due⟩

def occupied (st : Source) : Bool := !st.committedService.isEmpty

theorem occupied_host (sentBits : SentBits) (u : Rust) (slot : Nat) (h : image.HostState) :
    occupied (hostOf sentBits u slot h) = h.in_service.isSome := by
  change (!(h.in_service.map (·.val)).toList.isEmpty) = _
  cases h.in_service <;> rfl

def AckTicks (flow : event.FlowId) (st : Source) (a : Raw) (b : Born) (bits : Option image.SackReply) : Prop :=
  let k := st.privateState.rest
  ∃ r r' reply ends next sourced wake o,
    RxUpdate flow k.net.stop_time_ns.val r r' k.state.swift_receivers ends ∧
    r.ack_timer_payload = a.payload ∧ r.ack_timer_armed = true ∧
    falcon.on_ack_timer r a.key.time_ns = ok (reply, r') ∧
    IssuesAck a.target k.net.nodes.val.length flow (occupied st) st.privateState.wake k.state.next_payload_seq
      k.state.sourced_packets r'.label reply next sourced wake o ∧
    b = ackBorn k a ends next sourced o (ackDue r' k.net.stop_time_ns.val) ∧ bits = ackBits o

variable {st : Source} {a : Raw} {b : Born} {bits : Option image.SackReply}

theorem AckTicks.once {b' bits'} (one : AckTicks flow st a b bits) (two : AckTicks flow st a b' bits') :
    b = b' ∧ bits = bits' := by
  obtain ⟨_, _, _, _, _, _, _, _, placed, _, _, ran, chosen, rfl, rfl⟩ := one
  obtain ⟨_, _, _, _, _, _, _, _, placed', _, _, ran', chosen', rfl, rfl⟩ := two
  obtain ⟨rfl, eq⟩ := placed.once placed'
  cases same (ran.symm.trans ran')
  cases eq rfl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := chosen.once chosen'
  exact ⟨rfl, rfl⟩

theorem AckTicks.renewed (one : AckTicks flow st a b bits) :
    Renewed st.privateState.rest (tickPlan st a none b none bits).rest := by
  obtain ⟨_, _, _, _, _, _, _, _, placed, _, _, ran, _, rfl, rfl⟩ := one
  refine .receives rfl rfl rfl id ?_ (.still rfl rfl fun _ => id) rfl
  exact placed.fixed (held_token _ ran) _ rfl

def falconAck (image : SimulationImage (family (Role Kept))) : Plans (Role Kept)
  | .switch, _, _, _ => False
  | .host, st, a, plan => ∃ (f : event.FlowId) (b : Born) (bits : Option RustTime.image.SackReply), f.val = (image.packetIdentity a.payload.val).flow ∧
      AckTicks f st a b bits ∧ plan = tickPlan st a none b none bits

theorem falconAck_once {image : SimulationImage (family (Role Kept))} {k input a p q}
    (one : falconAck image k input a p) (two : falconAck image k input a q) : p = q := by
  cases k with
  | switch => exact one.elim
  | host =>
    obtain ⟨_, _, _, f, h, rfl⟩ := one
    obtain ⟨_, _, _, g, i, rfl⟩ := two
    cases UScalar.eq_of_val_eq (f.trans g.symm)
    obtain ⟨rfl, rfl⟩ := h.once i
    rfl

end DispatchProof.HostArm
