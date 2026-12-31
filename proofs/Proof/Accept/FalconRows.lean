import Proof.Accept.ReceiverSlots
import Proof.Accept.WindowBound
import Proof.Dispatch.StartSwift

/-! # The rows read by the Falcon validator

`flow` and `packet_agrees` find both ends at the source and target
slots. Their enclosing loops are in Rust. The comparisons below are
the calls they make, with the times read from the initial events. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start
open HostArm (flowOf receiversOf fixedOf)
open FalconProof (senderAt receiverAt)

variable {im : Image} {s : image.HostState} {g : image.FlowGeneratorState}
  {h : image.FalconHandle} {f : image.FlowDescriptor} {tx : falcon.FalconSender}
  {rx : falcon.FalconReceiver} {id : event.FlowId}

namespace FalconEnds

def firstTime (im : Image) : U64 :=
  (im.initial_events.val.head?.map (·.key.time_ns)).getD im.stop_time_ns

def matchesTimeout (source : event.NodeId) (h : image.FalconHandle) (d : U64) (e : event.Event) : Bool :=
  decide (e.target = source ∧ e.kind = .RetransmissionTimeout ∧
    e.payload = h.pacing_timer_payload ∧ e.key.time_ns = d)

/-- `SimulationImage::falcon_sender` after looking up the descriptor. -/
def atSource (im : Image) (f : image.FlowDescriptor) : Option falcon.FalconSender := do
  let n ← im.nodes.val[f.source.val]?
  let s ← im.host_states.val[n.state_slot.val]?
  senderAt s.swift_receivers f.id

structure Checked (im : Image) (f : image.FlowDescriptor) (g : image.FlowGeneratorState)
    (h : image.FalconHandle) (tx : falcon.FalconSender) (rx : falcon.FalconReceiver) (waits : Bool) : Prop where
  start : ∃ (hops : U32) (new : falcon.FalconSender), validate.falcon.start (im.stop_time_ns, hops, waits) g h tx rx = ok (.Ok new) ∧
    validate.falcon.sender_shape g h tx new = ok true ∧ WindowRows.Checked tx.window new.window
  later : tx.window.next ≠ 0#u64 → (∃ n, falcon.need tx = ok n ∧
    validate.card.status g.next_emission h.pacer_armed n im.stop_time_ns = ok (.Ok ())) ∧
    validate.falcon.timer_agrees h.timer_ns tx (firstTime im) im.stop_time_ns = ok true
  timeout : ∀ d, h.timer_ns = some d → ∃ count : U64,
    count.val = im.initial_events.val.countP (matchesTimeout f.source h d) ∧
    validate.falcon.timeout_count true count = ok true
  token : ∃ q ∈ im.initial_packets.val, q.id = rx.ack_timer_payload ∧ validate.falcon.ack_token f.id q = ok true

end FalconEnds

/-- Returns for each Falcon generator and packet, and the comparison at
    the end of `validate_generators`. -/
structure FalconRows (im : Image) : Prop where
  pairs : ∀ s ∈ im.host_states.val, ∀ (i : Nat) g, s.generators.val[i]? = some g → ∀ h, g.kind = .Falcon h →
    ∃ f tx rx, flowOf im g.flow = some f ∧ senderAt s.swift_receivers g.flow = some tx ∧
      falconReceiver im f = some rx ∧ FalconEnds.Checked im f g h tx rx (gated (stageAt s.stages.val i))
  counts : ∃ n send recv : Usize, n.val = (FalconEnds.flows im).length ∧
    recv.val = (FalconEnds.rows im).length ∧ validate.falcon.paired n (send, recv) = ok true
  packets : ∀ q ∈ im.initial_packets.val, SwitchArm.falconPacket q.kind = true →
    ∃ f tx rx, flowOf im q.flow = some f ∧ FalconEnds.atSource im f = some tx ∧
      falconReceiver im f = some rx ∧ validate.falcon.sent q.kind tx = ok true
  feedback : ∀ q ∈ im.initial_packets.val, q.kind = .Feedback →
    ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, g.flow = q.flow →
      validate.senders.generic_feedback g.kind = ok true

namespace FalconRows

open FalconEnds

theorem off (send : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ h, g.kind ≠ .Falcon h)
    (recv : ∀ s ∈ im.host_states.val, (receiversOf s).falcon = [])
    (wire : ∀ q ∈ im.initial_packets.val, SwitchArm.falconPacket q.kind = false) : FalconRows im where
  pairs s ms _ g at' h tag := (send s ms g (List.mem_of_getElem? at') h tag).elim
  counts := by
    have none' : flows im = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro f mem
      obtain ⟨s, ms, g, mg, _, h, tag⟩ := flow_mem.mp mem
      exact send s ms g mg h tag
    have empty : rows im = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro r mem
      obtain ⟨⟨s, i⟩, in', mr⟩ := List.mem_flatMap.mp mem
      have at' : im.host_states.val[i]? = some s := List.mem_zipIdx_iff_getElem?.mp in'
      simp [recv s (List.mem_of_getElem? at')] at mr
    exact ⟨0#usize, 0#usize, 0#usize, by rw [none']; rfl, by rw [empty]; rfl, by simp [validate.falcon.paired]⟩
  packets q mq fal := by rw [wire q mq] at fal; cases fal
  feedback _ _ _ s ms g mg _ := by
    cases k : g.kind <;> simp [validate.senders.generic_feedback]
    exact send s ms g mg _ k

theorem checked (rows : FalconRows im) : Counts im where
  size := by
    obtain ⟨n, send, recv, flows, size, check⟩ := rows.counts
    by_cases eq : send = n
    · have other : recv = n := by simpa [validate.falcon.paired, eq] using check
      rw [← size, other, flows]
    · simp [validate.falcon.paired, eq] at check
  pair id mem := by
    obtain ⟨s, ms, g, mg, rfl, h, tag⟩ := flow_mem.mp mem
    obtain ⟨i, at'⟩ := List.getElem?_of_mem mg
    obtain ⟨f, tx, rx, found, _, read, _⟩ := rows.pairs s ms i g at' h tag
    exact ⟨f, rx, found, read⟩

theorem turns (rows : FalconRows im) :
    ∀ s ∈ im.host_states.val, ∀ (i : Nat) g, s.generators.val[i]? = some g → ∀ h, g.kind = .Falcon h →
      FalconTurn im.stop_time_ns (FalconProof.endsOf s.swift_receivers) g h (gated (stageAt s.stages.val i)) := by
  intro s ms i g at' h tag
  obtain ⟨_, tx, rx, _, found, _, good⟩ := rows.pairs s ms i g at' h tag
  obtain ⟨_, _, begin', _⟩ := good.start
  exact FalconTurn.of_checks found begin' fun started => (good.later started).1

theorem senders (rows : FalconRows im) (lone : Lone im) : FalconSenders im := by
  intro q mem fal
  obtain ⟨f, _, rx, flow, _, found, _⟩ := rows.packets q mem fal
  obtain ⟨_, s, _, slot, at'⟩ := read found
  rw [← (Wiring.flow_known flow).2]
  exact flow_mem.mp (rows.checked.returned lone slot (OnSpec.Falcon.receiver_mem at')).1

theorem pacing (rows : FalconRows im) (lone : Lone im) : OnSpec.Falcon.Pacing im :=
  fun d md kind => rows.senders lone d md (by rw [kind]; rfl)

theorem ack_packet (rows : FalconRows im) (lone : Lone im)
    {t : image.HostState} (mt : t ∈ im.host_states.val) {id : event.FlowId} {r : falcon.FalconReceiver}
    (row : (id, r) ∈ (receiversOf t).falcon) :
    ∃ q ∈ im.initial_packets.val, q.id = r.ack_timer_payload ∧ q.kind = .FalconAckTimer ∧ q.flow = id := by
  obtain ⟨i, slot⟩ := List.getElem?_of_mem mt
  obtain ⟨mem, f, _, look, read, _⟩ := rows.checked.returned lone slot row
  obtain ⟨s, ms, g, mg, rfl, h, tag⟩ := flow_mem.mp mem
  obtain ⟨j, at'⟩ := List.getElem?_of_mem mg
  obtain ⟨_, tx, rx, flow, _, found, good⟩ := rows.pairs s ms j g at' h tag
  cases Option.some.inj (look.symm.trans flow)
  cases Option.some.inj (read.symm.trans found)
  obtain ⟨q, mq, id, valid⟩ := good.token
  exact ⟨q, mq, id, (ack valid).1, (ack valid).2.trans (Wiring.flow_known look).2⟩

theorem acked (rows : FalconRows im) (lone : Lone im) : Acked im := by
  rintro t mt ⟨id, r⟩ row
  obtain ⟨q, mq, key, kind, _⟩ := rows.ack_packet lone mt row
  exact ⟨q, mq, key, kind⟩

end FalconRows

end DispatchProof.Accept
