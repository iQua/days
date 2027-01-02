import Proof.Dispatch.SwitchTook

/-! # Launching a packet from a switch without telemetry

The switch keeps one reply table. A SACK reply takes its blocks
from that table regardless of the number of the outgoing port. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open HostArm (linkOf)
open HostArm.SackTable (carries)
open scoped HostArm

variable {bits : SentBits} {trim : Bool} {x w v y : Rust} {node : image.NodeDescriptor}
    {packet : image.PacketDescriptor} {parent : Raw} {port : scalar.switch.SwitchPort}
    {target : core.result.Result event.NodeId scalar.ExecutionError}
    {bag : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)} {suffix : scalar.pfc.egress.Suffix}
    {before out : alloc.vec.Vec event.Event}

structure Forwarded (bits : SentBits) (trim : Bool) (x w : Rust) (node : image.NodeDescriptor)
    (t : event.NodeId) (packet : image.PacketDescriptor) : Prop where
  fields : ∃ hs ss, w = { x with hosts := hs, switch_states := ss } ∧ HostArm.tabled hs = HostArm.tabled x.hosts
  hosts : HostArm.hosts bits w = HostArm.hosts bits x
  single : Routing.Inventory w.image w.switch_states.val
  switches : (hostStorage bits).rows w .switch = (hostStorage bits).rows x .switch
  records : ∀ m p, HostArm.held w m p = HostArm.held x m p ∨ p = packet.id.val ∧
    (HostArm.At m .switch node.state_slot.val ∨
      ∃ n ∈ x.image.nodes.val, n.id = t ∧ HostArm.At m (descriptor n).kind (descriptor n).stateSlot)
  sacked : trim = true → carries packet.kind = true →
    ∃ n ∈ x.image.nodes.val, n.id = t ∧ ∃ r,
      (HostArm.held x (descriptor node) packet.id.val).read (HostArm.SackTable.bitmap packet.kind) = some r ∧
      (HostArm.held w (descriptor n) packet.id.val).read (HostArm.SackTable.tagged r) = some r

theorem forwarded_at {t : event.NodeId}
    (whole : x.local_node = none) (single : Routing.Inventory x.image x.switch_states.val)
    (switch : node.kind = .Switch)
    (away : HostArm.Absent bits x (descriptor node) packet.id.val)
    (absent : ∀ n ∈ x.image.nodes.val, n.id = t → HostArm.Absent bits x (descriptor n) packet.id.val)
    (pass : Forwards trim x w node (.Ok t) packet) :
    Forwarded bits trim x w node t packet := by
  by_cases sends : trim = true ∧ carries packet.kind = true
  swap
  · have stay : w = x := by
      unfold Forwards HostArm.SackTable.Pass at pass
      split at pass
      · split at pass
        · exact absurd ⟨by assumption, by assumption⟩ sends
        · exact pass
      · exact pass
    subst w
    exact ⟨⟨_, _, rfl, rfl⟩, rfl, single, rfl, fun _ _ => .inl rfl, fun a b => absurd ⟨a, b⟩ sends⟩
  obtain ⟨rfl, carry⟩ := sends
  simp only [Forwards, HostArm.SackTable.Pass, carry, ite_true] at pass
  obtain ⟨n, mem, aim, z, r, src, dst⟩ := HostArm.SackTable.forwarded whole single away absent pass
  obtain ⟨_, _, rfl, form⟩ := src.fields
  obtain ⟨_, _, rfl, form'⟩ := dst.fields
  refine ⟨⟨_, _, rfl, form'.trans form⟩, dst.rows.trans src.rows, dst.single, dst.switches.trans src.switches,
    ?_, fun _ _ => ⟨n, mem, aim, r, src.was, dst.now⟩⟩
  intro m p
  rcases dst.others m p with same | ⟨eq, loc⟩
  · rcases src.others m p with old | ⟨eq, kind, slot⟩
    · exact .inl (same.trans old)
    · exact .inr ⟨eq, .inl ⟨kind.trans (by simp only [descriptor, switch]; rfl), slot⟩⟩
  · exact .inr ⟨eq, .inr ⟨n, mem, aim, loc⟩⟩

theorem port_launch {plan : Option scalar.PfcFramePlan} {s : image.SwitchState} {q : image.SwitchQueueState}
    (whole : x.local_node = none) (single : Routing.Inventory x.image x.switch_states.val)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (read : x.switch_states.val[port.state_slot.val]? = some s) (found : s.queues.val[port.queue_slot.val]? = some q)
    (switch : node.kind = .Switch)
    (away : HostArm.Absent bits x (descriptor node) packet.id.val)
    (absent : ∀ t, target = .Ok t → ∀ link, linkOf x.image port.egress_link = some link → link.source = node.id →
      ∀ n ∈ x.image.nodes.val, n.id = t → HostArm.Absent bits x (descriptor n) packet.id.val)
    (pass : Forwards trim x w node target packet)
    (run : scalar.switch.TransitionState.launch false w node parent port packet target none = ok (.Ok suffix, v, bag))
    (send : scalar.switch.TransitionState.publish_switch_children v port.state_slot parent plan suffix before =
      ok (.Ok (), y, out)) :
    ∃ t link arrival departure, target = .Ok t ∧ linkOf x.image port.egress_link = some link ∧ link.source = node.id ∧
      link.arrival_time_ns parent.key.time_ns packet.size_bytes = ok (.Ok arrival) ∧
      U64.checked_sub arrival link.propagation_ns = some departure ∧
      suffix = .Service packet.id departure arrival target ∧ Forwarded bits trim x v node t packet := by
  obtain ⟨⟨link, arrival, departure, linked, source, arrives, departs, rfl⟩, went⟩ :=
    launched_int (q := q) (fun _ => ⟨s, by contradiction, found⟩) run
  rcases went with ⟨sameState, _⟩ | ⟨_, _, no, _⟩
  swap
  · contradiction
  subst v
  rw [forwards_image pass] at linked
  obtain ⟨t, rfl⟩ : ∃ t, target = .Ok t := by
    cases target with
    | Ok t => exact ⟨_, rfl⟩
    | Err e =>
      have stay : w = x := by
        unfold Forwards HostArm.SackTable.Pass at pass
        split at pass
        · split at pass
          · simp only [scalar.sack.TransitionState.forward_sack, whole, core.option.Option.is_none,
              Option.isNone_none, ite_true] at pass
            exact ((Prod.mk.inj (same pass)).2).symm
          · exact pass
        · exact pass
      subst w
      obtain ⟨_, _, _, _, _, _, emit, _⟩ := published read store send
      exact targeted emit
  exact ⟨t, link, arrival, departure, rfl, linked, source, arrives, departs, rfl,
    forwarded_at whole single switch away (absent t rfl link linked source) pass⟩

end DispatchProof.SwitchReady
