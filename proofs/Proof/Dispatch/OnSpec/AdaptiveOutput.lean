import Proof.Dispatch.OnSpec.AdaptiveAir
import Proof.Dispatch.OnSpec.DepthRaw
import Proof.Dispatch.OnSpec.PortRoute

/-! # The handler reads the chosen port just before queue admission -/

namespace DispatchProof.OnSpec.Adaptive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly AdaptiveArm
open scoped HostArm

variable {H M A Y : Type} {r : Setting H M A Y} {x w y : Rust} {s : MachineState Rows} {a : Raw} {mark : Bool}
    {n : image.NodeDescriptor} {plan : spray.SprayImage} {e : StoreSpec.Entry image.PacketDescriptor}
    {input : RoleState Rows .switch} {blank out : Children}

theorem Incoming.output (h : Incoming r x s n a mark e) (net : Network r plan)
    (point : Point r.net plan n) (eligible : Eligible e.descriptor)
    (lookup : Into.emptied (beforeEvent r.x₀ r.log a) = Into.emptied x)
    (state : input = s.localState ⟨n.id.val, .switch, n.state_slot.val⟩)
    (charges : BalancedPorts input)
    (choose : scalar.adaptive.TransitionState.adaptive_choice x n a.payload = ok (.Ok (), w))
    (run : scalar.switch.TransitionState.switch_remote_arrival false true r.TRIM w n a blank = ok (.Ok (), y, out)) :
    DecisionAt x w e.descriptor (input.privateState.rest.queues.length ≠ 1 →
      AtOutput r.net x w n plan e.descriptor input (r.values.slot a)) := by
  have still : HostArm.Still r.net x := h.during.still
  have inspection := AdaptiveArm.inspect (entry := e) point still.image h.real.whole still.choosing still.sprays h.real.store
    (by rw [h.named]; exact h.stored) (by rw [h.named]; exact choose)
  have free := SwitchReady.Uncontrolled.of_image (x := x) net.switching.uncontrolled net.on still
  rcases inspection with ⟨control, rfl⟩ | ⟨routed, inspection⟩
  · rcases free.arrival h.real.whole h.real.store h.stored run with ⟨header, kind, _⟩ | ⟨pfc, credit, _⟩
    · exact .inl ⟨header, kind, rfl⟩
    cases k : e.descriptor.kind <;> simp [image.PacketKind.is_control_frame, k] at control
    · exact (pfc _ k).elim
    · exact (credit _ k).elim
  refine .inr ⟨routed, fun many => ?_⟩
  obtain ⟨sprayer, eq⟩ := Inspection.frame inspection
  have current : w.image = r.net := by rw [eq]; exact still.image
  have whole : w.local_node = none := by rw [eq]; exact h.real.whole
  have store : StoreProof.StoreInv StoreProof.payloadOf w.packets := by rw [eq]; exact h.real.store
  have stored : packets w a.payload.val = some e := by rw [eq]; exact h.stored
  have off : SwitchReady.Uncontrolled w := by
    rw [eq]; exact free
  obtain ⟨notice, token⟩ := h.lane net point
  obtain ⟨travels, slot, j, picked⟩ := selected whole off store stored routed notice token run
  have member : descriptor n ∈ r.image.nodes := by
    rw [← net.switching.nodes]; exact List.mem_map_of_mem point.member
  have mem : (⟨n.id.val, .switch, n.state_slot.val⟩ : NodeDescriptor) ∈ r.image.nodes := by
    simpa only [descriptor, point.switch, role] using member
  obtain ⟨sw, at', qs, _⟩ := switch_at h.sync mem
  rw [← state] at qs
  have mult : sw.queues.val.length ≠ 1 := by simpa only [qs, List.length_map] using many
  obtain ⟨d, target, read, link, lands⟩ := egress whole (n := n) (s := sw) (by rw [eq]; exact at') mult picked
  obtain ⟨other, found, rfl⟩ := HostArm.packet_read store read
  obtain rfl := Option.some.inj (found.symm.trans stored)
  have active := point.sprays net.prepared.joining net.ids net.uses current (eligible.service travels) link
  obtain ⟨path, old, seen⟩ := h.path net point travels active
  obtain ⟨l, is, edge⟩ := read_link point net.prepared.joining net.ids current link
  obtain ⟨q, there, leaves⟩ := lands l is
  have source : r.values.slot a = j.val := by
    change portRead r.SPRAY r.net (beforeEvent r.x₀ r.log a) a = _
    rw [net.sprayed]
    have idle : Into.held x = [] := h.sync.valid.1
    have got := portRead_arrival (spray := true) net.machine.ids net.switching.nodes member h.owner idle h.remote
      (by exact choose) picked
    unfold portRead at got ⊢
    rw [lookup]; exact got
  rw [source]
  refine ⟨SwitchArm.erase q, l, by rw [qs, List.getElem?_map, there]; rfl, leaves, ?_⟩
  exact delivered point net.woven still.image still.choosing h.real.store
    (show SavedCopies r.image x s from h.sync.valid.2.2.2.2.2.2.2.2.1.2)
    ((balance_iff h.sync mem).mp (state ▸ charges)) active old seen inspection edge

end DispatchProof.OnSpec.Adaptive
