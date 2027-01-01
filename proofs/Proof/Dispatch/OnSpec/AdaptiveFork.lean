import Proof.Dispatch.OnSpec.AdaptiveEnds
import Proof.Dispatch.OnSpec.SpraySwitch

/-! # Recovering the position and endpoints of a rank write

The compared packet has an output port because the samples occupy
different ports. Its pre-admission decode identifies the tier. -/

namespace DispatchProof.OnSpec.Adaptive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly AdaptiveArm
open AdaptiveProof (Ends Pending Refined)

variable {H M A Y : Type} {r : Setting H M A Y} {plan : spray.SprayImage}
    {frames : List (Frame Rows)} {i : Nat} {v : Visit H M Rust}
    {n : image.NodeDescriptor} {x w : Rust} {s : MachineState Rows}
    {e : StoreSpec.Entry image.PacketDescriptor} {rank value : U32}

structure Fork (r : Setting H M A Y) (plan : spray.SprayImage) (v : Visit H M Rust)
    (ends : Ends) (slot rank port value : U32) : Prop where
  endpoints : EndsFor r plan v.parent.payload ends
  position : BranchAt plan.fabric ends slot rank (hop r v)
  width : 0 < plan.fabric.param_b.val
  refines : Pending plan.fabric ends slot rank (hop r v) →
    Refined plan.fabric (endsOf r.net) ends slot rank port value (hop r v)

theorem Incoming.many (h : Incoming r x s n v.parent (r.c.marks v.parent) e)
    (net : Network r plan) (point : Point r.net plan n)
    (change : Compared plan x w n v.parent.payload rank value) :
    (s.localState ⟨n.id.val, .switch, n.state_slot.val⟩).privateState.rest.queues.length ≠ 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, step⟩ := change
  have mem : descriptor n ∈ r.image.nodes := by
    rw [← net.switching.nodes]; exact List.mem_map_of_mem point.member
  have mem : (⟨n.id.val, .switch, n.state_slot.val⟩ : NodeDescriptor) ∈ r.image.nodes := by
    simpa only [descriptor, point.switch, role] using mem
  obtain ⟨sw, row, queues, _⟩ := switch_at h.sync mem
  rw [queues, List.length_map]
  have still : HostArm.Still r.net x := h.during.still
  have joined : Completion.Joined x.image plan.fabric := still.image ▸ net.woven.joined
  exact step.many_ports joined point.shape (s := sw) (by
    change x.switch_states.val[(UScalar.cast .Usize n.state_slot).val]? = some sw
    rw [SprayProof.u32_to_usize_val]; exact row)

theorem Logged.written (calls : Logged r plan frames) (net : Network r plan)
    (row : r.log[i]? = some v) (start : StartsAt r.d r.x₀ r.log i x)
    (target : Targeted r v n)
    {f : spray.SprayFlowState} {rt : scalar.SprayRuntime} {st next : adaptive.AdaptiveState}
    {leaf left right port : U32} (stored : packets x v.parent.payload.val = some e)
    (id : e.descriptor.id = v.parent.payload) (flow : Start.entryOf plan e.descriptor.flow = some f)
    (found : plan.fabric.host_switch.val[(toSlot f (HostArm.forward e.descriptor.kind)).val]? = some leaf)
    (routed : e.descriptor.kind.is_control_frame = ok false)
    (step : Write (arrival x n plan rt st e.descriptor f leaf) w left right port next rank value) :
    Fork r plan v (pair plan f e.descriptor leaf) n.state_slot rank port value := by
  have change : Compared plan x w n v.parent.payload rank value :=
    ⟨e, f, rt, st, leaf, left, right, port, next, stored, id, flow, found, routed, step⟩
  obtain ⟨point, s, b, y, input, res, incoming, _, eq, _, _, ports⟩ := calls i v x n row start target
  cases stored.symm.trans incoming.stored
  rcases ports with ⟨_, kind, _⟩ | ⟨_, ports⟩
  · simp [kind, image.PacketKind.is_control_frame] at routed
  obtain ⟨_, _, _, _, g, runtime, initial, dest, old, new, u, z, k, out, entry, _, delivery⟩ :=
    ports (eq ▸ incoming.many net point change)
  cases entry.symm.trans flow
  have last : plan.fabric.host_switch.val[(toSlot f (HostArm.forward e.descriptor.kind)).val]? = some dest :=
    delivery.path.attached.2
  cases last.symm.trans found
  have here : x.spray = some rt := step.runtime
  have was : x.spray = some runtime := delivery.atEntry
  cases was.symm.trans here
  have prior : choiceAt rt e.descriptor.id = some rank := by
    have named : StoreProof.storeMap choiceOf rt.packets e.descriptor.id.val =
      some ⟨e.descriptor.id, rank⟩ := step.ranks.2
    rw [choiceAt, named]
  cases prior.symm.trans delivery.rank
  have attached : Ends.attached (pair plan f e.descriptor leaf) plan.fabric := delivery.path.attached
  obtain ⟨seen, index⟩ := incoming.position net point delivery.old
  refine ⟨⟨e.descriptor, f, leaf, known_of incoming.during incoming.stored,
    entry, last, rfl⟩, ?_, point.shape.width, ?_⟩
  · rw [index]
    exact point.branchAt net.woven.joined attached delivery.path.before seen step.many
  · intro pending
    obtain ⟨newRank, refined⟩ := AdaptiveProof.refine_refines (wiring point.shape net.woven.joined.wired)
      attached pending step.many step.picked.1
    have run : adaptive.refine plan.fabric n.state_slot leaf rank port = ok value := step.refined
    cases Completion.same (run.symm.trans refined.ran)
    refine ⟨refined.ran, refined.monotone, ?_, refined.next⟩
    obtain ⟨a, b, l, one, two, up, ends, link, earlier⟩ := refined.links
    exact ⟨a, b, l, one, two, up, physical ends, link, earlier⟩

theorem Logged.fork (calls : Logged r plan frames) (net : Network r plan)
    (row : r.log[i]? = some v) (start : StartsAt r.d r.x₀ r.log i x)
    (target : Targeted r v n) (change : Compared plan x w n v.parent.payload rank value) :
    ∃ ends port, Fork r plan v ends n.state_slot rank port value := by
  obtain ⟨e, f, rt, st, leaf, left, right, port, next, stored, id, flow, found, routed, step⟩ := change
  exact ⟨_, port, calls.written net row start target stored id flow found routed step⟩

end DispatchProof.OnSpec.Adaptive
