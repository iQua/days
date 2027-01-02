import Proof.Dispatch.OnSpec.PfcFixed
import Proof.Dispatch.OnSpec.PfcDataAt

/-! # Apply the two arrival rules to a completed scalar call -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady SwitchArrive
open AdaptiveProof AdaptiveArm
open AdaptivePfcSpec (Site Input Output State)
open RailSpec (Node)
open scoped HostArm

variable {H M A Y : Type} {r : Setting H M A Y} {plan : spray.SprayImage}
    {node : image.NodeDescriptor} {x y : Rust} {before : MachineState Rows} {a : Raw}
    {s : View} {seq : U64} {res : TransitionResult Rows .switch} {j : Nat}
    {q : image.SwitchQueueState} {n : Node} {ps : List PortRow}
    {v : Visit H M Rust} {b : Landing Kept} {old : Children}
    {id slot : Nat} {rows : List Recorded} {req : Option scalar.SupersededTimer}
    {arm : model.TransitionHandler}

theorem VisitAt.inbound (h : VisitAt r plan x before node v.parent s res)
    (cursor : seq.val = s.privateState.cursor) (remote : v.parent.kind = .RemoteArrival)
    (lookup : Into.emptied (beforeEvent r.x₀ r.log v.parent) = Into.emptied x)
    (run : r.d.ops.dispatch_into x node .SwitchRemoteArrival v.parent old =
      ok (.Ok (), v.shown, v.children))
    (at' : s.privateState.rest.queues[j]? = some q)
    (select : j = if s.privateState.rest.queues.length = 1 then 0 else receiver r v.parent s)
    (call : Received r s v.parent seq res j b)
    (others : ∀ ps, s.privateState.layout = some ps → Neighbours s res.nextState ps j) :
    Step r plan x v.shown node v.parent s seq res j := by
  obtain ⟨swift, ops⟩ := h.net.ops
  obtain ⟨w, blank, choose, land, kept⟩ := split_call h.point.switch ops run
  have during : r.During x before := h.sync.valid.2.2.2.2.2.2.2.2.2
  obtain ⟨⟨time, d⟩, e, copy, stored, desc⟩ :=
    content_stored during h.pending (.inl (congrArg EventProof.kind remote))
  change e.descriptor = d at desc
  subst d
  have known : Given r.net ((factsOf e.descriptor).original r.net) ∨
      r.fits ((factsOf e.descriptor).original r.net) :=
    (during.fits _ _ (SwitchArm.identity_of stored)).imp_left And.right
  rw [h.net.fits] at known
  have valid := eligible h.net.woven h.net.checked.present h.net.checked.policy h.net.original known
  have incoming : Incoming r x before node v.parent (r.c.marks v.parent) e :=
    ⟨h.sync, h.pending, remote, h.owner, stored⟩
  have state : s = before.localState ⟨node.id.val, .switch, node.state_slot.val⟩ := by
    rw [h.owner]; exact h.state
  rcases incoming.output h.net h.point valid lookup state h.counts choose land with
    ⟨header, frame, rfl⟩ | ⟨routed, output⟩
  · exact h.command cursor remote at' call (header := header) (by rw [copy, headerOf, frame]) others kept
  have data : headerOf (r.values.content v.parent.payload.val v.parent.target.val) = none := by
    rw [copy, headerOf]
    cases kind : e.descriptor.kind <;> first | rfl | simp [image.PacketKind.is_control_frame, kind] at routed
  apply h.data cursor remote stored copy routed data choose kept _ call others
  rw [select]
  split
  · rename_i one
    exact direct_at h.net h.routes h.point incoming state h.wired one choose routed
  · rename_i many
    rw [receiver, landingIndex, data]
    exact output many

end DispatchProof.OnSpec.Adaptive.Pause
