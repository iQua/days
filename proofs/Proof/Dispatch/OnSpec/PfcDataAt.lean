import Proof.Dispatch.OnSpec.PfcVisit

/-! # A routing decision and its gate on the same physical port -/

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
    {b : Landing Kept}

variable (h : VisitAt r plan x before node a s res)
include h

theorem VisitAt.data {w : Rust} {e : StoreSpec.Entry image.PacketDescriptor} {time : Option Nat}
    (cursor : seq.val = s.privateState.cursor) (remote : a.kind = .RemoteArrival)
    (stored : packets x a.payload.val = some e)
    (copy : r.values.content a.payload.val a.target.val = some (time, e.descriptor))
    (routed : e.descriptor.kind.is_control_frame = ok false)
    (data : headerOf (r.values.content a.payload.val a.target.val) = none)
    (choose : scalar.adaptive.TransitionState.adaptive_choice x node a.payload = ok (.Ok (), w))
    (kept : memories y = memories w)
    (output : AtOutput r.net x w node plan e.descriptor s j)
    (call : Received r s a seq res j b)
    (others : ∀ ps, s.privateState.layout = some ps → Neighbours s res.nextState ps j) :
    Step r plan x y node a s seq res j := by
  obtain ⟨q, l, at', link, f, rt, engine, leaf, old, value, u, z, k, n, entry, uses, delivery⟩ := output
  let pick := arrival x node plan rt engine e.descriptor f leaf
  let site := siteOf r plan a.target.val node.state_slot.val
  have facts := h.facts at'
  have port : site.ports[j]? = some n := by
    rw [← Passage.named_port delivery.path h.point.shape h.net.woven.joined]
    exact h.wired.named at' link
  have read := reads (slot := node.state_slot) (engine := engine)
    (via := HostArm.pathsOf r.values.chosen) h.distinct port at'
  have incoming : Incoming r x before node a (r.c.marks a) e := ⟨h.sync, h.pending, remote, h.owner, stored⟩
  obtain ⟨flow, prev, src, ingress, source⟩ := ingress_at (j := j) (pick := pick)
    h.net h.point incoming h.member h.state routed delivery link
  obtain ⟨was, result, now, route⟩ := route_at (a := pick) h.net h.point h.sync h.member h.state
    (SprayProof.u32_to_usize_val _) delivery.atEntry delivery.row delivery.rule kept
  obtain ⟨next, act, wake, sent, step, post, away, memory, decisions, keep, marked, emitted⟩ :=
    received_data (r.c.marks a) call facts read cursor rfl ingress data copy
      (scan h.distinct (h.wired.length _ _)) port route rfl source
  rw [h.netHere] at emitted
  have choice : Routed r plan x y node a q e.descriptor (target pick) n :=
    ⟨w, f, rt, engine, leaf, old, value, u, z, k, l, choose, kept, entry, uses, link, rfl, delivery⟩
  exact ⟨engine, result, q, _, _, next, was, now, at', port, read, cursor,
    .data remote copy routed choice ingress source call keep marked emitted,
    step, post, memory, decisions, away, others,
    h.shared port step post away others⟩

end DispatchProof.OnSpec.Adaptive.Pause
