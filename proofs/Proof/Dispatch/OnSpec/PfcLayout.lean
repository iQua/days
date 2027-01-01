import Proof.Dispatch.OnSpec.PfcInbound

/-! # Reading the installed gate on either layout -/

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
    {mark : Bool}

theorem at_queue {p : PortRow} (ports : LocalPorts r a.key.time_ns.val s ps)
    (hit : ps[j]? = some p) : ∃ q, s.privateState.rest.queues[j]? = some q := by
  have inside := (List.getElem?_eq_some_iff.mp hit).1
  rw [← ports.lengths] at inside
  exact ⟨_, List.getElem?_eq_getElem inside⟩

theorem VisitAt.gate (h : VisitAt r plan x before node a s res)
    (cursor : seq.val = s.privateState.cursor)
    (aligned : Aligned res.nextState) (net : res.nextState.privateState.rest.net = r.net)
    (call : Lands r.image (landingsAt (HostArm.pathsOf r.values.chosen) r.values.content
      r.values.carried r.values.slot) arm (⟨id, .switch, slot⟩ : NodeDescriptor) a mark s seq rows req res) :
    a.kind = .RemoteArrival ∧
    ∃ j q b, s.privateState.rest.queues[j]? = some q ∧
      j = (if s.privateState.rest.queues.length = 1 then 0 else receiver r a s) ∧
      Received r s a seq res j b ∧
      ∀ ps, s.privateState.layout = some ps → Neighbours s res.nextState ps j := by
  have same := net.trans h.netHere.symm
  cases layout : s.privateState.layout with
  | none =>
    have one := h.one layout
    obtain ⟨q, sole⟩ := one.port.single
    obtain ⟨priv, ids, busy, marks, l, call⟩ := call
    have does := call.does
    change landingsAt _ _ _ _ .switch s a seq = some l at does
    rw [landingsAt_one _ _ _ _ _ _ layout] at does
    obtain ⟨b, gate⟩ := received_one (r := r) (h := arm) (id := id) (slot := slot)
      (m := mark) (rows := rows) (req := req) one cursor same
      ⟨priv, ids, busy, marks, l, {call with does}⟩
    exact ⟨call.remote, 0, q, b, by rw [sole]; rfl, by simp [sole], gate,
      fun _ eq => by cases eq⟩
  | some ps =>
    have ports := h.many layout
    obtain ⟨remote, hit, neighbours⟩ := receives ports aligned call
    obtain ⟨b, gate⟩ := received_many ports h.pairs cursor same call hit
    obtain ⟨p, _, found, _⟩ := hit
    obtain ⟨q, at'⟩ := at_queue ports found
    exact ⟨remote, _, q, b, at', by rw [ite_eq_right ports.many], gate,
      fun _ eq => by cases eq; exact neighbours⟩

end DispatchProof.OnSpec.Adaptive.Pause
