import Proof.Dispatch.OnSpec.PfcActions
import Proof.Dispatch.OnSpec.SprayLog

/-! # Every switch arm, for either scalar dispatcher -/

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
    {mark swift : Bool} {f : Frame Rows} {hand : model.TransitionHandler}

theorem VisitAt.dispatch (h : VisitAt r plan x before node v.parent s res)
    (visit : SprayCall swift r.d r.net plan x v node hand f)
    (quiet : r.HPCC = false)
    (lookup : Into.emptied (beforeEvent r.x₀ r.log v.parent) = Into.emptied x)
    (aligned : Aligned res.nextState) (net : res.nextState.privateState.rest.net = r.net)
    (cursor : seq.val = s.privateState.cursor)
    (call : AtPorts r arm ⟨id, .switch, slot⟩ v.parent mark s seq rows req res) :
    ∃ j, Step r plan x v.shown node v.parent s seq res j := by
  obtain ⟨old, ran⟩ := visit.ran
  obtain ⟨w, first, _, kept, _⟩ := visit.steps
  have branch := (dispatch_target visit.target).2.2.2
  simp only [descriptor, h.point.switch, role] at branch
  rcases call with serve | finish | arrive
  · have ready := serves_ready serve
    have which : hand = .SwitchTxReady := handler_injective (by rw [branch, ready]; rfl)
    subst hand
    cases first.same (by nofun)
    obtain ⟨sw, ops⟩ := h.net.ops
    have route : ∃ blank : Children, blank.val = [] ∧
        SwitchReady.step false true r.TRIM x node v.parent blank = ok (.Ok (), v.shown, v.children) := by
      cases sw with
      | false => exact Into.switch_ready (Into.enters ops) ran
      | true => exact Into.commonly (Into.enters_swift ops) Into.switch_ready (.switch h.point.switch) ran
    obtain ⟨_, _, actual⟩ := route
    exact ⟨_, h.starts cursor quiet aligned lookup actual serve kept⟩
  · have done : v.parent.kind = .TxComplete := by
      obtain ⟨_, _, _, _, _, _, _, kind, _⟩ := finish
      exact kind
    have which : hand = .SwitchTxComplete := handler_injective (by rw [branch, done]; rfl)
    subst hand
    cases first.same (by nofun)
    exact h.finishes cursor finish kept
  · obtain ⟨remote, j, q, b, at', select, gate, others⟩ := h.gate cursor aligned net arrive
    have which : hand = .SwitchRemoteArrival := handler_injective (by rw [branch, remote]; rfl)
    subst hand
    exact ⟨j, h.inbound cursor remote lookup ran at' select gate others⟩

end DispatchProof.OnSpec.Adaptive.Pause
