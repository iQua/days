import Proof.Dispatch.OnSpec.PfcLayout
import Proof.Dispatch.OnSpec.PfcWake

/-! # The actual service selector and the slot finishing service -/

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

theorem VisitAt.finishes (h : VisitAt r plan x before node a s res)
    (cursor : seq.val = s.privateState.cursor)
    (call : Completes r.image (ports HostArm.finishing) arm (⟨id, .switch, slot⟩ : NodeDescriptor)
      a mark s seq rows req res) (kept : memories y = memories x) :
    ∃ j, Step r plan x y node a s seq res j := by
  cases layout : s.privateState.layout with
  | none =>
    obtain ⟨q, sole⟩ := (h.one layout).port.single
    obtain ⟨token, raise, finished⟩ := finished_one (r := r) layout call
    obtain ⟨_, _, _, _, _, _, _, done, _⟩ := call
    exact ⟨0, h.complete cursor done (q := q) (by rw [sole]; rfl) finished
      (fun _ eq => by cases layout.symm.trans eq) kept⟩
  | some ps =>
    have ports := h.many layout
    obtain ⟨token, raise, finished⟩ := finished_many ports call
    obtain ⟨done, ⟨p, _, found, _⟩, neighbours⟩ := completes_at ports call
    obtain ⟨q, at'⟩ := at_queue ports found
    exact ⟨_, h.complete cursor done at' finished
      (fun _ eq => by cases layout.symm.trans eq; exact neighbours) kept⟩

theorem VisitAt.starts {blank out : Children}
    (h : VisitAt r plan x before node a s res)
    (cursor : seq.val = s.privateState.cursor)
    (quiet : r.HPCC = false) (aligned : Aligned res.nextState)
    (lookup : Into.emptied (beforeEvent r.x₀ r.log a) = Into.emptied x)
    (run : SwitchReady.step false true r.TRIM x node a blank = ok (.Ok (), y, out))
    (call : Serves r.image r.port arm (⟨id, .switch, slot⟩ : NodeDescriptor) a mark s seq rows req res)
    (kept : memories y = memories x) :
    Step r plan x y node a s seq res (r.values.slot a) := by
  have ready := serves_ready call
  have member : descriptor node ∈ r.image.nodes := by
    simp only [descriptor, h.owner, h.point.switch, role]; exact h.member
  obtain ⟨zero, q, facts, answer⟩ :=
    ready_port h.setup (siteAddress _ _ _ _) quiet h.net.machine.ids h.sync member
      h.point.switch h.owner h.state h.pending ready lookup h.counts h.single h.sound run
  refine h.wake cursor ready quiet facts answer ?_ ?_ kept
  · cases layout : s.privateState.layout with
    | none =>
      rw [zero layout]
      exact woke_one (h.one layout).port.single layout call
    | some ps => exact woke_many (h.many layout) h.pairs aligned call
  · intro ps layout
    exact (ready_at (h.many layout) aligned call).2.2

end DispatchProof.OnSpec.Adaptive.Pause
