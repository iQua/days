import Proof.Dispatch.OnSpec.PfcVisit

/-! # Finishing a transmission and receiving a control frame

Neither call changes the routing state. The address of the control
port is determined by the header, even with many queues. -/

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

theorem VisitAt.complete {token raise}
    (cursor : seq.val = s.privateState.cursor) (done : a.kind = .TxComplete)
    (at' : s.privateState.rest.queues[j]? = some q)
    (call : Finished (localAt s j) (localAt res.nextState j) a seq res.children token raise)
    (others : ∀ ps, s.privateState.layout = some ps → Neighbours s res.nextState ps j)
    (kept : memories y = memories x) :
    Step r plan x y node a s seq res j := by
  let site := siteOf r plan a.target.val node.state_slot.val
  obtain ⟨engine, was, _⟩ := engine_present h.net h.point h.sync
  obtain ⟨n, port⟩ := h.located at'
  have facts := h.facts at'
  have read := reads (slot := node.state_slot) (engine := engine)
    (via := HostArm.pathsOf r.values.chosen) h.distinct port at'
  obtain ⟨next, step, post, away, memory, decisions⟩ :=
    completed_step (model plan.fabric) r.net.seed.val (policies site s) site (r.c.marks a) call
      read cursor facts.one (identified facts.port facts.length) facts.credit
  exact ⟨engine, engine, q, _, _, next, was, by rw [engineAt, kept]; exact was,
    at', port, read, cursor, .complete done call, step, post, memory, decisions, away, others,
    h.shared port step post away others⟩

theorem VisitAt.command {header : image.PfcHeader}
    (cursor : seq.val = s.privateState.cursor) (remote : a.kind = .RemoteArrival)
    (at' : s.privateState.rest.queues[j]? = some q)
    (call : Received r s a seq res j b)
    (control : headerOf (r.values.content a.payload.val a.target.val) = some header)
    (others : ∀ ps, s.privateState.layout = some ps → Neighbours s res.nextState ps j)
    (kept : memories y = memories x) :
    Step r plan x y node a s seq res j := by
  let site := siteOf r plan a.target.val node.state_slot.val
  obtain ⟨engine, was, _⟩ := engine_present h.net h.point h.sync
  obtain ⟨n, port⟩ := h.located at'
  have facts := h.facts at'
  have read := reads (slot := node.state_slot) (engine := engine)
    (via := HostArm.pathsOf r.values.chosen) h.distinct port at'
  have phase := phased h.sync h.pending
  rw [remote] at phase
  obtain ⟨next, step, post, away, memory, decisions⟩ :=
    received_control (site := site) (model plan.fabric) r.net.seed.val (policies site s) call read
      facts.one cursor rfl facts.port remote phase facts.busy facts.sound control
      (fun link => h.wired.control at' link port)
  exact ⟨engine, engine, q, _, _, next, was, by rw [engineAt, kept]; exact was,
    at', port, read, cursor, .control remote control call kept, step, post, memory, decisions, away, others,
    h.shared port step post away others⟩

end DispatchProof.OnSpec.Adaptive.Pause
