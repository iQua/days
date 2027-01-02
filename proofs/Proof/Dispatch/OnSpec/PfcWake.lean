import Proof.Dispatch.OnSpec.PfcVisit
import Proof.Dispatch.OnSpec.PfcExit

/-! # Spending a ready token at the selected output -/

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

theorem VisitAt.ready_event (ready : a.kind = .TxReady) :
    project r.c.marks a = wire a false := by
  rw [h.net.machine.marks]
  apply congrArg (wire a)
  refine pick_const (P := (· = a)) (value := (r.facts.bit · a)) fun y => ?_
  simp [DispatchProof.Reads.bit, ready]

theorem VisitAt.wake
    (cursor : seq.val = s.privateState.cursor) (ready : a.kind = .TxReady)
    (quiet : r.HPCC = false)
    (facts : PortFacts r s a (siteOf r plan a.target.val node.state_slot.val) j q)
    (answer : RoundAnswer q (localAt s j).privateState.rest (localAt s j).privateState.waiting)
    (call : Woke r s j a seq res)
    (others : ∀ ps, s.privateState.layout = some ps → Neighbours s res.nextState ps j)
    (kept : memories y = memories x) :
    Step r plan x y node a s seq res j := by
  let site := siteOf r plan a.target.val node.state_slot.val
  obtain ⟨engine, was, _⟩ := engine_present h.net h.point h.sync
  have now : engineAt y node.state_slot = some engine := by rw [engineAt, kept]; exact was
  obtain ⟨n, port⟩ := h.located facts.atIndex
  have read := reads (slot := node.state_slot) (engine := engine)
    (via := HostArm.pathsOf r.values.chosen) h.distinct port facts.atIndex
  have names := identified facts.port facts.length
  have order := facts.port.lined.order
  rw [behind_all facts.low] at order
  rcases call with idle | ⟨launch, go⟩
  · obtain ⟨next, step, post, away, memory, decisions⟩ :=
      idle_step (a := a) (model plan.fabric) r.net.seed.val (policies site s) site idle read facts.one
        (local_cursor _ _).symm names order answer facts.credit
    rw [← h.ready_event ready] at step
    exact ⟨engine, engine, q, _, _, next, was, now, facts.atIndex, port, read, cursor,
      .idle ready idle, step, post, memory, decisions, away, others,
      h.shared port step post away others⟩
  obtain ⟨along, cable, peer⟩ := go.exit h.net h.routes h.sync h.point h.owner h.member h.state facts port
  obtain ⟨u, debit⟩ := go.debited along quiet (by rw [h.netHere]; exact h.net.on)
    facts read cursor (scan h.distinct (h.wired.length _ _)) port
  obtain ⟨next, sent, es, step, post, away, memory, decisions, marks, emitted⟩ :=
    served_step (model plan.fabric) r.net.seed.val (policies site s) go read cursor facts.one facts.length
      names order answer debit cable peer
  rw [← h.ready_event ready] at step
  rw [local_net, h.netHere] at emitted
  exact ⟨engine, engine, q, _, _, next, was, now, facts.atIndex, port, read, cursor,
    .serve ready go marks emitted, step, post, memory, decisions, away, others,
    h.shared port step post away others⟩

end DispatchProof.OnSpec.Adaptive.Pause
