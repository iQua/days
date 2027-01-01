import Proof.Local.AdaptiveReplay
import Proof.Local.SwitchPause
import Proof.Dispatch.ArrivalStep

/-! # Routing and admission in one worker call

The serial run supplies the validated fabric and the live switch memory.
The ownership and service invariants locate the worker's copy of every
value read. Both calls then reach admission with the same new choice. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (Choosing Joined bound same)
open DispatchProof.SwitchArm (packets)
open DispatchProof.AdaptiveArm (Point)

variable {n : Node} {g l g' l' : State} {parent : event.Event}
  {children c c' : alloc.vec.Vec event.Event} {S C : Bool}

/-- **A selected switch arrival, including the pre-admission routing
    step, gives the same children and a related state on both engines.**
    On an ordinary fabric the pre-admission step is the identity. -/
theorem switch_arrival_same (P : Part n g l) (on : S = g.spray.isSome)
    (switch : n.kind = .Switch) (sole : Sole l)
    (small : ∀ y, packets l parent.payload.val = some y → Small g.image y.descriptor)
    (fresh : ∀ y, packets l parent.payload.val = some y → y.resident.transmitters = 0)
    (out : parent.payload.val ∉ queued l)
    (ready : Ready n (arrival parent.payload) (g, l)) (plain : Plain g l parent.payload)
    (choosing : Choosing g) (planned : g.spray.isSome = g.image.spray.isSome)
    (fabric : ∀ plan, g.image.spray = some plan → plan.config.mode = .Adaptive →
      Point g.image plan n ∧ Joined g.image plan.fabric ∧ Adaptive.Service g l)
    (serial : Routing.arrive false S C g n parent children = ok (.Ok (), g', c))
    (local' : Routing.arrive false S C l n parent children = ok (.Ok (), l', c')) :
    c = c' ∧ Twin n (arrival parent.payload) (g, l) g' l' := by
  cases active : Routing.adaptive g.image with
  | false =>
    rw [Routing.ordinary active] at serial
    rw [Routing.ordinary (P.net ▸ active)] at local'
    exact switch_remote_arrival_same P on switch sole small fresh out ready plain serial local'
  | true =>
    obtain ⟨plan, has, mode⟩ := Routing.adaptive_iff.mp active
    obtain ⟨point, joined, service⟩ := fabric plan has mode
    have enabled : S = true := by rw [on, planned, has]; rfl
    simp only [Routing.arrive, ite_eq_left enabled] at serial local'
    obtain ⟨⟨result, w⟩, call, serial⟩ := bound serial
    obtain ⟨⟨result', v⟩, call', local'⟩ := bound local'
    cases result with
    | Err _ => cases same serial
    | Ok _ =>
    cases result' with
    | Err _ => cases same local'
    | Ok _ =>
    have before := Adaptive.replay P service point joined choosing planned fresh plain call call'
    have sole' : Sole v := by unfold Sole; rw [before.switches]; exact sole
    have out' : parent.payload.val ∉ queued v := by unfold queued; rw [before.switches]; exact out
    have small' : ∀ y, packets v parent.payload.val = some y → Small w.image y.descriptor := by
      rw [before.table, before.twin.still.1]
      exact small
    exact (switch_remote_arrival_agree before.twin switch (fun _ h => h) sole' small' rfl out'
      ready before.plain on _ _ serial local' _ _ rfl rfl).symm

end LocalProof
