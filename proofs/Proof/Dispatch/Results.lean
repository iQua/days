import Proof.Dispatch.Export
import Proof.Dispatch.Plain

/-! # F3 on the returned driver, for a deterministic graph

`Lawful.lean` has F1 to F5 for the bodies of the arms. -/

namespace DispatchProof

open DaysExecutor DispatchSpec FelProof.Live

variable {H M A X Y : Type} {S : StateFamily}
    {c : Containers H M A} {d : Driver A X Y} {v : View S X}
    {image : SimulationImage S} {body : Body S} {before after : MachineState S}
    {q last : Queue H M} {x final : X} {y : Y}
    {log : List (Visit H M X)} {frames : List (Frame S)}

def barrier (s : MachineState S) : RoundState S where
  machine := s
  outboxes := fun _ => []

theorem barrier_ready (wf : MachineWellFormed image before) :
    PostExchangeStart image (barrier before) := by
  refine ⟨fun _ _ => rfl, wf, ?_⟩
  intro n mem
  obtain ⟨_, _, _, _, _, owners, _⟩ := wf
  simpa only [barrier, List.map_nil, List.append_nil] using owners n mem

variable (ex : Execution c d image body v q before x y last final log frames after)
    {finish : RoundState S} {drained : List Event} {bounds : BoundFamily}

include ex in
include ex in
include ex in
include ex in
/-- F3. The prepared start supplies the empty-outbox invariant. The
    other scheduler must itself have succeeded through the stop. -/
theorem Execution.rounds (det : TransitionDeterministic (graph body))
    (obs : TransitionObservationsUseEventKey (graph body))
    (init : InitialMachine image before) (full : d.cut = none) {schedule : List BoundFamily}
    (steps : SafeHorizonRounds image (graph body) (barrier before) schedule finish)
    (stop : StoppedThroughInclusiveStop image finish) :
    CanonicalSerialThroughStop image (graph body) before
      ((log.map (Visit.view c)).map Prod.fst) after ∧ SameMachineResult image after finish.machine := by
  have loop := ex.loop
  rw [full] at loop
  rw [ex.batches, List.map_map]
  exact run_result ex.protocol.laws det obs ex.start loop init
    (barrier_ready ex.start.machine) steps stop

include ex in
include ex in
end DispatchProof
