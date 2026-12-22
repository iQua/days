import Proof.Dispatch.Agreement
import DaysExecutor.Proofs
import DaysExecutor.IntraRoundReordering

/-! # A sequence of rounds ends in the result of the loop

The executor's serial witness is existential. We identify that witness
with the observed loop by determinism on the declared LPs. The rounds must
stop where the loop stops. No statement about a GPU kernel
or a Rust round implementation is inferred from these hypotheses.
-/

namespace DispatchProof

open DaysExecutor DispatchSpec FelProof.Live

variable {S : StateFamily} {image : SimulationImage S} {body : Body S}

variable {H M A : Type} {c : Containers H M A} {s last : Queue H M}
         {cut : Option Nat} {start finish : RoundState S}
         {frames : List (Frame S)} {after : MachineState S}
         {bounds : BoundFamily} {drained : List Event}

/-- F3 identifies the result of the finite, stopped hot loop with the
    result of an entire successful sequence of safe-horizon rounds. -/
theorem run_result (laws : Laws image body)
    (det : TransitionDeterministic (graph body))
    (obs : TransitionObservationsUseEventKey (graph body))
    (initial : Represents c image s start.machine)
    (loop : Loop c image body none s start.machine frames last after)
    (init : InitialMachine image start.machine) (post : PostExchangeStart image start)
    {schedule : List BoundFamily}
    (rounds : SafeHorizonRounds image (graph body) start schedule finish)
    (stop : StoppedThroughInclusiveStop image finish) :
    CanonicalSerialThroughStop image (graph body) start.machine (frames.map Frame.parent) after ∧
    SameMachineResult image after finish.machine := by
  have safety := replay image body laws det obs
  have actual := through_stop laws initial loop
  obtain ⟨order, serial, execution, eq⟩ :=
    runComposition_proved image (graph body) safety _ _ _ init post rounds stop
  exact ⟨actual, (canonical_result safety (withinInclusiveStop image.stopTimeNs)
    initial.machine actual execution finish.machine eq).2⟩

end DispatchProof
