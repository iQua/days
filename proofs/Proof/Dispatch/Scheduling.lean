import Proof.Dispatch.Agreement
import DaysExecutor.Proofs
import DaysExecutor.DecisionPointScope
import DaysExecutor.IntraRoundReordering

/-! # Applying the five scheduling results to the dispatch graph

The executor's serial witness is existential. We identify that witness
with the observed loop by determinism on the declared LPs. A round must
use exactly the same cut as the loop. No statement about a GPU kernel
or a Rust round implementation is inferred from these hypotheses.
-/

namespace DispatchProof

open DaysExecutor DispatchSpec FelProof.Live

variable {S : StateFamily} {image : SimulationImage S} {body : Body S}

/-- No support, child advance, phase, origin or key uniqueness assumption
    is needed on top of successful resolution and checked emission. -/
theorem accepted (static : StaticImageWellFormed image) (initial : InitialEventsRoleCorrect image)
    (det : TransitionDeterministic (graph body))
    (targets : GeneratedEventsRoleCorrect image (graph body))
    (oob : OutOfBandEmissionsMatch image (graph body))
    (bounds : CertifiedBoundSoundness image (graph body))
    (desc : TransitionDescriptorEffectsCoherent image (graph body))
    (obs : TransitionObservationsUseEventKey (graph body))
    (progress : TransitionEnabledOnReachable image (graph body)) :
    AcceptedModel image (graph body) := by
  obtain ⟨advance, origin, phase, distinct⟩ := EventProof.child_obligations (realized body)
  exact ⟨static, initial, ⟨det, EventProof.role_correct (realized body), targets,
    advance, origin, phase, distinct, oob, bounds, desc, obs⟩, progress⟩

/-- F1 at a successful post-exchange start, including the runtime
    outbox inequality for the transition graph. -/
theorem lower_bound (ok : AcceptedModel image (graph body)) {bounds : BoundFamily}
    {start finish : RoundState S} {events : List Event}
    (post : PostExchangeStart image start)
    (valid : BoundFamilyValid (graph body) start.machine bounds)
    (drain : SequentialRoundDrain image (graph body) bounds start events finish) :
    ConstantGlobalBoundsValid image (graph body) start.machine ∧
    (∀ target e, UnseenRemoteAt (graph body) start.machine.pending target e →
      bounds target ≤ e.key.timeNs) ∧
    ∀ env ∈ flattenedOutboxes image finish, ¬ belowBound bounds env.event := by
  have lower := remoteLowerBound_proved image (graph body)
  exact ⟨lower.1 ok start post, lower.2 ok _ _ _ _ post valid drain⟩

variable {H M A : Type} {c : Containers H M A} {s last : Queue H M}
         {cut : Option Nat} {start finish : RoundState S}
         {frames : List (Frame S)} {after : MachineState S}
         {bounds : BoundFamily} {drained : List Event}

/-- F2 with the actual Scalar order and result for this cut. -/
theorem round_result (laws : Laws image body)
    (det : TransitionDeterministic (graph body))
    (obs : TransitionObservationsUseEventKey (graph body))
    (initial : Represents c image s start.machine)
    (loop : Loop c image body cut s start.machine frames last after)
    (round : SafeHorizonRound image (graph body) bounds
      (FelSpec.Eligible image.stopTimeNs cut) start drained finish) :
    (∀ e, e ∈ frames.map Frame.parent ↔ e ∈ drained) ∧
      SameMachineResult image after finish.machine := by
  have safety := replay image body laws det obs
  obtain ⟨order, serial, execution, members, eq⟩ :=
    (roundSerializability_proved image (graph body)).1 safety _ _ _ _ _ round
  obtain ⟨same, result⟩ := canonical_result safety _ initial.machine (run laws initial loop).1.1
    execution finish.machine eq
  exact ⟨same.symm ▸ members, result⟩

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

/-- F4 applies to each logged role input and result, including service
    decisions. Its non-preemption and privacy discipline is explicit. -/
theorem service (laws : Laws image body) {before : MachineState S}
    (initial : Represents c image s before)
    (loop : Loop c image body cut s before frames last after)
    (discipline : CompleteActualServiceStartDiscipline image (graph body)) :
    ∀ f ∈ frames, ∀ packet, SelectionIntroduced f.input f.result.nextState packet →
      f.parent.kind = .txReady ∧
      f.result.decisions.map ServiceDecision.packet = [packet] ∧
      ServiceDecisionChildrenMatch image f.result := by
  intro f mem
  have tr := ((run laws initial loop).1.2.2.1 f mem).2.2.2.1
  exact ((decisionPointScope_proved image (graph body)).1 discipline).2.2 _ _ _ _ tr

/-- F5 uses the exact edges exposed by the callback. The required
    ordering and independence conditions still belong to the candidate. -/
theorem reordering (ok : AcceptedModel image (graph body))
    (initial : Represents c image s start.machine)
    (loop : Loop c image body cut s start.machine frames last after)
    (round : SafeHorizonRound image (graph body) bounds
      (FelSpec.Eligible image.stopTimeNs cut) start drained finish)
    {candidate : List Event}
    (commute : IndependentStepsCommute image (graph body) (frames.flatMap Frame.edges))
    (order : PreservesRequiredIntraRoundOrder (frames.flatMap Frame.edges) drained candidate) :
    ∃ result, ExecutionInOrder image (graph body) start.machine candidate result ∧
      SameMachineResult image after result := by
  obtain ⟨ids, oracle, det, targets, _, desc, obs⟩ := ok.replayAssumptions
  have laws : Laws image body := ⟨ids, oracle, targets, desc⟩
  have spec := (run laws initial loop).1
  have members := (round_result laws det obs initial loop round).1
  exact (intraRoundReordering_proved image (graph body)).1 ok _ _ _ _ _ _ _ _ _
    round spec.1 spec.2.2.2.1 commute members order

end DispatchProof
