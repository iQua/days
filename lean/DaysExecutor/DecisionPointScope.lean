import DaysExecutor.DecisionPointWitnesses
import DaysExecutor.EagerSelectionWitness
import DaysExecutor.WitnessChecks

namespace DaysExecutor

theorem committedServiceMultiplicityCounterexamples_proved :
    CommittedServiceMultiplicityCounterexamples := by
  exact ⟨committedServiceDuplicatorCheck_true,
    committedServicePartialEraserCheck_true⟩

theorem f4DecisionPointScope_proved
    (image : SimulationImage State)
    (transition : TransitionRelation State) :
    F4DecisionPointScope image transition := by
  refine
    ⟨fun service =>
      ⟨f2RoundSerializability_core image transition,
        f3RunComposition_proved image transition, ?_⟩,
      reachableEagerSelectionCountermodel_proved,
      privatePayloadSmugglerCountermodel_structural,
      committedServiceErasurePreemptorCountermodel_structural,
      committedServiceMultiplicityCounterexamples_proved⟩
  intro node event state result hstep packet hcommit
  obtain ⟨decision, hmem, hpacket⟩ :=
    (service.2.1 node event state result hstep packet).mp hcommit
  obtain ⟨hlen, hstart⟩ := service.1 node event state result hstep
  refine ⟨(hstart decision hmem).1, ?_, service.2.2.2.1 node event state result hstep⟩
  cases h : result.decisions with
  | nil => simp [h] at hmem
  | cons head tail =>
      have hempty : tail = [] := by simpa [h] using hlen
      subst tail
      have heq : decision = head := by simpa [h] using hmem
      simp [← heq, hpacket]

/-- The three-round FIFO execution satisfies F4 and really commits packet 12.
This exercises the conditional's conclusion on a nonempty decision trace. -/
theorem f4_fifo_service_witness :
    AcceptedModel queueCounterexampleImage (tinyQueueTransition false) ∧
    CompleteActualServiceStartDiscipline queueCounterexampleImage (tinyQueueTransition false) ∧
    ∃ node state result,
      tinyQueueTransition false node queueCounterexampleReady state result ∧
      SelectionIntroduced state result.nextState 12 ∧
      result.decisions.map ServiceDecision.packet = [12] ∧
      ServiceDecisionChildrenMatch queueCounterexampleImage result := by
  obtain ⟨haccepted, hservice, _⟩ := tinyQueue_multiRound_heterogeneous_witness
  let node : NodeDescriptor := ⟨1, .switch, 0⟩
  let state := tinyQueueArrivalState false (queueCounterexampleLocalState node) 21
  let result := tinyQueueTransitionResult false node queueCounterexampleReady state
  have hstep : tinyQueueTransition false node queueCounterexampleReady state result :=
    ⟨by decide, rfl, trivial, by intro h; contradiction, rfl⟩
  have hcommit : SelectionIntroduced state result.nextState 12 := by rfl
  have hscope := (f4DecisionPointScope_proved _ _).1 hservice
  exact ⟨haccepted, hservice, node, state, result, hstep, hcommit,
    (hscope.2.2 node queueCounterexampleReady state result hstep 12 hcommit).2⟩

end DaysExecutor
