import DaysExecutor.DecisionPointWitnesses
import DaysExecutor.EagerSelectionWitness
import DaysExecutor.WitnessChecks

namespace DaysExecutor

theorem committedServiceMultiplicityCounterexamples_proved :
    CommittedServiceMultiplicityCounterexamples := by
  exact ⟨committedServiceDuplicatorCheck_true,
    committedServicePartialEraserCheck_true⟩

/-- **Every packet that goes into service was chosen by its ready token.** The trace
names it, and its completion and its arrival carry it. The proof uses three parts of
`CompleteActualServiceStartDiscipline`. It does not need a choice that ignores the
private state: a port keeps its queue, credits and scheduler there. -/
theorem serviceDecision_of_trace
    (image : SimulationImage State)
    (transition : TransitionRelation State)
    (once : ActualServiceStartDiscipline transition)
    (complete : ServiceDecisionTraceComplete transition)
    (carried : ServiceDecisionEmissionsMatch image transition) :
    ∀ node event state result,
      transition node event state result →
      ∀ packet, SelectionIntroduced state result.nextState packet →
        event.kind = .txReady ∧
        result.decisions.map ServiceDecision.packet = [packet] ∧
        ServiceDecisionChildrenMatch image result := by
  intro node event state result hstep packet hcommit
  obtain ⟨decision, hmem, hpacket⟩ :=
    (complete node event state result hstep packet).mp hcommit
  obtain ⟨hlen, hstart⟩ := once node event state result hstep
  refine ⟨(hstart decision hmem).1, ?_, carried node event state result hstep⟩
  cases h : result.decisions with
  | nil => simp [h] at hmem
  | cons head tail =>
      have hempty : tail = [] := by simpa [h] using hlen
      subst tail
      have heq : decision = head := by simpa [h] using hmem
      simp [← heq, hpacket]

theorem decisionPointScope_proved
    (image : SimulationImage State)
    (transition : TransitionRelation State) :
    DecisionPointScope image transition :=
  ⟨fun ⟨once, complete, _, carried, _⟩ =>
      ⟨roundSerializability_core image transition,
        runComposition_proved image transition,
        serviceDecision_of_trace image transition once complete carried⟩,
    reachableEagerSelectionCountermodel_proved,
    privatePayloadSmugglerCountermodel_structural,
    committedServiceErasurePreemptorCountermodel_structural,
    committedServiceMultiplicityCounterexamples_proved⟩

/-- The three-round FIFO execution satisfies the service contract and commits packet 12.
This exercises the conditional's conclusion on a nonempty decision trace. -/
theorem fifo_service_witness :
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
  have hscope := (decisionPointScope_proved _ _).1 hservice
  exact ⟨haccepted, hservice, node, state, result, hstep, hcommit,
    (hscope.2.2 node queueCounterexampleReady state result hstep 12 hcommit).2⟩

end DaysExecutor
