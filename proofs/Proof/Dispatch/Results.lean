import Proof.Dispatch.Export
import Proof.Dispatch.Discipline

/-! # F1 through F5 on the returned driver and its callback trace -/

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
/-- F1. A cut may be resumed with empty outboxes. Both the start
    invariant and constant global bound follow at this boundary. -/
theorem Execution.bound (ok : AcceptedModel image (graph body))
    (drain : SequentialRoundDrain image (graph body) (constantGlobalBounds image after)
      (barrier after) drained finish) :
    ConstantGlobalBoundsValid image (graph body) after ∧
    (∀ target e, UnseenRemoteAt (graph body) after.pending target e →
      constantGlobalBounds image after target ≤ e.key.timeNs) ∧
    ∀ env ∈ flattenedOutboxes image finish,
      ¬ belowBound (constantGlobalBounds image after) env.event := by
  have post := barrier_ready ex.pending.machine
  exact lower_bound ok post (constantGlobalBoundsValid image _ ok _ post) drain

include ex in
/-- F2. Equality is for the actual events passed to the callback and
    includes the scheduling model's role state and counted inventories. -/
theorem Execution.round (det : TransitionDeterministic (graph body))
    (obs : TransitionObservationsUseEventKey (graph body))
    (steps : SafeHorizonRound image (graph body) bounds (FelSpec.Eligible image.stopTimeNs d.cut)
      (barrier before) drained finish) :
    (∀ e, e ∈ (log.map (Visit.view c)).map Prod.fst ↔ e ∈ drained) ∧
      SameMachineResult image after finish.machine := by
  rw [ex.batches, List.map_map]
  exact round_result ex.protocol.laws det obs ex.start ex.loop steps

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
/-- F4. Use the actual selected frame in each iteration. -/
theorem Execution.decisions (policy : CompleteActualServiceStartDiscipline image (graph body)) :
    ∀ f ∈ frames, ∀ packet, SelectionIntroduced f.input f.result.nextState packet →
      f.parent.kind = .txReady ∧ f.result.decisions.map ServiceDecision.packet = [packet] ∧
      ServiceDecisionChildrenMatch image f.result :=
  service ex.protocol.laws ex.start ex.loop policy

theorem Plain.decisions {image : SimulationImage Plain.Ports}
    {v : View Plain.Ports X} {initial result : MachineState Plain.Ports}
    {trace : List (Frame Plain.Ports)}
    (run : Execution c d image (Plain.Fired image) v q initial x y last final log trace result) :
    ∀ f ∈ trace, ∀ packet, SelectionIntroduced f.input f.result.nextState packet →
      f.parent.kind = .txReady ∧ f.result.decisions.map ServiceDecision.packet = [packet] ∧
      ServiceDecisionChildrenMatch image f.result :=
  run.decisions (Plain.discipline image)

include ex in
/-- F5. Express the ordering test in terms of observer data only. -/
theorem Execution.reorder (ok : AcceptedModel image (graph body))
    (steps : SafeHorizonRound image (graph body) bounds (FelSpec.Eligible image.stopTimeNs d.cut)
      (barrier before) drained finish)
    {candidate : List Event}
    (commute : IndependentStepsCommute image (graph body) (log.flatMap (Visit.edges c)))
    (order : PreservesRequiredIntraRoundOrder (log.flatMap (Visit.edges c)) drained candidate) :
    ∃ result, ExecutionInOrder image (graph body) before candidate result ∧
      SameMachineResult image after result := by
  rw [ex.edges] at commute order
  exact reordering ok ex.start ex.loop steps commute order

include ex in
/-- The executor supplies commutation when every recorded edge carries
    its parent's payload. This restriction is checked on this trace,
    since a wake can select another packet. -/
theorem Execution.reorder_same_payload (ok : AcceptedModel image (graph body))
    (steps : SafeHorizonRound image (graph body) bounds (FelSpec.Eligible image.stopTimeNs d.cut)
      (barrier before) drained finish)
    {candidate : List Event}
    (payload : ∀ visit ∈ log, ∀ child ∈ (visit.view c).2,
      (visit.view c).1.payload = child.payload)
    (order : PreservesRequiredIntraRoundOrder (log.flatMap (Visit.edges c)) drained candidate) :
    ∃ result, ExecutionInOrder image (graph body) before candidate result ∧
      SameMachineResult image after result := by
  apply ex.reorder ok steps _ order
  apply acceptedModel_independentStepsCommute _ _ _ ok
  intro parent child edge
  obtain ⟨visit, mem, hit⟩ := List.mem_flatMap.mp edge
  obtain ⟨target, childMem, eq⟩ := List.mem_map.mp hit
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  exact payload visit mem target childMem

end DispatchProof
