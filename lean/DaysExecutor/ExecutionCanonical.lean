import DaysExecutor.ExecutionSort

namespace DaysExecutor

/-- An allocated event absent from pending cannot be reintroduced by a scalar step. -/
theorem availableEventStep_preserves_absent_allocated
    (image : SimulationImage State)
    (transition : TransitionRelation State)
    (ghost : Event)
    (before after : MachineState State)
    (hallocated : ghost.key ∈ before.allocatedKeys)
    (habsent : ghost ∉ before.pending)
    (hstep : AvailableEventStep image transition event before after) :
    ghost ∉ after.pending ∧ ghost.key ∈ after.allocatedKeys := by
  rcases hstep with
    ⟨_, node, _, result, _, _, _, hallocates, _, _, _, hpending, _⟩
  have hfresh := hallocates.2.2.1
  have hallocatedAfter := hallocates.2.2.2.1
  constructor
  · intro hghost
    rw [hpending, mem_insertEvents_iff] at hghost
    rcases hghost with hchild | hremaining
    · exact (hfresh ghost hchild) hallocated
    · exact habsent (mem_of_mem_dispatchResidue hremaining)
  · rw [hallocatedAfter]
    exact List.mem_append_left _ hallocated

/-- The processed event is absent immediately after its scalar step and remains allocated. -/
theorem availableEventStep_removes_processed
    (image : SimulationImage State)
    (transition : TransitionRelation State)
    (event : Event)
    (before after : MachineState State)
    (hbefore : MachineWellFormed image before)
    (hstep : AvailableEventStep image transition event before after) :
    event ∉ after.pending ∧ event.key ∈ after.allocatedKeys := by
  rcases hstep with
    ⟨hevent, node, _, result, _, _, _, hallocates, _, _, _, hpending, _⟩
  have hallocated := (hbefore.2.2.2.1 event hevent).1
  have hfresh := hallocates.2.2.1
  have hallocatedAfter := hallocates.2.2.2.1
  constructor
  · intro heventAfter
    rw [hpending, mem_insertEvents_iff] at heventAfter
    rcases heventAfter with hchild | herased
    · exact (hfresh event hchild) hallocated
    · exact (canonicalPending_nodup hbefore.1).not_mem_erase (mem_erase_of_mem_dispatchResidue herased)
  · rw [hallocatedAfter]
    exact List.mem_append_left _ hallocated

/-- An absent allocated event remains absent throughout an execution. -/
theorem executionInOrder_preserves_absent_allocated
    (image : SimulationImage State)
    (transition : TransitionRelation State)
    (hunique : UniqueNodeIds image)
    (horacle : DescriptorOracleWellFormed image)
    (hgenerated : GeneratedEventsRoleCorrect image transition)
    (hdescriptors : TransitionDescriptorEffectsCoherent image transition)
    (ghost : Event)
    (before after : MachineState State)
    (events : List Event)
    (hbefore : MachineWellFormed image before)
    (hallocated : ghost.key ∈ before.allocatedKeys)
    (habsent : ghost ∉ before.pending)
    (hexecution :
      ExecutionInOrder image transition before events after) :
    ghost ∉ after.pending ∧ ghost.key ∈ after.allocatedKeys := by
  induction hexecution with
  | refl =>
      exact ⟨habsent, hallocated⟩
  | step first rest ih =>
      have hmiddle :=
        availableEventStep_preserves_machineWellFormed image transition
          hunique horacle hgenerated hdescriptors _ _ _ hbefore first
      have hfirst :=
        availableEventStep_preserves_absent_allocated image transition
          ghost _ _ hallocated habsent first
      exact ih hmiddle hfirst.2 hfirst.1

/-- Every event in a well-formed execution is absent from the final pending queue. -/
theorem executionInOrder_events_not_pending
    (image : SimulationImage State)
    (transition : TransitionRelation State)
    (hunique : UniqueNodeIds image)
    (horacle : DescriptorOracleWellFormed image)
    (hgenerated : GeneratedEventsRoleCorrect image transition)
    (hdescriptors : TransitionDescriptorEffectsCoherent image transition)
    (before after : MachineState State)
    (events : List Event)
    (hbefore : MachineWellFormed image before)
    (hexecution :
      ExecutionInOrder image transition before events after) :
    ∀ event ∈ events, event ∉ after.pending := by
  induction hexecution with
  | refl =>
      simp
  | @step event before middle events after first rest ih =>
      have hmiddle :=
        availableEventStep_preserves_machineWellFormed image transition
          hunique horacle hgenerated hdescriptors event before middle
          hbefore first
      have hremoved :=
        availableEventStep_removes_processed image transition event
          before middle hbefore first
      have hheadAbsent :=
        executionInOrder_preserves_absent_allocated image transition
          hunique horacle hgenerated hdescriptors event middle after events
          hmiddle hremoved.2 hremoved.1 rest
      intro candidate hcandidate
      rcases List.mem_cons.mp hcandidate with rfl | htail
      · exact hheadAbsent.1
      · exact ih hmiddle candidate htail

/-- A pending event survives unless executed or retired by a strictly earlier
dispatch on its own LP. Cancellation can only affect a timeout. -/
theorem pending_or_cancelled_of_not_mem_execution
    (image : SimulationImage State)
    (transition : TransitionRelation State)
    (hunique : UniqueNodeIds image)
    (horacle : DescriptorOracleWellFormed image)
    (hgenerated : GeneratedEventsRoleCorrect image transition)
    (hdescriptors : TransitionDescriptorEffectsCoherent image transition)
    (candidate : Event)
    (before after : MachineState State)
    (events : List Event)
    (hbefore : MachineWellFormed image before)
    (hcandidate : candidate ∈ before.pending)
    (hnotExecuted : candidate ∉ events)
    (hexecution :
      ExecutionInOrder image transition before events after) :
    candidate ∈ after.pending ∨
      (candidate.kind = .retransmissionTimeout ∧
        ∃ parent ∈ events, parent.target = candidate.target ∧ parent.key < candidate.key) := by
  induction hexecution with
  | refl => exact .inl hcandidate
  | @step event before middle events after first rest ih =>
      have hmiddle :=
        availableEventStep_preserves_machineWellFormed image transition
          hunique horacle hgenerated hdescriptors event before middle
          hbefore first
      have hne : candidate ≠ event := fun h => hnotExecuted (List.mem_cons.mpr (.inl h))
      have htail : candidate ∉ events := fun h => hnotExecuted (List.mem_cons_of_mem _ h)
      obtain ⟨_, node, _, result, _, _, _, _, happlies, _, _, hpending, _⟩ := first
      by_cases hc : cancelledTimer event result.supersededTimer before.pending = some candidate
      · obtain ⟨_, _, _, hmatch⟩ := cancelledTimer_spec hc
        have htimers := happlies.2.2.2.2.2.2.1
        exact .inr ⟨hmatch.2.2.1, event, List.mem_cons_self, hmatch.1.symm,
          htimers.2.2 candidate (by simp [hc])⟩
      have hm : candidate ∈ middle.pending := by
        rw [hpending, mem_insertEvents_iff, mem_dispatchResidue_iff (canonicalPending_nodup hbefore.1)]
        exact .inr ⟨hne, hc, hcandidate⟩
      rcases ih hmiddle hm htail with h | ⟨hk, parent, hp, htarget, hlt⟩
      · exact .inl h
      · exact .inr ⟨hk, parent, List.mem_cons_of_mem _ hp, htarget, hlt⟩

/-- For packet-bearing events, non-execution still implies pending membership. -/
theorem pending_mem_of_not_mem_execution
    (image : SimulationImage State)
    (transition : TransitionRelation State)
    (hunique : UniqueNodeIds image)
    (horacle : DescriptorOracleWellFormed image)
    (hgenerated : GeneratedEventsRoleCorrect image transition)
    (hdescriptors : TransitionDescriptorEffectsCoherent image transition)
    (candidate : Event)
    (before after : MachineState State)
    (events : List Event)
    (hbefore : MachineWellFormed image before)
    (hcandidate : candidate ∈ before.pending)
    (hnotExecuted : candidate ∉ events)
    (hexecution :
      ExecutionInOrder image transition before events after)
    (hkind : candidate.kind ≠ .retransmissionTimeout) :
    candidate ∈ after.pending :=
  (pending_or_cancelled_of_not_mem_execution image transition hunique horacle hgenerated
    hdescriptors candidate before after events hbefore hcandidate hnotExecuted hexecution).resolve_right
    (fun h => hkind h.1)

/--
A strictly key-ordered execution which exhausts its cut is exactly the canonical restricted
execution of that cut.
-/
theorem executionInOrder_to_canonicalRestricted
    (image : SimulationImage State)
    (transition : TransitionRelation State)
    (hunique : UniqueNodeIds image)
    (horacle : DescriptorOracleWellFormed image)
    (hgenerated : GeneratedEventsRoleCorrect image transition)
    (hdescriptors : TransitionDescriptorEffectsCoherent image transition)
    (cut : Event → Prop)
    (before after : MachineState State)
    (events : List Event)
    (hbefore : MachineWellFormed image before)
    (hordered : KeyOrdered events)
    (hallCut : ∀ event ∈ events, cut event)
    (hnoFinal : NoEligibleEvent cut after.pending)
    (hexecution :
      ExecutionInOrder image transition before events after) :
    CanonicalSerialRestricted image transition cut before events after := by
  constructor
  · induction hexecution with
    | refl =>
        exact .refl _
    | @step event before middle events after first rest ih =>
        have hmiddle :=
          availableEventStep_preserves_machineWellFormed image transition
            hunique horacle hgenerated hdescriptors event before middle
            hbefore first
        have horderedParts := List.pairwise_cons.mp hordered
        have hleast : IsLeastEligible cut event before.pending := by
          refine ⟨first.1, hallCut event List.mem_cons_self, ?_⟩
          intro other hother hotherCut
          by_cases heq : other = event
          · subst other
            exact EventKey.le_refl event.key
          · have hhead : ∀ e ∈ event :: events, event.key ≤ e.key := by
              intro e he
              rcases List.mem_cons.mp he with rfl | ht
              · exact EventKey.le_refl _
              · exact EventKey.lt_implies_le (horderedParts.1 e ht)
            by_cases hm : other ∈ event :: events
            · exact hhead other hm
            rcases pending_or_cancelled_of_not_mem_execution image transition
                hunique horacle hgenerated hdescriptors other before after (event :: events)
                hbefore hother hm (.step first rest) with hfinal | ⟨_, parent, hp, _, hlt⟩
            · exact False.elim (hnoFinal other hfinal hotherCut)
            · exact EventKey.le_trans (hhead parent hp) (EventKey.lt_implies_le hlt)
        exact .step ⟨hleast, first⟩
          (ih hmiddle horderedParts.2
            (fun candidate hmem =>
              hallCut candidate (List.mem_cons_of_mem event hmem))
            hnoFinal)
  · exact hnoFinal

end DaysExecutor
