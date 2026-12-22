import DaysExecutor.ReplayAlgebra
import DaysExecutor.RoundReplay

namespace DaysExecutor

/-!
Exact-owner and cross-LP scalar replay lemmas.  The final diamond theorem is deliberately stated
only after all intermediate `AvailableEventStep` obligations have been reconstructed; no
enabledness assumption is hidden in the replay relation.
-/

private theorem listBagDifference_sublist [BEq α]
    (source removed : List α) :
    (listBagDifference source removed).Sublist source := by
  induction removed generalizing source with
  | nil =>
      exact .refl _
  | cons head tail ih =>
      simp only [listBagDifference, List.foldl_cons]
      exact (ih (source.erase head)).trans List.erase_sublist

private theorem ownedEventReference_oracle
    (image : SimulationImage State)
    (horacle : DescriptorOracleWellFormed image)
    (event : Event) :
    (ownedEventReference image event).descriptor =
      image.packetIdentity
        (ownedEventReference image event).descriptor.id := by
  simp only [ownedEventReference]
  rw [(horacle event.payload).1]

private theorem ownedRoleStateReferences_oracle
    (image : SimulationImage State)
    (horacle : DescriptorOracleWellFormed image)
    (node : NodeDescriptor)
    (state : RoleState State node.kind)
    (reference : OwnedPacketReference)
    (hreference :
      reference ∈ ownedRoleStateReferences image node state) :
    reference.descriptor =
      image.packetIdentity reference.descriptor.id := by
  unfold ownedRoleStateReferences at hreference
  rw [List.mem_append] at hreference
  rcases hreference with hqueue | hservice
  · rcases List.mem_map.mp hqueue with ⟨payload, _, rfl⟩
    simp only [ownedQueueReference]
    rw [(horacle payload).1]
  · rcases List.mem_map.mp hservice with ⟨payload, _, rfl⟩
    simp only [ownedInServiceReference]
    rw [(horacle payload).1]

theorem machineOwnedReferencesFor_oracle
    (image : SimulationImage State)
    (horacle : DescriptorOracleWellFormed image)
    (machine : MachineState State)
    (node : NodeDescriptor)
    (reference : OwnedPacketReference)
    (hreference :
      reference ∈ machineOwnedReferencesFor image machine node) :
    reference.descriptor =
      image.packetIdentity reference.descriptor.id := by
  unfold machineOwnedReferencesFor at hreference
  rw [List.mem_append] at hreference
  rcases hreference with hpending | hstate
  · rcases List.mem_map.mp hpending with ⟨event, _, rfl⟩
    exact ownedEventReference_oracle image horacle event
  · exact
      ownedRoleStateReferences_oracle image horacle node
        (machine.localState node) reference hstate

/--
At a well-formed scalar machine, the pending event and every role-state owner structurally removed
by its handler are held before the step.  This is the exact-owner fact needed when moving a step to
the left of an independent cross-LP step.
-/
theorem structuralConsumptionsHeld_of_machineWellFormed
    (image : SimulationImage State)
    (machine : MachineState State)
    (hwellFormed : MachineWellFormed image machine)
    (node : NodeDescriptor)
    (hnode : node ∈ image.nodes)
    (event : Event)
    (hevent : event ∈ machine.pending)
    (htarget : event.target = node.id)
    (nextState : RoleState State node.kind) :
    PacketReferencesHeld
      (eventPacketReferences image event ++
        stateReferenceConsumptions image node
          (machine.localState node) nextState)
      (machine.packetStore node) := by
  have hsplit := pendingOwnedReferencesFor_split image node.id machine.pending event hevent htarget
  have hsub := listBagDifference_sublist (ownedRoleStateReferences image node (machine.localState node))
    (ownedRoleStateReferences image node nextState)
  have hconsumed := (List.sublist_append_left (eventPacketReferences image event)
    (pendingOwnedReferencesFor image node.id (machine.pending.erase event))).append hsub
  have hmatch := hwellFormed.2.2.2.2.2.1 node hnode
  have hperm := hsplit.append_right (ownedRoleStateReferences image node (machine.localState node))
  intro reference hreference
  rw [← hmatch.1 reference (hperm.symm.subset (hconsumed.subset hreference))]
  unfold machineOwnedReferencesFor
  rw [hperm.count_eq]
  exact hconsumed.count_le reference

/--
In an observed inverted cross-LP pair, the smaller second event was already pending before the
first step.  It cannot be a child of the first step because accepted children strictly advance
their parent key.
-/
theorem right_mem_before_of_inverted_steps
    (image : SimulationImage State)
    (transition : TransitionRelation State)
    (hadvance : ChildrenAdvanceParent transition)
    (left right : Event)
    (before afterLeft afterLeftRight : MachineState State)
    (hleft :
      AvailableEventStep image transition left before afterLeft)
    (hright :
      AvailableEventStep image transition right afterLeft afterLeftRight)
    (hkey : right.key < left.key) :
    right ∈ before.pending := by
  rcases hleft with
    ⟨_, node, _, result, _, htransition, _, _, _, _, _, hpending, _⟩
  have hrightAfter : right ∈ afterLeft.pending := hright.1
  rw [hpending, mem_insertEvents_iff] at hrightAfter
  rcases hrightAfter with hchild | hremaining
  · have hforward := hadvance node left (before.localState node)
      result htransition right hchild
    exact False.elim
      (EventKey.lt_irrefl right.key
        (EventKey.lt_trans hkey hforward))
  · exact mem_of_mem_dispatchResidue hremaining

end DaysExecutor
