import Proof.Dispatch.Handler
import DaysExecutor.ScalarMaterialization

/-! # Committing a selected role's effects in the machine projection -/

namespace DispatchProof

open DaysExecutor DispatchSpec FelProof.Live

variable {S : StateFamily}

/-- These obligations concern one handler's returned effects. Availability
    of released references, target holds, coherence of the new stores and
    preservation of MachineWellFormed are proved below. -/
structure Effects (image : SimulationImage S) (before : MachineState S) (f : Frame S) : Prop where
  release : f.result.packetReferenceConsumptions.Perm
    (eventPacketReferences image f.parent ++
      stateReferenceConsumptions image f.node f.input f.result.nextState)
  acquire : ReferenceIncrementsValid image f.node f.input f.result
  owners : (ownedRoleStateReferences image f.node f.result.nextState).Nodup
  timers : TimerUpdateValid image f.node f.parent f.input f.result before.pending
  wire : WireEffectsValid image f.node f.parent f.input f.result
  channels : RemoteChildrenCertified image f.node f.parent f.result

/-- Only feedback releases a timer. So the event is not the timer itself. -/
theorem feedback_only {image : SimulationImage S} {n : NodeDescriptor} {e : Event}
    {input : RoleState S n.kind} {r : TransitionResult S n.kind}
    (update : FeedbackTimerEffect image n e input r) :
    r.supersededTimer ≠ none → e.kind ≠ .retransmissionTimeout := by
  intro some timer
  exact some (by simpa [FeedbackTimerEffect, timer] using update)

/-- An event that is not an arrival from a link releases no timer. -/
theorem no_timer {image : SimulationImage S} {n : NodeDescriptor} (e : Event) (input : RoleState S n.kind)
    (r : TransitionResult S n.kind) (plain : e.kind ≠ .remoteArrival) (none : r.supersededTimer = Option.none)
    (pending : List Event) : TimerUpdateValid image n e input r pending := by
  simp [TimerUpdateValid, FeedbackTimerEffect, plain, none, cancelledTimer]

/-- **What F4 needs of one call.** At most one packet is chosen, by a ready token. The
    packets that go into service are the chosen ones, and the completion and the
    arrival carry them. -/
structure Decided (image : SimulationImage S) (n : NodeDescriptor) (e : Event) (input : RoleState S n.kind)
    (r : TransitionResult S n.kind) : Prop where
  once : r.decisions.length ≤ 1 ∧ ∀ d ∈ r.decisions, e.kind = .txReady ∧ d.node = n.id ∧
    d.decisionKey = e.key ∧ d.committedNonPreemptively = true
  complete : ∀ packet, SelectionIntroduced input r.nextState packet ↔ ∃ d ∈ r.decisions, d.packet = packet
  carried : ServiceDecisionChildrenMatch image r

/-- Install the actual cursor from the producer. Packet-bearing children
    acquire holds at their targets, including the sending LP if local. -/
def commit (image : SimulationImage S) (before : MachineState S) (b : Reply) (f : Frame S) :
    MachineState S :=
  { materializeScalarResult image f.node f.parent f.result before with
    nextOriginSeq := fun id => if id = f.node.id then b.last.val else before.nextOriginSeq id }

variable {image : SimulationImage S} {body : Body S} {m : Mark}
         {before : MachineState S} {a : Raw} {b : Reply} {f : Frame S}

theorem committed (h : Called image body m before a b f) :
    commit image before b f = materializeScalarResult image f.node f.parent f.result before := by
  rw [commit, h.output.2]
  rfl

theorem applies (h : Called image body m before a b f)
    (wf : MachineWellFormed image before) (mem : f.parent ∈ before.pending)
    (effects : Effects image before f) :
    AppliesScalarTransitionResult image f.node f.parent f.result before (commit image before b f) := by
  have target := (EventProof.role_correct (realized body) _ _ _ _ h.transition).1
  have release := effects.release
  rw [h.input] at release
  refine ⟨?_, ?_, ?_, ⟨rfl, rfl, rfl, rfl⟩, ⟨release, ?_⟩, ?_, ?_, ?_⟩
  · simp [commit, materializeScalarResult]
  · simp [commit, materializeScalarResult]
  · intro other _ ne
    have diff : other ≠ f.node := fun eq => ne (congrArg NodeDescriptor.id eq)
    simp [commit, materializeScalarResult, diff, ne]
  · exact packetReferencesHeld_perm release
      (structuralConsumptionsHeld_of_machineWellFormed image before wf f.node h.member
        f.parent mem target f.result.nextState)
  · rw [← h.input]; exact effects.acquire
  · rw [← h.input]; exact effects.timers
  · rw [← h.input]; exact effects.wire

theorem allocated (h : Called image body m before a b f)
    (wf : MachineWellFormed image before) :
    AllocatesChildrenInOrder f.node f.result.children before (commit image before b f) := by
  obtain ⟨seq, distinct, fresh, _⟩ := h.allocation wf
  refine ⟨seq, distinct, fresh, rfl, ?_, ?_⟩
  · simpa [commit] using h.output.2
  · intro other ne; simp [commit, ne]

/-- The role need not supply a post-state invariant. Recover the source
    inventory from the structural delta, then all target holds from the
    preserved owner/store correspondence. -/
theorem preserve (laws : Laws image body) (h : Called image body m before a b f)
    (wf : MachineWellFormed image before) (effects : Effects image before f) (cut : Option Nat)
    (least : IsLeastEligible (FelSpec.Eligible image.stopTimeNs cut) f.parent before.pending) :
    Step image (graph body) cut before f (commit image before b f) := by
  have valid := h.valid effects.channels
  have alloc := allocated h wf
  have applied := applies h wf least.1 effects
  have result := materializeScalarResult_available image (graph body) laws.ids laws.oracle
    laws.targets laws.descriptors f.node h.member f.parent f.result before wf least.1
    valid.2.1 h.transition alloc.1 alloc.2.1 alloc.2.2.1 applied.2.2.2.2.1.1
    applied.2.2.2.2.2.1 effects.owners applied.2.2.2.2.2.2.1 applied.2.2.2.2.2.2.2
  dsimp only at result
  rw [← committed h] at result
  exact ⟨⟨least, result.1⟩, result.2, valid, h.input, applied, alloc, rfl, rfl, rfl⟩

end DispatchProof
