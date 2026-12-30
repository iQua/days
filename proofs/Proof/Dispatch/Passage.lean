import Proof.Dispatch.Once
import Proof.Fel.Set

/-! A queue may hold a packet for several steps. Once the packet has
reached this queue, every later arrival is strictly farther along the
route. This also holds when an arrival drops the packet. -/

namespace DispatchProof

open DaysExecutor DispatchSpec FelProof

variable {S : StateFamily} {image : SimulationImage S} {counter : Counter S} {course : Course}
  {s : MachineState S} {n : NodeDescriptor} {e : Event} {r : TransitionResult S n.kind}
  {p j : Nat} {cut : Option Nat}

structure PassedAt (image : SimulationImage S) (counter : Counter S) (course : Course)
    (s : MachineState S) (p j : Nat) : Prop extends Ahead image counter course s p ((course p).idxOf j) where
  later : ∀ b ∈ s.pending, Arrives b → b.payload = p → (course p).idxOf j < (course p).idxOf b.target

theorem PassedAt.queued (on : OnCourse image course s) (issued : Issued image counter s)
    (booked : Booked image counter s) (member : n ∈ image.nodes) (waiting : p ∈ (s.localState n).serviceQueue) :
    PassedAt image counter course s p n.id := by
  have holds : p ∈ (s.localState n).wireCopies := List.mem_append_left _ waiting
  have away := (on.queued n member p waiting).2
  refine ⟨⟨issued.held n member p holds, ?_, fun b mem came same => absurd same (away b mem came),
    fun b mem tick same => (booked.unused b mem tick).1 n member (same ▸ holds)⟩,
    fun b mem came same => absurd same (away b mem came)⟩
  intro m listed waits
  by_cases eq : n = m
  · rw [eq]
  · exact ((on.queued m listed p waits).1 n member eq holds).2.2.le

theorem PassedAt.step (past : PassedAt image counter course s p j)
    (distinct : ∀ p, (course p).Nodup) (canonical : CanonicalPending s.pending)
    (member : n ∈ image.nodes) (live : e ∈ s.pending) (target : n.id = e.target)
    (moves : Moves image counter course s n e r) :
    PassedAt image counter course (materializeScalarResult image n e r s) p j := by
  refine ⟨past.toAhead.step distinct canonical member live target moves, ?_⟩
  intro b mem came same
  rcases pending_after canonical b mem with child | ⟨old, _⟩
  · subst p
    rcases (moves.travels.leaves b child came).2 with ⟨queued, next⟩ | ⟨unused, _⟩
    · exact Nat.lt_of_le_of_lt (past.waits n member queued) (next.after (distinct _)).2.2
    · rcases moves.sends b child came unused with new | ⟨tick, eq⟩
      · exact absurd past.issued new
      · exact absurd eq.symm (past.over e live tick)
  · exact past.later b old came same

theorem PassedAt.received (past : Gone image counter course s e) (arrived : Arrives e)
    (distinct : ∀ p, (course p).Nodup) (canonical : CanonicalPending s.pending)
    (member : n ∈ image.nodes) (live : e ∈ s.pending) (target : n.id = e.target)
    (moves : Moves image counter course s n e r) :
    PassedAt image counter course (materializeScalarResult image n e r s) e.payload e.target := by
  refine ⟨(past.came arrived).step distinct canonical member live target moves, ?_⟩
  intro b mem came same
  rcases pending_after canonical b mem with child | ⟨old, ne⟩
  · rcases (moves.travels.leaves b child came).2 with ⟨queued, _⟩ | ⟨unused, _⟩
    · exact absurd same.symm ((moves.before.queued n member _ queued).2 e live arrived)
    · exact absurd same.symm (unused.2 e live arrived)
  · exact absurd (moves.before.single b old e live came arrived same) ne

/-- An event that is not later than a due event is due. -/
theorem due_before {stop : Nat} {cut : Option Nat} {a b : Event} (due : FelSpec.Eligible stop cut b)
    (le : a.key.timeNs ≤ b.key.timeNs) : FelSpec.Eligible stop cut a := by
  obtain ⟨within, below⟩ := due
  refine ⟨Nat.le_trans le within, ?_⟩
  cases cut with
  | none => trivial
  | some h => exact (EventKey.lt_timeBoundary_iff ..).mpr (Nat.lt_of_le_of_lt le ((EventKey.lt_timeBoundary_iff ..).mp below))

/-- Eligibility is a prefix, even at a checkpoint boundary. -/
theorem least_before_other {b : Event} (canonical : CanonicalPending s.pending)
    (least : IsLeastEligible (FelSpec.Eligible image.stopTimeNs cut) e s.pending)
    (mem : b ∈ s.pending) (ne : b ≠ e) : e.key < b.key := by
  rcases EventKey.lt_trichotomy e.key b.key with lt | eq | gt
  · exact lt
  · exact absurd (List.inj_on_of_nodup_map (keys_nodup canonical) mem least.1 eq.symm) ne
  · have earlier : b.key.timeNs ≤ e.key.timeNs := gt.elim Nat.le_of_lt (fun h => h.1.le)
    have le := least.2.2 b mem (due_before least.2.1 earlier)
    exact absurd (EventKey.le_antisymm (EventKey.lt_implies_le gt) le)
      (fun eq => EventKey.lt_irrefl _ (eq ▸ gt : e.key < e.key))

theorem strictly_later_pending (canonical : CanonicalPending s.pending)
    (least : IsLeastEligible (FelSpec.Eligible image.stopTimeNs cut) e s.pending)
    (children : ∀ b ∈ r.children, e.key < b.key) :
    ∀ b ∈ (materializeScalarResult image n e r s).pending, e.key < b.key := by
  intro b mem
  rcases pending_after canonical b mem with new | ⟨old, ne⟩
  · exact children b new
  · exact least_before_other canonical least old ne

/-- Only the dispatched event and a cancelled timeout can disappear. -/
theorem non_timer_stays {b : Event} (mem : b ∈ s.pending) (ne : b ≠ e)
    (other : b.kind ≠ .retransmissionTimeout) : b ∈ (materializeScalarResult image n e r s).pending := by
  refine (mem_insertEvents_iff ..).mpr (.inr ?_)
  have there := (List.mem_erase_of_ne ne).mpr mem
  unfold dispatchResidue eraseDispatched
  cases gone : cancelledTimer e r.supersededTimer s.pending with
  | none => exact there
  | some stale =>
    obtain ⟨_, timer, _, carries⟩ := cancelledTimer_spec gone
    exact (List.mem_erase_of_ne fun eq => other ((congrArg Event.kind eq).trans carries.2.2.1)).mpr there

end DispatchProof
