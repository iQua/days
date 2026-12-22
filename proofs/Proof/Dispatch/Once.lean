import Proof.Dispatch.Fresh
import Proof.Dispatch.Sound

/-! # A packet is served at an LP, and arrives there, at most once

A packet moves along its course and its id is never used again. So after an LP
served a packet, the packet waits and arrives only at later LPs of its course.
`Ahead` states that, and `Ahead.step` proves once that every arm keeps it.
`Moves` collects what an arm has proved about its call at that point.

A value per packet and LP is thus fixed for a run: the CE bit with which a
packet leaves a queue, and the HPCC record with which it arrives. -/

namespace DispatchProof

open DaysExecutor DispatchSpec

variable {S : StateFamily}

/-- The packet `p` was issued, and it waits and arrives only at position `k` of
    its course or later. -/
structure Ahead (image : SimulationImage S) (counter : Counter S) (course : Course) (s : MachineState S)
    (p k : Nat) : Prop where
  issued : Below image counter s p
  waits : ∀ m ∈ image.nodes, p ∈ (s.localState m).serviceQueue → k ≤ (course p).idxOf m.id
  comes : ∀ b ∈ s.pending, Arrives b → b.payload = p → k ≤ (course p).idxOf b.target

/-- What the event `e` says about its packet for the rest of the run: after a
    service at an LP the packet is past it, and after an arrival not before it. -/
structure Gone (image : SimulationImage S) (counter : Counter S) (course : Course) (s : MachineState S)
    (e : Event) : Prop where
  served : e.kind = .txComplete → Ahead image counter course s e.payload ((course e.payload).idxOf e.target + 1)
  came : Arrives e → Ahead image counter course s e.payload ((course e.payload).idxOf e.target)

/-- **What an arm has proved about its finished call** at LP `n`, for event `e`:
    its `Travels`, the field `starts` of its `Keeps`, and the invariant of the
    states before and after the call. `new` is the one further fact: an id that was unused
    was never issued. -/
structure Moves (image : SimulationImage S) (counter : Counter S) (course : Course) (s : MachineState S)
    (n : NodeDescriptor) (e : Event) (r : TransitionResult S n.kind) : Prop where
  travels : Travels image course s n e r
  new : ∀ p, (p ∈ r.nextState.serviceQueue ∨ ∃ c ∈ r.children, Arrives c ∧ c.payload = p) →
    Unused image s p → ¬Below image counter s p
  starts : ∀ c ∈ r.children, c.kind = .txComplete → c.target = n.id ∧
    c.payload ∈ r.nextState.committedService ∧ c.payload ∈ (s.localState n).serviceQueue
  grows : counter (s.localState n) ≤ counter r.nextState
  copies : r.nextState.wireCopies.Nodup
  before : OnCourse image course s
  course : OnCourse image course (materializeScalarResult image n e r s)
  issued : Issued image counter (materializeScalarResult image n e r s)

variable {image : SimulationImage S} {counter : Counter S} {course : Course} {s : MachineState S}
  {n : NodeDescriptor} {e : Event} {r : TransitionResult S n.kind}

theorem Below.step {p : Nat} (below : Below image counter s p)
    (grows : counter (s.localState n) ≤ counter r.nextState) :
    Below image counter (materializeScalarResult image n e r s) p := by
  intro m declared owner
  by_cases eq : m = n
  · subst eq
    simpa [materializeScalarResult] using (below m declared owner).trans_le grows
  · simpa [materializeScalarResult, eq] using below m declared owner

/-- **Every arm keeps `Ahead`** for every packet. -/
theorem Ahead.step {p k : Nat} (ahead : Ahead image counter course s p k)
    (distinct : ∀ p, (course p).Nodup) (canonical : CanonicalPending s.pending)
    (member : n ∈ image.nodes) (live : e ∈ s.pending) (target : n.id = e.target)
    (moves : Moves image counter course s n e r) :
    Ahead image counter course (materializeScalarResult image n e r s) p k := by
  refine ⟨ahead.issued.step moves.grows, ?_, ?_⟩
  · intro m declared waits
    by_cases eq : m = n
    · subst eq
      have waits : p ∈ r.nextState.serviceQueue := by simpa [materializeScalarResult] using waits
      rcases moves.travels.joins p waits with old | ⟨came, rfl⟩ | ⟨unused, _⟩
      · exact ahead.waits m declared old
      · rw [target]; exact ahead.comes e live came rfl
      · exact absurd ahead.issued (moves.new p (.inl waits) unused)
    · exact ahead.waits m declared (by simpa [materializeScalarResult, eq] using waits)
  · intro b mem came same
    rcases pending_after canonical b mem with child | ⟨old, _⟩
    · subst same
      rcases (moves.travels.leaves b child came).2 with ⟨queued, next⟩ | ⟨unused, _⟩
      · exact (ahead.waits n member queued).trans (next.after (distinct _)).2.2.le
      · exact absurd ahead.issued (moves.new _ (.inr ⟨b, child, came, rfl⟩) unused)
    · exact ahead.comes b old came same

theorem Gone.step {c : Event} (gone : Gone image counter course s c)
    (distinct : ∀ p, (course p).Nodup) (canonical : CanonicalPending s.pending)
    (member : n ∈ image.nodes) (live : e ∈ s.pending) (target : n.id = e.target)
    (moves : Moves image counter course s n e r) :
    Gone image counter course (materializeScalarResult image n e r s) c :=
  ⟨fun kind => (gone.served kind).step distinct canonical member live target moves,
    fun came => (gone.came came).step distinct canonical member live target moves⟩

/-- An event of a state that satisfies the invariant. For a completion, its
    packet is in service at the target. -/
theorem Gone.of {c : Event} (on : OnCourse image course s) (issued : Issued image counter s)
    (pending : c ∈ s.pending)
    (serving : c.kind = .txComplete → ∃ m ∈ image.nodes, m.id = c.target ∧ (s.localState m).wireCopies.Nodup ∧
      c.payload ∈ (s.localState m).committedService) :
    Gone image counter course s c := by
  constructor
  · intro kind
    obtain ⟨m, declared, owner, unique, serves⟩ := serving kind
    have holds : c.payload ∈ (s.localState m).wireCopies := List.mem_append_right _ serves
    refine ⟨issued.held m declared _ holds, fun k dk waits => ?_, fun b mem came same => ?_⟩
    · by_cases eq : m = k
      · subst eq
        exact absurd serves (List.disjoint_of_nodup_append unique waits)
      · rw [← owner]; exact ((on.queued k dk _ waits).1 m declared eq holds).2.2
    · rw [← owner, ← same]; exact ((on.flying b mem came).2 m declared (same ▸ holds)).2.2
  · intro came
    refine ⟨issued.flying c pending came, fun k dk waits => ?_, fun b mem comes same => ?_⟩
    · exact absurd rfl ((on.queued k dk _ waits).2 c pending came)
    · rw [on.single b mem c pending comes came same]

/-- The events that a call emits. -/
theorem Moves.emitted (moves : Moves image counter course s n e r) (member : n ∈ image.nodes)
    {c : Event} (child : c ∈ r.children)
    (pending : c ∈ (materializeScalarResult image n e r s).pending) :
    Gone image counter course (materializeScalarResult image n e r s) c := by
  refine Gone.of moves.course moves.issued pending fun kind => ⟨n, member, ?_⟩
  obtain ⟨owner, serves, _⟩ := moves.starts c child kind
  exact ⟨owner.symm, by simpa [materializeScalarResult] using moves.copies,
    by simpa [materializeScalarResult] using serves⟩

/-- **A packet that waits at an LP was not served there before.** -/
theorem Gone.not_served {c : Event} (gone : Gone image counter course s c) (kind : c.kind = .txComplete)
    (member : n ∈ image.nodes) (owner : c.target = n.id)
    (waits : c.payload ∈ (s.localState n).serviceQueue) : False := by
  have := (gone.served kind).waits n member waits
  rw [owner] at this
  omega

/-- **A packet that an LP sends on did not arrive at the next LP before.** -/
theorem Gone.not_sent {c : Event} (gone : Gone image counter course s c) (came : Arrives c)
    (distinct : ∀ p, (course p).Nodup) (member : n ∈ image.nodes)
    (leaves : c.payload ∈ (s.localState n).serviceQueue ∧ Next course c.payload n.id c.target ∨
      ¬Below image counter s c.payload) : False := by
  rcases leaves with ⟨waits, next⟩ | new
  · have := (gone.came came).waits n member waits
    have := (next.after (distinct _)).2.2
    omega
  · exact new (gone.came came).issued

end DispatchProof
