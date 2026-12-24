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

/-- The kinds of packets that a pacing timer carries for later: the data packet of the
    next tick, which the tick before made and stored, and the notice of a stage. A
    queue pair's token is neither. -/
def Deferred (kind : PacketKind) : Prop := kind = .data ∨ kind = .stageNotify

/-- **The packet of an event that starts at an LP.** An arrival at the source puts data into its queue, at the
    start of the course. A pacing timer carries the token of a queue pair, or a packet for later. -/
structure Begins (image : SimulationImage S) (course : Course) (e : Event) : Prop where
  source : e.kind = .packetArrival → (image.packetIdentity e.payload).kind = .data ∧ (course e.payload).head? = some e.target
  timer : e.kind = .pacingTimer → (image.packetIdentity e.payload).kind = .rocePacingTimer ∨
    Deferred (image.packetIdentity e.payload).kind

/-- A pacing timer that carries a packet for later. -/
def Books (image : SimulationImage S) (e : Event) : Prop :=
  e.kind = .pacingTimer ∧ Deferred (image.packetIdentity e.payload).kind

/-- **A booked packet is in no queue, in no service and on no link**, and one timer
    carries it. -/
structure Booked (image : SimulationImage S) (counter : Counter S) (s : MachineState S) : Prop where
  issued : ∀ b ∈ s.pending, Books image b → Below image counter s b.payload
  unused : ∀ b ∈ s.pending, Books image b → Unused image s b.payload
  single : ∀ a ∈ s.pending, ∀ b ∈ s.pending, Books image a → Books image b → a.payload = b.payload → a = b

/-- The packet `p` was issued, and it waits and arrives only at position `k` of
    its course or later. No timer carries it any more. -/
structure Ahead (image : SimulationImage S) (counter : Counter S) (course : Course) (s : MachineState S)
    (p k : Nat) : Prop where
  issued : Below image counter s p
  waits : ∀ m ∈ image.nodes, p ∈ (s.localState m).serviceQueue → k ≤ (course p).idxOf m.id
  comes : ∀ b ∈ s.pending, Arrives b → b.payload = p → k ≤ (course p).idxOf b.target
  over : ∀ b ∈ s.pending, Books image b → b.payload ≠ p

/-- What the event `e` says about its packet for the rest of the run: after a
    service at an LP the packet is past it, and after an arrival not before it. -/
structure Gone (image : SimulationImage S) (counter : Counter S) (course : Course) (s : MachineState S)
    (e : Event) : Prop where
  served : e.kind = .txComplete → Ahead image counter course s e.payload ((course e.payload).idxOf e.target + 1)
  came : Arrives e → Ahead image counter course s e.payload ((course e.payload).idxOf e.target)
  timed : Books image e → Below image counter s e.payload

/-- **What an arm has proved about its finished call** at LP `n`, for event `e`:
    its `Travels`, the field `starts` of its `Keeps`, and the invariant of the
    states before and after the call. Three further facts say where new packets
    come from. A packet that starts at this LP has a new id (`joins`, `sends`), or
    the event was its timer. A timer carries a new packet, or the packet of the
    event once more (`books`). -/
structure Moves (image : SimulationImage S) (counter : Counter S) (course : Course) (s : MachineState S)
    (n : NodeDescriptor) (e : Event) (r : TransitionResult S n.kind) : Prop where
  travels : Travels image course s n e r
  joins : ∀ p ∈ r.nextState.serviceQueue, Unused image s p →
    ¬Below image counter s p ∨ Books image e ∧ p = e.payload
  sends : ∀ c ∈ r.children, Arrives c → Unused image s c.payload →
    ¬Below image counter s c.payload ∨ Books image e ∧ c.payload = e.payload
  books : ∀ c ∈ r.children, Books image c →
    (¬Below image counter s c.payload ∧ Below image counter (materializeScalarResult image n e r s) c.payload ∨
      Books image e ∧ c.payload = e.payload) ∧
    c.payload ∉ r.nextState.wireCopies ∧ (∀ b ∈ r.children, Arrives b → b.payload ≠ c.payload) ∧
    ∀ b ∈ r.children, Books image b → b.payload = c.payload → b = c
  starts : ∀ c ∈ r.children, c.kind = .txComplete → c.target = n.id ∧
    c.payload ∈ r.nextState.committedService ∧ (c.payload ∈ (s.localState n).serviceQueue ∨ Unused image s c.payload)
  begins : ∀ c ∈ r.children, Begins image course c
  grows : counter (s.localState n) ≤ counter r.nextState
  copies : r.nextState.wireCopies.Nodup
  before : OnCourse image course s
  known : Issued image counter s
  course : OnCourse image course (materializeScalarResult image n e r s)
  issued : Issued image counter (materializeScalarResult image n e r s)

/-- The token of a queue pair is no packet for later. -/
theorem not_deferred {kind : PacketKind} (token : kind = .rocePacingTimer) : ¬Deferred kind := by
  rintro (data | notice) <;> rw [token] at * <;> contradiction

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

/-- An id that was never issued is unused. -/
theorem Issued.fresh {p : Nat} (issued : Issued image counter s) (new : ¬Below image counter s p) :
    Unused image s p :=
  ⟨fun m declared held => new (issued.held m declared p held),
    fun b mem came eq => new (eq ▸ issued.flying b mem came)⟩

/-- **Every arm keeps `Booked`.** -/
theorem Booked.step (booked : Booked image counter s) (canonical : CanonicalPending s.pending)
    (member : n ∈ image.nodes) (live : e ∈ s.pending) (moves : Moves image counter course s n e r) :
    Booked image counter (materializeScalarResult image n e r s) := by
  have pending := @pending_after _ image s n e r canonical
  -- A packet that this LP lets go of and that was unused stays unused.
  have stays : ∀ p, Unused image s p → p ∉ r.nextState.wireCopies →
      (∀ b ∈ r.children, Arrives b → b.payload ≠ p) →
      Unused image (materializeScalarResult image n e r s) p := by
    refine fun p unused away sent => ⟨fun m declared held => ?_, fun b mem came => ?_⟩
    · by_cases eq : m = n
      · subst eq; exact away (by simpa [materializeScalarResult] using held)
      · exact unused.1 m declared (by simpa [materializeScalarResult, eq] using held)
    · exact (pending b mem).elim (fun child => sent b child came) fun old => unused.2 b old.1 came
  have child : ∀ c ∈ r.children, Books image c → Unused image s c.payload := fun c mem is =>
    (moves.books c mem is).1.elim (fun new => moves.known.fresh new.1)
      fun again => again.2 ▸ booked.unused e live again.1
  -- No child carries the packet of another timer.
  have apart : ∀ c ∈ r.children, Books image c → ∀ b ∈ s.pending, b ≠ e → Books image b →
      c.payload ≠ b.payload := by
    intro c mem is b old other books same
    rcases (moves.books c mem is).1 with ⟨new, _⟩ | ⟨tick, eq⟩
    · exact new (same ▸ booked.issued b old books)
    · exact other (booked.single b old e live books tick (same.symm.trans eq))
  refine ⟨fun b mem is => ?_, fun b mem is => ?_, fun a ma b mb ia ib same => ?_⟩
  · rcases pending b mem with new | ⟨old, _⟩
    · rcases (moves.books b new is).1 with ⟨_, below⟩ | ⟨tick, eq⟩
      · exact below
      · rw [eq]; exact (booked.issued e live tick).step moves.grows
    · exact (booked.issued b old is).step moves.grows
  · rcases pending b mem with new | ⟨old, other⟩
    · obtain ⟨_, away, sent, _⟩ := moves.books b new is
      exact stays _ (child b new is) away sent
    · have unused := booked.unused b old is
      have below := booked.issued b old is
      have sent : ∀ c ∈ r.children, Arrives c → c.payload ≠ b.payload := fun c child came same => by
        rcases moves.sends c child came (same ▸ unused) with new | ⟨tick, eq⟩
        · exact new (same ▸ below)
        · exact other (booked.single b old e live is tick (same.symm.trans eq))
      refine stays _ unused (fun held => ?_) sent
      rcases List.mem_append.mp held with waits | serves
      · rcases moves.joins _ waits unused with new | ⟨tick, eq⟩
        · exact new below
        · exact other (booked.single b old e live is tick eq)
      · rcases moves.travels.serves _ serves with held | ⟨c, child, came, same⟩
        · exact unused.1 n member held
        · exact sent c child came same
  · rcases pending a ma with na | ⟨oa, ea⟩ <;> rcases pending b mb with nb | ⟨ob, eb⟩
    · exact (moves.books b nb ib).2.2.2 a na ia same
    · exact absurd same (apart a na ia b ob eb ib)
    · exact absurd same.symm (apart b nb ib a oa ea ia)
    · exact booked.single a oa b ob ia ib same

/-- **Every arm keeps `Ahead`** for every packet. -/
theorem Ahead.step {p k : Nat} (ahead : Ahead image counter course s p k)
    (distinct : ∀ p, (course p).Nodup) (canonical : CanonicalPending s.pending)
    (member : n ∈ image.nodes) (live : e ∈ s.pending) (target : n.id = e.target)
    (moves : Moves image counter course s n e r) :
    Ahead image counter course (materializeScalarResult image n e r s) p k := by
  refine ⟨ahead.issued.step moves.grows, ?_, ?_, ?_⟩
  · intro m declared waits
    by_cases eq : m = n
    · subst eq
      have waits : p ∈ r.nextState.serviceQueue := by simpa [materializeScalarResult] using waits
      rcases moves.travels.joins p waits with old | ⟨came, rfl⟩ | ⟨unused, _⟩
      · exact ahead.waits m declared old
      · rw [target]; exact ahead.comes e live came rfl
      · rcases moves.joins p waits unused with new | ⟨tick, rfl⟩
        · exact absurd ahead.issued new
        · exact absurd rfl (ahead.over e live tick)
    · exact ahead.waits m declared (by simpa [materializeScalarResult, eq] using waits)
  · intro b mem came same
    rcases pending_after canonical b mem with child | ⟨old, _⟩
    · subst same
      rcases (moves.travels.leaves b child came).2 with ⟨queued, next⟩ | ⟨unused, _⟩
      · exact (ahead.waits n member queued).trans (next.after (distinct _)).2.2.le
      · rcases moves.sends b child came unused with new | ⟨tick, eq⟩
        · exact absurd ahead.issued new
        · exact absurd eq.symm (ahead.over e live tick)
    · exact ahead.comes b old came same
  · intro b mem is same
    rcases pending_after canonical b mem with child | ⟨old, _⟩
    · rcases (moves.books b child is).1 with ⟨new, _⟩ | ⟨tick, eq⟩
      · exact new (same ▸ ahead.issued)
      · exact ahead.over e live tick (eq.symm.trans same)
    · exact ahead.over b old is same

theorem Gone.step {c : Event} (gone : Gone image counter course s c)
    (distinct : ∀ p, (course p).Nodup) (canonical : CanonicalPending s.pending)
    (member : n ∈ image.nodes) (live : e ∈ s.pending) (target : n.id = e.target)
    (moves : Moves image counter course s n e r) :
    Gone image counter course (materializeScalarResult image n e r s) c :=
  ⟨fun kind => (gone.served kind).step distinct canonical member live target moves,
    fun came => (gone.came came).step distinct canonical member live target moves,
    fun is => (gone.timed is).step moves.grows⟩

/-- An event of a state that satisfies the invariant. For a completion, its
    packet is in service at the target. -/
theorem Gone.of {c : Event} (on : OnCourse image course s) (issued : Issued image counter s)
    (booked : Booked image counter s) (pending : c ∈ s.pending)
    (serving : c.kind = .txComplete → ∃ m ∈ image.nodes, m.id = c.target ∧ (s.localState m).wireCopies.Nodup ∧
      c.payload ∈ (s.localState m).committedService) :
    Gone image counter course s c := by
  refine ⟨?_, ?_, booked.issued c pending⟩
  · intro kind
    obtain ⟨m, declared, owner, unique, serves⟩ := serving kind
    have holds : c.payload ∈ (s.localState m).wireCopies := List.mem_append_right _ serves
    refine ⟨issued.held m declared _ holds, fun k dk waits => ?_, fun b mem came same => ?_,
      fun b mem is same => (booked.unused b mem is).1 m declared (same ▸ holds)⟩
    · by_cases eq : m = k
      · subst eq
        exact absurd serves (List.disjoint_of_nodup_append unique waits)
      · rw [← owner]; exact ((on.queued k dk _ waits).1 m declared eq holds).2.2
    · rw [← owner, ← same]; exact ((on.flying b mem came).2 m declared (same ▸ holds)).2.2
  · intro came
    refine ⟨issued.flying c pending came, fun k dk waits => ?_, fun b mem comes same => ?_,
      fun b mem is same => (booked.unused b mem is).2 c pending came same.symm⟩
    · exact absurd rfl ((on.queued k dk _ waits).2 c pending came)
    · rw [on.single b mem c pending comes came same]

/-- The events that a call emits. -/
theorem Moves.emitted (moves : Moves image counter course s n e r) (member : n ∈ image.nodes)
    (booked : Booked image counter (materializeScalarResult image n e r s))
    {c : Event} (child : c ∈ r.children)
    (pending : c ∈ (materializeScalarResult image n e r s).pending) :
    Gone image counter course (materializeScalarResult image n e r s) c := by
  refine Gone.of moves.course moves.issued booked pending fun kind => ⟨n, member, ?_⟩
  obtain ⟨owner, serves, _⟩ := moves.starts c child kind
  exact ⟨owner.symm, by simpa [materializeScalarResult] using moves.copies,
    by simpa [materializeScalarResult] using serves⟩

/-- **A packet that waits at an LP was not served there before**, and neither was a packet with a new id. -/
theorem Gone.not_served {c : Event} (gone : Gone image counter course s c) (kind : c.kind = .txComplete)
    (member : n ∈ image.nodes) (owner : c.target = n.id)
    (waits : c.payload ∈ (s.localState n).serviceQueue ∨ ¬Below image counter s c.payload) : False := by
  have := (gone.served kind).waits n member (waits.resolve_right fun new => new (gone.served kind).issued)
  rw [owner] at this
  omega

/-- **A packet that an LP sends on did not arrive at the next LP before.** It waited
    here, it is new, or the event `e` is its timer. -/
theorem Gone.not_sent {c : Event} (gone : Gone image counter course s c) (came : Arrives c)
    (distinct : ∀ p, (course p).Nodup) (member : n ∈ image.nodes) (live : e ∈ s.pending)
    (leaves : c.payload ∈ (s.localState n).serviceQueue ∧ Next course c.payload n.id c.target ∨
      ¬Below image counter s c.payload ∨ Books image e ∧ c.payload = e.payload) : False := by
  rcases leaves with ⟨waits, next⟩ | new | ⟨tick, eq⟩
  · have := (gone.came came).waits n member waits
    have := (next.after (distinct _)).2.2
    omega
  · exact new (gone.came came).issued
  · exact (gone.came came).over e live tick eq.symm

end DispatchProof
