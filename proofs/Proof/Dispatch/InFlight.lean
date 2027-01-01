import Proof.Dispatch.Passage

/-! A completion can still be pending when the downstream LP has already
shortened its packet. In that case both events have the same time and
the same origin. No ready event can start the next service between them. -/

namespace DispatchProof

open DaysExecutor DispatchSpec FelProof

variable {S : StateFamily} {image : SimulationImage S} {course : Course} {s : MachineState S}
  {n : NodeDescriptor} {e b : Event} {r : TransitionResult S n.kind} {cut : Option Nat}

/-- Both children refer to the same link transmission. -/
def PairedWith (b a : Event) : Prop :=
  a.kind = .remoteArrival ∧ a.payload = b.payload ∧ b.key.timeNs ≤ a.key.timeNs ∧
  b.key.originNode = a.key.originNode

structure InFlight (image : SimulationImage S) (s : MachineState S) : Prop where
  phases : ∀ b ∈ s.pending, b.key.phase = eventPhase b.kind
  localOrigin : ∀ b ∈ s.pending, b.kind = .txComplete → b.key.originNode = b.target
  /-- For feedback as well as data, once the corresponding arrival
      leaves the queue, this completion is due before any later start.
      This weaker timing clause does not require that every remote
      arrival with that payload is a service event. -/
  covered : ∀ b ∈ s.pending, b.kind = .txComplete →
    (∃ a ∈ s.pending, PairedWith b a) ∨ ∀ a ∈ s.pending, b.key.timeNs ≤ a.key.timeNs
  /-- Either the arrival is still pending, or only the completion
      remains and every pending event is at least as late. -/
  paired : ∀ b ∈ s.pending, b.kind = .txComplete → (image.packetIdentity b.payload).kind = .data →
    (∃ a ∈ s.pending, PairedWith b a) ∨
    (∀ a ∈ s.pending, a.kind = .remoteArrival → a.payload ≠ b.payload) ∧
      ∀ a ∈ s.pending, b.key.timeNs ≤ a.key.timeNs

/-- An arrival concurrent with an outstanding transmission of its
    payload cannot be earlier than the completion of that transmission. -/
theorem InFlight.due (flying : InFlight image s) (on : OnCourse image course s)
    (pending : e ∈ s.pending) (arrived : e.kind = .remoteArrival)
    (mem : b ∈ s.pending) (done : b.kind = .txComplete) (same : b.payload = e.payload) :
    b.key.timeNs ≤ e.key.timeNs := by
  rcases flying.covered b mem done with ⟨a, held, remote, id, le, _⟩ | first
  · obtain rfl := on.single a held e pending (.inl remote) (.inl arrived) (id.trans same)
    exact le
  · exact first e pending

theorem InFlight.sibling (flying : InFlight image s) (on : OnCourse image course s)
    (least : IsLeastEligible (FelSpec.Eligible image.stopTimeNs cut) e s.pending)
    (arrived : e.kind = .remoteArrival) (data : (image.packetIdentity e.payload).kind = .data)
    (mem : b ∈ s.pending) (done : b.kind = .txComplete) (same : b.payload = e.payload) :
    b.key.timeNs = e.key.timeNs ∧ b.key.originNode = e.key.originNode := by
  rcases flying.paired b mem done (by rw [same, data]) with ⟨a, held, remote, id, le, origin⟩ | ⟨gone, _⟩
  · obtain rfl := on.single a held e least.1 (.inl remote) (.inl arrived) (id.trans same)
    exact ⟨Nat.le_antisymm le (time_le (least.2.2 b mem (due_before least.2.1 le))), origin⟩
  · exact absurd same.symm (gone e least.1 arrived)

theorem InFlight.step (flying : InFlight image s) (on : OnCourse image course s)
    (canonical : CanonicalPending s.pending)
    (least : IsLeastEligible (FelSpec.Eligible image.stopTimeNs cut) e s.pending)
    (headers : ∀ c ∈ r.children, e.key < c.key ∧ c.key.originNode = n.id ∧ c.key.phase = eventPhase c.kind)
    (localChild : ∀ c ∈ r.children, c.kind = .txComplete → c.target = n.id)
    (pairs : ∀ c ∈ r.children, c.kind = .txComplete →
      ∃ a ∈ r.children, a.kind = .remoteArrival ∧ a.payload = c.payload ∧ c.key.timeNs ≤ a.key.timeNs)
    (starts : ∀ a ∈ r.children, a.kind = .remoteArrival →
      (image.packetIdentity a.payload).kind = .data → e.kind = .txReady) :
    InFlight image (materializeScalarResult image n e r s) := by
  let s' := materializeScalarResult image n e r s
  have after := @pending_after _ image s n e r canonical
  have later : ∀ a ∈ s'.pending, e.key.timeNs ≤ a.key.timeNs :=
    fun a mem => time_le (EventKey.lt_implies_le
      (strictly_later_pending canonical least (fun c child => (headers c child).1) a mem))
  have sent : ∀ b ∈ r.children, b.kind = .txComplete → ∃ a ∈ s'.pending, PairedWith b a := by
    intro b child done
    obtain ⟨a, emitted, remote, same, le⟩ := pairs b child done
    exact ⟨a, (mem_insertEvents_iff ..).mpr (.inl emitted), remote, same, le,
      (headers b child).2.1.trans (headers a emitted).2.1.symm⟩
  refine ⟨fun b mem => ?_, fun b mem done => ?_, fun b mem done => ?_, fun b mem done data => ?_⟩
  · rcases after b mem with child | ⟨old, _⟩
    · exact (headers b child).2.2
    · exact flying.phases b old
  · rcases after b mem with child | ⟨old, _⟩
    · exact (headers b child).2.1.trans (localChild b child done).symm
    · exact flying.localOrigin b old done
  · rcases after b mem with child | ⟨old, _⟩
    · exact .inl (sent b child done)
    rcases flying.covered b old done with ⟨a, held, pair⟩ | first
    · by_cases same : a = e
      · subst a; exact .inr fun c h => pair.2.2.1.trans (later c h)
      · exact .inl ⟨a, non_timer_stays held same (by rw [pair.1]; decide), pair⟩
    · exact .inr fun c h => (first e least.1).trans (later c h)
  rcases after b mem with child | ⟨old, ne⟩
  · exact .inl (sent b child done)
  -- Once the arrival has run, phase 1 of the completion blocks phase 2.
  have last : b.key.timeNs ≤ e.key.timeNs →
      (∀ a ∈ s.pending, a.kind = .remoteArrival → a.payload = b.payload → a = e) →
      (∀ a ∈ s'.pending, a.kind = .remoteArrival → a.payload ≠ b.payload) ∧
        ∀ a ∈ s'.pending, b.key.timeNs ≤ a.key.timeNs := by
    intro low unique
    refine ⟨?_, fun a held => low.trans (later a held)⟩
    intro a held remote same
    rcases after a held with new | ⟨was, other⟩
    · have ready := starts a new remote (same ▸ data)
      have le := least.2.2 b old (due_before least.2.1 low)
      have phase : e.key.phase ≤ b.key.phase := by
        rcases le with lt | ⟨_, lt | ⟨eq, _⟩⟩
        · exact absurd lt (Nat.not_lt_of_le low)
        · exact lt.le
        · exact eq.le
      rw [flying.phases e least.1, flying.phases b old, ready, done] at phase
      exact absurd phase (by decide)
    · exact other (unique a was remote same)
  rcases flying.paired b old done data with ⟨a, held, pair⟩ | ⟨gone, low⟩
  · by_cases same : a = e
    · subst a
      exact .inr (last pair.2.2.1 fun c inside remote id =>
        on.single c inside e held (.inl remote) (.inl pair.1) (id.trans pair.2.1.symm))
    · exact .inl ⟨a, non_timer_stays held same (by rw [pair.1]; decide), pair⟩
  · exact .inr (last (low e least.1) fun a held remote id => absurd id (gone a held remote))

end DispatchProof
