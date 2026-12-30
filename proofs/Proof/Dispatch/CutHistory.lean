import Proof.Dispatch.CutMap
import Proof.Dispatch.InFlight

/-! The prefix of an execution suffices to justify the first cut.
No hypothesis about a later handler, or about the cut map itself, is
needed to prove that an actual first shortening passes the filter. -/

namespace DispatchProof

open DaysExecutor DispatchSpec

variable {S : StateFamily} {image : SimulationImage S} {counter : Counter S} {course : Course}
  {s : MachineState S} {n : NodeDescriptor} {e b : Event} {r : TransitionResult S n.kind}
  {parents emitted : List Event} {p j k : Nat} {cut : Option Nat}

theorem Ahead.passed (ahead : Ahead image counter course s p k) (lt : (course p).idxOf j < k) :
    PassedAt image counter course s p j :=
  ⟨⟨ahead.issued, fun m mem holds => lt.le.trans (ahead.waits m mem holds),
    fun a mem arrives same => lt.le.trans (ahead.comes a mem arrives same), ahead.over⟩,
    fun a mem arrives same => Nat.lt_of_lt_of_le lt (ahead.comes a mem arrives same)⟩

/-- An emitted event either still awaits dispatch or has run. Keep
the position of its sender if this is switch traffic for a data ID. -/
structure SentFrom (image : SimulationImage S) (counter : Counter S) (course : Course)
    (s : MachineState S) (b : Event) : Prop where
  when : b ∈ s.pending ∨ ∀ a ∈ s.pending, b.key < a.key
  whereFrom : (image.packetIdentity b.payload).kind = .data → HasRole image b.key.originNode .switch →
    PassedAt image counter course s b.payload b.key.originNode

structure CutHistory (image : SimulationImage S) (counter : Counter S) (course : Course)
    (s : MachineState S) (parents emitted : List Event) : Prop where
  flight : InFlight image s
  origin : ∀ b ∈ image.initialEvents ++ emitted, b.kind ≠ .retransmissionTimeout →
    SentFrom image counter course s b
  covered : ∀ b ∈ s.pending, b ∈ image.initialEvents ++ emitted
  held : ∀ m ∈ image.nodes, ∀ state, stateAt? image m = some state → ∀ p ∈ state.wireCopies,
    PassedAt image counter course s p m.id
  called : ∀ a ∈ parents, (∀ c ∈ s.pending, a.key < c.key) ∧
    (a.kind = .remoteArrival → PassedAt image counter course s a.payload a.target)

namespace CutHistory

/-- The initial port positions and link origins are facts about the
image. A transmitter is behind the arrival with which it is paired. -/
theorem initial (flight : InFlight image s)
    (same : ∀ b, b ∈ s.pending ↔ b ∈ image.initialEvents)
    (states : ∀ m ∈ image.nodes, stateAt? image m = some (s.localState m))
    (on : OnCourse image course s) (issued : Issued image counter s) (booked : Booked image counter s)
    (gone : ∀ b ∈ s.pending, Gone image counter course s b)
    (served : ∀ m ∈ image.nodes, ∀ p ∈ (s.localState m).committedService,
      ∃ b ∈ s.pending, b.kind = .txComplete ∧ b.target = m.id ∧ b.payload = p)
    (link : ∀ b ∈ image.initialEvents, b.kind ≠ .retransmissionTimeout →
      (image.packetIdentity b.payload).kind = .data → HasRole image b.key.originNode .switch →
      b.kind = .txComplete ∨ b.kind = .remoteArrival ∧ After course b.payload b.key.originNode b.target) :
    CutHistory image counter course s [] [] := by
  refine ⟨flight, ?_, by simpa using fun a => (same a).mp, ?_, by simp⟩
  · intro b mem real
    rw [List.append_nil] at mem
    have here := (same b).mpr mem
    refine ⟨.inl here, ?_⟩
    intro data sw
    rcases link b mem real data sw with done | ⟨kind, after⟩
    · rw [flight.localOrigin b here done]
      exact ((gone b here).served done).passed (Nat.lt_succ_self _)
    · exact ((gone b here).came (.inl kind)).passed after.2.2
  · intro m member state found p holds
    rw [states m member] at found
    cases found
    rcases List.mem_append.mp holds with waiting | busy
    · exact PassedAt.queued on issued booked member waiting
    · obtain ⟨b, mem, done, target, id⟩ := served m member p busy
      rw [← id, ← target]
      exact ((gone b mem).served done).passed (Nat.lt_succ_self _)

theorem site (past : CutHistory image counter course s parents emitted)
    (distinct : ∀ p, (course p).Nodup) (on : OnCourse image course s)
    (booked : Booked image counter s)
    (least : IsLeastEligible (FelSpec.Eligible image.stopTimeNs cut) e s.pending)
    (remote : e.kind = .remoteArrival) (port : HasRole image e.target .switch)
    (data : (image.packetIdentity e.payload).kind = .data) :
    CutMap.Site image course e.payload e parents emitted := by
  have here := least.1
  have arrives : Arrives e := .inl remote
  have upstream : ∀ b ∈ image.initialEvents ++ emitted, b.payload = e.payload →
      b.kind ≠ .retransmissionTimeout → CutMap.Upstream image course e.payload e.target b.key.originNode := by
    intro b mem same real sw
    have passed := (past.origin b mem real).whereFrom (by rw [same, data]) sw
    rw [← same]; exact passed.later e here arrives same.symm
  have earlier : ∀ b ∈ image.initialEvents ++ emitted, CutMap.Earlier image course e.payload e b := by
    intro b mem same real
    refine ⟨upstream b mem same real, ?_⟩
    rcases (past.origin b mem real).when with pending | before
    · have unique : Arrives b → b = e := fun came => on.single b pending e here came arrives same
      cases kind : b.kind with
      | remoteArrival =>
        obtain rfl := unique (.inl kind)
        exact .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))
      | packetArrival =>
        obtain rfl := unique (.inr kind)
        rw [remote] at kind; cases kind
      | pacingTimer =>
        have clocked : Books image b := ⟨kind, .inl (by rw [same, data])⟩
        exact absurd same.symm ((booked.unused b pending clocked).2 e here arrives)
      | retransmissionTimeout => exact absurd kind real
      | txReady => exact .inl rfl
      | txComplete => exact .inr (.inr (.inr ⟨rfl, past.flight.sibling on least remote data pending kind same⟩))
    · exact .inr (.inl (before e here))
  refine ⟨data, remote, rfl, port, by rw [past.flight.phases _ here, remote],
    upstream e (past.covered e here) rfl (by rw [remote]; decide), distinct _,
    (on.flying e here arrives).1, fun b mem => earlier b (List.mem_append_left _ mem),
    fun m member state slot holds _ => (past.held m member state slot _ holds).later e here arrives rfl,
    ?_, fun b mem => earlier b (List.mem_append_right _ mem)⟩
  intro a mem
  obtain ⟨old, passed⟩ := past.called a mem
  refine ⟨old e here, fun came same => ?_⟩
  rw [← same]; exact (passed came).later e here arrives same.symm

/-- A switch sends data or names it in a wake only from a queue
or on an arrival or completion of that packet. -/
def PortUse (image : SimulationImage S) (n : NodeDescriptor) (e : Event)
    (state : RoleState S n.kind) (r : TransitionResult S n.kind) : Prop :=
  n.kind = .switch → ∀ b ∈ r.children, b.kind ≠ .retransmissionTimeout →
    (image.packetIdentity b.payload).kind = .data →
      b.payload ∈ state.serviceQueue ∨ b.payload ∈ r.nextState.serviceQueue ∨
      b.payload = e.payload ∧ (e.kind = .remoteArrival ∨ e.kind = .txComplete)

theorem step (past : CutHistory image counter course s parents emitted)
    (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup) (booked : Booked image counter s)
    (canonical : CanonicalPending s.pending) (member : n ∈ image.nodes) (owner : n.id = e.target)
    (least : IsLeastEligible (FelSpec.Eligible image.stopTimeNs cut) e s.pending)
    (moves : Moves image counter course s n e r)
    (headers : ∀ c ∈ r.children, e.key < c.key ∧ c.key.originNode = n.id ∧ c.key.phase = eventPhase c.kind)
    (pairs : ∀ c ∈ r.children, c.kind = .txComplete →
      ∃ a ∈ r.children, a.kind = .remoteArrival ∧ a.payload = c.payload ∧ c.key.timeNs ≤ a.key.timeNs)
    (starts : ∀ a ∈ r.children, a.kind = .remoteArrival →
      (image.packetIdentity a.payload).kind = .data → e.kind = .txReady)
    (uses : PortUse image n e (s.localState n) r) :
    CutHistory image counter course (materializeScalarResult image n e r s)
      (parents ++ [e]) (emitted ++ r.children) := by
  let s' := materializeScalarResult image n e r s
  have now := past.flight.step moves.before canonical least headers (fun c child kind =>
    (moves.starts c child kind).1) pairs starts
  have after : ∀ a ∈ s'.pending, e.key < a.key :=
    strictly_later_pending canonical least fun c mem => (headers c mem).1
  have keep : ∀ {p i}, PassedAt image counter course s p i → PassedAt image counter course s' p i :=
    fun h => h.step distinct canonical member least.1 owner moves
  have received : e.kind = .remoteArrival → PassedAt image counter course s' e.payload e.target := by
    intro arrived
    have gone := Gone.of moves.before moves.known booked least.1 (fun done => by rw [arrived] at done; cases done)
    exact PassedAt.received gone (.inl arrived) distinct canonical member least.1 owner moves
  have older : ∀ {b : Event}, (∀ a ∈ s.pending, b.key < a.key) → ∀ a ∈ s'.pending, b.key < a.key :=
    fun old a mem => EventKey.lt_trans (old e least.1) (after a mem)
  refine ⟨now, ?_, ?_, fun m listed state slot p held => keep (past.held m listed state slot p held), ?_⟩
  · intro b mem real
    rw [← List.append_assoc] at mem
    rcases List.mem_append.mp mem with was | child
    · obtain ⟨pending | before, source⟩ := past.origin b was real
      · refine ⟨?_, fun data sw => keep (source data sw)⟩
        by_cases eq : b = e
        · subst b; exact .inr after
        · exact .inl (non_timer_stays pending eq real)
      · exact ⟨.inr (older before), fun data sw => keep (source data sw)⟩
    · refine ⟨.inl ((mem_insertEvents_iff ..).mpr (.inl child)), ?_⟩
      intro data sw
      have fromHere := (headers b child).2.1
      rw [fromHere] at sw ⊢
      obtain ⟨m, inNodes, id, role⟩ := sw
      have eq : m = n := List.inj_on_of_nodup_map ids inNodes member id
      subst m
      rcases uses role b child real data with old | waiting | ⟨id, arrived | done⟩
      · exact keep (PassedAt.queued moves.before moves.known booked member old)
      · exact PassedAt.queued moves.course moves.issued (booked.step canonical member least.1 moves)
          member (by simpa [materializeScalarResult] using waiting)
      · rw [id, owner]; exact received arrived
      · have prev := past.origin e (past.covered e least.1) (by rw [done]; decide)
        rw [id, owner, ← past.flight.localOrigin e least.1 done]
        apply keep
        exact prev.whereFrom (id ▸ data)
          ⟨n, member, owner.trans (past.flight.localOrigin e least.1 done).symm, role⟩
  · intro b mem
    rw [← List.append_assoc]
    rcases pending_after canonical b mem with new | ⟨old, _⟩
    · exact List.mem_append_right _ new
    · exact List.mem_append_left _ (past.covered b old)
  · intro a mem
    rcases List.mem_append.mp mem with old | last
    · obtain ⟨lt, passed⟩ := past.called a old
      exact ⟨older lt, fun k => keep (passed k)⟩
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨after, received⟩

end CutHistory

end DispatchProof
