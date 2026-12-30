import Proof.Dispatch.CutHistory

/-! Link the header in the shared Scalar store to the physical copies.
The queued and arriving copies agree with that store. A completion is
allowed to retain the original while the stored header moves on. -/

namespace DispatchProof

open DaysExecutor DispatchSpec

variable {S : StateFamily} {image : SimulationImage S} {course : Course}
  {source : Nat → Option CutSource} {s : MachineState S} {n : NodeDescriptor}
  {e b : Event} {r : TransitionResult S n.kind} {p i : Nat} {x y : Nat → Prop}

/-- Older observations of a packet still upstream of a cut must describe
the original. This matters when Swift rewrites the retained timestamp. -/
def OriginalAt (image : SimulationImage S) (p : Nat) (ds : List PacketDescriptor) : Prop :=
  ∀ d ∈ ds, d.id = p → d.identity = image.packetIdentity p

theorem OriginalAt.install {ds store : List PacketDescriptor} (old : OriginalAt image p store)
    (news : OriginalAt image p ds) :
    OriginalAt image p (ds.foldl (fun acc d => installDescriptor d acc) store) := by
  induction ds generalizing store with
  | nil => exact old
  | cons d ds ih =>
    apply ih _ (fun x mem => news x (List.mem_cons_of_mem _ mem))
    exact install_all (fun i => i.id = p → i = image.packetIdentity p) d store
      (news d (by simp)) old

structure CutState (image : SimulationImage S) (s : MachineState S) (header : Nat → Prop) : Prop where
  active : ∀ p, header p → image.cut p ≠ none ∧
    ∀ port key rest, image.cut p = some (.arrival port key rest) → ∀ a ∈ s.pending, key < a.key
  valid : ∀ a ∈ s.pending, a.kind ≠ .retransmissionTimeout → EventCopyValid image a
  queued : ∀ m ∈ image.nodes, ∀ p ∈ (s.localState m).serviceQueue,
    image.headerAt m.id p = true ↔ header p
  flying : ∀ b ∈ s.pending, Arrives b → (image.headerAt b.key.originNode b.payload = true ↔ header b.payload)
  port : ∀ m ∈ image.nodes, ∀ p ∈ (s.localState m).serviceQueue,
    image.headerAt m.id p = true → m.kind = .switch
  retained : ∀ b ∈ s.pending, ∀ p, image.cut p ≠ some .imported →
    (∀ port key rest, image.cut p = some (.arrival port key rest) → b.key < key) →
    OriginalAt image p s.observedPackets

/-- Exact change of form for an attempt. Losing the last hold can
remove the entry, but a retained header cannot grow back. -/
structure CutChange (image : SimulationImage S) (n : NodeDescriptor) (e : Event)
    (before : RoleState S n.kind) (r : TransitionResult S n.kind)
    (x y held : Nat → Prop) : Prop where
  keeps : ∀ p, x p → held p → y p
  gained : ∀ p, y p → x p ∨ p = e.payload ∧ CutsHere image n e before r
  cut : CutsHere image n e before r → y e.payload

theorem cut_here_key {before : RoleState S n.kind} (h : CutsHere image n e before r) :
    ∃ rest, image.cut e.payload = some (.arrival n.id e.key rest) := by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := h
  unfold SimulationImage.cut
  cases ht : image.trimming with
  | none => simp [ht] at h
  | some t =>
    simp only [ht, Option.bind_some] at h ⊢
    split at h
    · rename_i port key rest eq
      exact ⟨rest, by rw [h.1, h.2, eq]⟩
    · contradiction

theorem header_kind (map : CutMap image course source) (cut : image.cut p ≠ none) (i : NodeId) :
    (image.copyAt i p).kind = .roceTrimmed ↔ image.headerAt i p = true := by
  have data := map.data cut
  unfold SimulationImage.copyAt
  split
  · rename_i ht
    exact absurd (by simp [SimulationImage.cut, ht]) cut
  · split <;> simp_all [PacketIdentity.header]

theorem header_copy (header : image.headerAt i p = true) :
    (image.copyAt i p).kind = .roceTrimmed := by
  unfold SimulationImage.copyAt
  split
  · rename_i ht
    simp [SimulationImage.headerAt, SimulationImage.cut, ht] at header
  · simp [header, PacketIdentity.header]

theorem whole_copy (whole : image.headerAt i p = false) : image.copyAt i p = image.packetIdentity p := by
  unfold SimulationImage.copyAt
  split <;> simp [whole]

namespace CutState

theorem initial (map : CutMap image course source)
    (same : ∀ b, b ∈ s.pending ↔ b ∈ image.initialEvents)
    (states : ∀ m ∈ image.nodes, stateAt? image m = some (s.localState m))
    (empty : s.observedPackets = [])
    (loaded : ∀ p, image.cut p = some .imported ↔ x p) : CutState image s x := by
  have ok := map.initial
  have active : ∀ p, x p → image.cut p = some .imported := fun p => (loaded p).mpr
  refine ⟨fun p seen => ⟨by simp [active p seen], by simp [active p seen]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro b mem real
    unfold InitialCopiesValid at ok
    cases ht : image.trimming with
    | none => simp [EventCopyValid, SimulationImage.cut, ht]
    | some t =>
      rw [ht] at ok
      exact (ok.2.2.1 b ((same b).mp mem) real).1
  · intro m member p waiting
    rw [← loaded]
    unfold InitialCopiesValid at ok
    cases ht : image.trimming with
    | none => simp [SimulationImage.headerAt, SimulationImage.cut, ht]
    | some t =>
      rw [ht] at ok
      rw [(ok.2.2.2 m member _ (states m member) p (List.mem_append_left _ waiting)).1]
      simp [SimulationImage.cut, ht]
  · intro b mem came
    have real : b.kind ≠ .retransmissionTimeout := by rcases came with r | r <;> rw [r] <;> decide
    rw [← loaded]
    unfold InitialCopiesValid at ok
    cases ht : image.trimming with
    | none => simp [SimulationImage.headerAt, SimulationImage.cut, ht]
    | some t =>
      rw [ht] at ok
      rw [(ok.2.2.1 b ((same b).mp mem) real).2.1]
      simp [SimulationImage.cut, ht]

  · intro m member p waiting marked
    unfold InitialCopiesValid at ok
    cases ht : image.trimming with
    | none => simp [SimulationImage.headerAt, SimulationImage.cut, ht] at marked
    | some t =>
      rw [ht] at ok
      obtain ⟨eq, role⟩ := ok.2.2.2 m member _ (states m member) p (List.mem_append_left _ waiting)
      exact role (beq_iff_eq.mp (eq.symm.trans marked))
  · intro _ _ _ _ _
    simp [OriginalAt, empty]

/-- A stored header is past its first cut before each remaining call. -/
theorem service (state : CutState image s x) (pending : e ∈ s.pending)
    (sw : n.kind = .switch) (member : n ∈ image.nodes)
    (waits : p ∈ (s.localState n).serviceQueue) (header : x p) :
    ServiceOrder image n e p := by
  have here := (state.queued n member p waits).mpr header
  unfold ServiceOrder
  cases cut : image.cut p with
  | none => trivial
  | some c =>
    dsimp only
    rw [ite_eq_left here]
    refine ⟨sw, ?_⟩
    cases c with
    | imported => trivial
    | arrival port key rest => exact (state.active p header).2 _ _ _ cut e pending

/-- After a cut, a switch receiving the header must be on the suffix. -/
theorem placed {counter : Counter S} {parents emitted : List Event}
    (map : CutMap image course source) (history : CutHistory image counter course s parents emitted)
    (pending : e ∈ s.pending) (remote : e.kind = .remoteArrival) (sw : HasRole image e.target .switch)
    (member : e.target ∈ course e.payload)
    (incoming : image.headerAt e.key.originNode e.payload = true) :
    image.headerAt e.target e.payload = true := by
  cases cut : image.cut e.payload with
  | none => simp [SimulationImage.headerAt, cut] at incoming
  | some c =>
    rcases map.cases_cut cut with ⟨rfl, _, _⟩ | ⟨a, _, _, rfl, _, site⟩
    · simp [SimulationImage.headerAt, cut]
    · refine CutMap.downstream cut member sw ?_ site.placed
      have after : HasRole image e.key.originNode .switch →
          (course e.payload).idxOf e.key.originNode < (course e.payload).idxOf e.target := by
        intro port
        have prior := history.origin e (history.covered e pending) (by rw [remote]; decide)
        exact (prior.whereFrom site.data port).later e pending (.inl remote) rfl
      simp only [SimulationImage.headerAt, cut, Bool.or_eq_true, beq_iff_eq,
        List.contains_iff_mem, CutMap.mem_suffix] at incoming
      rcases incoming with eq | ⟨_, old, fromPort⟩
      · rw [← eq]; exact (after (eq ▸ site.port)).le
      · exact (Nat.lt_trans old (after fromPort)).le

/-- No change of stored form can affect an earlier queue or a
different pending arrival. Newly placed copies have the form checked
by the wire and the first cut of this ID. -/
theorem step {held : Nat → Prop} {cut : Option Nat}
    (state : CutState image s x) (map : CutMap image course source) (on : OnCourse image course s)
    (canonical : CanonicalPending s.pending) (member : n ∈ image.nodes)
    (least : IsLeastEligible (FelSpec.Eligible image.stopTimeNs cut) e s.pending)
    (headers : ∀ c ∈ r.children, e.key < c.key)
    (observed : ∀ d ∈ r.observedPackets, ObservationAt image e d)
    (wire : WireStepValid image n e (s.localState n) r)
    (change : CutChange image n e (s.localState n) r x y held)
    (waiting : ∀ m ∈ image.nodes, ∀ p ∈ ((materializeScalarResult image n e r s).localState m).serviceQueue, held p)
    (comes : ∀ a ∈ (materializeScalarResult image n e r s).pending, Arrives a → held a.payload) :
    CutState image (materializeScalarResult image n e r s) y := by
  let s' := materializeScalarResult image n e r s
  have later : ∀ b ∈ s'.pending, e.key < b.key := strictly_later_pending canonical least headers
  have active : ∀ p, y p → image.cut p ≠ none ∧
      ∀ port key rest, image.cut p = some (.arrival port key rest) → ∀ a ∈ s'.pending, key < a.key := by
    intro p seen
    rcases change.gained p seen with old | ⟨rfl, shortened⟩
    · obtain ⟨cut, lt⟩ := state.active p old
      exact ⟨cut, fun port key rest yes a mem => EventKey.lt_trans (lt port key rest yes e least.1) (later a mem)⟩
    · obtain ⟨rest, cut⟩ := cut_here_key shortened
      refine ⟨by simp [cut], ?_⟩
      intro i k l atCut
      obtain ⟨rfl, rfl, rfl⟩ := PacketCut.arrival.inj (Option.some.inj (cut.symm.trans atCut))
      exact later
  have intact : ∀ p i k l, image.cut p = some (.arrival i k l) → e.key < k → ¬y p := by
    intro p i k l atCut lt seen
    rcases change.gained p seen with old | ⟨rfl, shortened⟩
    · exact EventKey.lt_irrefl _ (EventKey.lt_trans ((state.active p old).2 i k l atCut e least.1) lt)
    · obtain ⟨_, yes⟩ := cut_here_key shortened
      have eq := (PacketCut.arrival.inj (Option.some.inj (yes.symm.trans atCut))).2.1
      exact EventKey.lt_irrefl _ (eq ▸ lt : k < k)
  have unchanged : ∀ m ∈ image.nodes, ∀ p ∈ (s.localState m).serviceQueue, held p →
      (image.headerAt m.id p = true ↔ y p) := by
    intro m listed p old stored
    rw [state.queued m listed p old]
    refine ⟨fun was => change.keeps p was stored, fun now => ?_⟩
    rcases change.gained p now with was | ⟨rfl, shortened⟩
    · exact was
    · exact absurd rfl ((on.queued m listed _ old).2 e least.1 (.inl shortened.2.2.1))
  refine ⟨active, ?_, ?_, ?_, ?_, ?_⟩
  · intro b mem real
    rcases pending_after canonical b mem with child | ⟨old, _⟩
    · exact (wire.2.2.2.2.2 b child real).1
    · exact state.valid b old real
  · intro m listed p waits
    have stored := waiting m listed p waits
    by_cases eq : m = n
    · subst m
      have now : p ∈ r.nextState.serviceQueue := by simpa [materializeScalarResult] using waits
      by_cases old : p ∈ (s.localState n).serviceQueue
      · exact unchanged n member p old stored
      have new := wire.2.2.2.1.2.1 p now old
      unfold NewCopyValid at new
      cases chosen : image.cut p with
      | none =>
        have no : ¬ y p := fun seen => (active p seen).1 chosen
        simp [SimulationImage.headerAt, chosen, no]
      | some c =>
        simp only [chosen] at new
        split at new
        · rename_i here
          obtain ⟨_, _, remote, rfl, _, _, incoming | shortened⟩ := new
          · have was := (state.flying e least.1 (.inl remote)).mp
              ((header_kind map (by simp [chosen]) _).mp incoming)
            exact iff_of_true here (change.keeps _ was stored)
          · exact iff_of_true here (change.cut shortened)
        · rename_i whole
          refine iff_of_false whole ?_
          cases c with
          | imported => exact False.elim new.2
          | arrival i key l => exact intact p i key l chosen new.2
    · exact unchanged m listed p (by simpa [materializeScalarResult, eq] using waits) stored
  · intro b mem arrived
    have stored := comes b mem arrived
    rcases pending_after canonical b mem with child | ⟨old, ne⟩
    · have real : b.kind ≠ .retransmissionTimeout := by rcases arrived with k | k <;> rw [k] <;> decide
      have carries : b.carriesWire = true := by rcases arrived with k | k <;> simp [Event.carriesWire, k]
      have sent := (wire.2.2.2.2.2 b child real).2.1 carries
      unfold SentCopyValid at sent
      cases chosen : image.cut b.payload with
      | none =>
        have no : ¬ y b.payload := fun seen => (active _ seen).1 chosen
        simp [SimulationImage.headerAt, chosen, no]
      | some c =>
        simp only [chosen] at sent
        obtain ⟨home, sent⟩ := sent
        rw [home]
        split at sent
        · rename_i here
          exact unchanged n member b.payload sent.2.1.2.2.2.1 stored
        · rename_i whole
          refine iff_of_false whole ?_
          cases c with
          | imported => contradiction
          | arrival i key l => exact intact _ i key l chosen sent
    · rw [state.flying b old arrived]
      refine ⟨fun was => change.keeps _ was stored, fun now => ?_⟩
      rcases change.gained _ now with was | ⟨same, shortened⟩
      · exact was
      · exact absurd (on.single b old e least.1 arrived (.inl shortened.2.2.1) same) ne

  · intro m listed p waits marked
    by_cases eq : m = n
    · subst m
      have now : p ∈ r.nextState.serviceQueue := by simpa [materializeScalarResult] using waits
      by_cases old : p ∈ (s.localState n).serviceQueue
      · exact state.port n member p old marked
      have new := wire.2.2.2.1.2.1 p now old
      unfold NewCopyValid at new
      cases chosen : image.cut p with
      | none => simp [SimulationImage.headerAt, chosen] at marked
      | some c =>
        simp only [chosen, marked, ite_true] at new
        exact new.1
    · exact state.port m listed p (by simpa [materializeScalarResult, eq] using waits) marked
  · intro b mem p whole before
    have early : ∀ port key rest, image.cut p = some (.arrival port key rest) → e.key < key :=
      fun i k l cut => EventKey.lt_trans (later b mem) (before i k l cut)
    apply (state.retained e least.1 p whole early).install (ds := r.observedPackets)
    intro d inside id
    have fact := observed d inside
    unfold ObservationAt at fact
    rw [id] at fact
    cases cut : image.cut p with
    | none => simpa only [cut] using fact
    | some c =>
      cases c with
      | imported => exact absurd cut whole
      | arrival i k l =>
        simp only [cut] at fact
        split at fact
        · rename_i here
          obtain ⟨rfl, kind⟩ := here
          have valid := state.valid e least.1 (by rcases kind with h | h <;> rw [h] <;> decide)
          rw [fact, SimulationImage.wirePacket]
          cases atPort : image.headerAt e.key.originNode e.payload with
          | false => exact whole_copy atPort
          | true =>
            simp only [EventCopyValid, cut, atPort, ite_true] at valid
            exact False.elim (EventKey.lt_irrefl _ (EventKey.lt_trans valid.1 (early _ _ _ cut)))
        · exact fact.1

end CutState
end DispatchProof
