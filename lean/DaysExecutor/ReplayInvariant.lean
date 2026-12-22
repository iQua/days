import DaysExecutor.ReplayAlgebra
import DaysExecutor.RoundReplay

namespace DaysExecutor

/-!
Preservation of the structural machine invariant by one scalar-style available event step.

The proof is intentionally independent of reachability.  `AvailableEventStep` already contains the
successful transition result and its structural reference validation; the premises on
the transition relation supply only role, child-key, and descriptor coherence.
-/

theorem canonicalPending_erase
    (event : Event)
    (pending : List Event)
    (hcanonical : CanonicalPending pending) :
    CanonicalPending (pending.erase event) := by
  exact hcanonical.erase event

/-- A successful cancellation removes the least matching carrier, and no
other pending entry except the dispatched event itself. -/
theorem TimerUpdateValid.retirement
    {image : SimulationImage State} {node : NodeDescriptor} {event : Event}
    {state : RoleState State node.kind} {result : TransitionResult State node.kind}
    {pending : List Event} {timer : ArmedTimer}
    (h : TimerUpdateValid image node event state result pending)
    (hp : CanonicalPending pending) (hr : result.supersededTimer = some timer) :
    ∃ stale ∈ pending, timer.carries event.target stale ∧ event.key < stale.key ∧
      (∀ other ∈ pending, timer.carries event.target other → stale.key ≤ other.key) ∧
      ∀ e, e ∈ dispatchResidue event result.supersededTimer pending ↔
        e ≠ event ∧ e ≠ stale ∧ e ∈ pending := by
  have hs := h.2.1
  have ha := h.2.2
  rw [hr] at hs ha ⊢
  cases hc : cancelledTimer event (some timer) pending with
  | none => simp [hc] at hs
  | some stale =>
    obtain ⟨hm, _, heq, hmatch⟩ := cancelledTimer_spec hc
    cases heq
    refine ⟨stale, hm, hmatch, ha stale (by simp [hc]),
      fun _ ho hto => cancelledTimer_least hp hc ho hto, ?_⟩
    intro e
    rw [mem_dispatchResidue_iff (canonicalPending_nodup hp), hc]
    simp [ne_eq, eq_comm]

theorem canonicalPending_dispatchResidue {event : Event} {request : Option ArmedTimer}
    {pending : List Event} (h : CanonicalPending pending) :
    CanonicalPending (dispatchResidue event request pending) :=
  (h.erase event).sublist (dispatchResidue_sublist _ _ _)

theorem freshEventKeys_dispatchResidue {event : Event} {request : Option ArmedTimer}
    {children pending : List Event} (h : FreshEventKeys children (pending.erase event)) :
    FreshEventKeys children (dispatchResidue event request pending) :=
  fun child hc other ho => h child hc other (mem_erase_of_mem_dispatchResidue ho)

private theorem mem_installDescriptor
    (candidate inserted : PacketDescriptor)
    (store : List PacketDescriptor)
    (compatible : ∀ d ∈ store, inserted.id = d.id → inserted.identity = d.identity) :
    candidate ∈ installDescriptor inserted store →
      candidate = inserted ∨ candidate ∈ store := by
  induction store with
  | nil =>
      simp [installDescriptor]
  | cons head tail ih =>
      simp only [installDescriptor]
      split
      · rename_i hid
        intro hmem
        rcases List.mem_cons.mp hmem with rfl | htail
        · cases ce : head.ecnMarked with
          | false =>
            left
            change head.identity.toDescriptor inserted.ecnMarked = inserted
            rw [← compatible head List.mem_cons_self hid, PacketDescriptor.toDescriptor_identity]
          | true =>
            right
            change head.identity.toDescriptor true ∈ head :: tail
            rw [← ce]
            exact List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem head htail)
      · split
        · intro hmem
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact Or.inl rfl
          · exact Or.inr hmem
        · intro hmem
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact Or.inr List.mem_cons_self
          · rcases ih (fun d hd => compatible d (List.mem_cons_of_mem head hd)) hmem with heq | htail
            · exact Or.inl heq
            · exact Or.inr (List.mem_cons_of_mem head htail)

private theorem descriptorListCoherent_install
    (image : SimulationImage State)
    (descriptor : PacketDescriptor)
    (store : List PacketDescriptor)
    (hstore : DescriptorListCoherent image store)
    (hdescriptor :
      descriptor.identity = image.packetIdentity descriptor.id) :
    DescriptorListCoherent image (installDescriptor descriptor store) := by
  induction store generalizing descriptor with
  | nil =>
      refine ⟨?_, ?_, ?_⟩
      · simp [installDescriptor]
      · simp [installDescriptor]
      · intro candidate hcandidate
        simp [installDescriptor] at hcandidate
        subst candidate
        exact hdescriptor
  | cons head tail ih =>
      rcases hstore with ⟨hsorted, hnodup, horacle⟩
      have hhead := (List.pairwise_cons.mp hsorted).1
      have htail := (List.pairwise_cons.mp hsorted).2
      have hheadOracle := horacle head List.mem_cons_self
      have htailOracle :
          ∀ candidate ∈ tail,
            candidate.identity = image.packetIdentity candidate.id := by
        intro candidate hcandidate
        exact horacle candidate (List.mem_cons_of_mem head hcandidate)
      simp only [installDescriptor]
      by_cases hid : descriptor.id = head.id
      · simp only [hid, ↓reduceIte]
        refine ⟨List.pairwise_cons.mpr ⟨hhead, htail⟩, hnodup, ?_⟩
        intro candidate hcandidate
        rcases List.mem_cons.mp hcandidate with rfl | hcandidate
        · exact hheadOracle
        · exact htailOracle candidate hcandidate
      · simp only [hid, ↓reduceIte]
        by_cases hle : descriptorLE descriptor head
        · simp only [hle, ↓reduceIte]
          have hdescriptorHead :
              descriptor.id < head.id :=
            Std.lt_of_le_of_ne hle hid
          apply And.intro
          · apply List.pairwise_cons.mpr
            constructor
            · intro candidate hcandidate
              rcases List.mem_cons.mp hcandidate with rfl | hcandidate
              · exact hdescriptorHead
              · have hheadLt := hhead candidate hcandidate
                exact Nat.lt_trans hdescriptorHead hheadLt
            · exact hsorted
          apply And.intro
          · apply List.nodup_cons.mpr
            constructor
            · intro hmemId
              rcases List.mem_cons.mp hmemId with heq | htailMemId
              · exact hid heq
              · rcases List.mem_map.mp htailMemId with
                  ⟨candidate, hcandidate, hcandidateId⟩
                have hheadLtCandidate := hhead candidate hcandidate
                have hheadLtDescriptor : head.id < descriptor.id := by
                  simpa [hcandidateId] using hheadLtCandidate
                exact (Nat.not_lt_of_ge hle) hheadLtDescriptor
            · exact hnodup
          · intro candidate hcandidate
            rcases List.mem_cons.mp hcandidate with rfl | hcandidate
            · exact hdescriptor
            · exact horacle candidate hcandidate
        · simp only [hle, ↓reduceIte]
          have hheadDescriptor : head.id < descriptor.id :=
            Nat.lt_of_not_le hle
          have htailCoherent : DescriptorListCoherent image tail :=
            ⟨htail, (List.nodup_cons.mp hnodup).2, htailOracle⟩
          have hi := ih descriptor htailCoherent hdescriptor
          have compatible : ∀ d ∈ tail, descriptor.id = d.id → descriptor.identity = d.identity := by
            intro d hd heq
            rw [hdescriptor, htailOracle d hd, heq]
          apply And.intro
          · apply List.pairwise_cons.mpr
            constructor
            · intro candidate hcandidate
              rcases mem_installDescriptor candidate descriptor tail compatible hcandidate with
                rfl | hcandidate
              · exact hheadDescriptor
              · exact hhead candidate hcandidate
            · exact hi.1
          apply And.intro
          · apply List.nodup_cons.mpr
            constructor
            · intro hmem
              rcases List.mem_map.mp hmem with
                ⟨candidate, hcandidate, hcandidateId⟩
              rcases mem_installDescriptor candidate descriptor tail compatible hcandidate with
                heq | hcandidate
              · subst candidate
                exact hid hcandidateId
              · exact (List.nodup_cons.mp hnodup).1
                  (List.mem_map.mpr ⟨candidate, hcandidate, hcandidateId⟩)
            · exact hi.2.1
          · intro candidate hcandidate
            rcases List.mem_cons.mp hcandidate with rfl | hcandidate
            · exact hheadOracle
            · exact hi.2.2 candidate hcandidate

theorem descriptorListCoherent_install_many
    (image : SimulationImage State)
    (descriptors : List PacketDescriptor)
    (store : List PacketDescriptor)
    (hstore : DescriptorListCoherent image store)
    (hdescriptors :
      ∀ descriptor ∈ descriptors,
        descriptor.identity = image.packetIdentity descriptor.id) :
    DescriptorListCoherent image
      (descriptors.foldl
        (fun current descriptor => installDescriptor descriptor current)
        store) := by
  induction descriptors generalizing store with
  | nil =>
      exact hstore
  | cons head tail ih =>
      simp only [List.foldl_cons]
      apply ih
      · exact descriptorListCoherent_install image head store hstore
          (hdescriptors head List.mem_cons_self)
      · intro descriptor hdescriptor
        exact hdescriptors descriptor (List.mem_cons_of_mem head hdescriptor)

/-- Every normalized observation has its attempt's original identity. -/
theorem descriptorListCoherent_canonicalize (image : SimulationImage State)
    (ds : List PacketDescriptor)
    (h : ∀ d ∈ ds, d.identity = image.packetIdentity d.id) :
    DescriptorListCoherent image (canonicalizeDescriptors ds) :=
  descriptorListCoherent_install_many image ds [] (by simp [DescriptorListCoherent]) h

/-- If the route never marks a particular attempt, its result is the original unmarked
descriptor, even if other attempts were marked. -/
theorem descriptorListCoherent_unmarked (image : SimulationImage State)
    (ds : List PacketDescriptor)
    (h : ∀ d ∈ ds, d.identity = image.packetIdentity d.id)
    {packet : PacketDescriptor} (hp : packet ∈ canonicalizeDescriptors ds)
    (hclear : ∀ d ∈ ds, d.id = packet.id → d.ecnMarked = false) :
    packet = (image.packetIdentity packet.id).toDescriptor false := by
  have clear := not_congr (canonicalizeDescriptors_marked_iff ds packet.id)
  simp at clear
  rw [← (descriptorListCoherent_canonicalize image ds h).2.2 packet hp,
    ← clear.mpr hclear packet hp rfl, PacketDescriptor.toDescriptor_identity]

theorem childrenOriginSequence_member
    (origin : NodeId)
    (next : Nat)
    (children : List Event)
    (hsequence : ChildrenUseOriginSequence origin next children)
    {child : Event}
    (hchild : child ∈ children) :
    child.key.originNode = origin ∧
      child.key.originSeq < next + children.length := by
  induction children generalizing next with
  | nil =>
      simp at hchild
  | cons head tail ih =>
      rcases hsequence with ⟨hheadOrigin, hheadSeq, htail⟩
      simp only [List.mem_cons] at hchild
      rcases hchild with rfl | hchild
      · simp [hheadOrigin, hheadSeq]
      · rcases ih (next + 1) htail hchild with ⟨horigin, hseq⟩
        constructor
        · exact horigin
        · simp only [List.length_cons]
          omega

theorem allocatedKeys_nodup_after
    (children : List Event)
    (before after : MachineState State)
    (hbefore : before.allocatedKeys.Nodup)
    (hallocates : AllocatesChildrenInOrder node children before after) :
    after.allocatedKeys.Nodup := by
  rw [hallocates.2.2.2.1]
  apply List.nodup_append.mpr
  refine ⟨hbefore, hallocates.2.1, ?_⟩
  intro oldKey hold childKey hchildKey heq
  rcases List.mem_map.mp hchildKey with ⟨child, hchild, hkey⟩
  subst childKey
  apply hallocates.2.2.1 child hchild
  rw [hkey]
  exact hold

theorem allocatedKeys_below_cursor_after
    (image : SimulationImage State)
    (node : NodeDescriptor)
    (children : List Event)
    (before after : MachineState State)
    (hnode : node ∈ image.nodes)
    (hbefore :
      ∀ key ∈ before.allocatedKeys,
        key.originSeq < before.nextOriginSeq key.originNode ∧
          ∃ origin ∈ image.nodes, key.originNode = origin.id)
    (hallocates : AllocatesChildrenInOrder node children before after) :
    ∀ key ∈ after.allocatedKeys,
      key.originSeq < after.nextOriginSeq key.originNode ∧
        ∃ origin ∈ image.nodes, key.originNode = origin.id := by
  intro key hkey
  rw [hallocates.2.2.2.1] at hkey
  rcases List.mem_append.mp hkey with hkeyOld | hkeyNew
  · rcases hbefore key hkeyOld with ⟨hseq, origin, horigin, hkeyOrigin⟩
    constructor
    · by_cases heq : key.originNode = node.id
      · rw [heq] at hseq
        rw [heq, hallocates.2.2.2.2.1]
        exact Nat.lt_of_lt_of_le hseq
          (Nat.le_add_right (before.nextOriginSeq node.id) children.length)
      · rw [hallocates.2.2.2.2.2 key.originNode heq]
        exact hseq
    · exact ⟨origin, horigin, hkeyOrigin⟩
  · rcases List.mem_map.mp hkeyNew with ⟨child, hchild, rfl⟩
    rcases childrenOriginSequence_member node.id
        (before.nextOriginSeq node.id) children hallocates.1 hchild with
      ⟨horigin, hseq⟩
    constructor
    · rw [horigin, hallocates.2.2.2.2.1]
      exact hseq
    · exact ⟨node, hnode, horigin⟩

/-- The first child uses the current origin cursor. Its payload decodes to
that cursor, and allocation advances past it (`deliver` in
`executor/src/scalar/pfc/threshold.rs`, `ChildEmission::emit` in
`executor/src/scalar/switch.rs`, `PayloadId::from_node_sequence` in
`executor/src/event.rs`). -/
theorem AllocatesChildrenInOrder.pfc_cursor
    {image : SimulationImage State} {node : NodeDescriptor} {event child : Event}
    {result : TransitionResult State node.kind} {before after : MachineState State}
    (halloc : AllocatesChildrenInOrder node result.children before after)
    (hvalid : OutOfBandChildrenValid image node event result)
    (hchild : child ∈ result.children) (hpfc : isPfcPayload image child.payload = true) :
    node.kind = .switch ∧ child.key.originSeq = before.nextOriginSeq node.id ∧
    child.payload = before.nextOriginSeq node.id * image.nodes.length + node.id ∧
    child.payload % image.nodes.length = node.id ∧
    child.payload / image.nodes.length = before.nextOriginSeq node.id ∧
    before.nextOriginSeq node.id < after.nextOriginSeq node.id := by
  have hremote := hvalid.2.2.2.1 child hchild hpfc
  obtain ⟨header, hk⟩ : ∃ header, (image.packetIdentity child.payload).kind = .pfc header := by
    cases hk : (image.packetIdentity child.payload).kind <;>
      simp [isPfcPayload, hk, PacketKind.deliveryLane] at hpfc ⊢
  have hc := hvalid.2.2.1 child (List.mem_filter.mpr
    ⟨hchild, by simp [hremote, hk, PacketKind.deliveryLane]⟩)
  simp only [OutOfBandChildValid, hk] at hc
  obtain ⟨hh, _, _, _, hs, hlt, hid, _⟩ := hc
  obtain ⟨tail, hlist⟩ := List.head?_eq_some_iff.mp hh
  have hseq := halloc.1
  rw [hlist] at hseq
  have heq : child.key.originSeq = before.nextOriginSeq node.id := hseq.2.1
  refine ⟨hs, heq, by rw [hid, heq], ?_, ?_, ?_⟩
  · rw [hid, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  · rw [hid, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hlt),
      Nat.div_eq_of_lt hlt, Nat.zero_add, heq]
  · rw [halloc.2.2.2.2.1, hlist, List.length_cons]
    omega

/-- All imports, plus PFC packet holders and every emitted frame, including
frames already consumed. A timeout by itself is not a packet holder. -/
def PfcReservedId (image : SimulationImage State) (machine : MachineState State)
    (p : PayloadId) : Prop :=
  p ∈ initialPayloadIds image ∨
    (isPfcPayload image p = true ∧
      ((∃ e ∈ machine.pending, e.kind ≠ .retransmissionTimeout ∧ e.payload = p) ∨
       (∃ edge ∈ machine.emissions, edge.2.payload = p) ∨
       (∃ owner ∈ image.nodes, p ∈ (machine.localState owner).wireCopies)))

def PfcReservations (image : SimulationImage State) (machine : MachineState State) : Prop :=
  ∀ node ∈ image.nodes, node.kind = .switch →
    ∀ p, PfcReservedId image machine p → p % image.nodes.length = node.id →
      p / image.nodes.length < machine.nextOriginSeq node.id

theorem InitialMachine.pfcReservations
    {image : SimulationImage State} {machine : MachineState State}
    (h : InitialMachine image machine) (hr : InitialOriginSequencesReserved image) :
    PfcReservations image machine := by
  obtain ⟨hpend, _, _, _, _, hcursor, _, hem, hstate, _⟩ := h
  intro node hn hs p hp hmod
  rw [hcursor]
  apply hr.2 node hn hs p _ hmod
  rcases hp with hp | ⟨_, ⟨e, he, hk, rfl⟩ | ⟨edge, he, _⟩ | ⟨owner, ho, hw⟩⟩
  · exact hp
  · rw [hpend, canonicalizeEvents, mem_insertEvents_iff] at he
    exact List.mem_append_left _ (List.mem_map.mpr ⟨e, List.mem_filter.mpr
      ⟨he.resolve_right (by simp), by simp [hk]⟩, rfl⟩)
  · simp [hem] at he
  · apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨owner, ho, by simp [(hstate owner ho).1, hw]⟩

/-- A live packet or a previously emitted frame cannot be assigned the new ID
(`enter` in `executor/src/scalar/residency.rs` refuses it). No remote LP is read during
allocation. -/
theorem AllocatesChildrenInOrder.pfc_fresh
    {image : SimulationImage State} {node : NodeDescriptor} {event child : Event}
    {result : TransitionResult State node.kind} {before after : MachineState State}
    (halloc : AllocatesChildrenInOrder node result.children before after)
    (hvalid : OutOfBandChildrenValid image node event result)
    (hnode : node ∈ image.nodes) (hr : PfcReservations image before)
    (hchild : child ∈ result.children) (hpfc : isPfcPayload image child.payload = true) :
    ¬ PfcReservedId image before child.payload := by
  obtain ⟨hs, _, _, hmod, hdiv, _⟩ := halloc.pfc_cursor hvalid hchild hpfc
  intro hused
  exact Nat.ne_of_lt (hr node hnode hs _ hused hmod) hdiv

theorem AvailableEventStep.preserves_pfcReservations
    {image : SimulationImage State} {transition : TransitionRelation State}
    {event : Event} {before after : MachineState State}
    (h : AvailableEventStep image transition event before after)
    (hu : UniqueNodeIds image) (hc : OutOfBandEmissionsMatch image transition)
    (hr : PfcReservations image before) : PfcReservations image after := by
  obtain ⟨_, node, hn, result, _, step, _, ha, happly, _, _, hpending, hem⟩ := h
  have hv := hc node event _ result step
  intro sw hsw hs p hp hmod
  have keep (hprev : PfcReservedId image before p) :
      p / image.nodes.length < after.nextOriginSeq sw.id := by
    apply Nat.lt_of_lt_of_le (hr sw hsw hs p hprev hmod)
    by_cases heq : sw.id = node.id
    · rw [heq, ha.2.2.2.2.1]
      exact Nat.le_add_right _ _
    · rw [ha.2.2.2.2.2 sw.id heq]
      exact Nat.le_refl _
  have fresh (child : Event) (hchild : child ∈ result.children)
      (hid : child.payload = p) (hframe : isPfcPayload image p = true) :
      p / image.nodes.length < after.nextOriginSeq sw.id := by
    subst p
    obtain ⟨_, _, _, hm, hd, hl⟩ := ha.pfc_cursor hv hchild hframe
    rw [hmod.symm.trans hm, hd]
    exact hl
  rcases hp with himp | ⟨hframe, ⟨e, he, hk, hid⟩ | ⟨edge, he, hid⟩ | ⟨owner, ho, hw⟩⟩
  · exact keep (.inl himp)
  · rw [hpending, mem_insertEvents_iff] at he
    rcases he with he | he
    · exact fresh e he hid hframe
    · exact keep (.inr ⟨hframe, .inl ⟨e, mem_of_mem_dispatchResidue he, hk, hid⟩⟩)
  · rw [hem, List.mem_append] at he
    rcases he with he | he
    · exact keep (.inr ⟨hframe, .inr (.inl ⟨edge, he, hid⟩)⟩)
    obtain ⟨child, hm, rfl⟩ := List.mem_map.mp he
    exact fresh child hm hid hframe
  · by_cases heq : owner.id = node.id
    · obtain rfl := node_eq_of_unique_ids hu ho hn heq
      rw [happly.1] at hw
      exact False.elim (Bool.noConfusion (hframe.symm.trans (hv.2.2.2.2 p hw)))
    · rw [(happly.2.2.1 owner ho heq).1] at hw
      exact keep (.inr ⟨hframe, .inr (.inr ⟨owner, ho, hw⟩)⟩)

theorem ExecutionInOrder.pfcReservations
    {image : SimulationImage State} {transition : TransitionRelation State}
    {start finish : MachineState State} {events : List Event}
    (run : ExecutionInOrder image transition start events finish)
    (hu : UniqueNodeIds image) (hc : OutOfBandEmissionsMatch image transition)
    (hi : InitialMachine image start) (hr : InitialOriginSequencesReserved image) :
    PfcReservations image finish := by
  have hs := hi.pfcReservations hr
  clear hi
  induction run with
  | refl => exact hs
  | step first _ ih => exact ih (first.preserves_pfcReservations hu hc hs)

def storeOwnedReferences :
    List PacketStoreEntry → List OwnedPacketReference
  | [] => []
  | entry :: tail =>
      (entry.owners.map fun owner =>
        ({ descriptor := entry.descriptor, owner } :
          OwnedPacketReference)) ++
        storeOwnedReferences tail

theorem mem_storeOwnedReferences
    {reference : OwnedPacketReference}
    {store : List PacketStoreEntry} :
    reference ∈ storeOwnedReferences store ↔
      ∃ entry ∈ store, ∃ owner ∈ entry.owners,
        reference = { descriptor := entry.descriptor, owner } := by
  induction store with
  | nil =>
      simp [storeOwnedReferences]
  | cons head tail ih =>
      simp only [storeOwnedReferences, List.mem_append, List.mem_map, ih,
        List.mem_cons]
      constructor
      · rintro (⟨owner, howner, rfl⟩ | ⟨entry, hentry, owner, howner, heq⟩)
        · exact ⟨head, Or.inl rfl, owner, howner, rfl⟩
        · exact ⟨entry, Or.inr hentry, owner, howner, heq⟩
      · rintro ⟨entry, rfl | hentry, owner, howner, heq⟩
        · exact Or.inl ⟨owner, howner, heq.symm⟩
        · exact Or.inr ⟨entry, hentry, owner, howner, heq⟩

private theorem count_ownedReference_map
    (descriptor : PacketIdentity)
    (owners : List ReferenceOwner)
    (owner : ReferenceOwner) :
    (owners.map fun candidate =>
      ({ descriptor, owner := candidate } :
        OwnedPacketReference)).count
        ({ descriptor, owner } : OwnedPacketReference) =
      owners.count owner := by
  induction owners with
  | nil =>
      rfl
  | cons head tail ih =>
      by_cases heq : head = owner
      · subst head
        simp only [List.map_cons, List.count_cons_self, ih]
      · have hrefNe :
            ({ descriptor, owner := head } : OwnedPacketReference) ≠
              { descriptor, owner } := by
          intro href
          exact heq (congrArg OwnedPacketReference.owner href)
        simp [List.count_cons, hrefNe, heq, ih]

theorem storeOwnedReferences_count
    (image : SimulationImage State)
    (store : List PacketStoreEntry)
    (reference : OwnedPacketReference)
    (hcoherent : DescriptorStoreCoherent image store)
    (hreference :
      reference.descriptor =
        image.packetIdentity reference.descriptor.id) :
    (storeOwnedReferences store).count reference =
      ownedReferenceCount reference store := by
  induction store with
  | nil =>
      rfl
  | cons head tail ih =>
      rcases hcoherent with ⟨hsorted, hnodup, hentries⟩
      have hheadEntry := hentries head List.mem_cons_self
      have htailEntries :
          ∀ entry ∈ tail,
            entry.owners ≠ [] ∧
              entry.owners.Nodup ∧
              entry.descriptor =
                image.packetIdentity entry.descriptor.id := by
        intro entry hentry
        exact hentries entry (List.mem_cons_of_mem head hentry)
      have htailCoherent : DescriptorStoreCoherent image tail :=
        ⟨(List.pairwise_cons.mp hsorted).2,
          (List.nodup_cons.mp hnodup).2, htailEntries⟩
      simp only [storeOwnedReferences, List.count_append,
        ownedReferenceCount]
      by_cases hid : head.descriptor.id = reference.descriptor.id
      · have hdescriptor : head.descriptor = reference.descriptor := by
          rw [hheadEntry.2.2, hreference, hid]
        have htailNotMem :
            reference ∉ storeOwnedReferences tail := by
          intro hmem
          rcases mem_storeOwnedReferences.mp hmem with
            ⟨entry, hentry, owner, howner, heq⟩
          have hentryId : entry.descriptor.id = reference.descriptor.id := by
            rw [heq]
          have hheadFresh :
              head.descriptor.id ∉
                tail.map fun candidate => candidate.descriptor.id :=
            (List.nodup_cons.mp hnodup).1
          apply hheadFresh
          exact List.mem_map.mpr
            ⟨entry, hentry, by simpa [hid] using hentryId⟩
        have htailCount :
            (storeOwnedReferences tail).count reference = 0 :=
          List.count_eq_zero.mpr htailNotMem
        have hmapCount :
            (head.owners.map fun owner =>
              ({ descriptor := head.descriptor, owner } :
                OwnedPacketReference)).count reference =
              head.owners.count reference.owner := by
          have hreferenceStruct :
              reference =
                { descriptor := head.descriptor
                  owner := reference.owner } := by
            rcases reference with ⟨refDescriptor, refOwner⟩
            simp only [OwnedPacketReference.descriptor,
              OwnedPacketReference.owner] at hdescriptor ⊢
            subst refDescriptor
            rfl
          rw [hreferenceStruct]
          exact count_ownedReference_map
            head.descriptor head.owners reference.owner
        simp only [hid, ↓reduceIte, htailCount, Nat.add_zero]
        exact hmapCount
      · have hmapNotMem :
            reference ∉
              head.owners.map fun owner =>
                ({ descriptor := head.descriptor, owner } :
                  OwnedPacketReference) := by
          intro hmem
          rcases List.mem_map.mp hmem with ⟨owner, _, heq⟩
          apply hid
          exact congrArg (fun ref => ref.descriptor.id) heq
        rw [List.count_eq_zero.mpr hmapNotMem, Nat.zero_add]
        simp only [hid, ↓reduceIte]
        exact ih htailCoherent

private theorem ownedReferenceCount_of_entry
    (store : List PacketStoreEntry)
    (hnodup : (store.map fun entry => entry.descriptor.id).Nodup)
    (entry : PacketStoreEntry)
    (hentry : entry ∈ store)
    (owner : ReferenceOwner) :
    ownedReferenceCount
        ({ descriptor := entry.descriptor, owner } :
          OwnedPacketReference)
        store =
      entry.owners.count owner := by
  induction store with
  | nil =>
      simp at hentry
  | cons head tail ih =>
      rcases List.mem_cons.mp hentry with rfl | htail
      · simp [ownedReferenceCount]
      · have hheadNe : head.descriptor.id ≠ entry.descriptor.id := by
          intro heq
          exact (List.nodup_cons.mp hnodup).1
            (List.mem_map.mpr ⟨entry, htail, heq.symm⟩)
        simp only [ownedReferenceCount, hheadNe, ↓reduceIte]
        exact ih (List.nodup_cons.mp hnodup).2 htail

theorem ownedReferencesMatchStore_iff_perm
    (image : SimulationImage State)
    (references : List OwnedPacketReference)
    (store : List PacketStoreEntry)
    (hcoherent : DescriptorStoreCoherent image store)
    (hreferences :
      ∀ reference ∈ references,
        reference.descriptor =
          image.packetIdentity reference.descriptor.id) :
    OwnedReferencesMatchStore references store ↔
      references.Perm (storeOwnedReferences store) := by
  constructor
  · intro hmatch
    rw [List.perm_iff_count]
    intro reference
    by_cases hmem : reference ∈ references
    · rw [hmatch.1 reference hmem,
        storeOwnedReferences_count image store reference hcoherent
          (hreferences reference hmem)]
    · have hreferenceCount : references.count reference = 0 :=
        List.count_eq_zero.mpr hmem
      have hstoreNotMem : reference ∉ storeOwnedReferences store := by
        intro hstoreMem
        rcases mem_storeOwnedReferences.mp hstoreMem with
          ⟨entry, hentry, owner, howner, heq⟩
        have hownerCount : 0 < entry.owners.count owner :=
          List.count_pos_iff.mpr howner
        have hpositive :
            0 < references.count
              ({ descriptor := entry.descriptor, owner } :
                OwnedPacketReference) := by
          rw [hmatch.2 entry hentry owner howner]
          exact hownerCount
        rw [← heq, hreferenceCount] at hpositive
        omega
      rw [hreferenceCount, List.count_eq_zero.mpr hstoreNotMem]
  · intro hperm
    constructor
    · intro reference hreferenceMem
      rw [hperm.count_eq reference,
        storeOwnedReferences_count image store reference hcoherent
          (hreferences reference hreferenceMem)]
    · intro entry hentry owner howner
      have hentryCoherent := hcoherent.2.2 entry hentry
      rw [hperm.count_eq
        ({ descriptor := entry.descriptor, owner } :
          OwnedPacketReference)]
      rw [storeOwnedReferences_count image store
        ({ descriptor := entry.descriptor, owner } :
          OwnedPacketReference) hcoherent]
      · exact ownedReferenceCount_of_entry store hcoherent.2.1
          entry hentry owner
      · exact hentryCoherent.2.2

private theorem head_descriptor_id_le_of_mem
    (head : PacketStoreEntry)
    (tail : List PacketStoreEntry)
    (hsorted : DescriptorStoreSorted (head :: tail))
    (entry : PacketStoreEntry)
    (hentry : entry ∈ head :: tail) :
    head.descriptor.id ≤ entry.descriptor.id := by
  rcases List.mem_cons.mp hentry with rfl | htail
  · exact Nat.le_refl _
  · exact Nat.le_of_lt ((List.pairwise_cons.mp hsorted).1 entry htail)

private theorem ownedStoresEquivalent_of_storeReferences_perm
    (image : SimulationImage State)
    (left right : List PacketStoreEntry)
    (hleft : DescriptorStoreCoherent image left)
    (hright : DescriptorStoreCoherent image right)
    (hperm :
      (storeOwnedReferences left).Perm
        (storeOwnedReferences right)) :
    OwnedStoresEquivalent left right := by
  induction left generalizing right with
  | nil =>
      cases right with
      | nil =>
          exact .nil
      | cons head tail =>
          have hnonempty := hright.2.2 head List.mem_cons_self |>.1
          obtain ⟨owner, howner⟩ : ∃ owner, owner ∈ head.owners := by
            cases howners : head.owners with
            | nil =>
                exact False.elim (hnonempty howners)
            | cons owner owners =>
                exact ⟨owner, by simp [howners]⟩
          have hmem :
              ({ descriptor := head.descriptor, owner } :
                OwnedPacketReference) ∈
                storeOwnedReferences (head :: tail) :=
            mem_storeOwnedReferences.mpr
              ⟨head, List.mem_cons_self, owner, howner, rfl⟩
          have himpossible := hperm.symm.subset hmem
          simpa [storeOwnedReferences] using himpossible
  | cons leftHead leftTail ih =>
      cases right with
      | nil =>
          have hnonempty := hleft.2.2 leftHead List.mem_cons_self |>.1
          obtain ⟨owner, howner⟩ : ∃ owner, owner ∈ leftHead.owners := by
            cases howners : leftHead.owners with
            | nil =>
                exact False.elim (hnonempty howners)
            | cons owner owners =>
                exact ⟨owner, by simp [howners]⟩
          have hmem :
              ({ descriptor := leftHead.descriptor, owner } :
                OwnedPacketReference) ∈
                storeOwnedReferences (leftHead :: leftTail) :=
            mem_storeOwnedReferences.mpr
              ⟨leftHead, List.mem_cons_self, owner, howner, rfl⟩
          have himpossible := hperm.subset hmem
          simpa [storeOwnedReferences] using himpossible
      | cons rightHead rightTail =>
          have hleftHeadNonempty :=
            (hleft.2.2 leftHead List.mem_cons_self).1
          have hrightHeadNonempty :=
            (hright.2.2 rightHead List.mem_cons_self).1
          obtain ⟨leftOwner, hleftOwner⟩ :
              ∃ owner, owner ∈ leftHead.owners := by
            cases howners : leftHead.owners with
            | nil =>
                exact False.elim (hleftHeadNonempty howners)
            | cons owner owners =>
                exact ⟨owner, by simp [howners]⟩
          obtain ⟨rightOwner, hrightOwner⟩ :
              ∃ owner, owner ∈ rightHead.owners := by
            cases howners : rightHead.owners with
            | nil =>
                exact False.elim (hrightHeadNonempty howners)
            | cons owner owners =>
                exact ⟨owner, by simp [howners]⟩
          have hleftReference :
              ({ descriptor := leftHead.descriptor, owner := leftOwner } :
                OwnedPacketReference) ∈
                storeOwnedReferences (leftHead :: leftTail) :=
            mem_storeOwnedReferences.mpr
              ⟨leftHead, List.mem_cons_self, leftOwner, hleftOwner, rfl⟩
          have hrightReference :
              ({ descriptor := rightHead.descriptor, owner := rightOwner } :
                OwnedPacketReference) ∈
                storeOwnedReferences (rightHead :: rightTail) :=
            mem_storeOwnedReferences.mpr
              ⟨rightHead, List.mem_cons_self, rightOwner, hrightOwner, rfl⟩
          rcases mem_storeOwnedReferences.mp
              (hperm.subset hleftReference) with
            ⟨rightEntry, hrightEntry, _, _, hrightEq⟩
          rcases mem_storeOwnedReferences.mp
              (hperm.symm.subset hrightReference) with
            ⟨leftEntry, hleftEntry, _, _, hleftEq⟩
          have hrightLeLeft :
              rightHead.descriptor.id ≤ leftHead.descriptor.id := by
            have hle := head_descriptor_id_le_of_mem
              rightHead rightTail hright.1 rightEntry hrightEntry
            have hid := congrArg
              (fun reference => reference.descriptor.id) hrightEq
            have hid' :
                leftHead.descriptor.id = rightEntry.descriptor.id := by
              simpa using hid
            rw [← hid'] at hle
            exact hle
          have hleftLeRight :
              leftHead.descriptor.id ≤ rightHead.descriptor.id := by
            have hle := head_descriptor_id_le_of_mem
              leftHead leftTail hleft.1 leftEntry hleftEntry
            have hid := congrArg
              (fun reference => reference.descriptor.id) hleftEq
            have hid' :
                rightHead.descriptor.id = leftEntry.descriptor.id := by
              simpa using hid
            rw [← hid'] at hle
            exact hle
          have hheadId :
              leftHead.descriptor.id = rightHead.descriptor.id :=
            Nat.le_antisymm hleftLeRight hrightLeLeft
          have hheadDescriptor :
              leftHead.descriptor = rightHead.descriptor := by
            rw [(hleft.2.2 leftHead List.mem_cons_self).2.2,
              (hright.2.2 rightHead List.mem_cons_self).2.2, hheadId]
          have howners :
              leftHead.owners.Perm rightHead.owners := by
            rw [List.perm_iff_count]
            intro owner
            let reference : OwnedPacketReference :=
              { descriptor := leftHead.descriptor, owner }
            have hcount := hperm.count_eq reference
            rw [storeOwnedReferences_count image
                (leftHead :: leftTail) reference hleft,
              storeOwnedReferences_count image
                (rightHead :: rightTail) reference hright] at hcount
            · rw [ownedReferenceCount_of_entry
                  (leftHead :: leftTail) hleft.2.1 leftHead
                  List.mem_cons_self owner] at hcount
              have hrightQuery :
                  reference =
                    { descriptor := rightHead.descriptor, owner } := by
                simp [reference, hheadDescriptor]
              rw [hrightQuery,
                ownedReferenceCount_of_entry
                  (rightHead :: rightTail) hright.2.1 rightHead
                  List.mem_cons_self owner] at hcount
              exact hcount
            · exact (hleft.2.2 leftHead List.mem_cons_self).2.2
            · dsimp [reference]
              rw [hheadDescriptor]
              exact (hright.2.2 rightHead List.mem_cons_self).2.2
          have hheadReferencePerm :
              (leftHead.owners.map fun owner =>
                ({ descriptor := leftHead.descriptor, owner } :
                  OwnedPacketReference)).Perm
                (rightHead.owners.map fun owner =>
                  ({ descriptor := rightHead.descriptor, owner } :
                    OwnedPacketReference)) := by
            rw [hheadDescriptor]
            exact howners.map _
          have htailPerm :
              (storeOwnedReferences leftTail).Perm
                (storeOwnedReferences rightTail) := by
            rw [List.perm_iff_count]
            intro reference
            have hall := hperm.count_eq reference
            have hheadCounts := hheadReferencePerm.count_eq reference
            simp only [storeOwnedReferences, List.count_append] at hall
            omega
          have hleftTail : DescriptorStoreCoherent image leftTail :=
            ⟨(List.pairwise_cons.mp hleft.1).2,
              (List.nodup_cons.mp hleft.2.1).2,
              fun entry hentry =>
                hleft.2.2 entry (List.mem_cons_of_mem leftHead hentry)⟩
          have hrightTail : DescriptorStoreCoherent image rightTail :=
            ⟨(List.pairwise_cons.mp hright.1).2,
              (List.nodup_cons.mp hright.2.1).2,
              fun entry hentry =>
                hright.2.2 entry (List.mem_cons_of_mem rightHead hentry)⟩
          exact .cons ⟨hheadDescriptor, howners⟩
            (ih rightTail hleftTail hrightTail htailPerm)

/--
Coherent owner stores are uniquely determined, modulo owner-list order, by the same exact
structural-reference multiset.
-/
theorem ownedStoresEquivalent_of_matching_references
    (image : SimulationImage State)
    (references : List OwnedPacketReference)
    (left right : List PacketStoreEntry)
    (hleftCoherent : DescriptorStoreCoherent image left)
    (hrightCoherent : DescriptorStoreCoherent image right)
    (hreferences :
      ∀ reference ∈ references,
        reference.descriptor =
          image.packetIdentity reference.descriptor.id)
    (hleftMatch : OwnedReferencesMatchStore references left)
    (hrightMatch : OwnedReferencesMatchStore references right) :
    OwnedStoresEquivalent left right := by
  apply ownedStoresEquivalent_of_storeReferences_perm image
    left right hleftCoherent hrightCoherent
  exact
    ((ownedReferencesMatchStore_iff_perm image references left
      hleftCoherent hreferences).mp hleftMatch).symm.trans
      ((ownedReferencesMatchStore_iff_perm image references right
        hrightCoherent hreferences).mp hrightMatch)

theorem storeOwnedReferences_acquire
    (image : SimulationImage State)
    (reference : OwnedPacketReference)
    (store : List PacketStoreEntry)
    (hcoherent : DescriptorStoreCoherent image store)
    (hreference :
      reference.descriptor =
        image.packetIdentity reference.descriptor.id) :
    (storeOwnedReferences
        (acquireOwnedReference reference store)).Perm
      (reference :: storeOwnedReferences store) := by
  induction store with
  | nil =>
      exact .refl _
  | cons head tail ih =>
      have hheadCoherent := hcoherent.2.2 head List.mem_cons_self
      have htailCoherent : DescriptorStoreCoherent image tail :=
        ⟨(List.pairwise_cons.mp hcoherent.1).2,
          (List.nodup_cons.mp hcoherent.2.1).2,
          fun entry hentry =>
            hcoherent.2.2 entry (List.mem_cons_of_mem head hentry)⟩
      simp only [acquireOwnedReference]
      by_cases hid : reference.descriptor.id = head.descriptor.id
      · have hdescriptor : reference.descriptor = head.descriptor := by
          rw [hreference, hheadCoherent.2.2, hid]
        have hreferenceEq :
            OwnedPacketReference.mk head.descriptor reference.owner =
              reference := by
          rcases reference with ⟨descriptor, owner⟩
          simp only [OwnedPacketReference.descriptor,
            OwnedPacketReference.owner] at hdescriptor ⊢
          subst descriptor
          rfl
        simp only [hid, ↓reduceIte, storeOwnedReferences, List.map_cons]
        rw [hreferenceEq]
        exact .refl _
      · simp only [hid, ↓reduceIte]
        by_cases hle : identityLE reference.descriptor head.descriptor
        · have hreferenceEq :
              OwnedPacketReference.mk
                  reference.descriptor reference.owner =
                reference := by
            cases reference
            rfl
          simp only [hle, ↓reduceIte, storeOwnedReferences, List.map_cons,
            List.map_nil, List.nil_append, hreferenceEq]
          exact .refl _
        · simp only [hle, ↓reduceIte, storeOwnedReferences]
          exact
            ((ih htailCoherent).append_left
              (head.owners.map fun owner =>
                ({ descriptor := head.descriptor, owner } :
                  OwnedPacketReference))).trans
              List.perm_middle

private theorem map_ownedReference_erase
    (descriptor : PacketIdentity)
    (owner : ReferenceOwner)
    (owners : List ReferenceOwner) :
    ((owners.erase owner).map fun candidate =>
        ({ descriptor, owner := candidate } :
          OwnedPacketReference)) =
      (owners.map fun candidate =>
        ({ descriptor, owner := candidate } :
          OwnedPacketReference)).erase
        ({ descriptor, owner } : OwnedPacketReference) := by
  induction owners with
  | nil =>
      rfl
  | cons head tail ih =>
      by_cases heq : head = owner
      · subst head
        simp
      · have hreferenceNe :
            ({ descriptor, owner := head } : OwnedPacketReference) ≠
              { descriptor, owner } := by
          intro href
          exact heq (congrArg OwnedPacketReference.owner href)
        simp [List.erase_cons, heq, hreferenceNe, ih]

theorem storeOwnedReferences_release
    (image : SimulationImage State)
    (reference : OwnedPacketReference)
    (store : List PacketStoreEntry)
    (hcoherent : DescriptorStoreCoherent image store)
    (hreference :
      reference.descriptor =
        image.packetIdentity reference.descriptor.id)
    (hheld : reference ∈ storeOwnedReferences store) :
    storeOwnedReferences (releaseOwnedReference reference store) =
      (storeOwnedReferences store).erase reference := by
  induction store with
  | nil =>
      simp [storeOwnedReferences] at hheld
  | cons head tail ih =>
      have hheadCoherent := hcoherent.2.2 head List.mem_cons_self
      have htailCoherent : DescriptorStoreCoherent image tail :=
        ⟨(List.pairwise_cons.mp hcoherent.1).2,
          (List.nodup_cons.mp hcoherent.2.1).2,
          fun entry hentry =>
            hcoherent.2.2 entry (List.mem_cons_of_mem head hentry)⟩
      by_cases hid : head.descriptor.id = reference.descriptor.id
      · have hdescriptor : head.descriptor = reference.descriptor := by
          rw [hheadCoherent.2.2, hreference, hid]
        have hownerMem : reference.owner ∈ head.owners := by
          rcases mem_storeOwnedReferences.mp hheld with
            ⟨entry, hentry, owner, howner, heq⟩
          have hentryId : entry.descriptor.id = head.descriptor.id := by
            have := congrArg
              (fun candidate => candidate.descriptor.id) heq
            simpa [hid] using this.symm
          rcases List.mem_cons.mp hentry with rfl | htailEntry
          · have hownerEq := congrArg OwnedPacketReference.owner heq
            simpa [hownerEq] using howner
          · have hheadFresh :=
              (List.nodup_cons.mp hcoherent.2.1).1
            exact False.elim (hheadFresh
              (List.mem_map.mpr ⟨entry, htailEntry, hentryId⟩))
        have hreferenceEq :
            OwnedPacketReference.mk head.descriptor reference.owner =
              reference := by
          rcases reference with ⟨descriptor, owner⟩
          simp only [OwnedPacketReference.descriptor,
            OwnedPacketReference.owner] at hdescriptor ⊢
          subst descriptor
          rfl
        rw [← hreferenceEq]
        have hmapErase :=
          map_ownedReference_erase
            head.descriptor reference.owner head.owners
        simp only [releaseOwnedReference, ↓reduceIte]
        by_cases hempty :
            (head.owners.erase reference.owner).isEmpty = true
        · have hremaining :
              head.owners.erase reference.owner = [] :=
            List.isEmpty_iff.mp hempty
          simp only [hempty, ↓reduceIte, storeOwnedReferences]
          rw [List.erase_append_left _]
          · rw [← hmapErase, hremaining]
            rfl
          · exact List.mem_map.mpr
              ⟨reference.owner, hownerMem, rfl⟩
        · simp only [hempty, Bool.false_eq_true, ↓reduceIte,
            storeOwnedReferences]
          rw [List.erase_append_left _]
          · rw [← hmapErase]
          · exact List.mem_map.mpr
              ⟨reference.owner, hownerMem, rfl⟩
      · have hheadNotMem :
            reference ∉
              head.owners.map fun owner =>
                ({ descriptor := head.descriptor, owner } :
                  OwnedPacketReference) := by
          intro hmem
          rcases List.mem_map.mp hmem with ⟨owner, _, heq⟩
          apply hid
          have := congrArg (fun candidate => candidate.descriptor.id) heq
          simpa using this
        have htailHeld : reference ∈ storeOwnedReferences tail := by
          rw [storeOwnedReferences, List.mem_append] at hheld
          exact hheld.resolve_left hheadNotMem
        simp only [releaseOwnedReference, hid, ↓reduceIte,
          storeOwnedReferences]
        rw [List.erase_append_right _ hheadNotMem]
        exact congrArg
          ((head.owners.map fun owner =>
            ({ descriptor := head.descriptor, owner } :
              OwnedPacketReference)) ++ ·)
          (ih htailCoherent htailHeld)

end DaysExecutor
