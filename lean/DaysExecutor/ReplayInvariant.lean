import DaysExecutor.ReplayAlgebra
import DaysExecutor.RoundReplay

namespace DaysExecutor

/-!
Preservation of the structural machine invariant by one scalar-style available event step.

The proof is intentionally independent of reachability.  `AvailableEventStep` already contains the
successful transition result and its structural reference validation; the premises on
the transition relation supply only role, child-key, and descriptor coherence.
-/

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

/-- A joined descriptor takes all immutable fields from one contributor. -/
theorem install_all (p : PacketIdentity → Prop) (d : PacketDescriptor)
    (store : List PacketDescriptor) (hd : p d.identity) (hs : ∀ x ∈ store, p x.identity) :
    ∀ x ∈ installDescriptor d store, p x.identity := by
  induction store with
  | nil => simpa [installDescriptor] using hd
  | cons a as ih =>
    rw [List.forall_mem_cons] at hs
    rw [installDescriptor]
    split
    · refine List.forall_mem_cons.mpr ⟨?_, hs.2⟩
      unfold joinedObservation
      split
      · exact hd
      · exact hs.1
    · split
      · exact List.forall_mem_cons.mpr ⟨hd, List.forall_mem_cons.mpr hs⟩
      · exact List.forall_mem_cons.mpr ⟨hs.1, ih hs.2⟩

private theorem install_sorted (d : PacketDescriptor) (store : List PacketDescriptor)
    (hs : store.Pairwise fun l r => l.id < r.id) :
    (installDescriptor d store).Pairwise fun l r => l.id < r.id := by
  induction store with
  | nil => simp [installDescriptor]
  | cons a as ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hs
    rw [installDescriptor]
    split
    · rename_i eq
      exact List.pairwise_cons.mpr ⟨by rw [joinedObservation_id a d eq]; exact ha, ht⟩
    · rename_i ne
      split
      · rename_i le
        have lt := Nat.lt_of_le_of_ne le ne
        exact List.pairwise_cons.mpr ⟨List.forall_mem_cons.mpr
          ⟨lt, fun x hx => Nat.lt_trans lt (ha x hx)⟩, hs⟩
      · rename_i gt
        exact List.pairwise_cons.mpr ⟨install_all (fun x => a.id < x.id) d as
          (Nat.lt_of_not_le gt) ha, ih ht⟩

private theorem installed_coherent (p : PacketIdentity → Prop)
    (ds store : List PacketDescriptor)
    (hs : store.Pairwise fun l r => l.id < r.id)
    (hp : ∀ x ∈ store, p x.identity)
    (hd : ∀ x ∈ ds, p x.identity) :
    let result := ds.foldl (fun acc d => installDescriptor d acc) store
    (result.Pairwise fun l r => l.id < r.id) ∧ (result.map PacketDescriptor.id).Nodup ∧
      ∀ x ∈ result, p x.identity := by
  induction ds generalizing store with
  | nil =>
    exact ⟨hs, List.pairwise_map.mpr (hs.imp fun h => Nat.ne_of_lt h), hp⟩
  | cons d ds ih =>
    rw [List.forall_mem_cons] at hd
    exact ih _ (install_sorted d store hs) (install_all p d store hd.1 hp) hd.2

theorem observedListCoherent_iff (image : SimulationImage State) (ds : List PacketDescriptor) :
    ObservedListCoherent image ds ↔
      (ds.Pairwise fun l r => l.id < r.id) ∧ (ds.map PacketDescriptor.id).Nodup ∧
        ∀ d ∈ ds, ObservationOf image d := by
  cases h : image.trimming <;> simp only [ObservedListCoherent, DescriptorListCoherent, ObservationOf, h]

theorem ObservationAt.observationOf {image : SimulationImage State}
    {event : Event} {d : PacketDescriptor} (h : ObservationAt image event d) :
    ObservationOf image d := by
  cases ht : image.trimming with
  | none => simpa [ObservationOf, ObservationAt, SimulationImage.cut, ht] using h
  | some t =>
    cases hc : t.cut d.id with
    | none => simpa [ObservationOf, ObservationAt, SimulationImage.cut, ht, hc] using h
    | some cut =>
      simp only [ObservationAt, SimulationImage.cut, ht, Option.bind_some, hc] at h
      simp only [ObservationOf, ht, hc]
      split at h
      · rename_i he
        rw [h]
        cases cut with
        | imported =>
          simp [SimulationImage.wirePacket, SimulationImage.copyAt, SimulationImage.headerAt,
            SimulationImage.cut, ht, ← he.1, hc]
        | arrival =>
          simp only [SimulationImage.wirePacket, SimulationImage.copyAt, ht, ← he.1]
          split <;> simp
      · cases cut with
        | imported => exact False.elim h.2
        | arrival => exact Or.inl h.1

/-- Two batches may report opposite sides of a cut. Their order is immaterial
even if the store already contains a third observation of the attempt. -/
theorem foldl_installObserved_batches_commute {image : SimulationImage State}
    (horacle : DescriptorOracleWellFormed image) (left right : List PacketDescriptor)
    (hl : ∀ d ∈ left, ObservationOf image d) (hr : ∀ d ∈ right, ObservationOf image d)
    (initial : List PacketDescriptor) :
    right.foldl (fun acc d => installDescriptor d acc)
        (left.foldl (fun acc d => installDescriptor d acc) initial) =
      left.foldl (fun acc d => installDescriptor d acc)
        (right.foldl (fun acc d => installDescriptor d acc) initial) := by
  have hall : ∀ d ∈ left ++ right, ObservationOf image d :=
    fun d h => (List.mem_append.mp h).elim (hl d) (hr d)
  rw [← List.foldl_append, ← List.foldl_append]
  apply List.perm_append_comm.foldl_eq'
  intro a ha b hb acc
  exact (installDescriptor_commutes_of_join a b
    (joinedObservation_comm horacle (hall a ha) (hall b hb)) acc).symm

theorem observedListCoherent_install_many (image : SimulationImage State)
    (descriptors store : List PacketDescriptor)
    (hstore : ObservedListCoherent image store)
    (hdescriptors : ∀ d ∈ descriptors, ObservationOf image d) :
    ObservedListCoherent image
      (descriptors.foldl (fun acc d => installDescriptor d acc) store) := by
  rw [observedListCoherent_iff] at hstore ⊢
  exact installed_coherent (fun x => ObservationOf image (x.toDescriptor false))
    descriptors store hstore.1 hstore.2.2 hdescriptors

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
  exact installed_coherent (fun x => x = image.packetIdentity x.id)
    descriptors store hstore.1 hstore.2.2 hdescriptors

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
