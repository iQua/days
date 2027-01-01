import Proof.Dispatch.Genesis
import Proof.Dispatch.Owners
import Proof.Dispatch.Facts
import Proof.Dispatch.HostReady
import Proof.Dispatch.Structure

/-! # The model image of an imported image

`Imports` extends `Projects`: it also reads the initial events, their CE bits,
the packets, the pinned timer tokens and the initial packet stores from the Rust
image. It leaves the packets that the run creates to `net.packetIdentity`,
which the proof of the run fixes, so `Imports` asks it to agree with the
imported packets only.

`Residual` then follows from facts that the validator checks, except the
origin cursors (`reserved`):

* The marked packets in service come from each occupied port.
* `oracle`: the identity of a packet has its id and its size.
* `stores`: each LP's store lists the owners of its packets once.
* `marks`: `Marking` says which imported packets may have the CE bit.
* `copies`: the selected cut map satisfies the initial ownership checks. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model SwitchArm
open HostArm (kindOf)

/-! ## Packets -/

/-- What the model reads of a stored packet. The CE bit is not part of it. -/
def identityOf (d : Packet) : PacketIdentity := ⟨d.id.val, d.flow.val, d.size_bytes.val, kindOf d.kind⟩

/-- A checkpoint can hold the shortened copy of an attempt. The identity
in the ownership table is still that of its original transmission. -/
def originalOf (im : Image) (d : Packet) : PacketIdentity :=
  let t := (factsOf d).original im
  ⟨d.id.val, d.flow.val, t.size.val, t.kind⟩

theorem originalOf_intact {im : Image} {d : Packet} (h : kindOf d.kind ≠ .roceTrimmed) :
    originalOf im d = identityOf d := by
  simp only [originalOf, Facts.intact (show (factsOf d).kind ≠ .roceTrimmed from h)]
  rfl

theorem originalOf_header {im : Image} {d : Packet} (h : kindOf d.kind = .roceTrimmed) :
    (originalOf im d).kind = .data := by
  simp [originalOf, Facts.original, factsOf, h]

/-! ## The stores -/

/-- The packets that `refs` names, each once and in ascending order. -/
def named (refs : List OwnedPacketReference) : List Nat :=
  (refs.map fun r => r.descriptor.id).dedup.mergeSort (· ≤ ·)

theorem mem_named {refs : List OwnedPacketReference} {p : Nat} :
    p ∈ named refs ↔ ∃ r ∈ refs, r.descriptor.id = p := by
  simp [named, List.mem_mergeSort]

theorem named_nodup (refs : List OwnedPacketReference) : (named refs).Nodup :=
  (List.mergeSort_perm ..).nodup_iff.mpr (List.nodup_dedup _)

theorem named_sorted (refs : List OwnedPacketReference) : (named refs).Pairwise (· < ·) := by
  have sorted : (named refs).Pairwise fun a b => decide (a ≤ b) = true :=
    List.pairwise_mergeSort (by simp only [decide_eq_true_eq]; omega)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  exact (sorted.and (named_nodup refs)).imp fun ⟨le, ne⟩ => lt_of_le_of_ne (by simpa using le) ne

/-- The store that lists the owners in `refs`, sorted by packet. -/
def storeOf (identity : Nat → PacketIdentity) (refs : List OwnedPacketReference) : List PacketStoreEntry :=
  (named refs).map fun p =>
    ⟨identity p, (refs.filter fun r => r.descriptor.id = p).map fun r => r.owner⟩

section Stores

variable {identity : Nat → PacketIdentity} {refs : List OwnedPacketReference}

theorem owners_count (own : ∀ r ∈ refs, r.descriptor = identity r.descriptor.id)
    (r : OwnedPacketReference) (mine : r.descriptor = identity r.descriptor.id) :
    ((refs.filter fun q => q.descriptor.id = r.descriptor.id).map (·.owner)).count r.owner = refs.count r := by
  induction refs with
  | nil => rfl
  | cons q l ih =>
    have rest := ih fun r mem => own r (List.mem_cons_of_mem _ mem)
    have here := own q List.mem_cons_self
    rw [List.count_cons, ← rest, List.filter_cons]
    by_cases same : q.descriptor.id = r.descriptor.id
    · have eq : q = r ↔ q.owner = r.owner := by
        constructor
        · rintro rfl; rfl
        · intro owner
          have : q.descriptor = r.descriptor := by rw [here, mine, same]
          exact congrArg₂ OwnedPacketReference.mk this owner
      simp only [same, decide_true, ite_true, List.map_cons, List.count_cons, beq_iff_eq, eq]
    · have ne : q ≠ r := fun eq => same (by rw [eq])
      simp [same, ne]

theorem stored_count (ids : ∀ p, (identity p).id = p) {l : List Nat} (once : l.Nodup)
    (r : OwnedPacketReference) (own : Nat → List ReferenceOwner) :
    ownedReferenceCount r (l.map fun p => ⟨identity p, own p⟩) =
      if r.descriptor.id ∈ l then (own r.descriptor.id).count r.owner else 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨fresh, once⟩ := List.nodup_cons.mp once
    rw [List.map_cons, ownedReferenceCount, ih once]
    simp only [ids]
    by_cases eq : p = r.descriptor.id
    · simp [eq]
    · simp [eq, Ne.symm eq]

theorem storeOf_matches (ids : ∀ p, (identity p).id = p)
    (own : ∀ r ∈ refs, r.descriptor = identity r.descriptor.id) :
    OwnedReferencesMatchStore refs (storeOf identity refs) := by
  constructor
  · intro r mem
    rw [storeOf, stored_count ids (named_nodup _), ite_eq_left (mem_named.mpr ⟨r, mem, rfl⟩),
      owners_count own r (own r mem)]
  · intro entry mem owner _
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp mem
    have count := owners_count own ⟨identity p, owner⟩ (by simp [ids])
    simpa [ids] using count.symm

theorem storeOf_formed (ids : ∀ p, (identity p).id = p) (once : refs.Nodup)
    (own : ∀ r ∈ refs, r.descriptor = identity r.descriptor.id) :
    DescriptorStoreSorted (storeOf identity refs) ∧
      ((storeOf identity refs).map fun entry => entry.descriptor.id).Nodup ∧
      ∀ entry ∈ storeOf identity refs, entry.owners ≠ [] ∧ entry.owners.Nodup ∧
        entry.descriptor = identity entry.descriptor.id := by
  have names : (storeOf identity refs).map (fun entry => entry.descriptor.id) =
      named refs := by
    simp [storeOf, List.map_map, Function.comp_def, ids]
  refine ⟨?_, names ▸ named_nodup _, ?_⟩
  · have sorted : ((storeOf identity refs).map fun entry => entry.descriptor.id).Pairwise (· < ·) := by
      rw [names]; exact named_sorted _
    exact List.pairwise_map.mp sorted
  · intro entry mem
    obtain ⟨p, here, rfl⟩ := List.mem_map.mp mem
    obtain ⟨r, mem, eq⟩ := mem_named.mp here
    refine ⟨?_, ?_, by simp [ids]⟩
    · intro empty
      have : r ∈ refs.filter fun q => q.descriptor.id = p := List.mem_filter.mpr ⟨mem, by simpa using eq⟩
      simp [List.map_eq_nil_iff.mp empty] at this
    · refine List.Nodup.map_on ?_ (once.filter _)
      intro a ha b hb same
      obtain ⟨ha, ia⟩ := List.mem_filter.mp ha
      obtain ⟨hb, ib⟩ := List.mem_filter.mp hb
      have : a.descriptor = b.descriptor := by
        rw [own a ha, own b hb, of_decide_eq_true ia, of_decide_eq_true ib]
      exact congrArg₂ OwnedPacketReference.mk this same

end Stores

/-! ## The projection -/

/-- The CE bit that an initial event carries: the bit of its packet. The other
    events carry none. This is `bit` in the state that `new` returns. -/
def bitOf (im : Image) (e : Raw) : Bool :=
  match e.kind with
  | .TxComplete | .RemoteArrival | .PacketArrival => (imageTable im e.payload.val).any Resident.marked
  | _ => false

/-- **The model image is the Rust image**: its LPs and cursors (`Projects`), its
    initial events, its packets and the owners of each packet. -/
structure Imports (bits : SentBits) (im : Image) (c : Caches)
    (net : SimulationImage (family (Role HostArm.Kept))) : Prop extends Projects bits im c net where
  events : net.initialEvents = im.initial_events.val.map (project (bitOf im))
  ids : ∀ p, (net.packetIdentity p).id = p
  /-- A TCP segment that is on no wire is not stored, so the run does not name it. -/
  packets : ∀ d ∈ imported im, net.packetIdentity d.id.val = originalOf im d
  original : ∀ p, (net.packetIdentity p).kind ≠ .roceTrimmed
  copies : InitialCopiesValid net
  bytes : ∀ p, net.payloadBytes p = (net.packetIdentity p).sizeBytes
  marked : ∀ p, net.initialCE p = (imageTable im p).any Resident.marked
  /-- A packet in service has left the queue with the bit that the image stores. -/
  sent : ∀ k, ∀ r ∈ imageRows bits im c k,
    PortRow.marked r.ports = r.committed.filter (fun p => (imageTable im p).any Resident.marked)
  /-- A pinned token of a timer is at a host. -/
  pinned : ∀ n ∈ net.nodes, ∀ p ∈ net.pinnedPayloads n.id, (net.packetIdentity p).kind = .rocePacingTimer →
    n.kind = .host ∧ (net.packetIdentity p).sizeBytes = 0
  stores : ∀ n ∈ net.nodes, ∀ s, stateAt? net n = some s →
    net.initialPacketStore n.id = storeOf net.packetIdentity (initialOwnedReferencesFor net n s)

/-- **Which imported packets may have the CE bit**, as the validator checks it. -/
structure Marking (im : Image) : Prop where
  /-- Data, or the ACK of a DCTCP receiver. -/
  kinds : ∀ d ∈ im.initial_packets.val, d.ecn_marked = true → (kindOf d.kind).carriesMark = true
  /-- A source brings in data. -/
  inputs : ∀ e ∈ im.initial_events.val, e.kind = .PacketArrival → ∀ d ∈ im.initial_packets.val,
    d.id = e.payload → kindOf d.kind = .data

variable {bits : SentBits} {im : Image} {c : Caches} {net : SimulationImage (family (Role HostArm.Kept))}

/-- A marked id is a marked packet of the image. -/
theorem marked_packet {p : Nat} (mark : (imageTable im p).any Resident.marked = true) :
    ∃ d ∈ imported im, d.id.val = p ∧ d.ecn_marked = true := by
  simp only [imageTable, Option.any_map] at mark
  obtain ⟨d, found, mark⟩ := (Option.any_eq_true _ _).mp mark
  exact ⟨d, List.mem_of_find?_eq_some found,
    by simpa using List.find?_some found, mark⟩

/-! ## The packets at each LP -/

/-- The packets at an LP, each with whether it still waits. -/
abbrev heldAt (im : Image) (d : image.NodeDescriptor) : List (Nat × Bool) :=
  Owners.nodeHeld im.host_states.val im.switch_states.val d

theorem slice_val {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by
  simp [alloc.vec.Vec.deref, Slice.from_val]

theorem indexed {α β : Type} {f : Nat → α → β} {l : List α} {i : Nat} {b : β}
    (here : (l.mapIdx f)[i]? = some b) : ∃ a, l[i]? = some a ∧ b = f i a := by
  rw [List.getElem?_mapIdx] at here
  obtain ⟨a, found, eq⟩ := Option.map_eq_some_iff.mp here
  exact ⟨a, found, eq.symm⟩

/-- The validator lists each port's queue then its service. The model
    lists all queues then all services, in the same order within each. -/
theorem port_holds (bits : SentBits) (slot : Nat) (qs : List image.SwitchQueueState) :
    (qs.flatMap fun q => Owners.held (Completion.waitingPackets q) q.in_service).Perm
      ((PortRow.waiting (qs.map (portRow bits slot))).map (·, true) ++
       (PortRow.committed (qs.map (portRow bits slot))).map (·, false)) := by
  rw [PortRow.waiting_eq]
  induction qs with
  | nil => exact .refl _
  | cons q qs ih =>
    rw [List.flatMap_cons, List.map_cons, List.flatMap_cons, List.map_append]
    have holds := List.Perm.append_left (Owners.held (Completion.waitingPackets q) q.in_service) ih
    have service : PortRow.committed (portRow bits slot q :: qs.map (portRow bits slot)) =
        q.in_service.toList.map (·.val) ++ PortRow.committed (qs.map (portRow bits slot)) := by
      cases busy : q.in_service <;> simp [PortRow.committed, portRow, busy]
    rw [service, List.map_append]
    refine holds.trans ?_
    simp only [Owners.held, List.map_map, portRow, Function.comp_def, List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

/-- Every occupied slot contributes the launch bit at this LP. -/
theorem port_bits {k : NodeKind} {i : Nat} {r : Row (Role HostArm.Kept k)}
    (at_i : (imageRows bits im c k)[i]? = some r) :
    PortRow.marked r.ports = r.committed.filter (bits k i) := by
  rw [Row.committed_eq]
  cases k with
  | host =>
    obtain ⟨h, _, rfl⟩ := indexed (f := HostArm.row bits c.indices c.ledger im) at_i
    cases eq : h.in_service <;> simp [HostArm.row, eq, List.filter_cons]
  | switch =>
    obtain ⟨s, _, rfl⟩ := indexed (f := row bits c.bytes c.orders im) at_i
    simp only [row, PortRow.marked_eq, PortRow.committed]
    generalize s.queues.val = qs
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      cases eq : q.in_service <;> simp [portRow, PortRow.marks, eq, ih, List.filter_cons]; split <;> rfl

/-- **The row of an LP holds the packets that the image places there.** -/
theorem row_at (_one : OneQueue im) {d : image.NodeDescriptor} {r : Row (Role HostArm.Kept (role d.kind))}
    (here : (imageRows bits im c (role d.kind))[d.state_slot.val]? = some r) :
    (heldAt im d).Perm (r.queue.map (·, true) ++ r.committed.map (·, false)) := by
  rw [Row.committed_eq]
  obtain ⟨id, kind, slot⟩ := d
  cases kind with
  | Host =>
    obtain ⟨h, found, rfl⟩ := indexed (f := HostArm.row bits c.indices c.ledger im) here
    cases busy : h.in_service <;>
      simp [heldAt, Owners.nodeHeld, found, Owners.hostHeld, Owners.held, HostArm.row, Row.queue,
        Row.committed_eq, busy, Function.comp_def]
  | Switch =>
    obtain ⟨s, found, rfl⟩ := indexed (f := row bits c.bytes c.orders im) here
    simp only [heldAt, Owners.nodeHeld, found, Option.elim_some]
    exact port_holds bits slot.val s.queues.val

theorem Projects.state (projects : Projects bits im c net) {n : NodeDescriptor} (mem : n ∈ net.nodes)
    {s : RoleState (family (Role HostArm.Kept)) n.kind} (here : stateAt? net n = some s) :
    ∃ d ∈ im.nodes.val, ∃ eq : n = descriptor d, ∃ r, (imageRows bits im c (role d.kind))[d.state_slot.val]? =
      some r ∧ s = eq ▸ decode (k := role d.kind) (imageTable im) r := by
  rw [← projects.nodes] at mem
  obtain ⟨d, own, rfl⟩ := List.mem_map.mp mem
  unfold stateAt? at here
  rw [projects.arena, list_get, List.getElem?_map] at here
  obtain ⟨r, at', rfl⟩ := Option.map_eq_some_iff.mp here
  exact ⟨d, own, rfl, r, at', rfl⟩

/-- **No LP holds a packet twice**, from a successful `unique_payloads`. -/
theorem Projects.once (projects : Projects bits im c net) (one : OneQueue im)
    (claims : ((Owners.allHeld im.nodes.val im.host_states.val im.switch_states.val).map Prod.fst).Nodup)
    {n : NodeDescriptor} (mem : n ∈ net.nodes) {s : RoleState (family (Role HostArm.Kept)) n.kind}
    (here : stateAt? net n = some s) : s.wireCopies.Nodup := by
  obtain ⟨d, own, rfl, r, at', rfl⟩ := projects.state mem here
  rw [Owners.allHeld, List.map_flatMap] at claims
  have part := (List.nodup_flatMap.mp claims).1 d own
  have part := ((row_at one at').map Prod.fst).nodup_iff.mp part
  simpa [RoleState.wireCopies, decode, Function.comp_def] using part

/-! ## The residual conditions -/

theorem references_nodup (ids : ∀ p, (net.packetIdentity p).id = p) (keys : UniqueEventKeys net.initialEvents)
    {n : NodeDescriptor} {s : RoleState (family (Role HostArm.Kept)) n.kind} (once : s.wireCopies.Nodup) :
    (initialOwnedReferencesFor net n s).Nodup := by
  have own {own : Nat → ReferenceOwner} {l : List Nat} (l_once : l.Nodup) :
      (l.map fun p => (⟨net.packetIdentity p, own p⟩ : OwnedPacketReference)).Nodup := by
    refine l_once.map fun a b same => ?_
    have := congrArg (fun r => r.descriptor.id) same
    simpa [ids] using this
  obtain ⟨queue, busy, _⟩ := List.nodup_append.mp once
  unfold initialOwnedReferencesFor ownedRoleStateReferences pendingOwnedReferencesFor
  refine List.nodup_append.mpr ⟨?_, List.nodup_append.mpr ⟨own queue, own busy, ?_⟩, ?_⟩
  · refine List.Nodup.map_on ?_ ((List.Nodup.of_map _ keys).filter _)
    intro a ha b hb same
    simp only [ownedEventReference, OwnedPacketReference.mk.injEq, ReferenceOwner.pendingEvent.injEq] at same
    exact List.inj_on_of_nodup_map keys (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1 same.2
  · intro a ha b hb eq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    simp [ownedQueueReference, ownedInServiceReference] at eq
  · intro a ha b hb eq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    rcases List.mem_append.mp hb with hb | hb <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb <;>
      simp [ownedEventReference, ownedQueueReference, ownedInServiceReference] at eq

theorem references_named (ids : ∀ p, (net.packetIdentity p).id = p)
    {n : NodeDescriptor} {s : RoleState (family (Role HostArm.Kept)) n.kind} :
    ∀ r ∈ initialOwnedReferencesFor net n s, r.descriptor = net.packetIdentity r.descriptor.id := by
  intro r mem
  simp only [initialOwnedReferencesFor, ownedRoleStateReferences, pendingOwnedReferencesFor,
    List.mem_append, List.mem_map] at mem
  rcases mem with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
    simp [ownedEventReference, ownedQueueReference, ownedInServiceReference, ids]

theorem declared_state (owned : ExactStateOwnership net) {n : NodeDescriptor} (mem : n ∈ net.nodes) :
    ∃ s, stateAt? net n = some s := by
  refine Option.isSome_iff_exists.mp ?_
  rw [stateAt?, list_get, List.getElem?_eq_getElem (owned.1 n mem)]
  rfl

/-- Every state of the arena belongs to an LP. -/
theorem owner_of (owned : ExactStateOwnership net) {k : NodeKind} {s : RoleState (family (Role HostArm.Kept)) k}
    (mem : s ∈ net.stateArena k) : ∃ n ∈ net.nodes, ∃ eq : n.kind = k, stateAt? net n = some (eq ▸ s) := by
  obtain ⟨i, bound, rfl⟩ := List.mem_iff_getElem.mp mem
  obtain ⟨n, own, rfl, rfl, _⟩ := (owned.2 k i).mp bound
  exact ⟨n, own, rfl, by simp [stateAt?, list_get, bound]⟩

/-- An LP marks exactly its packets that the image marks. -/
theorem Imports.marks_iff (h : Imports bits im c net) {k : NodeKind} {r : Row (Role HostArm.Kept k)}
    (row : r ∈ imageRows bits im c k) {p : Nat} : p ∈ (decode (imageTable im) r).marked ↔
      p ∈ r.wire ∧ (imageTable im p).any Resident.marked = true := by
  rw [decode]
  simp only [Table.initial, h.sent k r row, Row.wire, List.mem_append, List.mem_filter, or_and_right]

/-- The imported descriptor is the copy that the first service sees. -/
theorem Imports.entries (h : Imports bits im c net)
    (loaded : ∀ d ∈ imported im, net.cut d.id.val = some .imported ↔ kindOf d.kind = .roceTrimmed)
    (size : ∀ t, net.trimming = some t → ∀ d ∈ imported im, kindOf d.kind = .roceTrimmed →
      min t.sizeBytes (originalOf im d).sizeBytes = d.size_bytes.val) :
    ∀ d ∈ imported im, initialCopy net d.id.val = copyOf d.id.val d := by
  intro d mem
  have cut := loaded d mem
  unfold initialCopy
  rw [h.packets d mem]
  cases setting : net.trimming with
  | none =>
    have no : kindOf d.kind ≠ .roceTrimmed := fun eq => by
      have := cut.mpr eq
      simp [SimulationImage.cut, setting] at this
    exact originalOf_intact no
  | some t =>
    simp only [SimulationImage.cut, setting, Option.bind_some] at cut
    by_cases header : kindOf d.kind = .roceTrimmed
    · simp only [cut.mpr header, beq_self_eq_true, ite_true, PacketIdentity.header, size t setting d mem header]
      simp only [originalOf, copyOf, factsOf, header]
    · simp only [beq_iff_eq, cut, header, ite_false, originalOf_intact header]
      rfl

/-- All the remaining static conditions except the origin cursors
come from the projection, the cut map and the validator. -/
theorem Imports.residual (h : Imports bits im c net) (one : OneQueue im) (owned : ExactStateOwnership net)
    (unique : UniqueEventKeys net.initialEvents) (marks : Marking im)
    (claims : validate.ownership.unique_payloads im.nodes.deref im.host_states.deref im.switch_states.deref
      im.initial_events.deref = ok (.Ok ()))
    (reserved : InitialOriginSequencesReserved net) : Residual net := by
  have claims : ((Owners.allHeld im.nodes.val im.host_states.val im.switch_states.val).map Prod.fst).Nodup :=
    by simpa [slice_val] using (Owners.unique_payloads claims).1
  have once {n : NodeDescriptor} (mem : n ∈ net.nodes) {s : RoleState (family (Role HostArm.Kept)) n.kind}
      (here : stateAt? net n = some s) : s.wireCopies.Nodup := h.toProjects.once one claims mem here
  have carries {p : Nat} (mark : (imageTable im p).any Resident.marked = true) :
      (net.packetIdentity p).kind.carriesMark = true := by
    obtain ⟨d, mem, rfl, bit⟩ := marked_packet mark
    rw [h.packets d mem]
    by_cases header : kindOf d.kind = .roceTrimmed
    · rw [originalOf_header header]; rfl
    · rw [originalOf_intact header]
      exact marks.kinds d (List.mem_filter.mp mem).1 bit
  refine ⟨?_, fun p => ⟨h.ids p, (h.bytes p).symm, h.original p⟩, ⟨?_, ?_⟩, reserved, ⟨?_, ?_, ?_⟩, h.copies⟩
  · intro k s mem
    obtain ⟨n, own, rfl, here⟩ := owner_of owned mem
    exact (List.nodup_append.mp (once own here)).2.1
  · intro n mem
    obtain ⟨s, here⟩ := declared_state owned mem
    rw [h.stores n mem s here]
    exact storeOf_formed h.ids (references_nodup h.ids unique (once mem here)) (references_named h.ids)
  · intro n mem s here
    rw [h.stores n mem s here]
    exact storeOf_matches h.ids (references_named h.ids)
  · intro e mem
    rw [h.events] at mem
    obtain ⟨a, own, rfl⟩ := List.mem_map.mp mem
    constructor
    · intro mark
      change bitOf im a = true at mark
      unfold bitOf at mark
      cases kindA : a.kind <;> simp only [kindA, Bool.false_eq_true] at mark
      · refine ⟨carries mark, .inl ⟨by simp [project, wire, kindA, EventProof.kind], ?_⟩⟩
        obtain ⟨d, inside, eq, _⟩ := marked_packet mark
        change (net.packetIdentity a.payload.val).kind = _
        have data := marks.inputs a own kindA d (List.mem_filter.mp inside).1 (UScalar.eq_of_val_eq eq)
        rw [← eq, h.packets d inside, originalOf_intact (by rw [data]; decide)]
        exact data
      all_goals exact ⟨carries mark, .inr (by simp [project, wire, kindA, EventProof.kind])⟩
    · intro carries
      rw [h.marked]
      change bitOf im a = _
      cases kindA : a.kind <;>
        simp [Event.carriesWire, project, wire, kindA, EventProof.kind] at carries <;> simp [bitOf, kindA, project, wire]
  · intro k s mem
    obtain ⟨n, own, rfl, here⟩ := owner_of owned mem
    have wires := once own here
    rw [h.arena] at mem
    obtain ⟨r, row, rfl⟩ := List.mem_map.mp mem
    have marks {p : Nat} := h.marks_iff (p := p) row
    have sub : (decode (imageTable im) r).marked.Sublist (decode (imageTable im) r).wireCopies := by
      simp only [decode, RoleState.wireCopies, h.sent _ r row]
      exact List.Sublist.append List.filter_sublist List.filter_sublist
    refine ⟨⟨List.Nodup.sublist sub wires,
      fun p inside => ?_⟩, fun p inside => ?_⟩
    · obtain ⟨wire, mark⟩ := marks.mp inside
      exact ⟨wire, carries mark⟩
    · rw [h.marked, Bool.eq_iff_iff, List.contains_iff_mem]
      exact ⟨fun m => (marks.mp m).2, fun mark => marks.mpr ⟨inside, mark⟩⟩
  · intro n mem p pin
    refine ⟨fun mark => carries (h.marked p ▸ mark), h.pinned n mem p pin⟩

end DispatchProof.Start
