import Proof.Dispatch.Admitted
import Proof.Dispatch.Reserved
import Proof.Dispatch.RunImage

/-! # The model image at the real start of a run

`RunImage.lean` defines the model image of a run. Here the facts about its values at
the start come from the state `x` that `new` returns and from the validator's checks:

* `Starts.names`, `Starts.busy`: the two premises of `runImage_imports` about the values.
* `Starts.imports`: so the model image is the Rust image (`Imports`).
* `Starts.tokens`: each timer token of the model is loaded, with its packet.
* `runImage_named`: each id that the image names is the id of a packet of it.
* `runImage_reserved`: the origin counters are past all ids and keys of the image.
* `Starts.static`: the model image is well formed (`Machine.static`). -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model SwitchArm Assembly
open HostArm (kindOf payloads)

variable {HeapT M : Type} {SPRAY : Bool} {fits : SwitchArm.Facts → Prop} {im : Image} {mode : scalar.ObservationMode}
  {x : State} {log : List (Visit HeapT M State)} {sides : Sides} {course : Course}

/-- The values of the run from the image `im` that starts in `x` and has the log `log`. -/
noncomputable abbrev valuesAt (SPRAY : Bool) (fits : SwitchArm.Facts → Prop) (im : Image) (x : State)
    (log : List (Visit HeapT M State)) : Values :=
  valuesOf (reads SPRAY im fits payloads) (nodesOnly im) x im.initial_events.val log

/-- The model image of this run. -/
noncomputable abbrev imageAt (sides : Sides) (SPRAY : Bool) (fits : SwitchArm.Facts → Prop) (im : Image) (x : State)
    (log : List (Visit HeapT M State)) : SimulationImage Rows :=
  runImage sides (valuesAt SPRAY fits im x log) im x

/-! ## The values at the start -/

/-- The run names each packet that `new` stores. -/
theorem Starts.names (start : Starts im mode x) {d : Packet} (mem : d ∈ imported im) :
    (valuesAt SPRAY fits im x log).identity d.id.val = some ((factsOf d).original im) := by
  obtain ⟨e, stored, rfl⟩ := start.stored mem
  have held : (reads SPRAY im fits payloads).identity x e.descriptor.id.val = some ((factsOf e.descriptor).original im) := by
    change (packets x e.descriptor.id.val).map _ = _
    rw [stored]; rfl
  exact identified_iff.mpr ⟨by simp [first, held], .inl held⟩

/-- **A packet in service has the mark of the image**: its completion is an event of the
    image, so the run reads its mark in the first state. -/
theorem Starts.busy (start : Starts im mode x) (one : OneQueue im)
    (served : ∀ d ∈ im.nodes.val, ∀ p, (p, false) ∈ heldAt im d → ∃ e ∈ im.initial_events.val,
      e.kind = .TxComplete ∧ e.target.val = d.id.val ∧ e.payload.val = p)
    (hosts : Slots.Exact .Host im.nodes.val im.host_states.val.length)
    (switches : Slots.Exact .Switch im.nodes.val im.switch_states.val.length) :
    ∀ k, ∀ r ∈ imageRows (valuesAt SPRAY fits im x log).sent im (caches x) k, ∀ p, r.busy = some p →
      r.sent = (imageTable im p).any Resident.marked := by
  intro k r mem p serves
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp mem
  have bit : r.sent = (valuesAt SPRAY fits im x log).sent k i p := by
    cases k with
    | host =>
      obtain ⟨h, _, rfl⟩ := DispatchProof.Start.indexed (f := HostArm.row _ (caches x).indices (caches x).ledger im) at'
      change (h.in_service.map (·.val)).any _ = _
      rw [show h.in_service.map (·.val) = some p from serves]; rfl
    | switch =>
      obtain ⟨s, _, rfl⟩ := DispatchProof.Start.indexed (f := row _ (caches x).bytes (caches x).orders im) at'
      change (s.queues.val.head?.bind fun q => q.in_service.map (·.val)).any _ = _
      rw [show (s.queues.val.head?.bind fun q => q.in_service.map (·.val)) = some p from serves]; rfl
  -- An LP of the image has this slot.
  obtain ⟨n, found⟩ : ∃ n, (im.nodes.val.map descriptor).find? (fun m => m.kind = k ∧ m.stateSlot = i) = some n := by
    refine Option.isSome_iff_exists.mp (List.find?_isSome.mpr ?_)
    have low := (List.getElem?_eq_some_iff.mp at').1
    have named : ∃ t : model.NodeKind, role t = k ∧ i ∈ Slots.named t im.nodes.val := by
      cases k with
      | host => exact ⟨.Host, rfl, (hosts.2 i).mpr (lt_of_lt_of_eq low List.length_mapIdx)⟩
      | switch => exact ⟨.Switch, rfl, (switches.2 i).mpr (lt_of_lt_of_eq low List.length_mapIdx)⟩
    obtain ⟨t, rfl, inside⟩ := named
    obtain ⟨d, own, is⟩ := List.mem_filterMap.mp inside
    obtain ⟨kind, slot⟩ := Option.ite_none_right_eq_some.mp is
    exact ⟨descriptor d, List.mem_map_of_mem own, by simp [descriptor, kind, Option.some.inj slot]⟩
  obtain ⟨d, own, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
  obtain ⟨rfl, rfl⟩ : role d.kind = k ∧ d.state_slot.val = i := by
    have := List.find?_some found; exact of_decide_eq_true this
  have holds : (p, false) ∈ heldAt im d := by rw [row_at one at']; simp [serves]
  obtain ⟨e, me, kind, target, payload⟩ := served d own p holds
  rw [bit]
  have self : (nodesOnly im).nodes.find? (fun m => m.kind = role d.kind ∧ m.stateSlot = d.state_slot.val) =
      some (descriptor d) := found
  simp only [valuesAt, valuesOf, self, Option.getD_some]
  rw [pick_initial me ⟨kind, target, payload⟩]
  change (packets x p).any _ = _
  rw [start.table]
  simp only [initial, imageTable, Option.any_map, Function.comp_def]

/-- **The model image of the run is the Rust image.** -/
theorem Starts.imports (start : Starts im mode x) (one : OneQueue im)
    (served : ∀ d ∈ im.nodes.val, ∀ p, (p, false) ∈ heldAt im d → ∃ e ∈ im.initial_events.val,
      e.kind = .TxComplete ∧ e.target.val = d.id.val ∧ e.payload.val = p)
    (hosts : Slots.Exact .Host im.nodes.val im.host_states.val.length)
    (switches : Slots.Exact .Switch im.nodes.val im.switch_states.val.length)
    (ids : (im.nodes.val.map (·.id.val)).Nodup) (tokens : Tokens im)
    (zero : ∀ d ∈ im.initial_packets.val, kindOf d.kind = .rocePacingTimer → d.size_bytes.val = 0)
    (made : ∀ t : SwitchArm.Facts, fits t → t.kind ≠ .roceTrimmed) :
    Imports (valuesAt SPRAY fits im x log).sent im (caches x) (imageAt sides SPRAY fits im x log) :=
  runImage_imports ids (fun _ => start.names) (valued_whole made) (start.busy one served hosts switches) tokens zero

/-- **Each timer token of the model is loaded**, for `Loaded`. `plain` says
    which tokens the image has. -/
theorem Starts.tokens {Token : image.PacketKind → Prop} (start : Starts im mode x)
    (unmade : ∀ t : SwitchArm.Facts, fits t → t.kind ≠ .rocePacingTimer)
    (plain : ∀ d ∈ im.initial_packets.val, kindOf d.kind = .rocePacingTimer → Token d.kind) (p : Nat)
    (token : ((imageAt sides SPRAY fits im x log).packetIdentity p).kind = .rocePacingTimer) :
    ∃ u, (valuesAt SPRAY fits im x log).loaded p = some u ∧ Token u.2.kind := by
  obtain ⟨t, held, kind⟩ := runImage_tokens unmade token
  obtain ⟨e, stored, rfl⟩ := Option.map_eq_some_iff.mp
    (show (packets x p).map (fun e => (factsOf e.descriptor).original im) = some t from held)
  obtain ⟨mem, _, live⟩ := start.entry stored
  refine ⟨(e.sourceTime, e.descriptor), ?_, plain _ (image_packet mem) ?_⟩
  rotate_left
  · rw [Facts.original_kind] at kind
    split at kind
    · cases kind
    · exact kind
  change content x p = _
  have stored : SwitchArm.packets x p = some e := stored
  simp [content, stored, live]

/-- The mark of an initial event is the CE bit of its packet in the image. -/
theorem Starts.bits (start : Starts im mode x) {e : FelProof.Live.Raw} (mem : e ∈ im.initial_events.val) :
    (valuesAt SPRAY fits im x log).marks e = bitOf im e := by
  refine (pick_initial (P := (· = e)) (value := ((reads SPRAY im fits payloads).bit · e)) mem rfl).trans ?_
  have table : (packets x e.payload.val).any (·.descriptor.ecn_marked) =
      (imageTable im e.payload.val).any Resident.marked := by
    rw [start.table]
    simp only [initial, imageTable, Option.any_map, Function.comp_def]
  unfold Reads.bit bitOf
  cases e.kind <;> first | exact table | rfl

/-! ## The origin counters -/

/-- The counter for the keys of an LP's events. -/
def originAt (im : Image) (d : image.NodeDescriptor) : Nat :=
  match d.kind with
  | .Host => (im.host_states.val[d.state_slot.val]?).elim 0 (·.next_origin_seq.val)
  | .Switch => (im.switch_states.val[d.state_slot.val]?).elim 0 (·.next_origin_seq.val)

private theorem counted {α β : Type} {f : Nat → α → β} {l : List α} {i : Nat} {g : β → Nat} {k : α → Nat}
    (same : ∀ a, g (f i a) = k a) : ((l.mapIdx f)[i]?).elim 0 g = (l[i]?).elim 0 k := by
  rw [List.getElem?_mapIdx]
  cases l[i]? <;> simp [same]

theorem runImage_origin {values : Values} {x₀ : State} (ids : (im.nodes.val.map (·.id.val)).Nodup)
    {d : image.NodeDescriptor} (own : d ∈ im.nodes.val) :
    (runImage sides values im x₀).initialNextOriginSeq d.id.val = originAt im d := by
  change (nodeOf im (descriptor d).id).elim 0 _ = _
  rw [nodeOf_mem ids (List.mem_map_of_mem own)]
  obtain ⟨id, kind, slot⟩ := d
  cases kind with
  | Host =>
    change ((im.host_states.val.mapIdx _)[slot.val]?).elim 0 _ = (im.host_states.val[slot.val]?).elim 0 _
    exact counted fun _ => rfl
  | Switch =>
    change ((im.switch_states.val.mapIdx _)[slot.val]?).elim 0 _ = (im.switch_states.val[slot.val]?).elim 0 _
    exact counted fun _ => rfl

/-- **Each id that the image names is the id of a packet of the image.** -/
theorem runImage_named {values : Values} (h : Imports values.sent im (caches x) (runImage sides values im x))
    (owned : ExactStateOwnership (runImage sides values im x)) (one : OneQueue im) (positions : Positions im course)
    (tokens : Tokens im) (named : ∀ e ∈ im.initial_events.val, e.kind ≠ .RetransmissionTimeout →
      ∃ q ∈ im.initial_packets.val, q.id = e.payload)
    (sent : ∀ e ∈ x.tcp_sent_segments.entries, ∀ s ∈ e.2.entries, ∃ q ∈ im.initial_packets.val, q.id = s.2.id)
    {p : Nat} (mem : p ∈ initialPayloadIds (runImage sides values im x)) :
    ∃ q ∈ im.initial_packets.val, q.id.val = p := by
  have event {e : Event} (mem : e ∈ (runImage sides values im x).initialEvents)
      (kind : e.kind ≠ .retransmissionTimeout) : ∃ q ∈ im.initial_packets.val, q.id.val = e.payload := by
    rw [h.events] at mem
    obtain ⟨a, own, rfl⟩ := List.mem_map.mp mem
    obtain ⟨q, mq, id⟩ := named a own fun is => kind (by simp [project, wire, is, EventProof.kind])
    exact ⟨q, mq, congrArg UScalar.val id⟩
  have at_lp {n : NodeDescriptor} (declared : n ∈ (runImage sides values im x).nodes)
      {s : RoleState Rows n.kind} (here : stateAt? (runImage sides values im x) n = some s)
      {p : Nat} (holds : p ∈ s.wireCopies) : ∃ q ∈ im.initial_packets.val, q.id.val = p := by
    obtain ⟨d, own, rfl, r, at', rfl⟩ := h.toProjects.state declared here
    refine positions.known p (.inl ⟨d, own, ?_⟩)
    rw [row_at one at']
    rcases List.mem_append.mp holds with waits | serves
    · exact ⟨true, by simpa [decode] using waits⟩
    · exact ⟨false, by simpa [decode] using serves⟩
  simp only [initialPayloadIds, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap,
    Option.mem_toList] at mem
  rcases mem with ⟨e, ⟨mem, kind⟩, rfl⟩ | ⟨n, declared, (⟨entry, mem, rfl⟩ | pin) | ⟨s, here, holds | ⟨seg, mem, rfl⟩⟩⟩
  · exact event mem (by simpa using kind)
  · obtain ⟨s, here⟩ := declared_state owned declared
    rw [h.stores n declared s here] at mem
    obtain ⟨p, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨r, own, rfl⟩ := mem_named.mp inside
    rw [h.ids]
    simp only [initialOwnedReferencesFor, ownedRoleStateReferences, pendingOwnedReferencesFor,
      List.mem_append, List.mem_map, List.mem_filter] at own
    rcases own with ⟨e, ⟨me, both⟩, rfl⟩ | ⟨p, waits, rfl⟩ | ⟨p, serves, rfl⟩
    · simp only [ownedEventReference, h.ids]
      exact event me (by simp at both; exact both.2)
    · simp only [ownedQueueReference, h.ids]
      exact at_lp declared here (List.mem_append_left _ waits)
    · simp only [ownedInServiceReference, h.ids]
      exact at_lp declared here (List.mem_append_right _ serves)
  · change p ∈ pinsOf im n.id at pin
    unfold pinsOf at pin
    split at pin
    · rename_i slot _
      rcases List.mem_append.mp pin with pin | loose
      · cases host : im.host_states.val[slot]? with
        | none => simp [host] at pin
        | some s =>
          simp only [host, Option.elim_some, List.mem_map, List.mem_filterMap] at pin
          obtain ⟨q, ⟨g, mg, token⟩, rfl⟩ := pin
          obtain ⟨d, own, id, _⟩ := tokens s (List.mem_of_getElem? host) g mg q token
          exact ⟨d, own, congrArg UScalar.val id⟩
      · obtain ⟨d, mem, id⟩ := List.mem_map.mp loose
        exact ⟨d, image_packet (List.mem_filter.mp mem).1, id⟩
    · cases pin
  · exact at_lp declared here holds
  · obtain ⟨d, own, rfl, r, at', rfl⟩ := h.toProjects.state declared here
    change seg ∈ sentAt (decode (imageTable im) r) at mem
    obtain ⟨id, kind, slot⟩ := d
    cases kind with
    | Switch => cases mem
    | Host =>
      obtain ⟨_, _, rfl⟩ := indexed (f := HostArm.row values.sent (caches x).indices (caches x).ledger im) at'
      obtain ⟨e, inside, mem⟩ := List.mem_flatMap.mp mem
      obtain ⟨s, ms, rfl⟩ := List.mem_map.mp mem
      obtain ⟨q, mq, id⟩ := sent e (List.mem_filter.mp (List.mem_reverse.mp inside)).1 s (List.mem_reverse.mp ms)
      exact ⟨q, mq, congrArg UScalar.val id⟩

/-- **The counters are past every key and every id of the image** (`Residual.reserved`).
    `named` is the lookup of the packet of each event that is no retransmission timer. -/
theorem runImage_reserved {values : Values} (h : Imports values.sent im (caches x) (runImage sides values im x))
    (owned : ExactStateOwnership (runImage sides values im x)) (one : OneQueue im) (positions : Positions im course)
    (ids : (im.nodes.val.map (·.id.val)).Nodup) (tokens : Tokens im)
    (named : ∀ e ∈ im.initial_events.val, e.kind ≠ .RetransmissionTimeout →
      ∃ q ∈ im.initial_packets.val, q.id = e.payload)
    (sent : ∀ e ∈ x.tcp_sent_segments.entries, ∀ s ∈ e.2.entries, ∃ q ∈ im.initial_packets.val, q.id = s.2.id) {next : event.NodeId → U64}
    (checked : Reserved im.nodes.deref im.initial_events.deref im.initial_packets.deref next)
    (counts : ∀ d ∈ im.nodes.val, (next d.id).val = originAt im d) :
    InitialOriginSequencesReserved (runImage sides values im x) := by
  have packet {p : Nat} := runImage_named (p := p) h owned one positions tokens named sent
  have size : (runImage sides values im x).nodes.length = im.nodes.val.length := by rw [← h.nodes, List.length_map]
  refine ⟨fun n declared e mem owner => ?_, fun n declared kind p mem owner => ?_⟩
  · rw [← h.nodes] at declared
    obtain ⟨d, own, rfl⟩ := List.mem_map.mp declared
    rw [h.events] at mem
    obtain ⟨a, ma, rfl⟩ := List.mem_map.mp mem
    change _ < (runImage sides values im x).initialNextOriginSeq d.id.val
    rw [runImage_origin ids own, ← counts d own]
    exact checked.events_below d (by simpa [slice_val] using own) a (by simpa [slice_val] using ma)
      (UScalar.eq_of_val_eq owner)
  · rw [← h.nodes] at declared
    obtain ⟨d, own, rfl⟩ := List.mem_map.mp declared
    obtain ⟨q, mq, rfl⟩ := packet mem
    rw [size] at owner ⊢
    change _ < (runImage sides values im x).initialNextOriginSeq d.id.val
    rw [runImage_origin ids own]
    have low := positions.made q mq d own owner.symm
    obtain ⟨id, k, slot⟩ := d
    cases k with
    | Host => cases kind
    | Switch => exact low

/-! ## The well-formed image -/

/-- **`Machine.static`**: the model image of a run is well formed, from the validator's checks
    of the nodes, the events (`Validated`), the links and the channels (`Tables`), the marks
    and the owners. -/
theorem Imports.static {bits : SentBits} {c : Caches} {net : SimulationImage Rows} (h : Imports bits im c net)
    {A X Y : Type} {d : Driver A X Y} (nodes : d.nodes = im.nodes.deref) (valid : Validated d im.initial_events.deref)
    (tables : Tables d net) (one : OneQueue im) (owned : ExactStateOwnership net) (marks : Marking im)
    (claims : validate.ownership.unique_payloads im.nodes.deref im.host_states.deref im.switch_states.deref
      im.initial_events.deref = ok (.Ok ()))
    (reserved : InitialOriginSequencesReserved net) :
    StaticImageWellFormed net ∧ InitialEventsRoleCorrect net := by
  have nodes : d.nodes.val.map descriptor = net.nodes := by rw [nodes, slice_val]; exact h.nodes
  have head := headers (bitOf im) nodes (by rw [slice_val]; exact h.events.symm) valid
  have rest := h.residual one owned head.unique marks claims reserved
  have l := tables.facts nodes head.nodes
  exact ⟨⟨head.nodes, owned, rest.services, head.unique, head.ordered, l.unique, l.routes,
    head.targets, head.canonical, rest.oracle, rest.stores, rest.reserved, l.rates, l.endpoints,
    l.bounds, l.channels, l.directed, rest.marks, h.copies⟩, head.roles⟩

end DispatchProof.Start
