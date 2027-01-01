import Proof.Dispatch.Lanes
import Proof.Dispatch.Returned
import Proof.Dispatch.Resting
import Proof.Dispatch.RunStart
import Proof.Dispatch.Segments
import Proof.Dispatch.Senders
import Proof.Dispatch.StartCuts

/-! # The state that `new` returns is the first state of a run

`Stage.start` asks for fourteen facts about the first state. `Passed` lists the
checks of the validator that they need, each a check that returned without a
refusal, and `Passed.stage` proves the facts from them and from the return of `new`.
What the driver gives stays a premise: the calls, the event queue and its model. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model SwitchArm
open HostArm (kindOf payloads)

/-- **The checks of the validator that the first state needs**, for the paths `via` of the
    sprayed packets. The callers in `validate.rs` are reviewed and not extracted. -/
structure Passed (im : Image) (via : Wiring.Choices) : Prop where
  flowIds : validate.structure.flow_ids im.flows.deref = ok (.Ok ())
  packetIds : validate.structure.packet_ids im.initial_packets.deref = ok (.Ok ())
  nodeIds : validate.structure.node_ids im.nodes.deref = ok (.Ok ())
  linkIds : validate.structure.link_ids im.links.deref = ok (.Ok ())
  /-- `structure::initial_events` accepted the events. -/
  scan : Nonempty (Scanned im.nodes.deref im.initial_events.deref)
  routed : Routed im
  homed : Homed im
  carried : Carried im
  owners : validate.ownership.unique_payloads im.nodes.deref im.host_states.deref im.switch_states.deref
    im.initial_events.deref = ok (.Ok ())
  services : Services im
  places : ∃ (T1 : Type) (siblings : core.ops.function.Fn T1 (Raw × Raw) Bool) (s1 : T1),
    validate.placement.positions siblings im.initial_events.deref s1 = ok (.Ok ()) ∧
      Siblings im via siblings s1
  stands : Stands im via
  lanes : Lanes im
  sends : Sends im
  claims : Claims im
  tables : Tabled im
  /-- The owner of an id has made it (`validate.pfc.reserve.origin`). -/
  made : ∀ q ∈ im.initial_packets.val, ∀ d ∈ im.nodes.val, d.id.val = q.id.val % im.nodes.val.length →
    q.id.val / im.nodes.val.length < nextId im d
  fit : Fit im
  sequenced : Sequenced im
  asked : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, Asked s.roce_selective g
  heard : Heard im
  unreleased : ∀ s ∈ im.host_states.val, HostArm.Unreleased (HostArm.scores s.tcp_receivers) s.generators.val s.stages.val
  /-- The card of a host names exactly the senders that wait for it, and its round goes on at a sender of the host, or behind the
      last one. -/
  attended : ∀ s ∈ im.host_states.val, HostArm.Attended im s.generators.val (HostArm.waitingOf s.pfc) ∧
    HostArm.turnsOf s.generators.val.length s.pfc = true
  /-- A TCP sender that waits for its next departure, or that has data in flight, has an attempt with an
      issued id, and only a sender that waits for an acknowledgment has a timer. -/
  issued : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val,
    HostArm.IdsIssued im.nodes.val.length s.next_payload_seq.val g
  /-- Each TCP sender with a SACK row agrees with its scoreboard. -/
  boarded : ∀ s ∈ im.host_states.val, HostArm.Boarded s.generators.val (HostArm.scores s.tcp_receivers)
  marks : Marking im
  few : ∀ plan, im.spray = some plan → plan.packet_choices.val.length ≤ 2 ^ 30
  slots : validate.structure.state_slots im.nodes.deref im.host_states.len im.switch_states.len = ok (.Ok ())
  tokens : Tokens im
  ticking : Ticking im
  reserved : ∃ next : event.NodeId → U64,
    Nonempty (Reserved im.nodes.deref im.initial_events.deref im.initial_packets.deref next) ∧
      ∀ d ∈ im.nodes.val, (next d.id).val = originAt im d

variable {im : Image} {via : Wiring.Choices} {bits : SentBits} {c' : Caches}
  {net : SimulationImage (family (Role HostArm.Kept))}
  {fallback : (n : NodeDescriptor) → RoleState (family (Role HostArm.Kept)) n.kind}
  {mode : scalar.ObservationMode} {x : State} {SPRAY : Bool}

/-! ## Facts from the returns -/

theorem Passed.exact (p : Passed im via) : Slots.Exact .Host im.nodes.val im.host_states.val.length ∧
    Slots.Exact .Switch im.nodes.val im.switch_states.val.length := by
  simpa [slice_val] using Slots.state_slots p.slots

/-- Every switch state belongs to a descriptor. Each outgoing link
    has a queue in the adaptive layout. -/
theorem Passed.one (p : Passed im via) : OneQueue im := by
  have locate (i : Nat) (s : image.SwitchState) (at_i : im.switch_states.val[i]? = some s) :
      ∃ n ∈ im.nodes.val, n.kind = .Switch ∧ n.state_slot.val = i := by
    obtain ⟨n, declared, own⟩ := List.mem_filterMap.mp ((p.exact.2.2 i).mpr (List.getElem?_eq_some_iff.mp at_i).1)
    cases kind : n.kind with
    | Host => simp [kind, role] at own
    | Switch => exact ⟨n, declared, kind, by simpa [kind] using own⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, run⟩ := p.homed
  cases policy : Routing.adaptive im with
  | false =>
    apply (OneQueue.single policy).mpr
    simp only [policy, Bool.false_eq_true, ite_false] at run
    intro s mem
    obtain ⟨slot, at'⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨n, declared, kind, own⟩ := locate slot s at'
    exact (ports_homed run n declared kind s (own ▸ at')).1
  | true =>
    apply (Routing.Inventory.ports policy).mpr
    simp only [policy, ite_true] at run
    intro i s at_i
    obtain ⟨n, declared, kind, rfl⟩ := locate i s at_i
    simpa only [slice_val] using AdaptiveProof.check_switches_queues run
      (n := n) (ss := s) (by simpa only [slice_val] using declared) kind (by simpa only [slice_val] using at_i)

theorem Passed.flows (p : Passed im via) : (im.flows.val.map (·.id.val)).Nodup := by
  simpa [slice_val] using flow_ids_unique p.flowIds

theorem Passed.packets (p : Passed im via) : (im.initial_packets.val.map (·.id.val)).Nodup := packet_ids_nodup p.packetIds

theorem Passed.nodes (p : Passed im via) : ∀ (i : Nat) (d : image.NodeDescriptor), im.nodes.val[i]? = some d → d.id.val = i := by
  intro i d at'
  rw [← slice_val] at at'
  obtain ⟨low, rfl⟩ := List.getElem?_eq_some_iff.mp at'
  exact node_ids_dense p.nodeIds i low

theorem Passed.ids (p : Passed im via) : (im.nodes.val.map (·.id.val)).Nodup := by
  have : im.nodes.val.map (·.id.val) = List.range im.nodes.val.length := by
    refine List.ext_getElem (by simp) fun i h _ => ?_
    simp only [List.getElem_map, List.getElem_range]
    exact p.nodes i _ (List.getElem?_eq_getElem (by simpa using h))
  rw [this]; exact List.nodup_range

theorem Passed.links (p : Passed im via) : ∀ j (h : j < im.links.val.length), (im.links.val[j]).id.val = j := by
  simpa only [slice_val] using link_ids_dense p.linkIds

theorem Passed.targets (p : Passed im via) : ∀ e ∈ im.initial_events.val, e.target.val < im.nodes.val.length :=
  scanned_targets p.scan p.nodeIds

/-- **The packet of each event is in the image**, except for a timeout. A completion is of the packet in service at its LP, and
    no `TxReady` is pending. -/
theorem Passed.named (p : Passed im via) :
    ∀ e ∈ im.initial_events.val, e.kind ≠ .RetransmissionTimeout → ∃ q ∈ im.initial_packets.val, q.id = e.payload := by
  intro e mem other
  cases kind : e.kind with
  | RetransmissionTimeout => exact absurd kind other
  | PacketArrival => obtain ⟨q, mq, id, _⟩ := p.lanes.inputs e mem kind; exact ⟨q, mq, id⟩
  | RemoteArrival => obtain ⟨q, mq, id, _⟩ := p.stands.brought e mem (.inl kind); exact ⟨q, mq, id⟩
  | PacingTimer => obtain ⟨q, mq, id, _⟩ := p.claims e mem kind; exact ⟨q, mq, id⟩
  | TxReady =>
    obtain ⟨_, _, _, places, _⟩ := p.places
    exact absurd kind ((Placed.positions places).quiet e (by simpa [slice_val] using mem))
  | TxComplete =>
    have low := p.targets e mem
    have declared := List.getElem_mem low
    have served := (completions_match p.services p.owners p.exact.2 p.nodes p.targets p.one).1 e mem kind _ declared (p.nodes _ _ (List.getElem?_eq_getElem low))
    obtain ⟨q, mq, id, _⟩ := p.stands.held _ declared _ served
    exact ⟨q, mq, UScalar.eq_of_val_eq id⟩

/-- No TCP segment is empty. -/
theorem Passed.full (p : Passed im via) : ∀ q ∈ im.initial_packets.val, ∀ d, q.kind = .TcpData d → 1 ≤ q.size_bytes.val := p.carried.full

/-- A timer token has no bytes. -/
theorem Passed.zero (p : Passed im via) :
    ∀ d ∈ im.initial_packets.val, kindOf d.kind = .rocePacingTimer → d.size_bytes.val = 0 := p.carried.zero

theorem Passed.claimed (p : Passed im via) :
    ((Owners.allHeld im.nodes.val im.host_states.val im.switch_states.val).map Prod.fst).Nodup ∧
      ∀ e ∈ im.initial_events.val,
        Owners.Outside (Owners.allHeld im.nodes.val im.host_states.val im.switch_states.val) e := by
  simpa [slice_val] using Owners.unique_payloads p.owners

/-- The validator placed each packet of the image on its course. -/
theorem Passed.positions (p : Passed im via) (h : Imports bits im c' net)
    (distinct : ∀ q, (Wiring.courseOf net im via q).Nodup) : Positions im (Wiring.courseOf net im via) := by
  obtain ⟨_, siblings, s1, places, pairs⟩ := p.places
  exact p.stands.positions (follows h p.flows) distinct p.claimed.2 p.services p.owners p.exact.2 places p.nodes p.targets p.one pairs
    (p.lanes.course h p.flows p.links) p.made

variable {H M A X Y : Type} [Ord M] {c : Containers H M A} {d : Driver A State Y} {clear : State → State}
  {fits : SwitchArm.Facts → Prop} {events : List Raw} {log : List (Visit H M State)}

/-- **The packets that are cut before the start are the stored headers**, for an image that satisfies `Imports`. -/
theorem Passed.loaded (p : Passed im via) (start : Starts im mode x) (h : Imports bits im c' net) (owned : ExactStateOwnership net)
    (ids : UniqueNodeIds net) (canonical : InitialKeysCanonical net) {t : Tables d net} (tabled : Wiring.Tabled d net im t)
    (decoded : Wiring.Decoded net im via) (cutting : Cutting im via) (steers : HostArm.ChosenRelayed net im via)
    {source : Nat → Option CutSource} (cuts : CutMap net (Wiring.courseOf net im via) source)
    (first : ∀ p, source p = some .imported ↔ IsHeader x p) (trims : 0 < headerSize im → net.trimming ≠ none)
    (loose : ∀ q ∈ imported im, kindOf q.kind = .roceTrimmed → Loose im q → q.id.val ∈ initialPayloadIds net) (q : Nat) :
    net.cut q = some .imported ↔ IsHeader x q := by
  obtain ⟨_, siblings, s1, places, _⟩ := p.places
  have single : Placed.Single siblings s1 im.initial_events.val := by simpa only [slice_val] using Placed.positions places
  exact cutting.loaded p.stands h tabled decoded (p.routed.relayed p.nodeIds h.nodes) steers p.flows p.packets
    (p.positions h (Wiring.wired tabled decoded).distinct) p.lanes p.claims single.quiet canonical ids
    (fun e me => ⟨_, List.getElem_mem (p.targets e me), p.nodes _ _ (List.getElem?_eq_getElem (p.targets e me))⟩) owned p.one loose start cuts first trims q

/-- **The state that `new` returns is the first state of the run.** -/
theorem Passed.stage (p : Passed im via) (start : Starts im mode x) (choices : Decodes SPRAY im x) (h : Imports bits im c' net)
    (owned : ExactStateOwnership net) (ids : UniqueNodeIds net) (keys : UniqueEventKeys net.initialEvents)
    (ours : ∀ p ∈ initialPayloadIds net, ∃ q ∈ im.initial_packets.val, q.id.val = p)
    (reserved : InitialOriginSequencesReserved net) {t : Tables d net} (tabled : Wiring.Tabled d net im t)
    (decoded : Wiring.Decoded net im via)
    (reuse : Reuses d (reads SPRAY im fits payloads).timers clear) {q last : Queue H M} {y₀ : Y} {final : State}
    {old₀ : Children} {ts : Timers} (calls : Calls c d q x y₀ old₀ ts log last final)
    (memory : ∀ visit ∈ log, StorageOK c visit) (init : InitialMachine net (prepared net fallback))
    (rep : Represents c net q (prepared net fallback)) (loaded : events = im.initial_events.val)
    (bit : ∀ e ∈ im.initial_events.val, c.marks e = bitOf im e)
    (marks : c.marks = (valuesOf (reads SPRAY im fits payloads) net x events log).marks)
    (cutting : Cutting im via) (single' : Edges.Single im) (steers : HostArm.ChosenRelayed net im via) (roles : InitialEventsRoleCorrect net) (canonical : InitialKeysCanonical net)
    (cuts : CutMap net (Wiring.courseOf net im via) (cutSource (reads SPRAY im fits payloads).header c.marks x log))
    (size : ∀ t, net.trimming = some t → t.sizeBytes = headerSize im) (trims : 0 < headerSize im → net.trimming ≠ none)
    (loose : ∀ q ∈ imported im, kindOf q.kind = .roceTrimmed → Loose im q → q.id.val ∈ initialPayloadIds net)
    (oracle : DescriptorOracleWellFormed net) :
    InitialFrames im net ∧ Stage c d net clear (reads SPRAY im fits payloads) (Wiring.courseOf net im via) x events log x
      (prepared net fallback) := by
  subst loaded
  obtain ⟨claims, outside⟩ := p.claimed
  have distinct := (Wiring.wired tabled decoded).distinct
  have positions := p.positions h distinct
  obtain ⟨_, siblings, s1, places, siblings'⟩ := p.places
  have single : Placed.Single siblings s1 im.initial_events.val := by simpa only [slice_val] using Placed.positions places
  have named : ∀ e ∈ im.initial_events.val, e.kind = .PacingTimer → ∃ q ∈ im.initial_packets.val, q.id.val = e.payload.val :=
    fun e me kind => (p.claims e me kind).imp fun _ found => ⟨found.1, congrArg UScalar.val found.2.1⟩
  have packet : ∀ {p' t}, (SwitchArm.packets x p').map (fun e => (factsOf e.descriptor).original im) = some t →
      ∃ q ∈ im.initial_packets.val, q.id.val = p' ∧ (factsOf q).original im = t := fun held => by
    obtain ⟨e, stored, facts⟩ := Option.map_eq_some_iff.mp held
    obtain ⟨mem, id, _⟩ := start.entry stored
    exact ⟨e.descriptor, image_packet mem, id, facts⟩
  have declared : ∀ e ∈ im.initial_events.val, ∃ n ∈ im.nodes.val, n.id.val = e.target.val := fun e me =>
    ⟨_, List.getElem_mem (p.targets e me), p.nodes _ _ (List.getElem?_eq_getElem (p.targets e me))⟩
  have keys' : InitialKeysCanonical net := canonical
  have relayed := p.routed.relayed p.nodeIds h.nodes
  have first : ∀ q, cutSource (reads SPRAY im fits payloads).header c.marks x log q = some .imported ↔ IsHeader x q :=
    fun q => cutSource_imported_iff
  have loaded := p.loaded start h owned ids canonical tabled decoded cutting steers cuts first trims loose
  have state : ∀ m ∈ net.nodes, stateAt? net m = some ((prepared net fallback).localState m) := fun m declared =>
    (h.toProjects.opening (fallback := fallback) owned p.one declared).elim fun _ all => all.2.2.1
  have residual := h.residual p.one owned keys p.marks p.owners reserved
  refine ⟨cutting.frames p.stands h tabled decoded relayed steers p.flows p.packets positions p.lanes p.claims single.quiet keys' ids declared
    owned p.one loose single' start cuts first size trims oracle, ?_⟩
  refine Stage.start reuse start.unused.timers calls memory init rep ?_ ?_ ?_ (fun e me => ?_)
    (start.still p.few (fun s host g sends => (p.asked s host g sends).counted) (fun s host r mem => p.heard.edged host mem) p.unreleased p.attended p.issued
      p.boarded (start.segments p.sequenced p.full))
    (h.booked owned p.one positions outside single named) (fun p' t held => ?_)
    (fun m declared p' waits => (start.waits h owned p.one p.stands outside positions.served choices m declared p' waits).imp_left identity_travels) ids marks
    (fun e me comes => start.live positions me (comes.elim .inl .inr)) (start.carries h p.claims)
    (fun b mem => ⟨p.lanes.begins h tabled decoded b mem, h.paces p.claims b mem⟩) (fun m declared p' some' => ?_) (fun e me => (residual.marks.1 e me).1)
    (fun b mem is => ?_) (fun p' has => ?_) (fun _ has => identity_travels (start.steered p.few choices p.stands.raised has)) (start.unspent p.few)
    (start.residing h owned p.one positions claims outside single siblings' p.packets declared p.stands.raised) cuts ?_
    (.initial cuts (fun _ => Iff.rfl) state rfl loaded) (start.unlisted p.packets fun q => (loaded q).mp)
    (by
      rintro p' (⟨_, mem, rfl⟩ | ⟨d, md, home, low⟩)
      · exact h.below owned p.one positions mem
      · intro n mem eq
        obtain ⟨d', md', id, _, _, _, count⟩ := h.toProjects.opening (fallback := fallback) owned p.one mem
        have size : net.nodes.length = im.nodes.val.length := by rw [← h.nodes, List.length_map]
        rw [size] at eq ⊢
        obtain rfl : d' = d := List.inj_on_of_nodup_map p.ids md' md (id.trans (eq.trans home.symm))
        change _ < counters HostArm.payloads ((prepared net fallback).localState n)
        rw [count]; exact low)
  · rw [h.events]
    exact List.map_congr_left fun e me => by simp [project, bit e me]
  · intro p' held
    obtain ⟨t, is⟩ := Option.ne_none_iff_exists'.mp held
    obtain ⟨q, mq, id, _⟩ := packet is
    exact id ▸ h.below owned p.one positions mq
  · intro p' mem
    obtain ⟨q, mq, id⟩ := ours p' mem
    exact id ▸ h.below owned p.one positions mq
  · exact h.gone owned p.one positions claims outside single named me
      ⟨_, List.getElem_mem (p.targets e me), p.nodes _ _ (List.getElem?_eq_getElem (p.targets e me))⟩
  · obtain ⟨q, mq, _, rfl⟩ := packet held
    exact cutting.given single' p.fit p.sequenced mq
  · obtain ⟨q, mq, id, _⟩ := start.recorded p.tables some'
    exact ⟨id ▸ h.below owned p.one positions mq, start.unrecorded h p.claims p.tables p.packets some'⟩
  · rw [h.events] at mem
    obtain ⟨e, me, rfl⟩ := List.mem_map.mp mem
    exact start.arrived positions choices me (kind_injective is)
  · obtain ⟨⟨q, mq, id⟩, free⟩ := start.noted p.few choices outside single has
    refine ⟨id ▸ h.below owned p.one positions mq, fun b mem early => ?_⟩
    rw [h.events] at mem
    obtain ⟨e, me, rfl⟩ := List.mem_map.mp mem
    exact free e me (early.elim (fun is => .inr (kind_injective is.1)) fun is => .inl (kind_injective is))
  · refine .initial (cutting.flight p.stands h distinct p.flows positions keys' single siblings') (fun _ => Iff.rfl) state
      (h.on_course owned p.one positions claims outside ids) (h.issued owned p.one positions) (h.booked owned p.one positions outside single named)
      (fun b mem => ?_) (fun m declared' q serves => ?_) (cutting.link p.stands h distinct p.flows p.packets single.quiet roles ids)
    · obtain ⟨e, me, rfl⟩ := h.pending mem
      have gone := h.gone (fallback := fallback) owned p.one positions claims outside single named me (declared e me)
      exact ⟨gone.served, gone.came, gone.timed⟩
    · obtain ⟨n, md, id, _, _, busy, _⟩ := h.toProjects.opening (fallback := fallback) owned p.one declared'
      obtain ⟨e, me, kind, target, payload⟩ := positions.served n md q ((busy q).mp serves)
      refine ⟨project (bitOf im) e, ?_, completes.mpr kind, target.trans id, payload⟩
      change _ ∈ net.initialEvents
      rw [h.events]; exact List.mem_map_of_mem me

/-! ## The run of the model image -/

section Run

variable {sides : Sides} {facts : SwitchArm.Facts → Prop} {via : Wiring.Choices}

/-- The model image of the run is the Rust image. -/
theorem Passed.imports (p : Passed im via) (start : Starts im mode x) (whole : ∀ t : SwitchArm.Facts, facts t → t.kind ≠ .roceTrimmed)
    {log : List (Visit H M State)} :
    Imports (valuesAt SPRAY facts im x log).sent im (caches x) (imageAt sides SPRAY facts im x log) :=
  start.imports p.one (completions_match p.services p.owners p.exact.2 p.nodes p.targets p.one).2 p.exact.1 p.exact.2 p.ids p.tokens p.zero whole

/-- A run of an image with a cut packet has a header size. -/
theorem runImage_trims {log : List (Visit H M State)} : 0 < headerSize im → (imageAt sides SPRAY facts im x log).trimming ≠ none := fun some' => by
  change (if headerSize im = 0 then none else some _) ≠ none
  rw [ite_eq_right (Nat.pos_iff_ne_zero.mp some')]
  exact Option.some_ne_none _

/-- The run cuts to the header size of the image. -/
theorem runImage_size {log : List (Visit H M State)} {t : Trimming} (is : (imageAt sides SPRAY facts im x log).trimming = some t) :
    t.sizeBytes = headerSize im := by
  change (if headerSize im = 0 then none else some _) = some t at is
  split at is <;> cases is
  rfl

/-- A cut packet that no port and no event holds stays at every host, and its sender is at one. -/
theorem Passed.loose_run (p : Passed im via) (cutting : Cutting im via) {log : List (Visit H M State)} :
    ∀ q ∈ imported im, kindOf q.kind = .roceTrimmed → Loose im q → q.id.val ∈ initialPayloadIds (imageAt sides SPRAY facts im x log) := by
  intro q inside cut alone
  obtain ⟨c, kind⟩ : ∃ c, q.kind = .RoceTrimmed c := by cases k : q.kind <;> rw [k] at cut <;> first | exact ⟨_, rfl⟩ | cases cut
  obtain ⟨_, _, s, ms, _⟩ := cutting.sized q (image_packet inside) c kind
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp ms
  obtain ⟨⟨id, k, slot⟩, md, is'⟩ := List.mem_filterMap.mp ((p.exact.1.2 i).mpr (List.getElem?_eq_some_iff.mp at').1)
  cases k with
  | Switch => simp [role] at is'
  | Host =>
    have declared : (⟨id.val, .host, slot.val⟩ : NodeDescriptor) ∈ im.nodes.val.map descriptor := List.mem_map_of_mem md
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, declared, List.mem_append_left _ (List.mem_append_right _ ?_)⟩)
    change _ ∈ pinsOf im id.val
    unfold pinsOf
    rw [nodeOf_mem p.ids declared]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨inside, by simpa using alone⟩, rfl⟩)

/-- **The packets that are cut before the start of the run are the stored headers.** -/
theorem Passed.loaded_run (p : Passed im via) (start : Starts im mode x) (nodes : d.nodes = im.nodes.deref) (valid : Validated d im.initial_events.deref)
    {t : Tables d (imageAt sides SPRAY facts im x log)} (tabled : Wiring.Tabled d (imageAt sides SPRAY facts im x log) im t)
    (decoded : Wiring.Decoded (imageAt sides SPRAY facts im x log) im via)
    (whole : ∀ t : SwitchArm.Facts, facts t → t.kind ≠ .roceTrimmed) (own : via = HostArm.pathsOf (valuesAt SPRAY facts im x log).chosen)
    (cutting : Cutting im via) (steers : HostArm.ChosenRelayed (imageAt sides SPRAY facts im x log) im via) (q : Nat) :
    (imageAt sides SPRAY facts im x log).cut q = some .imported ↔ IsHeader x q := by
  have h := p.imports (sides := sides) (SPRAY := SPRAY) (facts := facts) start whole (log := log)
  have owned := DispatchProof.Projects.owned h.toProjects p.exact.1 p.exact.2
  obtain ⟨next, ⟨checked⟩, counts⟩ := p.reserved
  have static := h.static nodes valid t p.one owned p.marks p.owners (runImage_reserved h owned p.one
    (p.positions h (Wiring.wired tabled decoded).distinct) p.ids p.tokens p.named
    (fun e me s ms => (start.listed e me s ms).imp fun _ h => ⟨h.1, h.2.1⟩) checked counts)
  subst own
  exact p.loaded start h owned static.1.1 static.1.2.2.2.2.2.2.2.2.1 tabled decoded cutting steers runImage_cuts
    (fun _ => cutSource_imported_iff) runImage_trims (p.loose_run cutting) q

/-- **The run of the model image starts in the state that `new` returns, and the image is
    well formed.** What is left are the calls, the queue and its model, and the tables of
    routes and links. -/
theorem Passed.run (p : Passed im via) (start : Starts im mode x) (choices : Decodes SPRAY im x)
    (nodes : d.nodes = im.nodes.deref) (valid : Validated d im.initial_events.deref)
    {t : Tables d (imageAt sides SPRAY facts im x log)}
    (tabled : Wiring.Tabled d (imageAt sides SPRAY facts im x log) im t)
    (decoded : Wiring.Decoded (imageAt sides SPRAY facts im x log) im via)
    (reuse : Reuses d (reads SPRAY im facts payloads).timers clear) {q last : Queue H M} {y₀ : Y} {final : State}
    {old₀ : Children} {ts : Timers} (calls : Calls c d q x y₀ old₀ ts log last final)
    (memory : ∀ visit ∈ log, StorageOK c visit)
    (init : InitialMachine (imageAt sides SPRAY facts im x log) (prepared (imageAt sides SPRAY facts im x log) fallback))
    (rep : Represents c (imageAt sides SPRAY facts im x log) q (prepared (imageAt sides SPRAY facts im x log) fallback))
    (marks : c.marks = (valuesAt SPRAY facts im x log).marks)
    (whole : ∀ t : SwitchArm.Facts, facts t → t.kind ≠ .roceTrimmed) (own : via = HostArm.pathsOf (valuesAt SPRAY facts im x log).chosen)
    (cutting : Cutting im via) (single : Edges.Single im) (steers : HostArm.ChosenRelayed (imageAt sides SPRAY facts im x log) im via) :
    (StaticImageWellFormed (imageAt sides SPRAY facts im x log) ∧
      InitialEventsRoleCorrect (imageAt sides SPRAY facts im x log)) ∧
    InitialFrames im (imageAt sides SPRAY facts im x log) ∧ Stage c d (imageAt sides SPRAY facts im x log) clear (reads SPRAY im facts payloads)
      (Wiring.courseOf (imageAt sides SPRAY facts im x log) im via) x im.initial_events.val log x
      (prepared (imageAt sides SPRAY facts im x log) fallback) := by
  have h := p.imports (sides := sides) (SPRAY := SPRAY) (facts := facts) start whole (log := log)
  have owned := DispatchProof.Projects.owned h.toProjects p.exact.1 p.exact.2
  obtain ⟨next, ⟨checked⟩, counts⟩ := p.reserved
  have reserved := runImage_reserved h owned p.one (p.positions h (Wiring.wired tabled decoded).distinct) p.ids p.tokens
    p.named (fun e me s ms => (start.listed e me s ms).imp fun _ h => ⟨h.1, h.2.1⟩) checked counts
  have static := h.static nodes valid t p.one owned p.marks p.owners reserved
  refine ⟨static, p.stage start choices h owned static.1.1 static.1.2.2.2.1
    (fun _ mem => runImage_named h owned p.one (p.positions h (Wiring.wired tabled decoded).distinct) p.tokens p.named
      (fun e me s ms => (start.listed e me s ms).imp fun _ h => ⟨h.1, h.2.1⟩) mem) reserved tabled decoded reuse calls
    memory init rep rfl (fun e me => ?_) marks cutting single steers static.2 static.1.2.2.2.2.2.2.2.2.1
      ?_ (fun _ => runImage_size) runImage_trims (p.loose_run cutting) static.1.2.2.2.2.2.2.2.2.2.1⟩
  · rw [marks]
    exact start.bits me
  · subst own
    rw [marks]
    exact runImage_cuts

end Run

end DispatchProof.Start
