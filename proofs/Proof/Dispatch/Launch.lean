import Proof.Dispatch.Lanes
import Proof.Dispatch.Returned
import Proof.Dispatch.Resting
import Proof.Dispatch.RunStart
import Proof.Dispatch.Segments
import Proof.Dispatch.Senders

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
  services : validate.placement.service_events im.nodes.deref im.host_states.deref im.switch_states.deref
    im.initial_events.deref = ok (.Ok ())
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
  unreleased : ∀ s ∈ im.host_states.val, HostArm.Unreleased s.generators.val s.stages.val
  /-- The card of a host names exactly the senders that wait for it, and its round goes on at a sender of the host, or behind the
      last one. -/
  attended : ∀ s ∈ im.host_states.val, HostArm.Attended im s.generators.val (HostArm.waitingOf s.pfc) ∧
    HostArm.turnsOf s.generators.val.length s.pfc = true
  /-- A TCP sender that waits for its next departure, or that has data in flight, has an attempt with an
      issued id, and only a sender that waits for an acknowledgment has a timer. -/
  issued : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val,
    HostArm.IdsIssued im.nodes.val.length s.next_payload_seq.val g
  marks : Marking im
  few : ∀ plan, im.spray = some plan → plan.packet_choices.val.length ≤ 2 ^ 30
  slots : validate.structure.state_slots im.nodes.deref im.host_states.len im.switch_states.len = ok (.Ok ())
  tokens : Tokens im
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

/-- **Each switch LP has one queue** (`ports::check`), and each switch state belongs to an LP (`state_slots`). -/
theorem Passed.one (p : Passed im via) : OneQueue im := by
  intro s mem
  obtain ⟨slot, at'⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨n, declared, own⟩ := List.mem_filterMap.mp ((p.exact.2.2 slot).mpr (List.getElem?_eq_some_iff.mp at').1)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, run⟩ := p.homed
  cases kind : n.kind with
  | Host => simp [kind, role] at own
  | Switch =>
    simp [kind] at own
    exact (ports_homed run n declared kind s (own ▸ at')).1

theorem Passed.flows (p : Passed im via) : (im.flows.val.map (·.id.val)).Nodup := by
  simpa [slice_val] using flow_ids_unique p.flowIds

theorem Passed.packets (p : Passed im via) : (im.initial_packets.val.map (·.id.val)).Nodup := packet_ids_nodup p.packetIds

theorem Passed.nodes (p : Passed im via) : ∀ (i : Nat) (d : image.NodeDescriptor), im.nodes.val[i]? = some d → d.id.val = i := by
  intro i d at'
  rw [← slice_val] at at'
  obtain ⟨low, rfl⟩ := List.getElem?_eq_some_iff.mp at'
  exact node_ids_dense p.nodeIds i low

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
    have served := (completions_match p.services p.nodes p.targets p.one).1 e mem kind _ declared (p.nodes _ _ (List.getElem?_eq_getElem low))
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
  exact p.stands.positions (follows h p.flows) distinct p.claimed.2 p.services places p.nodes p.targets p.one pairs
    (p.lanes.course h p.flows p.links) p.made

variable {H M A X Y : Type} [Ord M] {c : Containers H M A} {d : Driver A State Y} {clear : State → State}
  {fits : SwitchArm.Facts → Prop} {events : List Raw} {log : List (Visit H M State)}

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
    (marks : c.marks = (valuesOf (reads SPRAY im fits payloads) net x events log).marks) :
    Stage c d net clear (reads SPRAY im fits payloads) (Wiring.courseOf net im via) x events log x
      (prepared net fallback) := by
  subst loaded
  obtain ⟨claims, outside⟩ := p.claimed
  have distinct := (Wiring.wired tabled decoded).distinct
  have positions := p.positions h distinct
  obtain ⟨_, siblings, s1, places, siblings'⟩ := p.places
  have single : Placed.Single siblings s1 im.initial_events.val := by simpa only [slice_val] using Placed.positions places
  have named : ∀ e ∈ im.initial_events.val, e.kind = .PacingTimer → ∃ q ∈ im.initial_packets.val, q.id.val = e.payload.val :=
    fun e me kind => (p.claims e me kind).imp fun _ found => ⟨found.1, congrArg UScalar.val found.2.1⟩
  have packet : ∀ {p' t}, (SwitchArm.packets x p').map (fun e => factsOf e.descriptor) = some t →
      ∃ q ∈ im.initial_packets.val, q.id.val = p' ∧ factsOf q = t := fun held => by
    obtain ⟨q, mem, id, facts⟩ := start.identity held
    exact ⟨q, image_packet mem, id, facts⟩
  have residual := h.residual p.one owned keys p.marks p.owners reserved
  refine Stage.start reuse start.unused.timers calls memory init rep ?_ ?_ ?_ (fun e me => ?_)
    (start.still p.few (fun s host g sends => (p.asked s host g sends).counted) (fun s host r mem => p.heard.edged host mem) p.unreleased p.attended p.issued
      (start.segments p.sequenced p.full))
    (h.booked owned p.one positions outside single named) (fun p' t held => ?_)
    (start.waits h owned p.one p.stands outside positions.served choices) ids marks
    (fun e me comes => start.live positions me (comes.elim .inl .inr)) (start.carries h p.claims)
    (fun b mem => ⟨p.lanes.begins h tabled decoded b mem, h.paces p.claims b mem⟩) (fun m declared p' some' => ?_) (fun e me => (residual.marks.1 e me).1)
    (fun b mem is => ?_) (fun p' has => ?_) (fun _ has => start.steered p.few choices has) (start.unspent p.few)
    (start.residing h owned p.one positions claims outside single siblings' p.packets fun e me =>
      ⟨_, List.getElem_mem (p.targets e me), p.nodes _ _ (List.getElem?_eq_getElem (p.targets e me))⟩)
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
  · obtain ⟨q, mq, id, facts⟩ := packet held
    exact ⟨⟨q, mq, facts⟩, fun n ends => facts ▸ p.fit.edged p.sequenced mq (by rw [← ends, ← facts]; rfl)⟩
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

/-! ## The run of the model image -/

section Run

variable {sides : Sides} {facts : SwitchArm.Facts → Prop} {via : Wiring.Choices}

theorem Passed.ids (p : Passed im via) : (im.nodes.val.map (·.id.val)).Nodup := by
  have : im.nodes.val.map (·.id.val) = List.range im.nodes.val.length := by
    refine List.ext_getElem (by simp) fun i h _ => ?_
    simp only [List.getElem_map, List.getElem_range]
    exact p.nodes i _ (List.getElem?_eq_getElem (by simpa using h))
  rw [this]; exact List.nodup_range

/-- The model image of the run is the Rust image. -/
theorem Passed.imports (p : Passed im via) (start : Starts im mode x) {log : List (Visit H M State)} :
    Imports (valuesAt SPRAY facts im x log).sent im (caches x) (imageAt sides SPRAY facts im x log) :=
  start.imports p.one (completions_match p.services p.nodes p.targets p.one).2 p.exact.1 p.exact.2 p.ids p.tokens p.zero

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
    (marks : c.marks = (valuesAt SPRAY facts im x log).marks) :
    (StaticImageWellFormed (imageAt sides SPRAY facts im x log) ∧
      InitialEventsRoleCorrect (imageAt sides SPRAY facts im x log)) ∧
    Stage c d (imageAt sides SPRAY facts im x log) clear (reads SPRAY im facts payloads)
      (Wiring.courseOf (imageAt sides SPRAY facts im x log) im via) x im.initial_events.val log x
      (prepared (imageAt sides SPRAY facts im x log) fallback) := by
  have h := p.imports (sides := sides) (SPRAY := SPRAY) (facts := facts) start (log := log)
  have owned := DispatchProof.Projects.owned h.toProjects p.exact.1 p.exact.2
  obtain ⟨next, ⟨checked⟩, counts⟩ := p.reserved
  have reserved := runImage_reserved h owned p.one (p.positions h (Wiring.wired tabled decoded).distinct) p.ids p.tokens
    p.named (fun e me s ms => (start.listed e me s ms).imp fun _ h => ⟨h.1, h.2.1⟩) checked counts
  have static := h.static nodes valid t p.one owned p.marks p.owners reserved
  refine ⟨static, p.stage start choices h owned static.1.1 static.1.2.2.2.1
    (fun _ mem => runImage_named h owned p.one (p.positions h (Wiring.wired tabled decoded).distinct) p.tokens p.named
      (fun e me s ms => (start.listed e me s ms).imp fun _ h => ⟨h.1, h.2.1⟩) mem) reserved tabled decoded reuse calls
    memory init rep rfl (fun e me => ?_) marks⟩
  rw [marks]
  exact start.bits me

end Run

end DispatchProof.Start
