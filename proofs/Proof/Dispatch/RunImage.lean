import Proof.Dispatch.Armed
import Proof.Dispatch.TickSenders
import Proof.Dispatch.Assembly
import Proof.Dispatch.CutMap
import Proof.Dispatch.Original
import Proof.Dispatch.PortFacts
import Proof.Dispatch.Senders
import Proof.Dispatch.Ways
import Proof.Dispatch.Wired

/-! # The one model image of a run

`runImage` builds the image of the model machine from the Rust image, the state that
`new` returns and the values that the run fixes. There is no circle: the values read
only the nodes of a model image (`values_of_nodes`).

* `runImage_listed`: the image lists each packet of the run.
* `runImage_imports`: it is the Rust image in the sense of `Imports`.
* `runImage_cuts`: the cuts of the model are the first cuts in the log of the run (`CutMap`).
* `runImage_tokens`: each timer token of the model is loaded at the start.

A host pins its timer tokens and the packets that go nowhere (`Loose`): the store has them for the whole
run. `tcpAttempt` has the first octet of each data packet of a sender with BBR: the rule for a departure compares it with SND.UNA. No
departure event carries such a packet. So the model lists each stored packet that a timer has, as the engine does. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model SwitchArm Assembly
open HostArm (kindOf payloads)

/-! ## The definition -/

/-- **What the channel table and the handlers choose**: the lanes of `ChannelTable`, the
    flows of its notices, and the link and class of a packet at a monitor. -/
structure Sides where
  control : List (Nat × Nat)
  notify : List Nat
  marked : image.FlowDescriptor → Bool
  ingress : Nat → Nat → Option (Nat × Nat)

/-- A saved TCP segment can be present only in the sent ledger. Keep its
    flow and size in the packet oracle even without a copy on the wire. -/
def savedData (im : Image) (p : Nat) : Nat × Nat :=
  match im.initial_packets.val.find? (fun d => d.id.val == p) with
  | some d => if isTcpData d then (d.flow.val, d.size_bytes.val) else (0, 0)
  | none => (0, 0)

/-- A packet as the run stores it first, or the saved data for its ID. -/
def packetOf (identity : Nat → Option SwitchArm.Facts) (p : Nat) (saved : Nat × Nat := (0, 0)) : PacketIdentity :=
  match identity p with
  | some t => ⟨p, t.flow.val, t.size.val, t.kind⟩
  | none => ⟨p, saved.1, saved.2, .data⟩

/-- The chunk that the stage of the flow announces. -/
def chunkOf (im : Image) (f : image.FlowDescriptor) : Nat :=
  ((im.host_states.val.flatMap fun s => s.generators.val.zip s.stages.val).findSome? fun (g, stage) =>
    match stage with
    | some { role := .Collective id, .. } => if g.flow = f.id then some id.chunk_bytes.val else none
    | _ => none).getD 0

/-- The LP with the id. -/
def nodeOf (im : Image) (id : Nat) : Option NodeDescriptor :=
  (im.nodes.val.map descriptor).find? fun n => n.id = id

/-- **A packet that goes nowhere**: it waits in no queue, and no arrival and no timer of the image brings
    it to one. So it stays in the store as it is. -/
def Loose (im : Image) (d : Packet) : Prop :=
  (∀ n ∈ im.nodes.val, (d.id.val, true) ∉ heldAt im n) ∧
    ∀ e ∈ im.initial_events.val, e.kind = .RemoteArrival ∨ e.kind = .PacketArrival ∨ e.kind = .PacingTimer ∧ Deferred (kindOf d.kind) →
      e.payload.val ≠ d.id.val

/-- The packets that the store has for the whole run: the tokens of the queue pairs at a host, and,
    at every host, the packets that go nowhere. -/
noncomputable def pinsOf (im : Image) (id : Nat) : List Nat :=
  open Classical in
  match nodeOf im id with
  | some ⟨_, .host, slot⟩ => ((im.host_states.val[slot]?).elim [] fun s => (s.generators.val.filterMap tokenOf).map (·.val)) ++
      ((imported im).filter fun d => Loose im d).map (·.id.val)
  | _ => []

/-- **The first octet of a data packet of a sender with BBR**, from the packet as the run stores it first. -/
noncomputable def attemptOf (im : Image) (identity : Nat → Option SwitchArm.Facts) (p : Nat) : Option Nat :=
  open Classical in
  (identity p).bind fun t =>
    if t.kind = .data ∧ ∃ s ∈ im.host_states.val, HostArm.WithBbr (HostArm.scores s.tcp_receivers) t.flow then
      t.edge.map (· - t.size.val) else none

/-- **The sent TCP segments of a host**, from the last flow and the last sequence down. At a cut the engine
    lists them in this order and keeps the first one of an id. -/
def sentAt : {k : NodeKind} → RoleState Rows k → List TcpSegment
  | .host, s => s.privateState.rest.segments.reverse.flatMap fun e => e.2.entries.reverse.map fun d => ⟨d.1.val, identityOf d.2⟩
  | .switch, _ => []

/-- The image with the nodes of `im` and nothing else. -/
def nodesOnly (im : Image) : SimulationImage Rows where
  stopTimeNs := 0
  nodes := im.nodes.val.map descriptor
  stateArena _ := []
  links := []
  channels := []
  initialEvents := []
  packetIdentity := fun p => packetOf (fun _ => none) p
  initialPacketStore _ := []
  initialNextOriginSeq _ := 0
  payloadBytes _ := 0

/-- The route commitments need just the node table and its initial
    queues. The bits of transmissions are read first from the log. -/
noncomputable def starting (im : Image) (x : State) (bits : SentBits) : SimulationImage Rows :=
  { nodesOnly im with stateArena := fun k => (imageRows bits im (caches x) k).map (decode (imageTable im)) }

/-- The image with the packet stores that its owners need. -/
def withStores (net : SimulationImage Rows) : SimulationImage Rows :=
  { net with
    initialPacketStore := fun id => match net.nodes.find? fun n => n.id = id with
      | none => []
      | some n => match stateAt? net n with
        | none => []
        | some s => storeOf net.packetIdentity (initialOwnedReferencesFor net n s) }

/-- **The size to which the switches cut**, 0 if none does. The validator accepts one size for all ports. -/
def headerSize (im : Image) : Nat :=
  ((HostArm.wires im.switch_states.val).flatten.findSome? fun w => w.2.2.cut).elim 0 (·.val)

/-- The queue of the switch LP marks when a packet leaves. -/
def departs (im : Image) (id : Nat) : Bool :=
  match nodeOf im id with
  | some ⟨_, .switch, slot⟩ => ((HostArm.wires im.switch_states.val)[slot]?).any fun ws => ws.any (·.2.2.departs)
  | _ => false

/-- The model image without the cuts, which needs only what is known at the start. -/
noncomputable def wholeImage (sides : Sides) (values : Values) (im : Image) (x₀ : State) : SimulationImage Rows :=
  let rows := imageRows values.sent im (caches x₀)
  withStores
    { stopTimeNs := im.stop_time_ns.val
      nodes := im.nodes.val.map descriptor
      stateArena := fun k => (rows k).map (decode (imageTable im))
      links := im.links.val.map TimeProof.link
      channels := im.channels.val.mapIdx (channelAt sides.control sides.notify)
      initialEvents := im.initial_events.val.map (project (bitOf im))
      packetIdentity := fun p => packetOf values.identity p (savedData im p)
      payloadBytes := fun p => (packetOf values.identity p (savedData im p)).sizeBytes
      initialCE := fun p => (imageTable im p).any Resident.marked
      pinnedPayloads := pinsOf im
      initialPacketStore := fun _ => []
      initialNextOriginSeq := fun id =>
        (nodeOf im id).elim 0 fun n => ((rows n.kind)[n.stateSlot]?).elim 0 Row.cursor
      physicalSwitch := fun id => (nodeOf im id).elim 0 fun n =>
        (im.switch_states.val[n.stateSlot]?).elim 0 (·.physical_switch.val)
      pfcIngress := sides.ingress
      notifyFlows := (im.flows.val.filter sides.marked).map fun f =>
        ⟨f.id.val, f.source.val, f.target.val, chunkOf im f⟩
      armedTimers := HostArm.armedTimers
      tickSenders := HostArm.tickSenders im
      tcpSegments := fun _ => sentAt
      tcpAttempt := attemptOf im values.identity
      markAtDeparture := departs im }

/-- **The model image of the run** that starts in `x₀` with the image `im`. A packet is cut where the log of
    the run first shows its header. -/
noncomputable def runImage (sides : Sides) (values : Values) (im : Image) (x₀ : State) : SimulationImage Rows :=
  CutMap.attach (wholeImage sides values im x₀) (headerSize im)
    (Wiring.courseOf (wholeImage sides values im x₀) im (HostArm.pathsOf values.chosen)) values.source

/-! ## What holds by definition -/

variable {sides : Sides} {values : Values} {im : Image} {x₀ : State}

/-- **The values of a run read only the nodes and their initial states.** -/
theorem values_of_nodes {HeapT M : Type} (facts : Reads Rows State SwitchArm.Facts SideRecords (Option spray.DecodedPath))
    (events : List Raw) (log : List (Visit HeapT M State)) :
    valuesOf facts (runImage sides values im x₀) x₀ events log = valuesOf facts (starting im x₀ values.sent) x₀ events log := rfl

/-- **`Open.listed`.** -/
theorem runImage_listed : HostArm.Listed (runImage sides values im x₀) values.identity where
  bytes known := by simp [runImage, wholeImage, CutMap.attach, withStores, packetOf, known]
  packet known := by simp [runImage, wholeImage, CutMap.attach, withStores, packetOf, known]

/-- `Remote.armed`. -/
theorem runImage_armed : (runImage sides values im x₀).armedTimers = HostArm.armedTimers := rfl

theorem runImage_ticks : (runImage sides values im x₀).tickSenders = HostArm.tickSenders im := rfl

/-- A packet of BBR has the first octet that its header had. -/
theorem runImage_attempt {p : Nat} {t : SwitchArm.Facts} (known : values.identity p = some t) (kind : t.kind = .data)
    {s : image.HostState} (host : s ∈ im.host_states.val) (paced : HostArm.WithBbr (HostArm.scores s.tcp_receivers) t.flow) :
    (runImage sides values im x₀).tcpAttempt p = t.edge.map (· - t.size.val) := by
  change attemptOf im values.identity p = _
  unfold attemptOf
  rw [known, Option.bind_some]
  exact ite_eq_left ⟨kind, s, host, paced⟩

/-- An attempt of the model is a data packet of the run. -/
theorem runImage_attempted {p n : Nat} (some' : (runImage sides values im x₀).tcpAttempt p = some n) :
    ∃ t, values.identity p = some t ∧ t.kind = .data ∧ t.edge ≠ none := by
  change attemptOf im values.identity p = _ at some'
  unfold attemptOf at some'
  obtain ⟨t, known, is⟩ := Option.bind_eq_some_iff.mp some'
  split at is
  · rename_i has
    exact ⟨t, known, has.1, fun none' => by rw [none'] at is; cases is⟩
  · cases is

theorem runImage_id (p : Nat) : ((runImage sides values im x₀).packetIdentity p).id = p := by
  change (packetOf values.identity p (savedData im p)).id = p
  unfold packetOf; split <;> rfl

/-- `Machine.oracle`. `whole` is `valued_whole`. -/
theorem runImage_oracle (whole : ∀ p t, values.identity p = some t → t.kind ≠ .roceTrimmed) :
    DescriptorOracleWellFormed (runImage sides values im x₀) := fun p => by
  refine ⟨runImage_id p, rfl, ?_⟩
  change (packetOf values.identity p (savedData im p)).kind ≠ _
  unfold packetOf
  split
  · rename_i t known; exact whole p t known
  · exact nofun

/-- **The cuts of the model are the first cuts of the run**, for `Whole.cuts`. -/
theorem runImage_cuts : CutMap (runImage sides values im x₀)
    (Wiring.courseOf (runImage sides values im x₀) im (HostArm.pathsOf values.chosen)) values.source :=
  CutMap.attached (headerSize im)

/-- **A stored packet has a whole identity**, so the run names no header. -/
theorem valued_whole {HeapT M : Type} {SPRAY : Bool} {net : Image} {fits : SwitchArm.Facts → Prop} {image : SimulationImage Rows}
    {events : List Raw} {log : List (Visit HeapT M State)} (made : ∀ t, fits t → t.kind ≠ .roceTrimmed)
    (p : Nat) (t : SwitchArm.Facts)
    (known : (valuesOf (reads SPRAY net fits payloads) image x₀ events log).identity p = some t) : t.kind ≠ .roceTrimmed := by
  rcases identified_source known with loaded | fit
  · obtain ⟨e, _, rfl⟩ := Option.map_eq_some_iff.mp loaded
    exact Facts.original_whole _ _
  · exact made t fit

/-- **Each timer token of the model is loaded at the start**, because no maker of a new
    packet may give it this kind (`unmade`). -/
theorem runImage_tokens {HeapT M : Type} {facts : Reads Rows State SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
    {events : List Raw} {log : List (Visit HeapT M State)} {p : Nat}
    (unmade : ∀ t : SwitchArm.Facts, facts.fits t → t.kind ≠ .rocePacingTimer)
    (token : ((runImage sides (valuesOf facts (nodesOnly im) x₀ events log) im x₀).packetIdentity p).kind =
      .rocePacingTimer) : ∃ t, facts.identity x₀ p = some t ∧ t.kind = .rocePacingTimer := by
  change (packetOf (identified facts x₀ log) p (savedData im p)).kind = _ at token
  unfold packetOf at token
  split at token
  · rename_i t known
    exact (identified_source known).elim (⟨t, ·, token⟩) fun fits => absurd token (unmade t fits)
  · cases token

/-! ## The Rust image -/

theorem nodeOf_mem (ids : (im.nodes.val.map (·.id.val)).Nodup) {n : NodeDescriptor}
    (mem : n ∈ im.nodes.val.map descriptor) : nodeOf im n.id = some n := by
  obtain ⟨m, hit⟩ : ∃ m, nodeOf im n.id = some m :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨n, mem, by simp⟩)
  rw [hit]
  have once : ((im.nodes.val.map descriptor).map (·.id)).Nodup := by simpa [Function.comp_def, descriptor] using ids
  exact congrArg some (List.inj_on_of_nodup_map once (List.mem_of_find?_eq_some hit) mem
    (by simpa using List.find?_some hit))

/-- **The model image of the run is the Rust image.** `loaded` and `sent` are about the
    values of the run at its start. `zero` is the validator's check of a timer token. -/
theorem runImage_imports (ids : (im.nodes.val.map (·.id.val)).Nodup)
    (loaded : ∀ d ∈ imported im, values.identity d.id.val = some ((factsOf d).original im))
    (whole : ∀ p t, values.identity p = some t → t.kind ≠ .roceTrimmed)
    (sent : ∀ k, ∀ r ∈ imageRows values.sent im (caches x₀) k,
      PortRow.marked r.ports = r.committed.filter (fun p => (imageTable im p).any Resident.marked))
    (tokens : Tokens im)
    (zero : ∀ d ∈ im.initial_packets.val, kindOf d.kind = .rocePacingTimer → d.size_bytes.val = 0) :
    Imports values.sent im (caches x₀) (runImage sides values im x₀) where
  nodes := rfl
  arena _ := rfl
  cursors n mem r here := by
    change (nodeOf im n.id).elim 0 _ = _
    rw [nodeOf_mem ids mem]
    simp [here]
  events := rfl
  ids := runImage_id
  original p := (runImage_oracle whole p).2.2
  copies := runImage_cuts.initial
  packets d mem := by
    change packetOf values.identity d.id.val (savedData im d.id.val) = _
    simp only [packetOf, loaded d mem, originalOf, Facts.original_flow]; rfl
  bytes _ := rfl
  marked _ := rfl
  sent := sent
  pinned n mem p pin := by
    change p ∈ pinsOf im n.id at pin
    unfold pinsOf at pin
    rw [nodeOf_mem ids mem] at pin
    obtain ⟨id, kind, slot⟩ := n
    cases kind with
    | switch => cases pin
    | host =>
      intro kind
      refine ⟨rfl, ?_⟩
      have small : ∀ d ∈ imported im, d.id.val = p → ((runImage sides values im x₀).packetIdentity p).sizeBytes = 0 := by
        rintro d mem rfl
        change (packetOf values.identity d.id.val (savedData im d.id.val)).kind = _ at kind
        change (packetOf values.identity d.id.val (savedData im d.id.val)).sizeBytes = 0
        simp only [packetOf, loaded d mem] at kind ⊢
        have intact : (factsOf d).kind ≠ .roceTrimmed := fun is => by
          simp only [Facts.original, is, ite_true] at kind; cases kind
        rw [Facts.intact intact] at kind ⊢
        exact zero d (image_packet mem) kind
      rcases List.mem_append.mp pin with token | loose
      · cases here : im.host_states.val[slot]? with
        | none => simp [here] at token
        | some s =>
          simp only [here, Option.elim_some, List.mem_map, List.mem_filterMap] at token
          obtain ⟨q, ⟨g, mg, token⟩, rfl⟩ := token
          obtain ⟨d, own, rfl, _, kind, _⟩ := tokens s (List.mem_of_getElem? here) g mg q token
          exact small d (Senders.token_imported own kind) rfl
      · obtain ⟨d, mem, id⟩ := List.mem_map.mp loose
        exact small d (List.mem_filter.mp mem).1 id
  stores n mem s here := by
    change (match (im.nodes.val.map descriptor).find? fun m => m.id = n.id with
      | none => [] | some n => _) = _
    rw [show (im.nodes.val.map descriptor).find? (fun m => m.id = n.id) = some n from nodeOf_mem ids mem]
    change (match stateAt? (runImage sides values im x₀) n with | none => [] | some s => _) = _
    rw [here]; rfl

end DispatchProof.Start
