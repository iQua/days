import Proof.Dispatch.Launch
import Proof.Dispatch.Mapped
import Proof.Dispatch.Routed
import Proof.Dispatch.SwiftRoutes
import Proof.Dispatch.StartPorts

/-! # One run of the shipped driver, ready for its arms

`Assembly.assembled` proves the run of the driver from the nine arms, for a `Setting`.
`Launch.setting` is the setting of a real run: its model image is `runImage`, and its first state
is the one that `new` returns. This file proves for it what the start owes: `Machine`,
`Accepted`, `Mapped`, `Listed` and `Whole`. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly
open HostArm (kindOf payloads pathsOf)

variable {HeapT M A Y : Type} [Ord M]

/-- **One run of the driver** `d` from the state `x` that `new` returns for the image `im`:
    the queue's containers, the three flags, the condition `fits` on new packets, the fact
    `good` about switch ports, and the log. -/
structure Launch (HeapT M A Y : Type) where
  c : Containers HeapT M A
  d : Driver A State Y
  sides : Sides
  HPCC : Bool
  SPRAY : Bool
  /-- The image has a port that trims, marks at departure or carries SACK options. -/
  TRIM : Bool
  fits : SwitchArm.Facts → Prop
  good : Kept → Prop
  im : Image
  x : State
  log : List (Visit HeapT M State)

/-- **The setting of the run**, with its model image. -/
noncomputable def Launch.setting (l : Launch HeapT M A Y) : Setting HeapT M A Y where
  c := l.c
  d := l.d
  image := imageAt l.sides l.SPRAY l.fits l.im l.x l.log
  net := l.im
  HPCC := l.HPCC
  SPRAY := l.SPRAY
  TRIM := l.TRIM
  fits := l.fits
  good := l.good
  course := Wiring.courseOf (imageAt l.sides l.SPRAY l.fits l.im l.x l.log) l.im
    (pathsOf (valuesAt l.SPRAY l.fits l.im l.x l.log).chosen)
  x₀ := l.x
  events := l.im.initial_events.val
  log := l.log

variable {l : Launch HeapT M A Y} {mode : scalar.ObservationMode}

/-- The values of the setting are those that its model image is made from. -/
theorem Launch.values : l.setting.values = valuesAt l.SPRAY l.fits l.im l.x l.log := rfl

theorem Launch.listed : HostArm.Listed l.setting.image l.setting.values.identity := runImage_listed

/-- What the theorem needs of the driver and of the tables of routes and links. -/
structure Driven (r : Setting HeapT M A Y) (t : Tables r.d r.image) : Prop where
  nodes : r.d.nodes = r.net.nodes.deref
  stop : r.d.stop = r.net.stop_time_ns
  valid : Nonempty (Validated r.d r.net.initial_events.deref)
  /-- The driver uses the shipped dispatcher, with the flags of the run, and with Swift on or off. -/
  ops : ∃ SWIFT, r.d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch r.HPCC r.SPRAY SWIFT r.TRIM
  tabled : Wiring.Tabled r.d r.image r.net t
  marks : r.c.marks = r.values.marks

/-- `Driven`, with what is proved about the paths of sprayed packets (`Launch.decoding`): each is a path of the
    fabric, and the first state has the paths of the packets on their way. -/
structure Decoding (r : Setting HeapT M A Y) (t : Tables r.d r.image) : Prop extends Driven r t where
  decoded : Wiring.Decoded r.image r.net (pathsOf r.values.chosen)
  choices : Decodes r.SPRAY r.net r.x₀
  /-- The driver sprays if the image has a sprayer. -/
  mode : r.facts.mode

variable {t : Tables l.setting.d l.setting.image}
  (p : Passed l.im (pathsOf l.setting.values.chosen)) (start : Starts l.im mode l.x) (o : Decoding l.setting t)
  (made : ∀ t : SwitchArm.Facts, l.fits t → t.kind ≠ .roceTrimmed)

include p start o made in
/-- The image of the run is well formed. -/
theorem Passed.formed : StaticImageWellFormed l.setting.image ∧ InitialEventsRoleCorrect l.setting.image := by
  have h := p.imports (sides := l.sides) (SPRAY := l.SPRAY) (facts := l.fits) start made (log := l.log)
  have owned := DispatchProof.Projects.owned h.toProjects p.exact.1 p.exact.2
  obtain ⟨next, ⟨checked⟩, counts⟩ := p.reserved
  exact h.static o.nodes o.valid.some t p.one owned p.marks p.owners
    (runImage_reserved h owned p.one (p.positions h (Wiring.wired o.tabled o.decoded).distinct) p.ids p.tokens
      p.named (fun e me s ms => (start.listed e me s ms).imp fun _ h => ⟨h.1, h.2.1⟩) checked counts)

include p start o made in
/-- **`Machine` of the run.** -/
theorem Passed.machine : Machine l.setting where
  enters := by
    obtain ⟨SWIFT, ops⟩ := o.ops
    cases SWIFT with
    | false => exact ⟨_, Into.enters ops⟩
    | true => exact ⟨_, Into.enters_swift ops⟩
  takes := o.ops.elim fun _ ops => Into.takes ops
  nodes := o.tabled.nodes
  stop := congrArg UScalar.val o.stop
  static := (p.formed start o made).1
  oracle := (p.formed start o made).1.2.2.2.2.2.2.2.2.2.1
  distinct := (Wiring.wired o.tabled o.decoded).distinct
  marks := o.marks
  mode := o.mode

/-- A timer token goes nowhere. -/
theorem Passed.token_loose {im : Image} {via : Wiring.Choices} (p : Passed im via) {d : Packet} (mem : d ∈ im.initial_packets.val) (kind : kindOf d.kind = .rocePacingTimer) :
    Loose im d := by
  have same {q : Packet} (mq : q ∈ im.initial_packets.val) (id : q.id.val = d.id.val) : q = d :=
    List.inj_on_of_nodup_map p.packets mq mem id
  refine ⟨fun n mn own => ?_, fun e me is eq => ?_⟩
  · obtain ⟨q, mq, id, path, terminal, step, way, leaves⟩ := p.stands.held n mn _ own
    obtain rfl := same mq id
    rcases way.lane (leaving_some leaves) with lane | ⟨h, frame⟩
    · rw [kind] at lane; cases lane
    · rw [kind] at frame; cases frame
  · rcases is with is | is | ⟨_, later⟩
    · exact p.lanes.tokens e me (.inl is) d mem (UScalar.eq_of_val_eq eq.symm) kind
    · exact p.lanes.tokens e me (.inr is) d mem (UScalar.eq_of_val_eq eq.symm) kind
    · rw [kind] at later; rcases later with k | k <;> cases k

/-- The model knows the packet of the departure events of a sender with BBR. -/
theorem Passed.ticked {via : Wiring.Choices} {mode : scalar.ObservationMode} (p : Passed l.im via)
    (start : Starts l.im mode l.x) (made : ∀ t : SwitchArm.Facts, l.fits t → t.kind ≠ .roceTrimmed) {s : image.HostState}
    (host : s ∈ l.im.host_states.val) {e : event.FlowId × event.PayloadId} (row : e ∈ HostArm.tickersOf (HostArm.scores s.tcp_receivers)) :
    (l.setting.image.packetIdentity e.2.val).kind = .rocePacingTimer ∧ (l.setting.image.packetIdentity e.2.val).flow = e.1.val := by
  obtain ⟨d, own, id, flow, kind⟩ := p.ticking.named s host e row
  have kind : kindOf d.kind = .rocePacingTimer := by rw [kind]; rfl
  have eq : l.setting.image.packetIdentity d.id.val = _ := (p.imports (sides := l.sides) (SPRAY := l.SPRAY) (facts := l.fits) start made
    (log := l.log)).packets d (Senders.token_imported own kind)
  rw [← id, eq, ← flow]
  exact ⟨by rw [originalOf_intact (by rw [kind]; decide)]; exact kind, rfl⟩

/-- **The timer of a queue pair carries its token**, for `Accepted.steady`. -/
theorem Passed.steady {via : Wiring.Choices} {mode : scalar.ObservationMode} (p : Passed l.im via)
    (start : Starts l.im mode l.x) (made : ∀ t : SwitchArm.Facts, l.fits t → t.kind ≠ .roceTrimmed) : HostArm.Tokens l.setting.image l.im where
  pairs := by
    intro h host g mem token is
    have own : tokenOf g = some token := by
      cases kind : g.kind <;> simp only [HostArm.tokenIn, HostArm.fixedOf, kind, reduceCtorEq] at is <;>
        simpa [tokenOf, kind] using is
    exact (Senders.token_known (p.imports (sides := l.sides) (SPRAY := l.SPRAY) (facts := l.fits) start made (log := l.log))
      p.tokens host mem own).1
  departs _ host _ row := (p.ticked start made host row).1

/-- Each host of the image pins the timer tokens. -/
theorem Passed.pins_at {via : Wiring.Choices} (p : Passed l.im via) {n : NodeDescriptor} (declared : n ∈ l.im.nodes.val.map descriptor)
    (host : n.kind = .host) {d : Packet} (own : d ∈ l.im.initial_packets.val) (kind : kindOf d.kind = .rocePacingTimer) :
    d.id.val ∈ l.setting.image.pinnedPayloads n.id := by
  obtain ⟨id, k, slot⟩ := n
  obtain rfl : k = .host := host
  change _ ∈ pinsOf l.im id
  unfold pinsOf
  rw [nodeOf_mem p.ids declared]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨d, List.mem_filter.mpr
    ⟨Senders.token_imported own kind, by simpa using p.token_loose own kind⟩, rfl⟩)

/-- The packet of a timer token is an initial payload. -/
theorem Passed.pins_token {via : Wiring.Choices} (p : Passed l.im via) {s : image.HostState} (host : s ∈ l.im.host_states.val)
    {d : Packet} (own : d ∈ l.im.initial_packets.val) (kind : kindOf d.kind = .rocePacingTimer) :
    d.id.val ∈ initialPayloadIds l.setting.image := by
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp host
  obtain ⟨⟨id, k, slot⟩, md, is'⟩ := List.mem_filterMap.mp ((p.exact.1.2 i).mpr (List.getElem?_eq_some_iff.mp at').1)
  cases k with
  | Switch => simp [role] at is'
  | Host =>
    obtain rfl : slot.val = i := by simpa using is'
    have declared : (⟨id.val, .host, slot.val⟩ : NodeDescriptor) ∈ l.im.nodes.val.map descriptor := List.mem_map_of_mem md
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, declared, List.mem_append_left _ (List.mem_append_right _
      (p.pins_at declared rfl own kind))⟩)

/-- **The image names the token of each queue pair and of each sender with BBR**, for `Remote.pinned`. -/
theorem Passed.pinned {via : Wiring.Choices} (p : Passed l.im via) : HostArm.Pinned l.setting.image l.im where
  pairs := by
    intro h host g mem token is
    have own : tokenOf g = some token := by
      cases kind : g.kind <;> simp only [HostArm.tokenIn, HostArm.fixedOf, kind, reduceCtorEq] at is <;>
        simpa [tokenOf, kind] using is
    obtain ⟨d, inside, rfl, _, kind, _⟩ := p.tokens h host g mem token own
    exact p.pins_token host inside kind
  departs := by
    intro h host e row
    obtain ⟨d, inside, id, _, kind⟩ := p.ticking.named h host e row
    rw [← id]
    exact p.pins_token host inside (by rw [kind]; rfl)

/-- **`Accepted` of the run**, from the image. `one` is the validator's check that no
    two senders have one flow. -/
theorem Passed.accepted {via : Wiring.Choices} (p : Passed l.im via) (start : Starts l.im mode l.x)
    (made : ∀ t : SwitchArm.Facts, l.fits t → t.kind ≠ .roceTrimmed) (one : HostArm.OneSender l.im) : Accepted l.setting where
  count := by simp [Launch.setting, runImage, CutMap.attach, wholeImage, withStores, nodesOnly]
  small := by
    intro m mem
    obtain ⟨e, own, rfl⟩ := List.mem_map.mp (show m ∈ l.im.nodes.val.map descriptor from mem)
    obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp own
    have low := (List.getElem?_eq_some_iff.mp at').1
    change e.id.val < (l.im.nodes.val.map descriptor).length
    rw [p.nodes i e at', List.length_map]; exact low
  arenas k := by
    change ((imageRows _ l.im (caches l.x) k).map _).length = _
    rw [List.length_map]
    cases k <;> exact List.length_mapIdx
  one := one
  steady := p.steady start made

/-- **`Mapped` of the run.** `placed` is the validator's check that each sender is at the
    source of its flow. -/
theorem Decoding.mapped (o : Decoding l.setting t)
    (placed : ∀ n ∈ l.im.nodes.val, n.kind = .Host → ∀ h, l.im.host_states.val[n.state_slot.val]? = some h →
      ∀ g ∈ h.generators.val, ∃ f ∈ l.im.flows.val, f.id = g.flow ∧ f.source = n.id) : Mapped l.setting t where
  tabled := o.tabled
  decoded := o.decoded
  course := rfl
  placed := by
    intro m mem host h here g own
    obtain ⟨n, inside, rfl⟩ := List.mem_map.mp (show m ∈ l.im.nodes.val.map descriptor from mem)
    have kind : n.kind = .Host := by
      cases is : n.kind with
      | Host => rfl
      | Switch => simp [descriptor, role, is] at host
    obtain ⟨f, mf, id, source⟩ := placed n inside kind h here g own
    exact ⟨f, by change f ∈ l.im.flows.deref.val; rw [slice_val]; exact mf, id, congrArg UScalar.val source⟩

include p start o made in
/-- **Each switch port of the run satisfies `Ported`**, with HPCC on or off. The control
    channels are those that the validator's lane checks claimed. -/
theorem Passed.ported (choosing : Choosing l.TRIM l.im) (linking : Linking l.HPCC l.im t.channels.controls.owners)
    (channels : t.channels.channels = l.im.channels.deref) :
    ∀ r ∈ imageRows l.setting.values.sent l.im (caches l.x) .switch, Configured (SwitchReady.Ported l.HPCC l.TRIM l.setting.image l.im) r := by
  have h := p.imports (sides := l.sides) (SPRAY := l.SPRAY) (facts := l.fits) start made (log := l.log)
  have owned := DispatchProof.Projects.owned h.toProjects p.exact.1 p.exact.2
  have nodes := o.tabled.nodes
  have same := o.tabled.links
  obtain ⟨links, linked, ids, ends, table⟩ := t
  dsimp only at same linking channels
  subst same
  have joined : ∀ k ∈ l.im.links.deref.val, LinkFacts l.d.nodes.val k := by
    intro k mem
    obtain ⟨j, low, rfl⟩ := List.getElem_of_mem mem
    exact links_loop_facts l.d.nodes _ _ 0#usize rfl ends j low (by simp)
  have declared {id : event.NodeId} (found : ∃ n ∈ l.d.nodes.val, n.id = id) : ∃ n ∈ l.setting.image.nodes, n.id = id.val := by
    obtain ⟨n, mem, rfl⟩ := found
    exact ⟨descriptor n, nodes ▸ List.mem_map_of_mem mem, rfl⟩
  refine start.ported linking choosing (table.facts nodes (p.formed start o made).1.1 linked joined)
    (fun k mem => ⟨declared (joined k mem).source, declared (joined k mem).target⟩) channels p.one fun i low => ?_
  have inside : i < ((imageAt l.sides l.SPRAY l.fits l.im l.x l.log).stateArena .switch).length := by
    rw [h.toProjects.arena, List.length_map]; exact lt_of_lt_of_eq low List.length_mapIdx.symm
  obtain ⟨m, declared', kind, rfl, _⟩ := (owned.2 _ _).mp inside
  obtain ⟨n, own, rfl⟩ := List.mem_map.mp (show m ∈ l.im.nodes.val.map descriptor from declared')
  refine ⟨n, own, ?_, rfl⟩
  cases is : n.kind with
  | Switch => rfl
  | Host => simp [descriptor, role, is] at kind

include p start o made in
/-- **`Whole` of the run**: the state that `new` returns has all facts that the arms keep.
    `ported` is the fact about the link control of the switch ports: `Passed.ported` gives it. -/
theorem Passed.whole (cutting : Cutting l.im (pathsOf l.setting.values.chosen)) (single : Edges.Single l.im)
    (steers : HostArm.ChosenRelayed l.setting.image l.im (pathsOf l.setting.values.chosen)) (mix : ∀ s ∈ l.im.switch_states.val, ∀ q ∈ s.queues.val, Compatible q.pfc)
    (paced : Paced l.im) (flowing : Flowing l.im)
    (ported : ∀ r ∈ imageRows l.setting.values.sent l.im (caches l.x) .switch, Configured l.good r)
    (fallback : (n : NodeDescriptor) → RoleState Assembly.Rows n.kind) {q last : Queue HeapT M} {y : Y} {final : State}
    (startup : Startup l.c l.setting.image q)
    (calls : Calls l.c l.d q l.x y (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer) l.log last final)
    (memory : ∀ visit ∈ l.log, StorageOK l.c visit) :
    InitialMachine l.setting.image (prepared l.setting.image fallback) ∧
      Whole l.setting q last y final (prepared l.setting.image fallback) := by
  have h := p.imports (sides := l.sides) (SPRAY := l.SPRAY) (facts := l.fits) start made (log := l.log)
  have owned := DispatchProof.Projects.owned h.toProjects p.exact.1 p.exact.2
  have machine := p.machine start o made
  obtain ⟨static, roles⟩ := p.formed start o made
  obtain ⟨init, agree⟩ := prepare static roles fallback
  have positions := p.positions h machine.distinct
  obtain ⟨claims, outside⟩ := p.claimed
  have rep := startup.represents init
  obtain ⟨frames, stage⟩ := (p.run start o.choices o.nodes o.valid.some o.tabled o.decoded machine.reuse calls memory init rep o.marks made rfl cutting single steers).2
  have arena := start.arena h.toProjects
  have valid : l.setting.shape.valid l.x (prepared l.setting.image fallback) := by
    refine ⟨start.unused.timers, start.range h.toProjects owned, start.real p.one, ?_,
      h.sound owned p.one positions claims outside static.2.2.2.2.2.2.2.2.1 static.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h.on_course owned p.one positions claims outside static.1, h.ticking owned p.one p.stands paced,
      h.issued owned p.one positions, ⟨start.lining h owned p.one p.stands flowing paced mix, start.copies h.copies frames fallback⟩, stage⟩
    intro r mem
    rw [start.rows] at mem
    exact ported r mem
  exact ⟨init, calls, memory, rep, by
    change Agrees l.setting.image (Model.arena (store (valuesAt l.SPRAY l.fits l.im l.x l.log).sent) l.x) _
    rw [arena]; exact agree,
    (valid_decoded static.1 l.x _ valid).initial arena (h.toProjects.origins owned), valid⟩

end DispatchProof.Start
