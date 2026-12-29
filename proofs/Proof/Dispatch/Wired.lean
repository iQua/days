import Proof.Dispatch.Admitted
import Proof.Dispatch.HostReady
import Proof.Dispatch.SprayRoute

/-! # Routes and channels of an accepted image

What an arm that sends a packet needs from the image. `Wired` says where a
packet goes: over a declared link to a declared LP, which is the next one on the
packet's course. `Covered` says that a declared channel covers each packet of the
run. Both take the packet and the port's link, so they serve a host and a switch,
also for packets that the LP only forwards.

`wired` proves `Wired` from the accepted tables, with and without spraying.
`Covered` is about the packets that a run sends, which no check of the initial
image can list. -/

namespace DispatchProof.Wiring

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof
open Model Completion SwitchArm Route HostArm

/-- The image's packet table describes the size, flow and direction of `d`. -/
structure Tells {S : StateFamily} (image : SimulationImage S) (d : RustTime.image.PacketDescriptor) :
    Prop where
  size : image.payloadBytes d.id.val = d.size_bytes.val
  flow : (image.packetIdentity d.id.val).flow = d.flow.val
  data : (image.packetIdentity d.id.val).kind = .data ↔ forward d.kind = true

/-- The path that a sprayed run chose for each packet, if any. -/
abbrev Choices := event.PayloadId → Option spray.DecodedPath

/-- The links that a packet of flow `f` takes, and the LP where it ends. -/
def trip (via : Option spray.DecodedPath) (f : image.FlowDescriptor) (data : Bool) :
    List event.LinkId × event.NodeId :=
  (match via with
    | some path => path.links.val.take path.len.val
    | none => if data then f.route.val else f.reverse_route.val,
   if data then f.target else f.source)

/-- The path of payload `p`. A payload is a 64-bit identifier. -/
def chosen (via : Choices) (p : Nat) : Option spray.DecodedPath :=
  if h : p < 2 ^ UScalarTy.U64.numBits then via (UScalar.ofNatCore p h) else none

/-- **The course of a payload.** Data and feedback visit the LPs of their flow's route, or
    of the sprayed path, and without a path they stay where they start. A stage notice goes
    from the source of its flow to the target. A PFC or credit frame goes from the LP that
    made it, which its ID names, to the LP that sends on the controlled link. A timer
    token goes nowhere. -/
def courseOf {S : StateFamily} (image : SimulationImage S) (net : RustTime.image.SimulationImage)
    (via : Choices) : Course := fun p =>
  let kind := (image.packetIdentity p).kind
  match kind, net.flows.deref.val.find? (·.id.val == (image.packetIdentity p).flow) with
  | .rocePacingTimer, _ => []
  | .pfc h, _ => [p % image.nodes.length, ((net.links.deref.val[h.controlledLink]?.map (·.source)).getD 0#u64).val].dedup
  | _, none => []
  | .stageNotify, some f => [f.source.val, f.target.val].dedup
  | _, some f =>
    let t := trip (chosen via p) f (decide (kind = .data))
    if t.1 = [] then [(if kind = .data then f.source else f.target).val]
    else (lps net.links.deref t.1 t.2).map (·.val)

/-- The course of data or feedback of a known flow. -/
theorem course_travels {S : StateFamily} {image : SimulationImage S} {net : RustTime.image.SimulationImage}
    {via : Choices} {p : Nat} {f : RustTime.image.FlowDescriptor}
    (lane : (image.packetIdentity p).kind.deliveryLane = some .service)
    (pick : net.flows.deref.val.find? (·.id.val == (image.packetIdentity p).flow) = some f) :
    courseOf image net via p =
      let t := trip (chosen via p) f (decide ((image.packetIdentity p).kind = .data))
      if t.1 = [] then [(if (image.packetIdentity p).kind = .data then f.source else f.target).val]
      else (lps net.links.deref t.1 t.2).map (·.val) := by
  unfold courseOf
  rw [pick]
  cases kind : (image.packetIdentity p).kind <;> simp_all [PacketKind.deliveryLane]

/-- **Where a packet goes.** A packet that leaves over the link `egress` of its
    route, or of its sprayed path, reaches a declared LP, the next one on its
    course. No course visits an LP twice. -/
structure Wired {S : StateFamily} (image : SimulationImage S) (net : RustTime.image.SimulationImage)
    (via : Choices) (course : Course) : Prop where
  link : ∀ id l, linkOf net id = some l → TimeProof.link l ∈ image.links
  onward : ∀ {d : RustTime.image.PacketDescriptor} {egress : event.LinkId}
    {l : RustTime.image.LinkDescriptor} {t : U64}, Tells image d →
    pathVia net (via d.id) egress d = some (l, t) →
    (image.packetIdentity d.id.val).kind.deliveryLane = some .service →
    (∃ peer ∈ image.nodes, t.val = peer.id) ∧ Next course d.id.val l.source.val t.val
  distinct : ∀ p, (course p).Nodup

/-- A declared service channel from the link's source to `t` with a delay that a
    packet of `bytes` bytes does not undercut. -/
def Covers {S : StateFamily} (image : SimulationImage S) (l : RustTime.image.LinkDescriptor)
    (t bytes : Nat) : Prop :=
  ∃ c ∈ image.channels, c.lane = .service ∧ c.link = l.id.val ∧ c.source = l.source.val ∧
    c.target = t ∧ c.minDelayNs ≤ linkDelayNs (TimeProof.link l) bytes

/-- **A channel covers every packet of the run**, on each hop that it can take. -/
def Covered {S : StateFamily} (image : SimulationImage S) (net : RustTime.image.SimulationImage)
    (via : Choices) (used : Nat → Prop) : Prop :=
  ∀ {d : RustTime.image.PacketDescriptor} {egress : event.LinkId}
    {l : RustTime.image.LinkDescriptor} {t : U64}, used d.id.val → Tells image d →
    pathVia net (via d.id) egress d = some (l, t) →
    (image.packetIdentity d.id.val).kind.deliveryLane = some .service →
    Covers image l t.val d.size_bytes.val

/-! ## Lookups -/

theorem link_known {net : image.SimulationImage} {id : event.LinkId} {l : image.LinkDescriptor}
    (found : linkOf net id = some l) : l ∈ net.links.deref.val ∧ l.id = id := by
  unfold linkOf at found
  split at found
  · rename_i r look
    cases found
    have run : scalar.indexed_lookup
        scalar.TransitionState.link.closure.Insts.CoreOpsFunctionFnTupleShared2LinkDescriptorBool
        net.links.deref id id = ok (some l) := Result.match.isOk.mp look
    obtain ⟨mem, eq⟩ := indexed _ _ _ _ _ run
    exact ⟨mem, of_decide_eq_true (same eq)⟩
  · cases found

theorem flow_known {net : image.SimulationImage} {id : event.FlowId} {f : image.FlowDescriptor}
    (found : flowOf net id = some f) : f ∈ net.flows.deref.val ∧ f.id = id := by
  unfold flowOf at found
  split at found
  · rename_i r look
    cases found
    have run : scalar.image_flow net id = ok (.Ok f) := Result.match.isOk.mp look
    unfold scalar.image_flow at run
    obtain ⟨o, hit, run⟩ := bound run
    cases o with
    | none => simp [core.option.Option.ok_or] at run
    | some g =>
      simp only [core.option.Option.ok_or] at run
      cases same run
      obtain ⟨mem, eq⟩ := indexed _ _ _ _ _ hit
      exact ⟨mem, of_decide_eq_true (same eq)⟩
  · cases found

theorem chosen_eq (via : Choices) (p : event.PayloadId) : chosen via p.val = via p := by
  have small : p.val < 2 ^ UScalarTy.U64.numBits := p.hBounds
  simp only [chosen, small, ↓reduceDIte]
  exact congrArg via (UScalar.eq_of_val_eq (UScalar.ofNatCore_val_eq small))

/-- `pathVia` reads the link, the flow and the LP behind the link on the trip. -/
theorem path_trip {net : image.SimulationImage} {via : Option spray.DecodedPath}
    {egress : event.LinkId} {d : image.PacketDescriptor} {l : image.LinkDescriptor} {t : U64}
    (path : pathVia net via egress d = some (l, t)) :
    linkOf net egress = some l ∧ ∃ f, flowOf net d.flow = some f ∧
      let w := trip via f (forward d.kind)
      w.1.idxOf l.id < w.1.length ∧
        (match w.1[w.1.idxOf l.id + 1]? with
          | some next => (linkOf net next).map (·.source)
          | none => some w.2) = some t := by
  have here := via_link path
  refine ⟨here, ?_⟩
  cases via with
  | none =>
    simp only [pathVia, pathOf, here, Option.map_eq_some_iff] at path
    obtain ⟨u, run, eq⟩ := path
    cases eq
    unfold onward at run
    split at run
    · cases run
    · rename_i f found
      refine ⟨f, found, ?_⟩
      change (if (trip none f (forward d.kind)).1.idxOf l.id < (trip none f (forward d.kind)).1.length then
        (match (trip none f (forward d.kind)).1[(trip none f (forward d.kind)).1.idxOf l.id + 1]? with
          | some next => (linkOf net next).map (·.source)
          | none => some (trip none f (forward d.kind)).2) else none) = some t at run
      split at run
      · rename_i inside
        exact ⟨inside, run⟩
      · cases run
  | some decoded =>
    simp only [pathVia, here] at path
    split at path
    · rename_i l' f first found
      cases first
      refine ⟨f, found, ?_⟩
      split at path
      · rename_i inside
        obtain ⟨u, run, eq⟩ := Option.map_eq_some_iff.mp path
        cases eq
        exact ⟨inside, run⟩
      · cases path
    · cases path

/-! ## The next LP -/

/-- A packet on `path` moves from the source of one link to the source of the
    next, and at the end to the terminal. -/
theorem steps_on {links : Slice image.LinkDescriptor} {path : List event.LinkId}
    {terminal t : event.NodeId} {l : image.LinkDescriptor}
    (here : sourceOf links l.id = l.source) (inside : path.idxOf l.id < path.length)
    (next : (match path[path.idxOf l.id + 1]? with
      | some id => sourceOf links id = t
      | none => terminal = t)) :
    ∃ front back, (lps links path terminal).map (·.val) = front ++ l.source.val :: t.val :: back := by
  have at' : path[path.idxOf l.id]'inside = l.id := List.getElem_idxOf inside
  have split : path = path.take (path.idxOf l.id) ++ l.id :: path.drop (path.idxOf l.id + 1) := by
    conv_lhs => rw [← List.take_append_drop (path.idxOf l.id) path, List.drop_eq_getElem_cons inside, at']
  refine ⟨((path.take (path.idxOf l.id)).map (sourceOf links)).map (·.val), ?_⟩
  cases more : path.drop (path.idxOf l.id + 1) with
  | nil =>
    have none' : path[path.idxOf l.id + 1]? = none := by
      rw [List.getElem?_eq_none]; simpa using more
    rw [none'] at next
    refine ⟨[], ?_⟩
    conv_lhs => rw [split, more]
    simp [lps, here, next]
  | cons id rest =>
    have some' : path[path.idxOf l.id + 1]? = some id := by
      have := congrArg (·[0]?) more
      simpa using this
    rw [some'] at next
    refine ⟨(rest.map (sourceOf links)).map (·.val) ++ [terminal.val], ?_⟩
    conv_lhs => rw [split, more]
    simp [lps, here, next]

/-! ## The accepted tables give `Wired` -/

/-- The Rust image has the accepted tables, and `validate_flows` accepted each
    route that a flow has. A flow without packets may have none. -/
structure Tabled {A X Y : Type} {S : StateFamily} (d : Driver A X Y) (image : SimulationImage S)
    (net : RustTime.image.SimulationImage) (t : Tables d image) : Prop where
  nodes : d.nodes.val.map descriptor = image.nodes
  links : t.links = net.links.deref
  flows : t.channels.notifies.flows = net.flows.deref
  routes : ∀ f ∈ net.flows.deref.val, ∀ route start terminal,
    (route, start, terminal) ∈ [(f.route, f.source, f.target), (f.reverse_route, f.target, f.source)] →
    route.val = [] ∨ validate.route.check net.links.deref d.nodes t.channels.switches route.deref
      start terminal = ok (.Ok ())

/-- **A sprayed packet's path is a decoded one**, between two hosts of a wired
    fabric. `ep` gives the physical ends of a link, and `place` the physical node
    of an LP. Data goes to the target of the flow. Its reply goes to the source. -/
structure Decoded {S : StateFamily} (image : SimulationImage S) (net : RustTime.image.SimulationImage)
    (via : Choices) : Prop where
  paths : ∀ p path, chosen via p = some path → ∀ f ∈ net.flows.deref.val,
    f.id.val = (image.packetIdentity p).flow →
    (image.packetIdentity p).kind.deliveryLane = some .service ∧
    ∃ (fabric : spray.SprayFabric) (ep : event.LinkId → RailSpec.Node × RailSpec.Node)
      (place : Nat → RailSpec.Node) (source target : Usize) (rank : U32),
      SprayProof.FabricWired fabric ep ∧ source.val < fabric.host_switch.length ∧
      target.val < fabric.host_switch.length ∧ source.val ≠ target.val ∧
      spray.decode_path_links fabric source target rank = ok (some path) ∧
      (∀ id ∈ SprayProof.decodedLinks path,
        (ep id).1 = place (sourceOf net.links.deref id).val) ∧
      place (if (image.packetIdentity p).kind = .data then f.target else f.source).val = .host target.val ∧
      ∀ id, (SprayProof.decodedLinks path).head? = some id →
        sourceOf net.links.deref id = if (image.packetIdentity p).kind = .data then f.source else f.target

/-- A run without spraying decodes no path. -/
theorem Decoded.off {S : StateFamily} (image : SimulationImage S)
    (net : RustTime.image.SimulationImage) : Decoded image net fun _ => none :=
  ⟨fun p path some' => by simp [chosen] at some'⟩

/-- **The routes of an accepted image are wired**, with and without spraying. -/
theorem wired {A X Y : Type} {S : StateFamily} {d : Driver A X Y} {image : SimulationImage S}
    {net : RustTime.image.SimulationImage} {t : Tables d image} {via : Choices}
    (tabled : Tabled d image net t) (decoded : Decoded image net via) :
    Wired image net via (courseOf image net via) := by
  have dense := link_ids_dense t.ids
  have flowIds := flow_ids_unique t.channels.notifies.ids
  rw [tabled.links] at dense
  rw [tabled.flows] at flowIds
  have declared {id : event.NodeId} (found : ∃ n ∈ d.nodes.val, n.id = id) :
      ∃ n ∈ image.nodes, id.val = n.id := by
    obtain ⟨n, mem, rfl⟩ := found
    exact ⟨descriptor n, tabled.nodes ▸ List.mem_map_of_mem mem, rfl⟩
  have ends : ∀ l ∈ net.links.deref.val, LinkFacts d.nodes.val l := by
    intro l mem
    obtain ⟨j, h, rfl⟩ := List.getElem_of_mem mem
    have run := t.ends
    rw [tabled.links] at run
    unfold validate.structure.links at run
    exact links_loop_facts d.nodes _ _ 0#usize rfl run j h (by simp)
  have hosts : ∀ f ∈ net.flows.deref.val, (∃ n ∈ d.nodes.val, n.id = f.source) ∧
      ∃ n ∈ d.nodes.val, n.id = f.target := by
    intro f mem
    obtain ⟨⟨a, ma, ia, _⟩, b, mb, ib, _⟩ :=
      flow_ends (t.channels.notifies.ends f (by rw [tabled.flows]; exact mem))
    exact ⟨⟨a, ma, ia⟩, b, mb, ib⟩
  -- A link that the engine finds stands at its ID.
  have placed {id : event.LinkId} {l : RustTime.image.LinkDescriptor} (found : linkOf net id = some l) :
      sourceOf net.links.deref id = l.source := by
    obtain ⟨mem, rfl⟩ := link_known found
    obtain ⟨j, h, rfl⟩ := List.getElem_of_mem mem
    have at' : (net.links.deref.val[j]'h).id.val = j := dense j h
    simp only [sourceOf, at']
    simp [List.getElem?_eq_getElem h]
  refine ⟨fun id l found => ?_, fun {p egress l u} tells path lane => ?_, fun p => ?_⟩
  · rw [← t.linked, tabled.links]
    exact List.mem_map_of_mem (link_known found).1
  · obtain ⟨here, f, found, inside, next⟩ := path_trip path
    have travels : (trip (via p.id) f (forward p.kind)).1 ≠ [] := by
      intro none'
      simp [none'] at inside
    obtain ⟨memL, rfl⟩ := link_known here
    obtain ⟨memF, idF⟩ := flow_known found
    have direction : decide ((image.packetIdentity p.id.val).kind = .data) = forward p.kind := by
      by_cases k : forward p.kind = true
      · simp [k, tells.data.mpr k]
      · simp only [k, decide_eq_false_iff_not]
        exact fun h => k (tells.data.mp h)
    have course : courseOf image net via p.id.val =
        (lps net.links.deref (trip (via p.id) f (forward p.kind)).1
          (trip (via p.id) f (forward p.kind)).2).map (·.val) := by
      have pick : net.flows.deref.val.find? (·.id.val == (image.packetIdentity p.id.val).flow) = some f := by
        rw [tells.flow]
        cases hit : net.flows.deref.val.find? (·.id.val == p.flow.val) with
        | none =>
          exact absurd (List.find?_eq_none.mp hit f memF) (by simp [idF])
        | some g =>
          have same' : g.id.val = f.id.val := by
            rw [idF]; simpa using List.find?_some hit
          exact congrArg some (List.inj_on_of_nodup_map flowIds (List.mem_of_find?_eq_some hit) memF same')
      rw [course_travels lane pick]
      simp only [chosen_eq, direction, ite_eq_right travels]
    refine ⟨?_, ?_⟩
    · split at next
      · obtain ⟨n, look, rfl⟩ := Option.map_eq_some_iff.mp next
        exact declared (ends n (link_known look).1).source
      · cases next
        simp only [trip]
        split
        · exact declared (hosts f memF).2
        · exact declared (hosts f memF).1
    · unfold Next
      rw [course]
      refine steps_on (placed here) inside ?_
      split at next
      · rename_i id at'
        obtain ⟨n, look, rfl⟩ := Option.map_eq_some_iff.mp next
        exact placed look
      · exact Option.some.inj next
  · unfold courseOf
    dsimp only
    split
    · exact List.nodup_nil
    · exact List.nodup_dedup _
    · exact List.nodup_nil
    · exact List.nodup_dedup _
    · rename_i f _ _ _ _
      have pick : net.flows.deref.val.find? (·.id.val == (image.packetIdentity p).flow) = some f := by assumption
      split
      · exact List.nodup_singleton _
      have memF := List.mem_of_find?_eq_some pick
      have idF : f.id.val = (image.packetIdentity p).flow := by simpa using List.find?_some pick
      cases way : chosen via p with
      | none =>
        have accepted : ∀ route start terminal,
            (route, start, terminal) ∈
              [(f.route, f.source, f.target), (f.reverse_route, f.target, f.source)] →
            ((lps net.links.deref route.val terminal).map (·.val)).Nodup := by
          intro route start terminal mem
          rcases tabled.routes f memF route start terminal mem with empty | run
          · simp [lps, empty]
          · by_cases empty : route.val = []
            · simp [lps, empty]
            · have view : route.deref.val = route.val := by
                simp only [alloc.vec.Vec.deref, Slice.from_val]
              rw [← view] at empty ⊢
              exact course_distinct empty run
        by_cases data : (image.packetIdentity p).kind = .data
        · simpa [trip, data] using accepted f.route f.source f.target (by simp)
        · simpa [trip, data] using accepted f.reverse_route f.target f.source (by simp)
      | some path =>
        obtain ⟨_, fabric, ep, place, source, target, rank, wiring, a, b, apart, run, starts, last, _⟩ :=
          decoded.paths p path way f memF idF
        have nodup := SprayRoute.decoded_distinct fabric ep wiring a b apart run
        refine List.Nodup.of_map place ?_
        let terminal := if (image.packetIdentity p).kind = .data then f.target else f.source
        have : ((lps net.links.deref (SprayProof.decodedLinks path) terminal).map (·.val)).map place =
            SprayRoute.stops ((SprayProof.decodedLinks path).map ep) target.val := by
          simp only [terminal, lps, SprayRoute.stops, List.map_append, List.map_map, List.map_cons, List.map_nil, last]
          congr 1
          exact List.map_congr_left fun id mem => (starts id mem).symm
        simp only [trip, decide_eq_true_eq]
        change (((lps net.links.deref (SprayProof.decodedLinks path) terminal).map (·.val)).map place).Nodup
        rw [this]
        exact nodup

/-- The flow of a payload is the one with its ID. -/
theorem found_at {fs : List RustTime.image.FlowDescriptor} {id : Nat} {f : RustTime.image.FlowDescriptor}
    (ids : (fs.map (·.id.val)).Nodup) (mem : f ∈ fs) (flow : id = f.id.val) :
    fs.find? (·.id.val == id) = some f := by
  cases hit : fs.find? (·.id.val == id) with
  | none => exact absurd (List.find?_eq_none.mp hit f mem) (by simp [flow])
  | some g =>
    have same : g.id.val = f.id.val := by simpa [flow] using List.find?_some hit
    exact congrArg some (List.inj_on_of_nodup_map ids (List.mem_of_find?_eq_some hit) mem same)

/-- **Where a packet starts.** Data starts at the source of its flow, on its route or on
    its sprayed path, and feedback at the target. -/
theorem origin {A X Y : Type} {S : StateFamily} {d : Driver A X Y} {image : SimulationImage S}
    {net : RustTime.image.SimulationImage} {t : Tables d image} {via : Choices}
    (tabled : Tabled d image net t) (decoded : Decoded image net via) {p : Nat} {f : RustTime.image.FlowDescriptor}
    (mem : f ∈ net.flows.deref.val) (flow : (image.packetIdentity p).flow = f.id.val)
    (lane : (image.packetIdentity p).kind.deliveryLane = some .service) :
    (courseOf image net via p).head? =
      some (if (image.packetIdentity p).kind = .data then f.source else f.target).val := by
  have ids := flow_ids_unique t.channels.notifies.ids
  rw [tabled.flows] at ids
  have pick := found_at ids mem flow
  rw [course_travels lane pick]
  dsimp only
  split
  · rfl
  rename_i travels
  rw [List.head?_map]
  cases way : chosen via p with
  | none =>
    simp only [way, trip] at travels ⊢
    have accepted : ∀ route start terminal,
        (route, start, terminal) ∈
          [(f.route, f.source, f.target), (f.reverse_route, f.target, f.source)] → route.val ≠ [] →
        (lps net.links.deref route.val terminal).head? = some start := by
      intro route start terminal mem' some'
      rcases tabled.routes f mem route start terminal mem' with empty | run
      · exact absurd empty some'
      · have view : route.deref.val = route.val := by
          simp only [alloc.vec.Vec.deref, Slice.from_val]
        rw [← view] at some' ⊢
        exact (distinct some' run).1
    by_cases data : (image.packetIdentity p).kind = .data
    · simp only [data, decide_true, ite_true] at travels ⊢
      rw [accepted f.route f.source f.target (by simp) travels]; rfl
    · simp only [data, decide_false, ite_false, Bool.false_eq_true] at travels ⊢
      rw [accepted f.reverse_route f.target f.source (by simp) travels]; rfl
  | some path =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, first⟩ := decoded.paths p path way f mem flow.symm
    simp only [way, trip, decide_eq_true_eq] at travels ⊢
    obtain ⟨id, rest, eq⟩ := List.exists_cons_of_ne_nil travels
    have start := first id (by
      rw [show SprayProof.decodedLinks path = id :: rest from eq]; rfl)
    simp [eq, lps, start]

/-- **The course of a stage notice** leads from the source of its flow to the target. -/
theorem notice {S : StateFamily} {image : SimulationImage S} {net : RustTime.image.SimulationImage}
    {via : Choices} {p : Nat} {f : RustTime.image.FlowDescriptor} (ids : (net.flows.deref.val.map (·.id.val)).Nodup)
    (mem : f ∈ net.flows.deref.val) (flow : (image.packetIdentity p).flow = f.id.val)
    (kind : (image.packetIdentity p).kind = .stageNotify) (apart : f.source ≠ f.target) :
    Next (courseOf image net via) p f.source.val f.target.val := by
  have pick := found_at ids mem flow
  have apart : f.source.val ≠ f.target.val := fun same => apart (UScalar.eq_of_val_eq same)
  have course : courseOf image net via p = [f.source.val, f.target.val] := by
    simp only [courseOf, pick, kind]
    exact List.Nodup.dedup (by simp [apart])
  unfold Next
  rw [course]
  exact ⟨[], [], rfl⟩

/-- **The course of a PFC or credit frame** contains the LP that sends on the controlled link. -/
theorem frame {S : StateFamily} {image : SimulationImage S} {net : RustTime.image.SimulationImage}
    {via : Choices} {p : Nat} {h : PfcHeader} {egress : event.LinkId} {l : RustTime.image.LinkDescriptor}
    (dense : ∀ j (h : j < net.links.deref.val.length), (net.links.deref.val[j]).id.val = j)
    (kind : (image.packetIdentity p).kind = .pfc h) (same : egress.val = h.controlledLink)
    (found : linkOf net egress = some l) : l.source.val ∈ courseOf image net via p := by
  obtain ⟨mem, rfl⟩ := link_known found
  obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem mem
  have at' : h.controlledLink = j := same.symm.trans (dense j inside)
  simp [courseOf, kind, at', List.getElem?_eq_getElem inside]

/-- **Only packets of the network, and frames, visit a switch.** -/
theorem roads {A X Y : Type} {S : StateFamily} {d : Driver A X Y} {image : SimulationImage S}
    {net : RustTime.image.SimulationImage} {t : Tables d image} {via : Choices}
    (tabled : Tabled d image net t) (ids : UniqueNodeIds image) {m : NodeDescriptor} (mem : m ∈ image.nodes)
    (switch : m.kind = .switch) {p : Nat} (visits : m.id ∈ courseOf image net via p) :
    (image.packetIdentity p).kind ≠ .stageNotify ∧ (image.packetIdentity p).kind ≠ .rocePacingTimer := by
  refine ⟨fun notice => ?_, fun token => by simp [courseOf, token] at visits⟩
  unfold courseOf at visits
  rw [notice] at visits
  cases pick : net.flows.deref.val.find? (·.id.val == (image.packetIdentity p).flow) with
  | none => simp [pick] at visits
  | some f =>
    simp only [pick, List.mem_dedup, List.mem_cons, List.not_mem_nil, or_false] at visits
    obtain ⟨⟨a, memA, idA, hostA⟩, b, memB, idB, hostB⟩ :=
      flow_ends (t.channels.notifies.ends f (by rw [tabled.flows]; exact List.mem_of_find?_eq_some pick))
    have host {n : RustTime.image.NodeDescriptor} (there : n ∈ d.nodes.val) (kind : n.kind = .Host)
        (same : m.id = n.id.val) : False := by
      have twin : m = descriptor n := List.inj_on_of_nodup_map ids mem (tabled.nodes ▸ List.mem_map_of_mem there) same
      rw [twin] at switch
      simp only [descriptor, kind] at switch
      cases switch
    rcases visits with same | same
    · exact host memA hostA (same.trans (congrArg UScalar.val idA).symm)
    · exact host memB hostB (same.trans (congrArg UScalar.val idB).symm)

end DispatchProof.Wiring
