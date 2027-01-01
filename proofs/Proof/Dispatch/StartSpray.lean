import Proof.Dispatch.PathTransmission
import Proof.Dispatch.RoceFeedback
import Proof.Dispatch.Selecting
import Proof.Dispatch.Setup
import Proof.Dispatch.SprayPaths
import Proof.Dispatch.Walks

/-! # The start of a sprayed run

`Passed` is about the paths of the whole run, which the image does not fix: a sprayed packet
gets its path when its source host sends it. The validator reads the paths that the image
already stores (`imagePath`). This file goes from the one to the other. Each path of the run is a path of the
fabric (`Launch.decoded`), and it retains each link committed in the image
(`Passed.along`). -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly
open HostArm (kindOf forward forward_kind decodes sprays decoded_sprays pathsOf)
open SprayProof (decodedLinks FabricWired)

variable {HeapT M A Y : Type} [Ord M] {l : Launch HeapT M A Y} {mode : scalar.ObservationMode}

/-- **What the validator checked of a sprayed image**: the links of its fabric, the two hosts of each sprayed
    flow, and the choices that it stores. -/
structure Sprayable (im : Image) : Prop where
  woven : ∀ plan, im.spray = some plan → Woven im plan
  seated : ∀ plan, im.spray = some plan → Seated im plan
  lively : Lively im
  /-- A flow with a PLB label has a Swift or Falcon sender (`spray::validate_spray_image`). -/
  labelled : ∀ plan, im.spray = some plan → ∀ h ∈ im.host_states.val, ∀ g ∈ h.generators.val, ∀ f,
    plan.flows.val[(UScalar.cast .Usize g.flow).val]? = some f → ∀ row, f.plb = some row →
      (∃ sender, g.kind = .Swift sender) ∨ ∃ handle, g.kind = .Falcon handle

theorem Sprayable.off {im : Image} (off : im.spray = none) : Sprayable im where
  woven plan is := by simp [off] at is
  seated plan is := by simp [off] at is
  lively := .off off
  labelled plan is := by simp [off] at is

/-- **A path of the run belongs to data or a reply of a sprayed flow, and it is one of the fabric's paths of the flow.** -/
theorem Launch.offered {id : event.PayloadId} {way : spray.DecodedPath} (is : pathsOf l.setting.values.chosen id = some way) :
    ∃ t, l.setting.values.identity id.val = some t ∧ l.SPRAY = true ∧ t.kind.deliveryLane = some .service ∧
      Wiring.fanned l.im t.flow = true ∧ ∀ f : image.FlowDescriptor, f.id = t.flow → Offered l.im f (decide (t.kind = .data)) way := by
  unfold pathsOf at is
  have at' := Option.join_eq_some_iff.mp is
  obtain ⟨z, _, read⟩ := chosenRoute_source (image := l.setting.image) (events := l.setting.events)
    (reads := l.setting.facts) (x := l.x) (log := l.log) (p := id.val) at'
  obtain ⟨⟨still, same'⟩, chosen⟩ := fixedChoice_iff.mp read
  obtain ⟨e, stored, chosen⟩ := Option.bind_eq_some_iff.mp (show chosenPath l.SPRAY z id.val = some (some way) from chosen)
  have run : decodes l.SPRAY z e.descriptor = ok (some way) := by
    split at chosen
    · rename_i path ran; cases chosen
      exact Result.match.isOk.mp ran
    · split at chosen <;> cases chosen
    · cases chosen
  obtain ⟨on, data, each⟩ := decodes_offered still run
  have route := decoded_sprays run
  rw [Bool.and_eq_true, show z.image = l.im from still.image, Wiring.sprays_fanned, Bool.and_eq_true] at route
  refine ⟨(factsOf e.descriptor).original l.im, ?_, on, ?_, by rw [Facts.original_flow]; exact route.2.2, ?_⟩
  · change identified l.setting.facts l.x l.log id.val = _
    rw [← same']
    change (SwitchArm.packets z id.val).map _ = _
    rw [stored]; rfl
  · rw [Facts.original_kind]
    split
    · rfl
    · exact HostArm.choice_lane data
  · rw [Facts.original_flow, show decide (((factsOf e.descriptor).original l.im).kind = .data) = forward e.descriptor.kind from
      Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff]; exact original_data l.im e.descriptor)]
    exact each

/-- **Beside a Go-back-N pair only Swift and Falcon flows have a choice of paths**: such a pair stands only in an image whose sprayed rows carry a PLB label. -/
theorem Sprayable.selecting {im : Image} (spraying : Sprayable im) : HostArm.Selecting im := by
  intro flow pair
  have row : ∀ {plan : spray.SprayImage}, im.spray = some plan → plan.config.mode = .Static ∧
      ∃ f, plan.flows.val[(UScalar.cast .Usize flow).val]? = some f ∧ f.plb = none ∧ SprayProof.StaticRow f := fun is => (spraying.woven _ is).neighbour pair
  refine ⟨fun plan f is at' => ?_, fun h mh g mg t kind plan f is at' => ?_⟩
  · obtain ⟨_, f', at'', _, idle⟩ := row is
    cases at'.symm.trans at''
    exact static_idle idle
  · obtain ⟨static, _⟩ := row is
    have plain : f.plb = none := by
      by_contra some'
      obtain ⟨label, has⟩ := Option.ne_none_iff_exists'.mp some'
      rcases spraying.labelled plan is h mh g mg f at' label has with ⟨_, pair⟩ | ⟨_, pair⟩ <;>
        rw [kind] at pair <;> cases pair
    obtain ⟨_, _, flows⟩ := (spraying.woven plan is).flows
    obtain ⟨_, _, run⟩ := flows f (List.mem_of_getElem? at')
    exact static_idle ((SprayProof.validate_static_neighbor _ _ _ _ _ _ static plain).mp run)

variable {t : Tables l.setting.d l.setting.image}

omit [Ord M] in
/-- What `Offered.wired` needs, from the accepted tables. -/
theorem Launch.joining (tabled : Wiring.Tabled l.setting.d l.setting.image l.im t) (nodes : l.setting.d.nodes = l.im.nodes.deref) : Joining l.im where
  hosts f mem := by
    have := flow_ends (t.channels.notifies.ends f (by rw [tabled.flows, slice_val]; exact mem))
    rwa [nodes, slice_val] at this
  distinct f mem some' := by
    rcases tabled.routes f (by rw [slice_val]; exact mem) f.route f.source f.target (by simp) with empty | run
    · exact absurd empty some'
    · have := Route.course_distinct (by rw [slice_val]; exact some') run
      rw [slice_val] at this
      exact List.Nodup.of_map _ this

theorem Passed.placing {im : Image} {via : Wiring.Choices} (p : Passed im via) : Placing im := ⟨p.nodes, p.exact.1.1⟩

/-- **Each path of the run is a path of the fabric between the two hosts of the packet's flow** (`Driven.decoded`). -/
theorem Launch.decoded (spraying : Sprayable l.im) {via : Wiring.Choices} (p : Passed l.im via)
    (tabled : Wiring.Tabled l.setting.d l.setting.image l.im t) (nodes : l.setting.d.nodes = l.im.nodes.deref) :
    Wiring.Decoded l.setting.image l.im (pathsOf l.setting.values.chosen) where
  paths n path is f mem flow := by
    unfold Wiring.chosen at is
    split at is <;> [skip; cases is]
    obtain ⟨u, known, _, data, _, each⟩ := Launch.offered is
    have packet := Launch.listed.packet known
    rw [UScalar.ofNatCore_val_eq] at packet
    rw [packet] at flow ⊢
    refine ⟨data, ?_⟩
    rw [slice_val] at mem
    simpa only [decide_eq_true_eq] using (each f (UScalar.eq_of_val_eq flow)).wired p.placing (Launch.joining tabled nodes) spraying.woven spraying.seated mem

/-! ## From the stored paths to the paths of the run -/

/-- A stored path belongs to a sprayed packet. -/
theorem imagePath_sprays {im : Image} (ids : (im.initial_packets.val.map (·.id.val)).Nodup) {q : Packet} (mem : q ∈ im.initial_packets.val)
    (has : imagePath im q.id ≠ none) : sprays im q = true := by
  obtain ⟨path, has⟩ := Option.ne_none_iff_exists'.mp has
  simp only [imagePath, found_packet ids mem, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at has
  obtain ⟨plan, is, has⟩ := has
  split at has <;> [skip; cases has]
  rename_i data
  obtain ⟨f, at', has⟩ := Option.bind_eq_some_iff.mp has
  split at has <;> [skip; cases has]
  rename_i routed
  exact sprays_iff.mpr ⟨data, plan, f, is, at', routed⟩

/-- `Starts.still`, from the checks of the validator. -/
theorem Passed.still {im : Image} {via : Wiring.Choices} {x : State} (p : Passed im via) (start : Starts im mode x) : HostArm.Still im x :=
  start.still p.few (fun _ host _ sends => (p.asked _ host _ sends).counted) (fun _ host _ mem => p.heard.edged host mem)
    p.unreleased p.attended p.issued p.boarded (start.segments p.sequenced p.full)

section Along

variable (moded : l.SPRAY = l.im.spray.isSome) {via : Wiring.Choices} (p : Passed l.im via) (start : Starts l.im mode l.x)

include p start in
theorem Passed.identity {q : Packet} (mem : q ∈ imported l.im) : l.setting.values.identity q.id.val = some ((factsOf q).original l.im) := by
  obtain ⟨e, stored, own⟩ := start.stored mem
  replace stored : SwitchArm.packets l.x q.id.val = some e := stored
  have here : l.setting.facts.identity l.x q.id.val = some ((factsOf q).original l.im) := by
    change (SwitchArm.packets l.x q.id.val).map _ = _
    rw [stored, ← own]; rfl
  exact identified_iff.mpr ⟨by unfold first; rw [List.findSome?_cons, show l.setting.facts.identity l.setting.x₀ q.id.val = _ from here], .inl here⟩

include moded p start in
/-- Every commitment made before the start is retained by the path of
    the run. Only an Adaptive path can have a different future. -/
theorem Passed.retains {q : Packet} (mem : q ∈ imported l.im) (has : sprays l.im q = true → imagePath l.im q.id ≠ none) :
    ∀ k, (Trip.initial l.setting.image l.x l.setting.events).asks q.id.val k →
      Trip.Matches (Trip.Shares l.im) k (imagePath l.im q.id) (pathsOf l.setting.values.chosen q.id) := by
  have known := p.identity start mem
  have own := image_packet mem
  obtain ⟨e, stored, own'⟩ := start.stored mem
  replace stored : SwitchArm.packets l.x q.id.val = some e := stored
  have here : l.setting.facts.chosen l.x q.id.val = some (imagePath l.im q.id) := by
    change chosenPath l.SPRAY l.x q.id.val = _
    rw [chosenPath, stored, Option.bind_some, own']
    by_cases on : sprays l.im q = true
    · obtain ⟨path, is⟩ := Option.ne_none_iff_exists'.mp (has on)
      have spray : l.SPRAY = true := by
        obtain ⟨_, plan, _, some', _⟩ := sprays_iff.mp on
        rw [moded, some']; rfl
      simp only [spray, is, start.lived p.few p.packets own is, Result.match.ok]
    · have none' : imagePath l.im q.id = none := by
        by_contra some'; exact on (imagePath_sprays p.packets own some')
      have plain : (l.SPRAY && sprays l.x.image q) = false := by rw [(p.still start).image]; simp [on]
      simp [none', HostArm.decoded_plain plain, plain]
  have settles : fixedChoice l.setting.facts l.x l.log l.x q.id.val = some (imagePath l.im q.id) := by
    refine fixedChoice_iff.mpr ⟨⟨p.still start, ?_⟩, here⟩
    refine Eq.trans ?_ known.symm
    change (SwitchArm.packets l.x q.id.val).map _ = _
    rw [stored, ← own']; rfl
  obtain ⟨u, value, agree⟩ := chosenRoute_initial (image := l.setting.image) (events := l.setting.events) settles
  change l.setting.values.chosen q.id.val = some u at value
  simp only [pathsOf, value, Option.join_some]
  exact agree

include moded p start in
/-- If the delay check used one path, the packet cannot later choose another. -/
theorem Passed.keeps {q : Packet} (mem : q ∈ imported l.im) (has : sprays l.im q = true → settledPath l.im q.id ≠ none) :
    pathsOf l.setting.values.chosen q.id = settledPath l.im q.id := by
  have stored : sprays l.im q = true → imagePath l.im q.id ≠ none := by
    intro on; have yes := has on
    unfold settledPath at yes; split at yes
    · exact absurd rfl yes
    · exact yes
  have same := p.retains moded start mem stored .origin (.inl rfl)
  cases off : Routing.adaptive l.im with
  | false => rw [settled_off off]; exact (Trip.unchanged off same).symm
  | true =>
    have empty : imagePath l.im q.id = none := by
      by_contra some'
      have on := imagePath_sprays p.packets (image_packet mem) some'
      exact has on (by simp [settledPath, off])
    rw [empty] at same
    rcases same with eq | ⟨_, _, _, eq, _⟩
    · simp [← eq, settledPath, off]
    · cases eq

end Along

/-! ## The checks of the validator, for the paths of the run -/

/-- **A path from the source of its flow leaves there.** -/
theorem Offered.leaves {im : Image} (placing : Placing im) (joining : Joining im) (spraying : Sprayable im)
    {f : image.FlowDescriptor} (mem : f ∈ im.flows.val) {way : spray.DecodedPath} (offered : Offered im f true way)
    {path : Slice event.LinkId} (is : path.val = decodedLinks way) :
    validate.placement.leaving im.links.deref path f.source = ok (some 0#usize) ∧ path.val ≠ [] := by
  obtain ⟨plan, s, rank, plan', at', routed, run⟩ := id offered
  obtain ⟨here, there, _, source, _⟩ := seats placing joining spraying.woven spraying.seated plan' mem at' routed
  have joined := (spraying.woven plan plan').joined
  have here' : (UScalar.cast .Usize s.src_slot).val < plan.fabric.host_switch.length := by rw [SprayProof.u32_to_usize_val]; exact here
  have there' : (UScalar.cast .Usize s.dst_slot).val < plan.fabric.host_switch.length := by rw [SprayProof.u32_to_usize_val]; exact there
  obtain ⟨id, rest, eq, start⟩ := decoded_head joined here' there' run
  obtain ⟨k, look, own, place⟩ := decoded_source joined here' there' run (id := id) (by rw [eq]; exact List.mem_cons_self)
  have from' : k.source = f.source := source _ (by rw [place, start, SprayProof.u32_to_usize_val])
  have first : path.val[(0#usize : Usize).val]? = some id := by rw [is, eq]; rfl
  have some' : path.val ≠ [] := by rw [is, eq]; simp
  refine ⟨?_, some'⟩
  unfold validate.placement.leaving validate.placement.leaving_loop
  have less : (0#usize : Usize) < Slice.len path := by
    have := List.length_pos_iff.mpr some'
    simpa using this
  simp only [less, ite_true, PfcControl.Validated.at_index first, bind_ok, validate.placement.leaves,
    Wiring.link_read (links := im.links.deref) (by rw [slice_val]; exact look) own, from']
  simp [event.NodeId.Insts.CoreCmpPartialEqNodeId.eq]

/-- A held packet is in the model arena used to settle the path. -/
theorem Passed.holds {via : Wiring.Choices} (p : Passed l.im via)
    {d : image.NodeDescriptor} (own : d ∈ l.im.nodes.val) {payload : Nat} {waits : Bool}
    (held : (payload, waits) ∈ heldAt l.im d) :
    (Trip.initial l.setting.image l.x l.setting.events).asks payload (.outgoing d.id.val) := by
  let rs := imageRows l.setting.values.sent l.im (caches l.x)
  have inside : d.state_slot.val ∈ Slots.named d.kind l.im.nodes.val :=
    List.mem_filterMap.mpr ⟨d, own, by simp⟩
  have low : d.state_slot.val < (rs (role d.kind)).length := by
    cases kd : d.kind <;> rw [kd] at inside
    · exact lt_of_lt_of_eq ((p.exact.1.2 _).mp inside) List.length_mapIdx.symm
    · exact lt_of_lt_of_eq ((p.exact.2.2 _).mp inside) List.length_mapIdx.symm
  let r := (rs (role d.kind))[d.state_slot.val]
  have at' : (rs (role d.kind))[d.state_slot.val]? = some r := List.getElem?_eq_getElem low
  have mem : descriptor d ∈ l.setting.image.nodes := List.mem_map_of_mem own
  refine .inr (.inr ⟨descriptor d, mem, decode (k := role d.kind) (imageTable l.im) r, ?_, ?_, rfl⟩)
  · unfold stateAt?
    rw [list_get]
    change ((rs (role d.kind)).map (decode (R := Role HostArm.Kept) (k := role d.kind)
      (imageTable l.im)))[d.state_slot.val]? = some (decode (R := Role HostArm.Kept) (k := role d.kind) (imageTable l.im) r)
    rw [List.getElem?_map, at']; rfl
  · rw [(row_at p.one at').mem_iff] at held
    cases waits <;> simp [RoleState.wireCopies, decode] at held ⊢
    · exact .inr held
    · exact .inl held

theorem Passed.along (moded : l.SPRAY = l.im.spray.isSome) (spraying : Sprayable l.im) (p : Passed l.im (imagePath l.im))
    (start : Starts l.im mode l.x) (tabled : Wiring.Tabled l.setting.d l.setting.image l.im t)
    (nodes : l.setting.d.nodes = l.im.nodes.deref) : Passed l.im (pathsOf l.setting.values.chosen) := by
  -- Retain the egress of each held packet, including one already in service.
  have at' : ∀ d ∈ l.im.nodes.val, ∀ y ∈ heldAt l.im d, ∀ q ∈ l.im.initial_packets.val, q.id.val = y.1 →
      Trip.Matches (Trip.Shares l.im) (.outgoing d.id.val) (imagePath l.im q.id)
        (pathsOf l.setting.values.chosen q.id) := by
    rintro d own ⟨_, w⟩ held q mem rfl
    exact p.retains moded start (held_import p.stands.raised mem held)
      (spraying.lively.paths q mem (.inl ⟨d, own, w, held⟩)) _ (p.holds own held)
  refine { p with places := ?_, stands := { p.stands with held := ?_, brought := ?_ } }
  · obtain ⟨T1, siblings, s1, places, pairs⟩ := p.places
    refine ⟨T1, siblings, s1, places, fun a ma kind b both => ?_⟩
    obtain ⟨q, mem, id, way⟩ := pairs a ma kind b both
    obtain ⟨d, own, target⟩ : ∃ d ∈ l.im.nodes.val, d.id.val = a.target.val :=
      ⟨_, List.getElem_mem (p.targets a ma), p.nodes _ _ (List.getElem?_eq_getElem (p.targets a ma))⟩
    have held := (completions_match p.services p.owners p.exact.2 p.nodes p.targets p.one).1 a ma kind d own target
    have same := at' d own _ held q mem (congrArg UScalar.val id)
    rw [target] at same
    exact ⟨q, mem, id, Trip.siblings same way⟩
  · intro d own y held
    obtain ⟨q, mem, id, way⟩ := p.stands.held d own y held
    exact ⟨q, mem, id, Trip.queued (at' d own y held q mem id) way⟩
  · intro e me comes
    obtain ⟨q, mem, id, over⟩ := p.stands.brought e me comes
    refine ⟨q, mem, id, fun lane => ?_⟩
    obtain ⟨path, terminal, way, some', target⟩ := over lane
    have inside := placed_import mem (id ▸ brought_placed me comes)
    have retains := p.retains moded start inside
    rcases comes with remote | kind
    · have agree := retains (spraying.lively.paths q mem (.inr ⟨e, me, remote, id.symm⟩))
      exact Trip.arriving (agree _ (.inr (.inl ⟨e, me, remote, congrArg UScalar.val id.symm, rfl⟩)))
        (agree _ (.inl rfl)) ⟨path, terminal, way, some', target⟩
    -- A packet arrival at its source need not have a rank until injection.
    cases is : pathsOf l.setting.values.chosen q.id with
    | none =>
      have empty : imagePath l.im q.id = none := by
        by_contra has
        have same := retains (fun _ => has) .origin (.inl rfl)
        rw [is] at same
        rcases same with eq | ⟨_, _, _, _, eq, _⟩
        · exact has eq
        · cases eq
      exact ⟨path, terminal, by rw [← empty]; exact way, some', target⟩
    | some decoded =>
      obtain ⟨u, known, _, _, _, each⟩ := Launch.offered is
      cases (p.identity start inside).symm.trans known
      obtain ⟨q', mem', id', f, mf, flow, input⟩ := p.lanes.inputs e me kind
      cases List.inj_on_of_nodup_map p.packets mem mem' (congrArg UScalar.val (id.trans id'.symm))
      have ⟨data, source⟩ : forward q.kind = true ∧ e.target = f.source := by
        unfold validate.senders.input at input
        obtain ⟨b, read, input⟩ := bound input
        cases b with
        | false => simp at input
        | true =>
          rw [HostArm.data_kind] at read
          have data : kindOf q.kind = .data := of_decide_eq_true (same read)
          exact ⟨by simp [forward, data], by simpa [event.NodeId.Insts.CoreCmpPartialEqNodeId.eq] using input⟩
      have offered : Offered l.im f true decoded := by
        have dir : decide (((factsOf q).original l.im).kind = .data) = true := by rw [decide_eq_true_iff]; exact (original_data l.im q).mpr data
        exact dir ▸ each f (flow.trans (Facts.original_flow l.im (factsOf q)).symm)
      have small : (decodedLinks decoded).length ≤ Usize.max := by
        have := decoded.links.property
        unfold decodedLinks
        simp only [List.length_take]; scalar_tac
      obtain ⟨leaves, travels⟩ := offered.leaves p.placing (Launch.joining tabled nodes) spraying mf (path := Slice.from (decodedLinks decoded) small) (Slice.from_val ..)
      refine ⟨_, f.target, ⟨f, mf, flow, ?_, data, Slice.from_val ..⟩, travels, .inr ⟨_, by rw [source]; exact leaves⟩⟩
      unfold validate.packet_terminal
      cases kind : q.kind <;> simp_all [forward, kindOf]

end DispatchProof.Start
