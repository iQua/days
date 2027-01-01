import Proof.Dispatch.Fabric
import Proof.Dispatch.Imported
import Proof.Dispatch.Opening
import Proof.Dispatch.Slots
import Proof.Dispatch.Ways
import Proof.Dispatch.Channel
import Proof.Dispatch.Wired
import Proof.Dispatch.SprayEntry

/-! # The paths of a sprayed run

A sprayed packet takes the path of its choice. `imagePath` is the path of a choice that the image
stores, as the validator reads it (`live_sprayed_path`), and `Lively` what
`validate_live_packet_choices` checks of these choices. `Lively.decodes` is about any choice that the
run stores later: its path is a path of the fabric between the two hosts of the flow, so
`Wiring.Decoded` holds for the paths of the whole run. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm
open HostArm (kindOf forward forward_kind needsChoice needs_choice decodes sprays decoded_sprays decoded_plain pathsOf payloads)
open SprayProof (decodedLinks FabricWired)

variable {im : Image} {x : State} {mode : scalar.ObservationMode}

/-! ## From a choice to its path -/

/-- The path that the choice `value` of a flow leads to: the shipped decoding, for a path number, an entropy value or a label. -/
def leads (plan : spray.SprayImage) (seed : U64) (f : spray.SprayFlowState) (value : U32) (data : Bool) : Result (Option spray.DecodedPath) :=
  f.path plan.fabric plan.config.mode seed (!data) value

/-- **What the engine decodes for a packet of a sprayed flow**: the path of the choice that the state holds. -/
theorem decodes_choice {z : State} (choosing : Choosing z) {plan : spray.SprayImage} {runtime : scalar.SprayRuntime}
    {q : Packet} {f : spray.SprayFlowState} (is : z.image.spray = some plan) (has : z.spray = some runtime)
    (data : needsChoice q.kind = true) (at' : entryOf plan q.flow = some f) (routed : usesPaths f = true) :
    decodes true z q = match choiceAt runtime q.id with
      | none => ok none
      | some value => leads plan z.image.seed f value (forward q.kind) := by
  have selected := (needs_choice q.kind).trans (congrArg ok data)
  unfold entryOf at at'
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp at'
  have found : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice spray.SprayFlowState) (alloc.vec.Vec.deref plan.flows)
      (UScalar.cast .Usize q.flow) = ok (some f) := by
    rw [HostArm.flow_read]; exact congrArg ok at'
  have gets : scalar.departed_choice (alloc.vec.Vec.deref runtime.departed) q.id = ok (newest runtime.departed.val q.id) := by
    rw [departed_read, slice_val]
  have turn : (decide ¬forward q.kind = true) = !forward q.kind := by cases forward q.kind <;> rfl
  simp only [decodes, ite_true]
  unfold scalar.TransitionState.spray_decoded_path
  simp only [selected, bind_ok, ite_true, is, has, lift, found, HostArm.routed_read, routed,
    StoreProof.store_get choiceInst choiceCopy choiceOf choice_reads _ (choosing.table runtime has), gets]
  unfold choiceAt leads
  cases StoreProof.storeMap choiceOf runtime.packets q.id.val with
  | some entry => simp only [HostArm.travels_forward, bind_ok, turn]
  | none => cases newest runtime.departed.val q.id <;> simp only [HostArm.travels_forward, bind_ok, turn]

/-- A path of a choice is one of the paths between the two hosts of the flow. -/
theorem leads_rank {plan : spray.SprayImage} {seed : U64} {f : spray.SprayFlowState} {value : U32} {path : spray.DecodedPath}
    {data : Bool} (run : leads plan seed f value data = ok (some path)) :
    ∃ rank, spray.decode_path_links plan.fabric (fromSlot f data) (toSlot f data) rank =
      ok (some path) := by
  unfold leads at run
  cases row : f.plb with
  | some label =>
    rw [PlbProof.labelled_path _ _ label row] at run
    obtain ⟨rank, run⟩ := PlbProof.path_is_decoded run
    exact ⟨rank, by cases data <;> exact run⟩
  | none =>
  simp only [spray.SprayFlowState.path, row, lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨rank, _, run⟩ := bound run
  cases rank with
  | none => simp at run
  | some rank =>
    refine ⟨rank, ?_⟩
    have order := slots_for f data
    simp only [Bool.not_eq_true, Bool.decide_eq_false] at order
    dsimp only at run
    rw [order, bind_ok] at run
    exact run

/-- A choice that decodes for the data also decodes in the return direction. For a path number or an entropy value
    both lookups rank the original pair of hosts, and only the link lookup changes. A label has a rank in each direction. -/
theorem leads_reply {plan : spray.SprayImage} (charted : Charted plan) {f : spray.SprayFlowState}
    (mem : f ∈ plan.flows.val) (routed : usesPaths f = true) {seed : U64} {value : U32} {path : spray.DecodedPath}
    (out : leads plan seed f value true = ok (some path)) :
    ∃ back, leads plan seed f value false = ok (some back) := by
  cases row : f.plb with
  | some label => exact charted.labelled mem routed seed value row true
  | none =>
  obtain ⟨ep, wired⟩ := charted.wired
  obtain ⟨a, b⟩ := charted.slots f mem routed
  obtain ⟨src, dst⟩ := slot_bounds true a b
  unfold leads at out ⊢
  simp only [spray.SprayFlowState.path, row, lift, bind_ok, spray.SprayFlowState.slots, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false,
    ite_true, uncurry_apply_pair] at out ⊢
  obtain ⟨_, one, out⟩ := bound out
  obtain ⟨_, two, out⟩ := bound out
  obtain ⟨rank, ranked, out⟩ := bound out
  rw [one, bind_ok, two, bind_ok, ranked, bind_ok]
  cases rank with
  | none => simp at out
  | some rank =>
    obtain ⟨_, run, links⟩ := SprayProof.decode_path_links_refines plan.fabric ep wired _ _ rank src dst
    obtain rfl := same (run.symm.trans out)
    rw [SpraySpec.Fabric.routeLinks] at links
    obtain ⟨_, way, _⟩ := Option.map_eq_some_iff.mp links.symm
    obtain ⟨_, run, links⟩ := SprayProof.decode_path_links_refines plan.fabric ep wired _ _ rank dst src
    rw [SpraySpec.Fabric.routeLinks, SprayProof.switchPath_reverse, way] at links
    obtain ⟨back, rfl, _⟩ := Option.map_eq_some_iff.mp links
    exact ⟨back, run⟩

/-- A stored packet with a chosen path has an entry in the live table.
    A choice in the log alone would put this id among the departed packets. -/
theorem chosen_active {e : StoreSpec.Entry Packet} {plan : spray.SprayImage} {f : spray.SprayFlowState}
    (choosing : Choosing x) (on : x.spray.isSome = true)
    (stored : SwitchArm.packets x e.descriptor.id.val = some e)
    (current : ¬Spent x e.descriptor.id.val) (chosen : chosenPath true x e.descriptor.id.val ≠ none)
    (required : ordinaryReply x.image e.descriptor = false)
    (kind : needsChoice e.descriptor.kind = true) (is : x.image.spray = some plan)
    (at' : entryOf plan e.descriptor.flow = some f) (routed : usesPaths f = true) :
    ∃ runtime entry path, x.spray = some runtime ∧
      StoreProof.storeMap choiceOf runtime.packets e.descriptor.id.val = some entry ∧
      leads plan x.image.seed f entry.value (forward e.descriptor.kind) = ok (some path) := by
  obtain ⟨runtime, has⟩ := Option.isSome_iff_exists.mp on
  have need := sprays_iff.mpr ⟨kind, plan, f, is, at', routed⟩
  rw [chosenPath, stored, Option.bind_some, decodes_choice choosing is has kind at' routed] at chosen
  unfold choiceAt at chosen
  cases live : StoreProof.storeMap choiceOf runtime.packets e.descriptor.id.val with
  | none =>
    have none' : newest runtime.departed.val e.descriptor.id = none :=
      by_contra fun h => current ⟨_, rfl, runtime, has, h⟩
    simp [live, none', need, required] at chosen
  | some entry =>
    cases read : leads plan x.image.seed f entry.value (forward e.descriptor.kind) with
    | ret result =>
      cases result with
      | some path => exact ⟨runtime, entry, path, has, live, read⟩
      | none => simp [live, read, need, required] at chosen
    | _ => simp [live, read] at chosen

/-! ## The choices of the image -/

/-- **The path of a choice that the image stores** (`live_sprayed_path`). -/
def imagePath (im : Image) : Wiring.Choices := fun id => do
  let plan ← im.spray
  let q ← im.initial_packets.val.find? fun q => decide (q.id = id)
  if needsChoice q.kind = true then
    let f ← entryOf plan q.flow
    if usesPaths f = true then
      let entry ← choices plan.packet_choices.val id.val
      match (leads plan im.seed f entry.value (forward q.kind)).match with
      | .ok path => path
      | _ => none
    else none
  else none

/-- The callback `validate::spray::settled_path`. Adaptive packets,
    including those already underway, can still take a different branch.
    The delay check walks every path in that case. -/
def settledPath (im : Image) : Wiring.Choices := fun id =>
  if Routing.adaptive im then none else imagePath im id

theorem settled_off (off : Routing.adaptive im = false) : settledPath im = imagePath im := by
  funext id; simp [settledPath, off]

/-- Without spraying no packet has a path of its own. -/
theorem imagePath_off (off : im.spray = none) : imagePath im = fun _ => none := by
  funext id; simp [imagePath, off]

/-- **What `validate_live_packet_choices` checks.** Each packet of a sprayed flow that waits, is in service or
    is on a link has a choice with a path, and each choice belongs to such a packet of a sprayed flow, which is data or an answer
    (`packet_needs_spray_choice`). -/
structure Lively (im : Image) : Prop where
  paths : ∀ q ∈ im.initial_packets.val, ((∃ d ∈ im.nodes.val, ∃ w, (q.id.val, w) ∈ heldAt im d) ∨
      ∃ e ∈ im.initial_events.val, e.kind = .RemoteArrival ∧ e.payload = q.id) →
    sprays im q = true → imagePath im q.id ≠ none
  listed : ∀ plan, im.spray = some plan → ∀ c ∈ plan.packet_choices.val, ∃ q ∈ im.initial_packets.val, q.id = c.payload ∧
    ((∃ d ∈ im.nodes.val, ∃ w, (q.id.val, w) ∈ heldAt im d) ∨
      ∃ e ∈ im.initial_events.val, e.kind = .RemoteArrival ∧ e.payload = q.id) ∧
      (kindOf q.kind).deliveryLane = some .service ∧ sprays im q = true

theorem Lively.off (off : im.spray = none) : Lively im where
  paths q _ _ on := by obtain ⟨_, _, _, is, _⟩ := sprays_iff.mp on; simp [off] at is
  listed plan is := by simp [off] at is

/-- The packet of an id. -/
theorem found_packet (ids : (im.initial_packets.val.map (·.id.val)).Nodup) {q : Packet} (mem : q ∈ im.initial_packets.val) :
    im.initial_packets.val.find? (fun p => decide (p.id = q.id)) = some q := by
  obtain ⟨p, hit⟩ : ∃ p, im.initial_packets.val.find? (fun p => decide (p.id = q.id)) = some p :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨q, mem, by simp⟩)
  rw [hit, List.inj_on_of_nodup_map ids (List.mem_of_find?_eq_some hit) mem (by
    have := List.find?_some hit; simp only [decide_eq_true_eq] at this; rw [this])]

/-- **The first state decodes the path that the image stores.** -/
theorem Starts.lived (start : Starts im mode x) (few : ∀ plan, im.spray = some plan → plan.packet_choices.val.length ≤ 2 ^ 30)
    (ids : (im.initial_packets.val.map (·.id.val)).Nodup) {q : Packet} (mem : q ∈ im.initial_packets.val)
    {path : spray.DecodedPath} (has : imagePath im q.id = some path) : decodes true x q = ok (some path) := by
  simp only [imagePath, found_packet ids mem, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at has
  obtain ⟨plan, is, has⟩ := has
  split at has <;> [skip; cases has]
  rename_i data
  obtain ⟨f, at', has⟩ := Option.bind_eq_some_iff.mp has
  split at has <;> [skip; cases has]
  rename_i routed
  obtain ⟨entry, own, has⟩ := Option.bind_eq_some_iff.mp has
  have sprayed := start.sprayed few
  unfold Sprayed at sprayed
  rw [is] at sprayed
  obtain ⟨runtime, here, _, view, gone, _⟩ := sprayed
  rw [decodes_choice (start.choosing few) (by rw [start.image]; exact is) here data at' routed, start.image]
  unfold choiceAt
  rw [view, own]
  dsimp only
  split at has
  · rename_i v run
    subst has
    exact Result.match.isOk.mp run
  · cases has

/-- **What the start asks of the choices** (`Decodes`). -/
theorem Lively.decodes {SPRAY : Bool} (lively : Lively im) (start : Starts im mode x)
    (few : ∀ plan, im.spray = some plan → plan.packet_choices.val.length ≤ 2 ^ 30)
    (ids : (im.initial_packets.val.map (·.id.val)).Nodup) : Decodes SPRAY im x where
  paths q mem on some' := by
    simp only [Bool.and_eq_true] at some'
    obtain ⟨rfl, some'⟩ := some'
    obtain ⟨path, is⟩ := Option.ne_none_iff_exists'.mp
      (lively.paths q mem (on.imp_left fun ⟨d, own, held⟩ => ⟨d, own, true, held⟩) some')
    exact ⟨path, start.lived few ids mem is⟩
  listed := lively.listed

/-! ## The choices of the run -/

/-- The rank-zero return route for a packet without a recorded choice.
    The second call of `rank_zero` in `seated` checks it with the host slots exchanged. -/
def ReturnRoute (im : Image) (plan : spray.SprayImage) : Prop :=
  ∀ f ∈ im.flows.val, ∀ s, entryOf plan f.id = some s → usesPaths s = true → ∃ path,
    spray.decode_path_links plan.fabric (UScalar.cast .Usize s.dst_slot) (UScalar.cast .Usize s.src_slot) 0#u32 = ok (some path) ∧
      f.reverse_route.val = decodedLinks path

/-- The validator checks both host slots and the rank-zero route in each direction. -/
structure Seated (im : Image) (plan : spray.SprayImage) : Prop where
  back : ReturnRoute im plan
  source : ∀ f ∈ im.flows.val, ∀ s, entryOf plan f.id = some s → usesPaths s = true →
    ∃ n ∈ im.nodes.val, n.id = f.source ∧ n.state_slot = s.src_slot
  target : ∀ f ∈ im.flows.val, ∀ s, entryOf plan f.id = some s → usesPaths s = true →
    ∃ n ∈ im.nodes.val, n.id = f.target ∧ n.state_slot = s.dst_slot
  first : ∀ f ∈ im.flows.val, ∀ s, entryOf plan f.id = some s → usesPaths s = true → ∃ path,
    spray.decode_path_links plan.fabric (UScalar.cast .Usize s.src_slot) (UScalar.cast .Usize s.dst_slot) 0#u32 = ok (some path) ∧
      f.route.val = decodedLinks path

/-- The place of the LP with the number `n`. -/
def placeAt (im : Image) (n : Nat) : RailSpec.Node :=
  if h : n < 2 ^ UScalarTy.U64.numBits then (Completion.placeOf im (UScalar.ofNatCore n h)).getD (.host 0) else .host 0

theorem placeAt_id (id : event.NodeId) : placeAt im id.val = (Completion.placeOf im id).getD (.host 0) := by
  have h : id.val < 2 ^ UScalarTy.U64.numBits := id.hBounds
  unfold placeAt
  rw [dite_eq_left h]
  congr 1

theorem hops_switches {e : RailSpec.Node × RailSpec.Node} : ∀ {path : List Nat}, e ∈ RailSpec.hops path → ∃ a, e.1 = .switch a
  | [], mem => nomatch mem
  | [_], mem => nomatch mem
  | a :: b :: rest, mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨a, rfl⟩
    · exact hops_switches mem

/-- A link of a route is at a switch. -/
theorem links_switched {src dst : Nat} {path : List Nat} {e : RailSpec.Node × RailSpec.Node}
    (mem : e ∈ RailSpec.links src dst path) : e ≠ (.host 0, .host 0) := by
  unfold RailSpec.links at mem
  split at mem
  · rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · simp
      · obtain ⟨a, is⟩ := hops_switches mem
        intro eq; rw [eq] at is; cases is
    · obtain rfl := List.mem_singleton.mp mem; simp
  · cases mem

section Fabric

variable {fabric : spray.SprayFabric} {source target : Usize} {rank : U32} {path : spray.DecodedPath}

/-- The links of a decoded path, as pairs of places. -/
theorem decoded_links (joined : Joined im fabric) (here : source.val < fabric.host_switch.length)
    (there : target.val < fabric.host_switch.length)
    (run : spray.decode_path_links fabric source target rank = ok (some path)) :
    ∃ switches, switches ≠ [] ∧ (decodedLinks path).map (endsOf im) = RailSpec.links source.val target.val switches := by
  obtain ⟨res, ran, eq⟩ := SprayProof.decode_path_links_refines fabric _ joined.wired source target rank here there
  cases same (run.symm.trans ran)
  simp only [Option.map_some, SpraySpec.Fabric.routeLinks] at eq
  obtain ⟨switches, found, eq⟩ := Option.map_eq_some_iff.mp eq.symm
  exact ⟨switches, (SprayRoute.switches_distinct found).2, eq.symm⟩

/-- **A link of a decoded path starts at the place of its source.** -/
theorem decoded_source (joined : Joined im fabric) (here : source.val < fabric.host_switch.length)
    (there : target.val < fabric.host_switch.length)
    (run : spray.decode_path_links fabric source target rank = ok (some path)) {id : event.LinkId}
    (mem : id ∈ decodedLinks path) :
    ∃ k, im.links.val[id.val]? = some k ∧ k.id = id ∧ Completion.placeOf im k.source = some (endsOf im id).1 := by
  obtain ⟨switches, _, eq⟩ := decoded_links joined here there run
  have real := links_switched (eq ▸ List.mem_map_of_mem (f := endsOf im) mem)
  revert real
  unfold endsOf
  cases im.links.val[id.val]? with
  | none => intro real; exact absurd rfl real
  | some k =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    split
    · rename_i own
      cases one : Completion.placeOf im k.source with
      | none => intro real; exact absurd rfl real
      | some a =>
        cases Completion.placeOf im k.target with
        | none => intro real; exact absurd rfl real
        | some b => intro _; exact ⟨k, rfl, own, one⟩
    · intro real; exact absurd rfl real

/-- **A decoded path starts with a link of its source host.** -/
theorem decoded_head (joined : Joined im fabric) (here : source.val < fabric.host_switch.length)
    (there : target.val < fabric.host_switch.length)
    (run : spray.decode_path_links fabric source target rank = ok (some path)) :
    ∃ id rest, decodedLinks path = id :: rest ∧ (endsOf im id).1 = .host source.val := by
  obtain ⟨switches, some', eq⟩ := decoded_links joined here there run
  obtain ⟨last, at'⟩ : ∃ last, switches.getLast? = some last := ⟨_, List.getLast?_eq_getLast_of_ne_nil some'⟩
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil some'
  cases way : decodedLinks path with
  | nil => rw [way] at eq; simp [RailSpec.links, at'] at eq
  | cons id tail =>
    rw [way] at eq
    simp only [RailSpec.links, at', List.head?_cons, List.map_cons, List.cons_append, List.cons.injEq] at eq
    exact ⟨id, tail, rfl, congrArg Prod.fst eq.1⟩

end Fabric

/-- What the start knows of the LPs: each stands at its number, and each host has a slot of its own. -/
structure Placing (im : Image) : Prop where
  nodes : ∀ (i : Nat) (d : image.NodeDescriptor), im.nodes.val[i]? = some d → d.id.val = i
  hosts : (Slots.named .Host im.nodes.val).Nodup

theorem Placing.at' (placing : Placing im) {n : image.NodeDescriptor} (mem : n ∈ im.nodes.val) : im.nodes.val[n.id.val]? = some n := by
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp mem
  rw [placing.nodes i n at', at']

/-- The place of a host is its slot. -/
theorem Placing.host (placing : Placing im) {n : image.NodeDescriptor} (mem : n ∈ im.nodes.val) (kind : n.kind = .Host) :
    placeAt im n.id.val = .host n.state_slot.val := by
  rw [placeAt_id]
  simp [Completion.placeOf, placing.at' mem, kind]

/-- One LP is at the place of a host. -/
theorem Placing.only (placing : Placing im) {n : image.NodeDescriptor} (mem : n ∈ im.nodes.val) (kind : n.kind = .Host)
    {id : event.NodeId} (same' : Completion.placeOf im id = some (.host n.state_slot.val)) : id = n.id := by
  unfold Completion.placeOf at same'
  obtain ⟨m, at', same'⟩ := Option.bind_eq_some_iff.mp same'
  have own := List.mem_of_getElem? at'
  have number : m.id = id := UScalar.eq_of_val_eq (placing.nodes _ m at')
  cases k : m.kind with
  | Host =>
    simp only [k, Option.some.injEq, RailSpec.Node.host.injEq] at same'
    by_contra other
    have sym : Std.Symm fun a a' : image.NodeDescriptor => ∀ b, (if role a.kind = role .Host then some a.state_slot.val else none) = some b →
        ∀ b', (if role a'.kind = role .Host then some a'.state_slot.val else none) = some b' → b ≠ b' :=
      ⟨fun _ _ h x hx y hy => (h y hy x hx).symm⟩
    have apart := (List.pairwise_filterMap.mp placing.hosts).forall own mem fun eq => other (number.symm.trans (congrArg image.NodeDescriptor.id eq))
    exact apart _ (by simp [k]) _ (by simp [kind]) same'
  | Switch =>
    simp only [k] at same'
    obtain ⟨_, _, is⟩ := Option.map_eq_some_iff.mp same'
    cases is

/-! ## The two hosts of a sprayed flow -/

/-- What the validator's tables say of the flows: each joins two hosts, and no fixed route visits an LP twice. -/
structure Joining (im : Image) : Prop where
  hosts : ∀ f ∈ im.flows.val, (∃ n ∈ im.nodes.val, n.id = f.source ∧ n.kind = .Host) ∧ ∃ n ∈ im.nodes.val, n.id = f.target ∧ n.kind = .Host
  distinct : ∀ f ∈ im.flows.val, f.route.val ≠ [] → (Route.lps im.links.deref f.route.val f.target).Nodup

/-- **The path `path` is one of the fabric's paths of flow `f`.** -/
def Offered (im : Image) (f : image.FlowDescriptor) (data : Bool) (path : spray.DecodedPath) : Prop :=
  ∃ plan s rank, im.spray = some plan ∧ entryOf plan f.id = some s ∧ usesPaths s = true ∧
    spray.decode_path_links plan.fabric (fromSlot s data) (toSlot s data) rank = ok (some path)

/-- **An offered path has a link**: the first one leaves its source host. -/
theorem Offered.nonempty (woven : ∀ plan, im.spray = some plan → Woven im plan) {f : image.FlowDescriptor} {data : Bool}
    {path : spray.DecodedPath} (offered : Offered im f data path) : decodedLinks path ≠ [] := by
  obtain ⟨plan, s, rank, is, at', routed, run⟩ := offered
  obtain ⟨here, there⟩ := (woven plan is).charted.slots s (List.mem_of_getElem? at') routed
  obtain ⟨one, two⟩ := slot_bounds data here there
  obtain ⟨id, rest, eq, _⟩ := decoded_head (woven plan is).joined one two run
  simp [eq]

/-- **Each link after the first of an offered path starts at a switch.** -/
theorem Offered.relays (woven : ∀ plan, im.spray = some plan → Woven im plan) {f : image.FlowDescriptor} {data : Bool}
    {path : spray.DecodedPath} (offered : Offered im f data path) {id : event.LinkId} (later : id ∈ (decodedLinks path).tail) :
    ∃ k, im.links.val[id.val]? = some k ∧ ∃ a, Completion.placeOf im k.source = some (.switch a) := by
  obtain ⟨plan, s, rank, is, at', routed, run⟩ := offered
  obtain ⟨here, there⟩ := (woven plan is).charted.slots s (List.mem_of_getElem? at') routed
  obtain ⟨one, two⟩ := slot_bounds data here there
  have joined := (woven plan is).joined
  obtain ⟨k, look, _, place⟩ := decoded_source joined one two run (List.mem_of_mem_tail later)
  obtain ⟨switches, _, eq⟩ := decoded_links joined one two run
  have behind : endsOf im id ∈ (RailSpec.links (fromSlot s data).val (toSlot s data).val switches).tail := by
    rw [← eq, ← List.map_tail]; exact List.mem_map_of_mem later
  have switched : ∃ a, (endsOf im id).1 = .switch a := by
    unfold RailSpec.links at behind
    split at behind
    · rcases List.mem_append.mp behind with mem | mem
      · exact hops_switches mem
      · exact ⟨_, congrArg Prod.fst (List.mem_singleton.mp mem)⟩
    · cases behind
  exact switched.elim fun a is => ⟨k, look, a, is ▸ place⟩

section Offered

variable (placing : Placing im) (joining : Joining im) (woven : ∀ plan, im.spray = some plan → Woven im plan)
  (seated : ∀ plan, im.spray = some plan → Seated im plan)

include placing joining woven seated

/-- The hosts of a sprayed flow, by the slots of its entry. -/
theorem seats {plan : spray.SprayImage} (is : im.spray = some plan) {f : image.FlowDescriptor} (mem : f ∈ im.flows.val)
    {s : spray.SprayFlowState} (at' : entryOf plan f.id = some s) (routed : usesPaths s = true) :
    s.src_slot.val < plan.fabric.host_switch.length ∧ s.dst_slot.val < plan.fabric.host_switch.length ∧
      placeAt im f.source.val = .host s.src_slot.val ∧
      (∀ id, Completion.placeOf im id = some (.host s.src_slot.val) → id = f.source) ∧
      placeAt im f.target.val = .host s.dst_slot.val ∧ (∀ id, Completion.placeOf im id = some (.host s.dst_slot.val) → id = f.target) := by
  obtain ⟨one, two⟩ := (woven plan is).charted.slots s (List.mem_of_getElem? at') routed
  obtain ⟨⟨a, inA, labelA, hostA⟩, b, inB, labelB, hostB⟩ := joining.hosts f mem
  have same' {n m : image.NodeDescriptor} (inN : n ∈ im.nodes.val) (inM : m ∈ im.nodes.val) (id : n.id = m.id) : n = m := by
    have := placing.at' inN
    rw [id, placing.at' inM] at this
    exact (Option.some.inj this).symm
  obtain ⟨a', inA', labelA', slotA⟩ := (seated plan is).source f mem s at' routed
  obtain ⟨b', inB', labelB', slotB⟩ := (seated plan is).target f mem s at' routed
  cases same' inA inA' (labelA.trans labelA'.symm)
  cases same' inB inB' (labelB.trans labelB'.symm)
  refine ⟨one, two, ?_, fun id here => ?_, ?_, fun id here => ?_⟩
  · rw [← labelA, placing.host inA hostA, slotA]
  · rw [← labelA]; exact placing.only inA hostA (by rw [slotA]; exact here)
  · rw [← labelB, placing.host inB hostB, slotB]
  · rw [← labelB]; exact placing.only inB hostB (by rw [slotB]; exact here)

/-- Host identities and slots in transmission order. -/
theorem ordered_seats {plan : spray.SprayImage} (is : im.spray = some plan) {f : image.FlowDescriptor}
    (mem : f ∈ im.flows.val) {s : spray.SprayFlowState} (at' : entryOf plan f.id = some s)
    (routed : usesPaths s = true) (data : Bool) :
    (fromSlot s data).val < plan.fabric.host_switch.length ∧ (toSlot s data).val < plan.fabric.host_switch.length ∧
    (∀ id, Completion.placeOf im id = some (.host (fromSlot s data).val) → id = if data then f.source else f.target) ∧
    placeAt im (if data then f.target else f.source).val = .host (toSlot s data).val := by
  obtain ⟨here, there, first, source, last, target⟩ := seats placing joining woven seated is mem at' routed
  obtain ⟨one, two⟩ := slot_bounds data here there
  refine ⟨one, two, ?_⟩
  cases data <;> simp only [fromSlot, toSlot, SprayProof.u32_to_usize_val, Bool.false_eq_true, ite_false, ite_true]
  · exact ⟨target, first⟩
  · exact ⟨source, last⟩

/-- **An offered path joins the two hosts in the packet's direction.** -/
theorem Offered.wired {f : image.FlowDescriptor} (mem : f ∈ im.flows.val) {data : Bool} {path : spray.DecodedPath} (offered : Offered im f data path) :
    ∃ (fabric : spray.SprayFabric) (ep : event.LinkId → RailSpec.Node × RailSpec.Node)
      (place : Nat → RailSpec.Node) (source target : Usize) (rank : U32),
      FabricWired fabric ep ∧ source.val < fabric.host_switch.length ∧ target.val < fabric.host_switch.length ∧ source.val ≠ target.val ∧
      spray.decode_path_links fabric source target rank = ok (some path) ∧
      (∀ id ∈ decodedLinks path, (ep id).1 = place (Route.sourceOf im.links.deref id).val) ∧
      place (if data then f.target else f.source).val = .host target.val ∧
      ∀ id, (decodedLinks path).head? = some id →
        Route.sourceOf im.links.deref id = if data then f.source else f.target := by
  obtain ⟨plan, s, rank, is, at', routed, run⟩ := offered
  obtain ⟨here, there, _, source, _, target⟩ := seats placing joining woven seated is mem at' routed
  have joined := (woven plan is).joined
  have here' : (UScalar.cast .Usize s.src_slot).val < plan.fabric.host_switch.length := by rw [SprayProof.u32_to_usize_val]; exact here
  have there' : (UScalar.cast .Usize s.dst_slot).val < plan.fabric.host_switch.length := by rw [SprayProof.u32_to_usize_val]; exact there
  have from' {rank : U32} {path : spray.DecodedPath} (run : spray.decode_path_links plan.fabric (UScalar.cast .Usize s.src_slot)
      (UScalar.cast .Usize s.dst_slot) rank = ok (some path)) {id : event.LinkId} {rest} (eq : decodedLinks path = id :: rest) :
      Route.sourceOf im.links.deref id = f.source := by
    obtain ⟨id', rest', eq', start⟩ := decoded_head joined here' there' run
    cases eq.symm.trans eq'
    obtain ⟨k, look, _, place⟩ := decoded_source joined here' there' run (id := id) (by rw [eq]; exact List.mem_cons_self)
    rw [Route.sourceOf, slice_val, look]
    exact source _ (by simp only [Option.map_some, Option.getD_some]; rw [place, start, SprayProof.u32_to_usize_val])
  have apart : (UScalar.cast .Usize s.src_slot).val ≠ (UScalar.cast .Usize s.dst_slot).val := by
    intro eq
    obtain ⟨first, run', route⟩ := (seated plan is).first f mem s at' routed
    obtain ⟨id, rest, eq', _⟩ := decoded_head joined here' there' run'
    have distinct := joining.distinct f mem (by rw [route, eq']; simp)
    rw [route, eq', Route.lps, List.map_cons, from' run' eq', List.cons_append, List.nodup_cons] at distinct
    refine distinct.1 (List.mem_append_right _ (List.mem_singleton.mpr ?_))
    obtain ⟨⟨a, inA, labelA, hostA⟩, _⟩ := joining.hosts f mem
    obtain ⟨a', inA', labelA', slotA⟩ := (seated plan is).source f mem s at' routed
    refine target _ ?_
    unfold Completion.placeOf
    have : a = a' := by
      have := placing.at' inA
      rw [labelA, ← labelA', placing.at' inA'] at this
      exact (Option.some.inj this).symm
    subst this
    rw [← labelA, placing.at' inA]
    simp only [Option.bind_eq_bind, Option.bind_some, hostA, slotA, Option.some.injEq, RailSpec.Node.host.injEq]
    rw [SprayProof.u32_to_usize_val, SprayProof.u32_to_usize_val] at eq
    exact eq
  obtain ⟨a, b, start, last⟩ := ordered_seats placing joining woven seated is mem at' routed data
  refine ⟨plan.fabric, endsOf im, placeAt im, _, _, rank, joined.wired, a, b, ?_, run, fun id mem => ?_, last, fun id at' => ?_⟩
  · cases data
    · exact Ne.symm apart
    · exact apart
  · obtain ⟨k, look, _, place⟩ := decoded_source joined a b run mem
    rw [Route.sourceOf, slice_val, look]
    simp only [Option.map_some, Option.getD_some]
    rw [placeAt_id, place]; rfl
  · obtain ⟨id', rest, eq, head⟩ := decoded_head joined a b run
    rw [eq] at at'
    cases at'
    obtain ⟨k, look, _, place⟩ := decoded_source joined a b run (id := id) (by rw [eq]; exact List.mem_cons_self)
    rw [Route.sourceOf, slice_val, look]
    exact start _ (by simp only [Option.map_some, Option.getD_some]; rw [place, head])

end Offered

/-- **A path that a state of the run decodes is offered.** -/
theorem decodes_offered {SPRAY : Bool} {z : State} (still : HostArm.Still im z) {q : Packet} {path : spray.DecodedPath}
    (run : decodes SPRAY z q = ok (some path)) :
    SPRAY = true ∧ needsChoice q.kind = true ∧ ∀ f : image.FlowDescriptor, f.id = q.flow → Offered im f (forward q.kind) path := by
  have on := decoded_sprays run
  rw [Bool.and_eq_true, still.image] at on
  obtain ⟨rfl, on⟩ := on
  obtain ⟨data, plan, s, is, at', routed⟩ := sprays_iff.mp on
  refine ⟨rfl, data, fun f flow => ⟨plan, s, ?_⟩⟩
  obtain ⟨runtime, has⟩ := Option.isSome_iff_exists.mp (still.sprays.trans (by rw [is]; rfl))
  rw [decodes_choice still.choosing (by rw [still.image]; exact is) has data at' routed] at run
  split at run
  · simp at run
  · obtain ⟨rank, run⟩ := leads_rank run
    exact ⟨rank, is, by rw [flow]; exact at', routed, run⟩

end DispatchProof.Start
