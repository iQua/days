import Proof.Dispatch.Facts
import Proof.Dispatch.Sizes
import Proof.Spray.SpecLaws

/-! # The injection gives a packet its path

`spray_commit_injection` runs when the source of a sprayed flow sends a packet for the
first time. It draws a choice and stores it for the packet's id. `injected` says what
follows for the run: the packet has a path that the engine decodes, no other packet's
choice changes, and the sprayer's state stays well formed (`Choosing`). -/

namespace DispatchProof.Completion

open Aeneas Aeneas.Std Result RustTime SprayProof SpraySpec
open HostArm
open SwitchArm (Noted noted_same noted_kept)

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## Every number below the count is a path -/

theorem switchPath_some {f : Fabric} {src dst rank : Nat} (less : rank < f.candidateCount src dst) :
    ∃ p, f.switchPath src dst rank = some p := by
  cases f with
  | fatTree t =>
    simp only [Fabric.candidateCount] at less
    simp only [Fabric.switchPath]
    split at less
    · rename_i leaves
      rw [ite_eq_left leaves]
      split at less
      · rename_i eq; rw [ite_eq_left eq, ite_eq_left (by omega)]; exact ⟨_, rfl⟩
      · rename_i ne
        rw [ite_eq_right ne]
        split at less
        · rename_i pod; rw [ite_eq_left pod, ite_eq_left less]; exact ⟨_, rfl⟩
        · rename_i pods; rw [ite_eq_right pods, ite_eq_left less]; exact ⟨_, rfl⟩
    · exact absurd less (Nat.not_lt_zero _)
  | rail a p =>
    simp only [Fabric.candidateCount] at less
    simp only [Fabric.switchPath]
    split at less
    · rename_i leaves
      rw [ite_eq_left leaves]
      split at less
      · rename_i eq; rw [ite_eq_left eq, ite_eq_left (by omega)]; exact ⟨_, rfl⟩
      · rename_i ne; rw [ite_eq_right ne, ite_eq_left less]; exact ⟨_, rfl⟩
    · exact absurd less (Nat.not_lt_zero _)

/-- The hash of a switch names a path for every value, if there is one. -/
theorem ecmpRank_some {f : Fabric} {src dst : Nat} (some' : 1 ≤ f.candidateCount src dst) (seed key ev : Nat) :
    ∃ r, f.ecmpRank seed key src dst ev = some r := by
  cases f with
  | fatTree t =>
    simp only [Fabric.candidateCount] at some'
    simp only [Fabric.ecmpRank]
    split at some'
    · rename_i leaves
      rw [ite_eq_left leaves]
      split at some'
      · rename_i eq; rw [ite_eq_left eq]; exact ⟨_, rfl⟩
      · rename_i ne
        rw [ite_eq_right ne]
        split at some'
        · rename_i pod; rw [ite_eq_left pod, ite_eq_right (by omega)]; exact ⟨_, rfl⟩
        · rename_i pods
          rw [ite_eq_right pods, ite_eq_right (fun zero => by rw [zero] at some'; simp at some')]; exact ⟨_, rfl⟩
    · omega
  | rail a p =>
    simp only [Fabric.candidateCount] at some'
    simp only [Fabric.ecmpRank]
    split at some'
    · rename_i leaves
      rw [ite_eq_left leaves]
      split at some'
      · rename_i eq; rw [ite_eq_left eq]; exact ⟨_, rfl⟩
      · rename_i ne; rw [ite_eq_right ne, ite_eq_right (by omega)]; exact ⟨_, rfl⟩
    · omega

/-- Two leaves of a wired fabric have a path. -/
theorem wired_ways {fabric : spray.SprayFabric} (match' : ParamsMatch fabric.kind fabric.param_a fabric.param_b) {src dst : Nat}
    (one : src < fabric.param_a.val) (two : dst < fabric.param_a.val) :
    1 ≤ (fabricOf fabric.kind fabric.param_a.val fabric.param_b.val).candidateCount src dst := by
  cases kind : fabric.kind with
  | FatTree =>
    simp only [ParamsMatch, kind] at match'
    have leaves : ({ k := 2 * fabric.param_b.val } : FatTreeSpec.Tree).leaves = fabric.param_a.val := by
      rw [ft_tree_leaves]; omega
    simp only [fabricOf, Fabric.candidateCount, leaves, ft_tree_width, one, two, and_self, ite_true]
    split
    · omega
    · split
      · exact match'.1
      · exact Nat.mul_pos match'.1 match'.1
  | Rail =>
    simp only [ParamsMatch, kind] at match'
    simp only [fabricOf, Fabric.candidateCount, one, two, and_self, ite_true]
    split <;> omega

/-- **What the validator checks of the fabric and of each sprayed flow**: the link tables join
    the switches in this shape, and both hosts of the flow are in the table of hosts. -/
structure Charted (plan : spray.SprayImage) : Prop where
  wired : ∃ ep, FabricWired plan.fabric ep
  slots : ∀ f ∈ plan.flows.val, f.routed = true →
    f.src_slot.val < plan.fabric.host_switch.val.length ∧ f.dst_slot.val < plan.fabric.host_switch.val.length

/-- The two hosts of a sprayed flow have a path. -/
theorem Charted.some_way {plan : spray.SprayImage} (drawn : Charted plan) {f : spray.SprayFlowState} (mem : f ∈ plan.flows.val)
    (routed : f.routed = true) {m : U32} (count : ways plan f = ok m) : 1 ≤ m.val := by
  obtain ⟨ep, wired⟩ := drawn.wired
  obtain ⟨srcIn, dstIn⟩ := drawn.slots f mem routed
  have srcVal : (UScalar.cast .Usize f.src_slot).val = f.src_slot.val := u32_to_usize_val _
  have dstVal : (UScalar.cast .Usize f.dst_slot).val = f.dst_slot.val := u32_to_usize_val _
  have srcIn' : (UScalar.cast .Usize f.src_slot).val < plan.fabric.host_switch.val.length := srcVal ▸ srcIn
  have dstIn' : (UScalar.cast .Usize f.dst_slot).val < plan.fabric.host_switch.val.length := dstVal ▸ dstIn
  obtain ⟨m', counted, value⟩ := candidate_count_refines plan.fabric.kind plan.fabric.param_a plan.fabric.param_b
    (plan.fabric.host_switch.val[(UScalar.cast .Usize f.src_slot).val]) (plan.fabric.host_switch.val[(UScalar.cast .Usize f.dst_slot).val])
    wired.params_match
  unfold ways at count
  rw [StoreProof.vindex _ _ srcIn', StoreProof.vindex _ _ dstIn', bind_ok, bind_ok, counted] at count
  rw [← same count, value]
  exact wired_ways wired.params_match (wired.host_leaves _ srcIn') (wired.host_leaves _ dstIn')

/-- Order the same pair of host slots for data or for its answer. -/
def fromSlot (f : spray.SprayFlowState) (data : Bool) : Usize :=
  UScalar.cast .Usize (if data then f.src_slot else f.dst_slot)

def toSlot (f : spray.SprayFlowState) (data : Bool) : Usize :=
  UScalar.cast .Usize (if data then f.dst_slot else f.src_slot)

theorem slots_for (f : spray.SprayFlowState) (data : Bool) :
    f.slots (¬ data) = ok (fromSlot f data, toSlot f data) := by
  rw [slots_refines]
  cases data <;> rfl

theorem slot_bounds {f : spray.SprayFlowState} {n : Nat} (data : Bool)
    (a : f.src_slot.val < n) (b : f.dst_slot.val < n) :
    (fromSlot f data).val < n ∧ (toSlot f data).val < n := by
  cases data <;> simp [fromSlot, toSlot, a, b]

/-- The choice `value` of a packet of the flow `f` names a path, and the engine decodes it. -/
def Decodable (plan : spray.SprayImage) (seed : U64) (f : spray.SprayFlowState) (value : U32) : Prop :=
  ∃ src dst rank,
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) plan.fabric.host_switch (UScalar.cast .Usize f.src_slot) = ok src ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) plan.fabric.host_switch (UScalar.cast .Usize f.dst_slot) = ok dst ∧
    spray.choice_to_rank plan.fabric.kind plan.fabric.param_a plan.fabric.param_b plan.config.mode seed f.flow_key src dst value =
      ok (some rank) ∧
    ∀ data, ∃ path, spray.decode_path_links plan.fabric (fromSlot f data) (toSlot f data) rank = ok (some path)

theorem Charted.leads {plan : spray.SprayImage} (drawn : Charted plan) {f : spray.SprayFlowState} (mem : f ∈ plan.flows.val)
    (routed : f.routed = true) (seed : U64) {value m : U32} (count : ways plan f = ok m)
    (low : plan.config.mode = .Random ∨ plan.config.mode = .Permute → value.val < m.val) : Decodable plan seed f value := by
  obtain ⟨ep, wired⟩ := drawn.wired
  obtain ⟨srcIn, dstIn⟩ := drawn.slots f mem routed
  have some' := drawn.some_way mem routed count
  have srcVal : (UScalar.cast .Usize f.src_slot).val = f.src_slot.val := u32_to_usize_val _
  have dstVal : (UScalar.cast .Usize f.dst_slot).val = f.dst_slot.val := u32_to_usize_val _
  have srcIn' : (UScalar.cast .Usize f.src_slot).val < plan.fabric.host_switch.val.length := srcVal ▸ srcIn
  have dstIn' : (UScalar.cast .Usize f.dst_slot).val < plan.fabric.host_switch.val.length := dstVal ▸ dstIn
  have one := StoreProof.vindex plan.fabric.host_switch _ srcIn'
  have two := StoreProof.vindex plan.fabric.host_switch _ dstIn'
  obtain ⟨m', counted, value'⟩ := candidate_count_refines plan.fabric.kind plan.fabric.param_a plan.fabric.param_b
    (plan.fabric.host_switch.val[(UScalar.cast .Usize f.src_slot).val]) (plan.fabric.host_switch.val[(UScalar.cast .Usize f.dst_slot).val])
    wired.params_match
  have : m' = m := by
    unfold ways at count
    rw [one, two, bind_ok, bind_ok, counted] at count
    exact same count
  subst this
  obtain ⟨r, ranked, spec⟩ := choice_to_rank_refines plan.fabric.kind plan.fabric.param_a plan.fabric.param_b plan.config.mode seed
    f.flow_key (plan.fabric.host_switch.val[(UScalar.cast .Usize f.src_slot).val])
    (plan.fabric.host_switch.val[(UScalar.cast .Usize f.dst_slot).val]) value wired.params_match
  have named : ∃ k, (fabricOf plan.fabric.kind plan.fabric.param_a.val plan.fabric.param_b.val).choiceToRank
      (modeToSpec plan.config.mode) seed.val f.flow_key.val (plan.fabric.host_switch.val[(UScalar.cast .Usize f.src_slot).val]).val
      (plan.fabric.host_switch.val[(UScalar.cast .Usize f.dst_slot).val]).val value.val = some k := by
    cases mode : plan.config.mode with
    | Random => exact ⟨_, ite_eq_left (value' ▸ low (.inl mode))⟩
    | Permute => exact ⟨_, ite_eq_left (value' ▸ low (.inr mode))⟩
    | Ecmp => exact ecmpRank_some (value' ▸ some') _ _ _
    | Feedback => exact ecmpRank_some (value' ▸ some') _ _ _
  obtain ⟨k, named⟩ := named
  rw [named] at spec
  obtain ⟨rank, rfl, eq⟩ := Option.map_eq_some_iff.mp spec
  have less := choiceToRank_lt_candidateCount named
  obtain ⟨res, decoded, links⟩ := decode_path_links_refines plan.fabric ep wired (UScalar.cast .Usize f.src_slot)
    (UScalar.cast .Usize f.dst_slot) rank srcIn' dstIn'
  obtain ⟨p, path⟩ := switchPath_some (eq ▸ less)
  rw [Fabric.routeLinks, path] at links
  obtain ⟨dp, rfl, _⟩ := Option.map_eq_some_iff.mp links
  refine ⟨_, _, rank, one, two, ranked, ?_⟩
  intro data
  cases data with
  | true => exact ⟨dp, decoded⟩
  | false =>
    obtain ⟨res, back, links⟩ := decode_path_links_refines plan.fabric ep wired _ _ rank dstIn' srcIn'
    rw [Fabric.routeLinks, switchPath_reverse, path] at links
    obtain ⟨ans, rfl, _⟩ := Option.map_eq_some_iff.mp links
    exact ⟨ans, back⟩

/-! ## The injection -/

/-- A flow of the sprayer's table is a flow of the image. -/
theorem aimed {plan : spray.SprayImage} {l : List spray.SprayFlowState} (same : l.map aim = plan.flows.val.map aim) (i : Nat) :
    (l[i]? = none → plan.flows.val[i]? = none) ∧
    ∀ f, l[i]? = some f → ∃ g, plan.flows.val[i]? = some g ∧ aim g = aim f := by
  have here := congrArg (·[i]?) same
  simp only [List.getElem?_map] at here
  constructor
  · intro none'
    rw [none'] at here
    exact Option.map_eq_none_iff.mp here.symm
  · intro f is
    rw [is] at here
    exact Option.map_eq_some_iff.mp here.symm

/-- **The engine decodes the path of a packet whose choice names one.** -/
theorem decoded_path {x : scalar.TransitionState} (choosing : Choosing x) {plan : spray.SprayImage} {runtime : scalar.SprayRuntime}
    (is : x.image.spray = some plan) (has : x.spray = some runtime) {d : image.PacketDescriptor} {g : spray.SprayFlowState}
    (data : needsChoice d.kind = true) (at' : plan.flows.val[(UScalar.cast .Usize d.flow).val]? = some g) (routed : g.routed = true)
    {value : U32} (chosen : choiceAt runtime d.id = some value) (leads : Decodable plan x.image.seed g value) :
    ∃ path, scalar.TransitionState.spray_decoded_path x d = ok (some path) := by
  obtain ⟨src, dst, rank, one, two, ranked, both⟩ := leads
  obtain ⟨path, links⟩ := both (forward d.kind)
  refine ⟨path, ?_⟩
  have data' := (needs_choice d.kind).trans (congrArg ok data)
  have inside := (List.getElem?_eq_some_iff.mp at').1
  have less : ¬UScalar.cast .Usize d.flow >= alloc.vec.Vec.len plan.flows := by
    simpa [UScalar.le_equiv] using inside
  have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice spray.SprayFlowState) plan.flows (UScalar.cast .Usize d.flow) = ok g := by
    rw [StoreProof.vindex _ _ inside, (List.getElem?_eq_some_iff.mp at').2]
  unfold scalar.TransitionState.spray_decoded_path
  simp only [data', bind_ok, ite_true, is, has, lift, less, ite_false, read, routed,
    StoreProof.store_get choiceInst choiceCopy choiceOf choice_reads _ (choosing.table runtime has)]
  unfold choiceAt at chosen
  cases entry : StoreProof.storeMap choiceOf runtime.packets d.id.val with
  | some e =>
    rw [entry] at chosen
    cases chosen
    simp only [one, two, ranked, links, data_kind, ← forward_kind, slots_for, bind_ok, uncurry_apply_pair]
  | none =>
    rw [entry] at chosen
    have past : scalar.departed_choice (alloc.vec.Vec.deref runtime.departed) d.id = ok (some value) := by
      rw [departed_read]; simpa [alloc.vec.Vec.deref] using chosen
    simp only [past, one, two, ranked, links, data_kind, ← forward_kind, slots_for, bind_ok, uncurry_apply_pair]

/-- A packet without a choice has no path. -/
theorem undrawn {x : scalar.TransitionState} (choosing : Choosing x) {d : image.PacketDescriptor} (none' : drawnFor x d.id = none)
    {path : spray.DecodedPath} : scalar.TransitionState.spray_decoded_path x d ≠ ok (some path) := by
  intro run
  unfold scalar.TransitionState.spray_decoded_path at run
  obtain ⟨b, _, run⟩ := bound run
  split at run
  swap
  · simp at run
  split at run
  · simp at run
  split at run
  · simp at run
  rename_i runtime has
  simp only [drawnFor, has, Option.bind_some, choiceAt] at none'
  obtain ⟨i, _, run⟩ := bound run
  dsimp only at run
  split at run
  · simp at run
  obtain ⟨flow, _, run⟩ := bound run
  split at run
  swap
  · simp at run
  rw [StoreProof.store_get choiceInst choiceCopy choiceOf choice_reads _ (choosing.table runtime has), bind_ok] at run
  cases entry : StoreProof.storeMap choiceOf runtime.packets d.id.val with
  | some e => rw [entry] at none'; cases none'
  | none =>
    rw [entry] at none' run
    have past : scalar.departed_choice (alloc.vec.Vec.deref runtime.departed) d.id = ok none := by
      rw [departed_read]; simpa [alloc.vec.Vec.deref] using none'
    simp [past] at run

/-- In the mode `Feedback` too, the flow goes to its next ordinal. -/
theorem feedback_counts {seed key now ordinal : U64} {count : U32} {pct : U8} {fb fb' : spray.SprayFeedbackState} {c c' : spray.SprayEpochCache}
    {value : U32} {next : U64} (run : spray.feedback_select seed key count pct now ordinal fb c = ok (some (value, next), fb', c')) :
    next.val = ordinal.val + 1 := by
  have step : ∀ {n : U64}, U64.checked_add ordinal 1#u64 = some n → n.val = ordinal.val + 1 := by
    intro n is
    by_cases fits : ordinal.val + (1#u64).val < SeededSpec.word
    · obtain ⟨m, eq, val⟩ := (SprayProof.checked_add_u64_spec ordinal 1#u64).1 fits
      cases is.symm.trans eq; simpa using val
    · cases is.symm.trans ((SprayProof.checked_add_u64_spec ordinal 1#u64).2 (by omega))
  unfold spray.feedback_select at run
  split at run
  · cases same run
  split at run
  · cases same run
  split at run
  · cases same run
  simp only [lift, bind_ok] at run
  split at run
  · cases same run
  split at run
  · cases same run
  rename_i n is
  obtain ⟨fb1, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨⟨⟨_, _⟩, _⟩, _, run⟩ := bound run
  simp only [uncurry] at run
  obtain ⟨_, _, run⟩ := bound run
  split at run
  · split at run
    · cases same run
    · obtain ⟨_, _, run⟩ := bound run
      cases same run; exact step is
  · obtain ⟨found, _, run⟩ := bound run
    cases found with
    | none => cases same run
    | some p =>
      dsimp only at run
      obtain ⟨_, _, run⟩ := bound run
      split at run
      · cases same run
      · cases same run; exact step is

/-- **The specification draws `value` for the next packet of the flow `f`**, and `next` is the ordinal after it. In the mode `Feedback` the
    choice also depends on the penalties of the flow, so only the ordinal is said of it. -/
def Picks (plan : spray.SprayImage) (seed : U64) (f : spray.SprayFlowState) (value : U32) (next : U64) : Prop :=
  ∃ m, ways plan f = ok m ∧ match plan.config.mode with
    | .Random => selectRandom seed.val f.flow_key.val m.val f.send_ordinal.val = some (value.val, next.val)
    | .Permute => selectPermute seed.val f.flow_key.val m.val f.send_ordinal.val = some (value.val, next.val)
    | .Ecmp => selectEcmp seed.val f.flow_key.val plan.config.entropy_count.val f.send_ordinal.val = some (value.val, next.val)
    | .Feedback => next.val = f.send_ordinal.val + 1

/-- What the injection of `payload` leaves. -/
structure Injected (x y : scalar.TransitionState) (flow : event.FlowId) (payload : event.PayloadId) : Prop where
  rest : ∃ choices, y = { x with spray := choices }
  choosing : Choosing y
  /-- A packet with a path keeps it. -/
  stays : ∀ (d : image.PacketDescriptor) (path : spray.DecodedPath), scalar.TransitionState.spray_decoded_path x d = ok (some path) →
    scalar.TransitionState.spray_decoded_path y d = ok (some path)
  still : y.spray.isSome = x.spray.isSome
  /-- No other packet gets a choice. -/
  noted : ∀ p, drawnFor y p ≠ none → drawnFor x p ≠ none ∨ p = payload
  /-- **The packet has a path**, if its flow is sprayed. -/
  path : x.spray.isSome = true → ∀ d : image.PacketDescriptor, d.id = payload → d.flow = flow → sprays x.image d = true →
    ∃ path, scalar.TransitionState.spray_decoded_path y d = ok (some path)
  /-- **The choice of the packet is the one of the specification**, and the flow goes to its next ordinal. -/
  drew : ∀ plan f, x.image.spray = some plan → entryNow x flow = some f → f.routed = true → ∃ value next f',
    Picks plan x.image.seed f value next ∧ drawnFor y payload = some value ∧ entryNow y flow = some f' ∧
      f'.send_ordinal = next ∧ aim f' = aim f
  /-- No other flow draws. -/
  others : ∀ other : event.FlowId, UScalar.cast .Usize other ≠ UScalar.cast .Usize flow → entryNow y other = entryNow x other
  /-- Each other packet keeps its choice, or it has none. -/
  keeps : ∀ p, p ≠ payload → drawnFor y p = drawnFor x p
  /-- For a flow that is not sprayed the call does nothing. -/
  idle : (∀ f, entryNow x flow = some f → f.routed ≠ true) → entryNow y flow = entryNow x flow ∧ drawnFor y payload = drawnFor x payload

/-- **The shipped injection**, for a packet that has no choice yet. -/
theorem injected {x y : scalar.TransitionState} {flow : event.FlowId} {payload : event.PayloadId} {now : U64}
    (choosing : Choosing x) (drawn : ∀ plan, x.image.spray = some plan → Charted plan) (fresh : drawnFor x payload = none)
    (run : scalar.TransitionState.spray_commit_injection x flow payload now = ok (.Ok (), y)) : Injected x y flow payload := by
  have steered := choosing.steered
  have made : (∃ choices, y = { x with spray := choices }) → y.spray.isSome = x.spray.isSome → Choosing y →
      (∀ p, p ≠ payload → drawnFor y p = drawnFor x p) →
      (x.spray.isSome = true → ∀ d : image.PacketDescriptor, d.id = payload → d.flow = flow → sprays x.image d = true →
        ∃ path, scalar.TransitionState.spray_decoded_path y d = ok (some path)) →
      (∀ plan f, x.image.spray = some plan → entryNow x flow = some f → f.routed = true → ∃ value next f',
        Picks plan x.image.seed f value next ∧ drawnFor y payload = some value ∧ entryNow y flow = some f' ∧
          f'.send_ordinal = next ∧ aim f' = aim f) →
      (∀ other : event.FlowId, UScalar.cast .Usize other ≠ UScalar.cast .Usize flow → entryNow y other = entryNow x other) →
      ((∀ f, entryNow x flow = some f → f.routed ≠ true) → entryNow y flow = entryNow x flow ∧ drawnFor y payload = drawnFor x payload) → Injected x y flow payload := by
    rintro ⟨sp, rfl⟩ still after others path drew alone unsprayed
    refine ⟨⟨_, rfl⟩, after, fun d p has => ?_, still, fun p drawn => ?_, path, drew, alone, others, unsprayed⟩
    · have other : d.id ≠ payload := fun eq => undrawn choosing (eq ▸ fresh) has
      refine (path_congr (x := x) (y := { x with spray := sp }) rfl choosing after ?_).trans has
      have same' := others d.id other
      cases one : x.spray with
      | none =>
        cases sp with
        | none => rfl
        | some _ => rw [one] at still; cases still
      | some _ =>
        cases sp with
        | none => rw [one] at still; cases still
        | some _ => simpa [drawnFor, one] using same'
    · by_cases eq : p = payload
      · exact .inr eq
      · exact .inl (others p eq ▸ drawn)
  have idle : (x.spray.isSome = true → ∀ d : image.PacketDescriptor, d.flow = flow → sprays x.image d = false) →
      (∀ plan f, x.image.spray = some plan → entryNow x flow = some f → False) → y = x → Injected x y flow payload := by
    rintro off gone rfl
    exact made ⟨_, rfl⟩ rfl choosing (fun _ _ => rfl) (fun on d _ same is => by rw [off on d same] at is; cases is)
      (fun plan f is has => (gone plan f is has).elim) (fun _ _ => rfl) fun _ => ⟨rfl, rfl⟩
  unfold scalar.TransitionState.spray_commit_injection at run
  cases is : x.image.spray with
  | none =>
    simp only [is] at run
    exact idle (fun _ d _ => by simp [sprays, is]) (fun plan f some' => by simp [is] at some') (by cases same run; rfl)
  | some plan =>
  cases has : x.spray with
  | none =>
    simp only [is, has] at run
    exact idle (fun on => by rw [has] at on; cases on) (fun plan f _ some' => by simp [entryNow, has] at some') (by cases same run; rfl)
  | some runtime =>
  have none' : choiceAt runtime payload = none := by simpa [drawnFor, has] using fresh
  have empty : StoreProof.storeMap choiceOf runtime.packets payload.val = none := by
    unfold choiceAt at none'
    cases entry : StoreProof.storeMap choiceOf runtime.packets payload.val with
    | none => rfl
    | some _ => rw [entry] at none'; cases none'
  simp only [is, has, StoreProof.store_get choiceInst choiceCopy choiceOf choice_reads _ (choosing.table runtime has), empty, bind_ok] at run
  rw [show core.option.Option.is_some (none : Option scalar.SprayPacketEntry) = false from rfl, ite_eq_right (by simp)] at run
  obtain ⟨⟨o, back⟩, lent, run⟩ := bound run
  obtain ⟨flows, caches, dense, size, aims, cached⟩ := steered plan runtime is has
  rw [dense] at lent
  obtain ⟨rfl, missing, back'⟩ | ⟨f, c, rfl, atF, atC, put⟩ := flow_borrowed size lent
  · -- The image has no such flow.
    simp only [uncurry] at run
    cases same run
    refine made ⟨_, rfl⟩ (by simp [has]) ⟨fun _ eq => by cases eq; exact choosing.table runtime has,
      Steered.kept (x := x) rfl (by change some (back none) = Option.map _ x.spray; rw [has, back', ← dense]; rfl) steered⟩
      (fun p _ => by simp only [drawnFor, has, Option.bind_some]; rfl) (fun _ d _ onFlow sprayed => ?_)
      (fun _ f _ here => by simp only [entryNow, has, Option.bind_some, dense, missing] at here; cases here) (fun other _ => by simp only [entryNow, has, Option.bind_some, back', dense])
      fun _ => ⟨by simp only [entryNow, has, Option.bind_some, back', dense], by simp only [drawnFor, has, Option.bind_some]; rfl⟩
    subst onFlow
    have gone := (aimed aims _).1 missing
    simp only [sprays, is, Option.any_some, gone, Option.any_none, Bool.and_false, Bool.false_eq_true] at sprayed
  obtain ⟨g, atG, aimG⟩ := (aimed aims _).2 f atF
  obtain ⟨routed', key, src, dst⟩ : g.routed = f.routed ∧ g.flow_key = f.flow_key ∧ g.src_slot = f.src_slot ∧ g.dst_slot = f.dst_slot := by
    simpa [aim] using aimG
  have here : entryNow x flow = some f := by simp only [entryNow, has, Option.bind_some, dense, atF]
  have inF := (List.getElem?_eq_some_iff.mp atF).1
  have table : ∀ {f' c' ps}, entryNow { x with spray := some { runtime with flows := back (some (f', c')), packets := ps } } flow = some f' ∧
      ∀ other : event.FlowId, UScalar.cast .Usize other ≠ UScalar.cast .Usize flow →
        entryNow { x with spray := some { runtime with flows := back (some (f', c')), packets := ps } } other = entryNow x other := by
    intro f' c' ps
    obtain ⟨flows', caches', eq, set, _⟩ := put f' c'
    refine ⟨by simp only [entryNow, Option.bind_some, eq, set, List.getElem?_set_self inF], fun other ne => ?_⟩
    have ne : (UScalar.cast .Usize flow).val ≠ (UScalar.cast .Usize other).val := fun eq => ne (UScalar.eq_of_val_eq eq.symm)
    simp only [entryNow, has, Option.bind_some, eq, dense, set, List.getElem?_set_ne ne]
  -- The table of flows and choices after the call.
  have finish : ∀ {f' : spray.SprayFlowState} {c' : spray.SprayEpochCache} {value m : U32} {o' ps},
      f.routed = true → ways plan f = ok m → aim f' = aim f →
      (∀ n, Permutes plan f n → CacheValid x.image.seed.val f.flow_key.val n.val c') → Picks plan x.image.seed f value f'.send_ordinal →
      (plan.config.mode = .Random ∨ plan.config.mode = .Permute → value.val < m.val) →
      packet_store.PacketStore.insert choiceInst choiceCopy runtime.packets ⟨payload, value⟩ = ok (o', ps) →
      y = { x with spray := some { runtime with flows := back (some (f', c')), packets := ps } } → Injected x y flow payload := by
    intro f' c' value m o' ps routed count aim' valid picks low insert eq
    obtain ⟨t, step, inv, view, _⟩ := StoreProof.store_insert choiceInst choiceCopy choiceOf choice_reads runtime.packets
      (choosing.table runtime has) ⟨payload, value⟩
      (StoreProof.store_insert_room choiceInst choiceCopy choiceOf choice_reads runtime.packets (choosing.table runtime has)
        ⟨payload, value⟩ insert)
    obtain ⟨-, rfl⟩ := Prod.mk.inj (same (insert.symm.trans step))
    subst eq
    have after : Choosing { x with spray := some { runtime with flows := back (some (f', c')), packets := ps } } :=
      ⟨fun _ eq => by cases eq; exact inv, steered.wrote is has dense rfl rfl (put f' c') atF atC aim' valid⟩
    refine made ⟨_, rfl⟩ (by simp [has]) after (fun p other => ?_) (fun _ d id onFlow sprayed => ?_)
      (fun plan' g' is' here' _ => ?_) table.2 fun off => absurd routed (off f here)
    · simp only [drawnFor, has, Option.bind_some, choiceAt]
      have ne : p.val ≠ payload.val := fun eq => other (UScalar.eq_of_val_eq eq)
      rw [view]
      simp [StoreSpec.Map.put, choiceOf, ne]
    · have data : needsChoice d.kind = true := by
        simp only [sprays, Bool.and_eq_true] at sprayed; exact sprayed.1
      have count' : ways plan g = ok m := by
        have : ways plan g = ways plan f := by unfold ways; rw [src, dst]
        rw [this, count]
      refine decoded_path after (g := g) (value := value) is rfl data (onFlow ▸ atG) (routed'.trans routed) ?_
        ((drawn plan is).leads (List.mem_of_getElem? atG) (routed'.trans routed) _ count' low)
      unfold choiceAt
      rw [view, id]
      simp [StoreSpec.Map.put, choiceOf]
    · obtain rfl := Option.some.inj (is.symm.trans is')
      obtain rfl := Option.some.inj (here.symm.trans here')
      refine ⟨value, _, f', picks, ?_, table.1, rfl, aim'⟩
      simp only [drawnFor, Option.bind_some, choiceAt]
      rw [view]
      simp [StoreSpec.Map.put, choiceOf]
  dsimp only [uncurry] at run
  split at run
  case isFalse off =>
    -- This flow is not sprayed.
    cases same run
    refine made ⟨_, rfl⟩ (by simp [has]) ⟨fun _ eq => by cases eq; exact choosing.table runtime has,
      steered.wrote is has dense rfl rfl (put f c) atF atC rfl (fun m count => cached _ f c m atF atC count)⟩
      (fun p _ => by simp only [drawnFor, has, Option.bind_some]; rfl) (fun _ d _ onFlow sprayed => ?_)
      (fun _ g' _ here' on => by obtain rfl := Option.some.inj (here.symm.trans here'); exact absurd on off) table.2
      fun _ => ⟨table.1.trans here.symm, by simp only [drawnFor, has, Option.bind_some]; rfl⟩
    subst onFlow
    simp only [sprays, is, Option.any_some, atG, routed', off, Bool.and_false, Bool.false_eq_true] at sprayed
  rename_i routed
  simp only [lift, bind_ok] at run
  obtain ⟨sw1, one, run⟩ := bound run
  obtain ⟨sw2, two, run⟩ := bound run
  obtain ⟨m, counted, run⟩ := bound run
  have count : ways plan f = ok m := by unfold ways; rw [one, two, bind_ok, bind_ok, counted]
  have some' : 1 ≤ m.val :=
    (drawn plan is).some_way (List.mem_of_getElem? atG) (routed'.trans routed)
      (by have : ways plan g = ways plan f := by unfold ways; rw [src, dst]
          rw [this, count])
  cases mode : plan.config.mode with
  | Random =>
    simp only [mode] at run
    obtain ⟨o2, drew, run⟩ := bound run
    obtain ⟨r, picked, spec⟩ := select_random_refines x.image.seed f.flow_key m f.send_ordinal
    obtain rfl := same (picked.symm.trans drew)
    cases r with
    | none => simp [core.option.Option.ok_or] at run
    | some p =>
    obtain ⟨value, next'⟩ := p
    dsimp only [uncurry, core.option.Option.ok_or] at run
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨⟨o', ps⟩, insert, run⟩ := bound run
    refine finish (f' := { f with send_ordinal := next' }) (c' := c) routed count rfl (fun n on => cached _ f c n atF atC on)
      ⟨m, count, by rw [mode]; exact spec.symm⟩ (fun _ => ?_) insert (by cases same run; rfl)
    unfold selectRandom at spec
    split at spec
    · cases spec
    · obtain ⟨low, -⟩ := Prod.mk.inj (Option.some.inj spec)
      dsimp only at low
      rw [low]
      split
      · omega
      · exact Nat.mod_lt _ (by omega)
  | Permute =>
    simp only [mode] at run
    obtain ⟨⟨o2, c'⟩, drew, run⟩ := bound run
    obtain ⟨r, c2, picked, spec, valid⟩ := select_permute_refines x.image.seed f.flow_key m f.send_ordinal c (cached _ f c m atF atC (.inl ⟨mode, count⟩))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (same (picked.symm.trans drew))
    cases r with
    | none => simp [core.option.Option.ok_or] at run
    | some p =>
    obtain ⟨value, next'⟩ := p
    dsimp only [uncurry, core.option.Option.ok_or] at run
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨⟨o', ps⟩, insert, run⟩ := bound run
    refine finish (f' := { f with send_ordinal := next' }) (c' := c2) routed count rfl
      (fun n on => by
        rcases on with ⟨_, other⟩ | ⟨other, _⟩
        · rw [← same (count.symm.trans other)]; exact valid
        · rw [mode] at other; cases other)
      ⟨m, count, by rw [mode]; exact spec.symm⟩ (fun _ => ?_) insert
      (by cases same run; rfl)
    unfold selectPermute at spec
    split at spec
    · cases spec
    · obtain ⟨low, -⟩ := Prod.mk.inj (Option.some.inj spec)
      dsimp only at low
      rw [low]
      exact permute_lt some'
  | Ecmp =>
    simp only [mode] at run
    obtain ⟨⟨o2, c'⟩, drew, run⟩ := bound run
    obtain ⟨r, c2, picked, spec, valid⟩ := select_ecmp_refines x.image.seed f.flow_key plan.config.entropy_count f.send_ordinal c
      (cached _ f c _ atF atC (.inr ⟨mode, rfl⟩))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (same (picked.symm.trans drew))
    cases r with
    | none => simp [core.option.Option.ok_or] at run
    | some p =>
    obtain ⟨value, next'⟩ := p
    dsimp only [uncurry, core.option.Option.ok_or] at run
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨⟨o', ps⟩, insert, run⟩ := bound run
    exact finish (f' := { f with send_ordinal := next' }) (c' := c2) routed count rfl
      (fun n on => by
        rcases on with ⟨other, _⟩ | ⟨_, rfl⟩
        · rw [mode] at other; cases other
        · exact valid)
      ⟨m, count, by rw [mode]; exact spec.symm⟩ (fun p => by rw [mode] at p; rcases p with p | p <;> cases p) insert (by cases same run; rfl)
  | Feedback =>
    simp only [mode] at run
    cases fb : f.feedback with
    | none => simp [fb] at run
    | some state =>
    simp only [fb] at run
    obtain ⟨⟨o2, fb', c'⟩, drew, run⟩ := bound run
    cases o2 with
    | none => simp [core.option.Option.ok_or] at run
    | some p =>
    obtain ⟨value, next'⟩ := p
    dsimp only [uncurry, core.option.Option.ok_or] at run
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨⟨o', ps⟩, insert, run⟩ := bound run
    exact finish (f' := { f with send_ordinal := next', feedback := some fb' }) (c' := c') routed count rfl
      (fun n on => by rcases on with ⟨other, _⟩ | ⟨other, _⟩ <;> (rw [mode] at other; cases other))
      ⟨m, count, by rw [mode]; exact feedback_counts drew⟩
      (fun p => by rw [mode] at p; rcases p with p | p <;> cases p) insert (by cases same run; rfl)

/-- The injection drops no choice. -/
theorem injection_drops {x y : scalar.TransitionState} {flow : event.FlowId} {payload : event.PayloadId} {now : U64}
    {r : core.result.Result Unit scalar.ExecutionError}
    (run : scalar.TransitionState.spray_commit_injection x flow payload now = ok (r, y)) {p : U64} (was : Dropped y p) : Dropped x p := by
  have all : Sizes.Holds (scalar.TransitionState.spray_commit_injection x flow payload now)
      fun res => ∀ rt, res.2.spray = some rt → ∃ rt', x.spray = some rt' ∧ rt.departed = rt'.departed := by
    unfold scalar.TransitionState.spray_commit_injection
    repeat' first
      | exact fun rt is => ⟨rt, is, rfl⟩
      | (rintro _ ⟨⟩; refine ⟨?_, ?_, ?_⟩; rotate_left; assumption; rfl)
      | (dsimp only; unwind)
  obtain ⟨rt, is, was⟩ := was
  obtain ⟨rt', is', eq⟩ := all _ run rt is
  exact ⟨rt', is', eq ▸ was⟩

/-! ## A call that injects one packet -/

/-- **What it leaves**: the packet has a path, and no other packet gets one or loses one. -/
structure Drawn (SPRAY : Bool) (x y : scalar.TransitionState) (d : image.PacketDescriptor) : Prop where
  adds : AddsPaths x y
  other : ∀ e : image.PacketDescriptor, e.id.val ≠ d.id.val →
    scalar.TransitionState.spray_decoded_path y e = scalar.TransitionState.spray_decoded_path x e
  /-- Each path stays, also that of a packet that is not stored. -/
  stays : ∀ (e : image.PacketDescriptor) (path : spray.DecodedPath), scalar.TransitionState.spray_decoded_path x e = ok (some path) →
    scalar.TransitionState.spray_decoded_path y e = ok (some path)
  noted : ∀ p, Noted y p → Noted x p ∨ p = d.id.val
  path : (SPRAY && sprays x.image d) = true → ∃ path, decodes SPRAY y d = ok (some path)
  drops : ∀ p, Dropped y p → Dropped x p

theorem Draws.drawn {SPRAY : Bool} {x y : scalar.TransitionState} {d : image.PacketDescriptor} (draws : Draws SPRAY x y d)
    (choosing : Choosing x) (on : SPRAY = true → x.spray.isSome = true)
    (charted : SPRAY = true → ∀ plan, x.image.spray = some plan → Charted plan) (fresh : ¬Noted x d.id.val) :
    Drawn SPRAY x y d := by
  obtain ⟨net, draws⟩ := draws
  cases SPRAY with
  | false =>
    have same' : y.spray = x.spray := draws
    exact ⟨.of net same', fun e _ => path_congr net choosing (choosing.of net same') (by rw [same']), fun e _ has => (path_congr net choosing (choosing.of net same') (by rw [same'])).trans has, fun _ now => .inl (noted_same (.of net same') choosing now), fun is => (by cases is),
      fun _ ⟨rt, is, was⟩ => ⟨rt, same' ▸ is, was⟩⟩
  | true =>
  obtain ⟨w, z, now, netW, sprayW, run, sprayY⟩ := draws
  have before : Choosing w := choosing.of netW sprayW
  have I := injected before (fun plan is => charted rfl plan (netW ▸ is))
    (by
      by_contra drawn
      exact fresh ⟨d.id, rfl, by simpa only [drawnFor, sprayW] using drawn⟩) run
  have netZ : z.image = w.image := by obtain ⟨_, rfl⟩ := I.rest; rfl
  have after : Choosing y := I.choosing.of (net.trans (netW.symm.trans netZ.symm)) sprayY
  have readW : ∀ d, scalar.TransitionState.spray_decoded_path w d = scalar.TransitionState.spray_decoded_path x d :=
    fun d => path_congr netW choosing before (by rw [sprayW])
  have readY : ∀ d, scalar.TransitionState.spray_decoded_path y d = scalar.TransitionState.spray_decoded_path z d :=
    fun d => path_congr (net.trans (netW.symm.trans netZ.symm)) I.choosing after (by rw [sprayY])
  have stays := fun e path has => (readY e).trans (I.stays e path ((readW e).trans has))
  have drops : ∀ p, Dropped y p → Dropped x p := fun p ⟨rt, is, was⟩ => by
    obtain ⟨rt', is', was'⟩ := injection_drops run ⟨rt, sprayY ▸ is, was⟩
    exact ⟨rt', sprayW ▸ is', was'⟩
  refine ⟨⟨fun _ => after, fun _ e path _ _ has => stays e path has,
    by rw [sprayY, I.still, sprayW], fun _ p now => .inl (drops p now)⟩, ?_, stays, ?_, fun is => ?_, drops⟩
  · intro e apart
    refine (readY e).trans (Eq.trans (path_congr netZ before I.choosing ?_) (readW e))
    have same' := I.keeps e.id (fun eq => apart (congrArg UScalar.val eq))
    have both := I.still
    cases left : z.spray <;> cases right : w.spray <;>
      simp only [drawnFor, left, right, Option.isSome_some, Option.isSome_none, Option.bind_none, Option.bind_some] at same' both <;>
      first | rfl | exact congrArg some same' | cases both
  · rintro _ ⟨id, rfl, drawn⟩
    refine (I.noted id (by simpa only [drawnFor, sprayY] using drawn)).imp (fun old => ⟨id, rfl, ?_⟩) (congrArg UScalar.val)
    simpa only [drawnFor, sprayW] using old
  · obtain ⟨path, has⟩ := I.path (by rw [sprayW]; exact on rfl) d rfl rfl (by rw [netW]; simpa using is)
    exact ⟨path, (readY d).trans has⟩

/-- **What the run says of the sprayer** before a call that may inject. -/
structure Steers (SPRAY : Bool) (x : scalar.TransitionState) : Prop where
  choosing : Choosing x
  on : SPRAY = true → x.spray.isSome = true
  charted : SPRAY = true → ∀ plan, x.image.spray = some plan → Charted plan

theorem Steers.drawn {SPRAY : Bool} {x y : scalar.TransitionState} {d : image.PacketDescriptor} (steers : Steers SPRAY x)
    (draws : Draws SPRAY x y d) (fresh : ¬Noted x d.id.val) : Drawn SPRAY x y d :=
  draws.drawn steers.choosing steers.on steers.charted fresh

/-- The injection writes only the sprayer. -/
theorem injection_rest {x y : scalar.TransitionState} {flow : event.FlowId} {payload : event.PayloadId} {now : U64}
    {r : core.result.Result Unit scalar.ExecutionError}
    (run : scalar.TransitionState.spray_commit_injection x flow payload now = ok (r, y)) : ∃ choices, y = { x with spray := choices } := by
  have all : Sizes.Holds (scalar.TransitionState.spray_commit_injection x flow payload now)
      fun res => ∃ choices, res.2 = { x with spray := choices } := by
    unfold scalar.TransitionState.spray_commit_injection
    repeat' first | exact ⟨_, rfl⟩ | (dsimp only; unwind)
  exact all _ run

/-! ## A call that injects several packets -/

/-- Every new packet of a routed flow has a path when it enters a queue.
    The source chooses for data and the receiver copies the choice for a reply. -/
def HasPath (SPRAY : Bool) (x y : scalar.TransitionState) (d : image.PacketDescriptor) : Prop :=
  (SPRAY && sprays x.image d) = true → ∃ path, decodes SPRAY y d = ok (some path)

open SwitchArm in
theorem HasPath.chosen {SPRAY : Bool} {x y : scalar.TransitionState} {e : StoreSpec.Entry image.PacketDescriptor} {p : Nat}
    (path : HasPath SPRAY x y e.descriptor) (net : y.image = x.image) (now : packets y p = some e) :
    chosenPath SPRAY y p ≠ none := by
  unfold chosenPath
  rw [now, Option.bind_some]
  cases plain : SPRAY && sprays y.image e.descriptor with
  | false => simp [decoded_plain plain]
  | true =>
    obtain ⟨_, has⟩ := path (net ▸ plain)
    simp [has]

/-- **What a call leaves of the paths** if the packets `ps` are new: each of them has a path, and no other packet
    gets one or loses one. The packets of `rs` are answers. An answer has the path of the packet that it answers. -/
structure DrawnAll (SPRAY : Bool) (x y : scalar.TransitionState) (ps : List image.PacketDescriptor)
    (rs : List image.PacketDescriptor := []) : Prop where
  adds : AddsPaths x y
  noted : ∀ p, Noted y p → Noted x p ∨ p ∈ ps.map (·.id.val)
  path : ∀ d ∈ ps, HasPath SPRAY x y d
  /-- First come the answers, and then the call injects the other packets, in this order. -/
  made : ∃ qs w, ps = rs ++ qs ∧ Undrawing x w ∧ Choosing w ∧ (∀ p, drawnFor w p ≠ none → drawnFor x p ≠ none ∨ ∃ r ∈ rs, p = r.id) ∧
    (∀ d ∈ qs, ¬Noted w d.id.val) ∧ DrawsAll w y (drawing SPRAY qs)

theorem unnoted {x : scalar.TransitionState} {p : U64} (bare : ¬Noted x p.val) : drawnFor x p = none := by
  by_contra held; exact bare ⟨p, rfl, held⟩

/-- The packets that the call injects are data, and the answers are not. -/
theorem DrawnAll.drives {SPRAY : Bool} {x y : scalar.TransitionState} {ps rs : List image.PacketDescriptor} (drawn : DrawnAll SPRAY x y ps rs)
    (distinct : (ps.map (·.id.val)).Nodup) (data : ∀ p ∈ ps, p ∈ rs ∨ HostArm.kindOf p.kind = .data)
    (replies : ∀ r ∈ rs, HostArm.kindOf r.kind = .feedback) : SwitchArm.Drives SPRAY x y ps := fun _ => by
  obtain ⟨qs, w, rfl, one, two, three, bare, draws⟩ := drawn.made
  rw [List.map_append, List.nodup_append] at distinct
  exact ⟨rs, qs, w, rfl, replies, fun q is => (data q (List.mem_append_right _ is)).resolve_left fun is' =>
    distinct.2.2 _ (List.mem_map_of_mem is') _ (List.mem_map_of_mem is) rfl, one, two, three,
    fun d is => unnoted (bare d is), distinct.2.1, draws.each⟩

/-- A call that injects nothing. Only the answers may get a path. -/
theorem DrawnAll.kept {SPRAY : Bool} {x y : scalar.TransitionState} {answers : U64 → Prop} {rs : List image.PacketDescriptor}
    (keeps : KeepsPaths x y answers) (choosing : Choosing x) (who : ∀ id, answers id → ∃ r ∈ rs, id = r.id)
    (paths : ∀ r ∈ rs, HasPath SPRAY x y r) : DrawnAll SPRAY x y rs rs :=
  ⟨keeps.adds, fun _ now => (noted_kept keeps choosing now).imp_right fun ⟨id, eq, is⟩ => by
    obtain ⟨r, inside, rfl⟩ := who id is
    exact List.mem_map.mpr ⟨r, inside, eq⟩, paths,
    [], y, (List.append_nil _).symm, keeps.counts choosing, keeps.choosing choosing, fun p now => (keeps.noted choosing p now).imp_right (who p),
    nofun, by rw [drawing_nil]; exact ⟨rfl, rfl⟩⟩

/-- **The packets of `ps` are new**, and no choice is there for them yet. -/
private theorem DrawsAll.leaves {SPRAY : Bool} {ps : List image.PacketDescriptor} (distinct : (ps.map (·.id.val)).Nodup)
    {y : scalar.TransitionState} : ∀ {x : scalar.TransitionState}, Steers SPRAY x → DrawsAll x y (drawing SPRAY ps) → (∀ d ∈ ps, ¬Noted x d.id.val) →
      Choosing y ∧ y.spray.isSome = x.spray.isSome ∧
      (∀ (e : image.PacketDescriptor) (path : spray.DecodedPath), scalar.TransitionState.spray_decoded_path x e = ok (some path) →
        scalar.TransitionState.spray_decoded_path y e = ok (some path)) ∧
      (∀ p, Noted y p → Noted x p ∨ p ∈ ps.map (·.id.val)) ∧ (∀ p, Dropped y p → Dropped x p) ∧
      ∀ d ∈ ps, (SPRAY && sprays x.image d) = true → ∃ path, decodes SPRAY y d = ok (some path) := by
  have same' : ∀ {x : scalar.TransitionState}, Choosing x → y.image = x.image → y.spray = x.spray →
      Choosing y ∧ y.spray.isSome = x.spray.isSome ∧
      (∀ (e : image.PacketDescriptor) (path : spray.DecodedPath), scalar.TransitionState.spray_decoded_path x e = ok (some path) →
        scalar.TransitionState.spray_decoded_path y e = ok (some path)) ∧ (∀ p, Noted y p → Noted x p) ∧ ∀ p, Dropped y p → Dropped x p := fun choosing net same' =>
    have after := choosing.of net same'
    ⟨after, by rw [same'], fun e _ has => (path_congr net choosing after (by rw [same'])).trans has, fun _ => noted_same (.of net same') choosing,
      fun _ ⟨rt, is, was⟩ => ⟨rt, same' ▸ is, was⟩⟩
  cases SPRAY with
  | false =>
    rintro x steers ⟨net, spray⟩ _
    obtain ⟨one, two, three, four, five⟩ := same' steers.choosing net spray
    exact ⟨one, two, three, fun p now => .inl (four p now), five, fun _ _ is => by cases is⟩
  | true =>
  induction ps with
  | nil =>
    rintro x steers ⟨net, spray⟩ _
    obtain ⟨one, two, three, four, five⟩ := same' steers.choosing net spray
    exact ⟨one, two, three, fun p now => .inl (four p now), five, fun _ mem => absurd mem List.not_mem_nil⟩
  | cons d ps more =>
    rintro x steers ⟨z, draws, rest⟩ fresh
    simp only [List.map_cons, List.nodup_cons] at distinct
    have D := steers.drawn draws (fresh d List.mem_cons_self)
    have steers' : Steers true z := ⟨D.adds.choosing steers.choosing, fun on => D.adds.sprays.trans (steers.on on),
      fun on plan is => steers.charted on plan (draws.1 ▸ is)⟩
    obtain ⟨choosing, sprayed, stays, noted, drops, path⟩ := more distinct.2 steers' rest fun e mem now => (D.noted _ now).elim
      (fresh e (List.mem_cons_of_mem _ mem)) fun eq => distinct.1 (eq ▸ List.mem_map_of_mem mem)
    refine ⟨choosing, sprayed.trans D.adds.sprays, fun e path has => stays e path (D.stays e path has), fun p now => ?_,
      fun p now => D.drops p (drops p now), fun e mem is => ?_⟩
    · rcases noted p now with now | isNew
      · exact (D.noted p now).imp_right fun (eq : p = d.id.val) => by rw [eq]; exact List.mem_cons_self
      · exact .inr (List.mem_cons_of_mem _ isNew)
    · rcases List.mem_cons.mp mem with rfl | mem
      · obtain ⟨p, has⟩ := D.path is; exact ⟨p, stays e p has⟩
      · exact path e mem (by rw [draws.1]; exact is)

/-- **Two parts of a call.** The first queues `ps`, and the second injects `qs`. No packet leaves the store and comes back. -/
theorem DrawnAll.more {SPRAY : Bool} {ps qs rs : List image.PacketDescriptor} {x w y : scalar.TransitionState} (one : DrawnAll SPRAY x w ps rs)
    (steers : Steers SPRAY x) (net : w.image = x.image) (I : DrawsAll w y (drawing SPRAY qs))
    (between : ∀ p, StoreProof.storeMap StoreProof.payloadOf y.packets p ≠ none → StoreProof.storeMap StoreProof.payloadOf x.packets p ≠ none → StoreProof.storeMap StoreProof.payloadOf w.packets p ≠ none)
    (fresh : ∀ d ∈ qs, ¬Noted x d.id.val) (distinct : ((ps ++ qs).map (·.id.val)).Nodup) : DrawnAll SPRAY x y (ps ++ qs) rs := by
  rw [List.map_append, List.nodup_append] at distinct
  obtain ⟨_, distinct, apart⟩ := distinct
  have steers' : Steers SPRAY w := ⟨one.adds.choosing steers.choosing, fun on => one.adds.sprays.trans (steers.on on),
    fun on plan is => steers.charted on plan (net ▸ is)⟩
  obtain ⟨choosing, sprayed, stays, noted, drops, path⟩ := I.leaves distinct steers' fun d mem now => (one.noted _ now).elim (fresh d mem)
    fun was => apart _ was _ (List.mem_map_of_mem mem) rfl
  refine ⟨⟨fun _ => choosing, fun before d path now was has => stays d path (one.adds.stays before d path (between _ now was) was has),
    sprayed.trans one.adds.sprays, fun before p now => (one.adds.drops before p (drops p now)).imp_right fun ⟨drawn, gone⟩ =>
      ⟨drawn, fun here => by_contra fun was => was (gone (between _ here was))⟩⟩, fun p now => ?_, fun d mem => ?_, ?_⟩
  · rw [List.map_append]
    rcases noted p now with now | isNew
    · exact (one.noted p now).imp_right (List.mem_append_left _)
    · exact .inr (List.mem_append_right _ isNew)
  · rcases List.mem_append.mp mem with mem | mem
    · intro is
      obtain ⟨way, has⟩ := one.path d mem is
      refine ⟨way, ?_⟩
      cases SPRAY with
      | false => cases is
      | true => exact stays d way has
    · exact fun is => path d mem (by rw [net]; exact is)
  · obtain ⟨qs', u, rfl, one, two, three, bare, draws⟩ := one.made
    refine ⟨qs' ++ qs, u, List.append_assoc _ _ _, one, two, three, fun d mem now => ?_, drawing_append SPRAY qs' qs ▸ draws.trans I⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact bare d mem now
    · obtain ⟨id, eq, held⟩ := now
      rcases three id held with old | ⟨r, is, rfl⟩
      · exact fresh d mem ⟨id, eq, old⟩
      · exact apart _ (List.mem_map_of_mem (List.mem_append_left _ is)) _ (List.mem_map_of_mem mem) eq

/-- A call that injects `ps`. -/
theorem Steers.injected {SPRAY : Bool} {ps : List image.PacketDescriptor} {x y : scalar.TransitionState} (steers : Steers SPRAY x)
    (I : DrawsAll x y (drawing SPRAY ps)) (fresh : ∀ d ∈ ps, ¬Noted x d.id.val) (distinct : (ps.map (·.id.val)).Nodup) :
    DrawnAll SPRAY x y ps :=
  (DrawnAll.kept (.of rfl rfl) steers.choosing (fun _ => False.elim) (by simp) : DrawnAll SPRAY x x [] []).more steers rfl I (fun _ _ was => was) fresh distinct

open SwitchArm in
/-- An injected packet has the path that the run chooses for it. -/
theorem DrawnAll.chosen {SPRAY : Bool} {x y : scalar.TransitionState} {ps rs : List image.PacketDescriptor} (drawn : DrawnAll SPRAY x y ps rs)
    (net : y.image = x.image) {e : StoreSpec.Entry image.PacketDescriptor} {p : Nat} (mem : e.descriptor ∈ ps)
    (now : packets y p = some e) : chosenPath SPRAY y p ≠ none :=
  (drawn.path _ mem).chosen net now

/-- **What the image of a run with spraying says**: it has a sprayer, whose choices lead to declared paths. -/
structure Sprayer (SPRAY : Bool) (net : image.SimulationImage) : Prop where
  on : SPRAY = true → net.spray.isSome = true
  charted : SPRAY = true → ∀ plan, net.spray = some plan → Charted plan

/-- A run without spraying needs nothing. -/
theorem Sprayer.off {net : image.SimulationImage} : Sprayer false net := ⟨nofun, nofun⟩

theorem Sprayer.steers {SPRAY : Bool} {net : image.SimulationImage} {x : scalar.TransitionState} (sprayer : Sprayer SPRAY net)
    (still : Still net x) : Steers SPRAY x :=
  ⟨still.choosing, fun on => still.sprays.trans (sprayer.on on), fun on plan is => sprayer.charted on plan (still.image ▸ is)⟩

end DispatchProof.Completion
