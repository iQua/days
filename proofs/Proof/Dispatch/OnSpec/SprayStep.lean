import Proof.Dispatch.Fabric
import Proof.Dispatch.SprayEntry
import Proof.Dispatch.OnSpec.SprayAnswers
import Proof.Dispatch.OnSpec.SprayFeedback

/-! # One change of the sprayer, in all modes

`nextChoice` is the choice that the specification gives to the next packet of a flow: the current label of the hash for a flow with PLB, and for each
other flow the selection of the mode, `selectRandom`, `selectPermute`, `selectEcmp` or `selectFeedback`. `SprayMove.stepped` proves that each shipped change of the
sprayer is a step of the specification. In the mode `Feedback` it takes the theorems of [SprayFeedback.lean](SprayFeedback.lean). The other modes read no
time and no note, so what a run keeps of the sprayer is only that it is well formed (`Choosing`). The rest of the file says what the calls for an
injection (`Enters`), for a mark (`Hears`) and for a reply (`Replied`) do in these words. [SprayModes.lean](SprayModes.lean) has the whole run. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime
open SprayProof SpraySpec
open Completion
open Start (entryOf sprays_iff)
open HostArm (sprays)
open StoreProof (StoreInv store_get store_insert store_insert_room)

variable {im : image.SimulationImage} {plan : spray.SprayImage} {T : Nat} {x y : scalar.TransitionState} {f g : spray.SprayFlowState}

/-- The number of shortest paths between the hosts of the entry `f`. -/
def pathCount (plan : spray.SprayImage) (f : spray.SprayFlowState) : Option Nat := do
  let src ← plan.fabric.host_switch.val[f.src_slot.val]?
  let dst ← plan.fabric.host_switch.val[f.dst_slot.val]?
  some ((fabricOf plan.fabric.kind plan.fabric.param_a.val plan.fabric.param_b.val).candidateCount src.val dst.val)

/-- The shipped count of the paths of a flow is the one of the specification. -/
theorem ways_counted {ep} (wired : SprayProof.FabricWired plan.fabric ep)
    (inside : f.src_slot.val < plan.fabric.host_switch.val.length ∧ f.dst_slot.val < plan.fabric.host_switch.val.length) {m : U32}
    (count : ways plan f = ok m) : pathCount plan f = some m.val := by
  have srcVal : (UScalar.cast .Usize f.src_slot).val = f.src_slot.val := SprayProof.u32_to_usize_val _
  have dstVal : (UScalar.cast .Usize f.dst_slot).val = f.dst_slot.val := SprayProof.u32_to_usize_val _
  have here : (UScalar.cast .Usize f.src_slot).val < plan.fabric.host_switch.val.length := srcVal ▸ inside.1
  have there : (UScalar.cast .Usize f.dst_slot).val < plan.fabric.host_switch.val.length := dstVal ▸ inside.2
  unfold ways at count
  rw [StoreProof.vindex _ _ here, StoreProof.vindex _ _ there, bind_ok, bind_ok] at count
  obtain ⟨r, ran, eq⟩ := SprayProof.candidate_count_refines plan.fabric.kind plan.fabric.param_a plan.fabric.param_b _ _ wired.params_match
  obtain rfl := Completion.same (ran.symm.trans count)
  simp only [pathCount, List.getElem?_eq_getElem inside.1, List.getElem?_eq_getElem inside.2, Option.bind_eq_bind, Option.bind_some, eq, srcVal, dstVal]

/-- **The next choice of a flow in the specification**, at the time `now`, and the state of the flow after it. A flow with PLB gives its packet the
    label of its count of moves, in each mode, and counts no choice. For the other flows there is one case for each mode. Only the mode `Feedback` reads the
    time and the blocked values. The modes `Random`, `Permute` and `Ecmp` only count the choices of the flow, and `Static` has no choice for them. `Adaptive` starts at zero and leaves the ordinal alone. -/
def nextChoice (im : image.SimulationImage) (plan : spray.SprayImage) (now : Nat) (f : spray.SprayFlowState) : Option (Nat × FeedbackState) :=
  match f.plb with
  | some row => some (PlbSpec.labelOf im.seed.val f.flow_key.val row.state.moves.val, stateOf f)
  | none => match plan.config.mode with
  | .Random => (pathCount plan f).bind fun m =>
      (selectRandom im.seed.val f.flow_key.val m f.send_ordinal.val).map fun a => (a.1, { stateOf f with sendOrdinal := a.2 })
  | .Permute => (pathCount plan f).bind fun m =>
      (selectPermute im.seed.val f.flow_key.val m f.send_ordinal.val).map fun a => (a.1, { stateOf f with sendOrdinal := a.2 })
  | .Ecmp =>
      (selectEcmp im.seed.val f.flow_key.val plan.config.entropy_count.val f.send_ordinal.val).map fun a => (a.1, { stateOf f with sendOrdinal := a.2 })
  | .Static => none
  | .Adaptive => some (0, stateOf f)
  | .Feedback => selectFeedback im.seed.val f.flow_key.val plan.config.entropy_count.val plan.config.saturated_pct.val now (stateOf f)

/-- **What a run keeps of the sprayer**, at the time `T`. -/
structure SprayTable (im : image.SimulationImage) (plan : spray.SprayImage) (T : Nat) (x : scalar.TransitionState) : Prop where
  net : x.image = im
  live : x.spray.isSome = true
  feedback : plan.config.mode = .Feedback → FeedbackTable im plan T x
  other : plan.config.mode ≠ .Feedback → Choosing x

theorem SprayTable.later {T' : Nat} (h : SprayTable im plan T x) (le : T ≤ T') : SprayTable im plan T' x :=
  { h with feedback := fun mode => (h.feedback mode).later le }

/-- **The specification draws `value` for the next packet of a flow**: `f` and `f'` are the entries of the flow before and after. The
    packet `payload` had no choice, and now it has the value. The row of PLB stays, and no other flow changes. -/
structure Draw (im : image.SimulationImage) (plan : spray.SprayImage) (now : Nat) (x y : scalar.TransitionState) (flow : event.FlowId)
    (payload : event.PayloadId) (f f' : spray.SprayFlowState) (value : U32) : Prop where
  fresh : choiceNow x payload = none
  was : entryNow x flow = some f
  is : entryNow y flow = some f'
  aims : aim f' = aim f
  row : f'.plb = f.plb
  spec : nextChoice im plan now f = some (value.val, stateOf f')
  drawn : choiceNow y payload = some value
  others : ∀ other : event.FlowId, UScalar.cast .Usize other ≠ UScalar.cast .Usize flow → entryNow y other = entryNow x other

/-- **What an injection does**, for each result of the shipped call. -/
inductive Injection (im : image.SimulationImage) (plan : spray.SprayImage) (now : Nat) (x y : scalar.TransitionState) (flow : event.FlowId)
    (payload : event.PayloadId) : core.result.Result Unit scalar.ExecutionError → Prop
  /-- The packet has a choice already, or its flow is not sprayed. No flow changes. -/
  | rests (none' : choiceNow x payload ≠ none ∨ ∀ f, entryNow x flow = some f → usesPaths f ≠ true)
      (all : ∀ flow, entryNow y flow = entryNow x flow) : Injection im plan now x y flow payload (.Ok ())
  /-- The specification draws a value, and the packet has it. -/
  | draws (f f' : spray.SprayFlowState) (value : U32) (draw : Draw im plan now x y flow payload f f' value) :
      Injection im plan now x y flow payload (.Ok ())
  /-- The specification draws no value, no flow counts a choice, and the call returns an error. -/
  | refuses (f : spray.SprayFlowState) (was : entryNow x flow = some f) (spec : nextChoice im plan now f = none)
      (counts : SameCounts x y) (blocks : KeepsBlocks now x y) (e : scalar.ExecutionError) : Injection im plan now x y flow payload (.Err e)

/-- **What one change of the sprayer does at the time `now`**, in the words of the specification. `asks` says which reply may get which choice,
    which flow hears of congestion on which path, and which acknowledgment event reaches the PLB step of which flow. -/
inductive SprayStep (im : image.SimulationImage) (plan : spray.SprayImage) (now : U64) (asks : Asks) (x y : scalar.TransitionState) : Prop
  /-- No flow changes. `Passes` has the three cases: the sprayer is the same, the choice of a packet that is no longer stored goes away, or the
      reply that the call has just stored gets a choice that `asks` permits. -/
  | rests (all : ∀ flow, entryNow y flow = entryNow x flow) (call : Passes now asks x y)
  | injects (packet : image.PacketDescriptor) (r) (run : scalar.TransitionState.spray_commit_injection x packet.flow packet.id now = ok (r, y))
      (does : Injection im plan now.val x y packet.flow packet.id r)
  /-- `asks` permits each congestion note. Only the mode `Feedback` learns from it. In the other modes the shipped call does nothing. -/
  | notes (flow : event.FlowId) (value : U32) (r) (heard : asks.note flow value) (run : scalar.TransitionState.spray_record_marked_feedback x flow now value = ok (r, y))
      (learns : plan.config.mode = .Feedback → Notes plan now.val x y flow value r)
      (ignores : plan.config.mode ≠ .Feedback → r = .Ok () ∧ y = x)
  /-- `asks` permits each event of the PLB step, and only the counters of the row change (`LabelFollows`). -/
  | follows (flow : event.FlowId) (ack : plb.AckEvent) (r) (heard : asks.label flow ack) (run : scalar.TransitionState.plb_ack x flow ack = ok (r, y))
      (does : LabelFollows x y flow ack r)

/-- **The specification drew the choice `value` of the packet `p`**, at an injection of this packet at the time `now`. -/
inductive DrawnBy (im : image.SimulationImage) (plan : spray.SprayImage) (now : U64) (p : event.PayloadId) (value : U32) : Prop
  | drawn {z w : scalar.TransitionState} {packet : image.PacketDescriptor} {f f' : spray.SprayFlowState} (is : packet.id = p)
      (table : SprayTable im plan now.val z) (draw : Draw im plan now.val z w packet.flow p f f' value)
      (run : scalar.TransitionState.spray_commit_injection z packet.flow p now = ok (.Ok (), w))

/-! ## The mode `Feedback` -/

theorem Selected.draw {now : Nat} {flow : event.FlowId} {payload : event.PayloadId} {f f' : spray.SprayFlowState} {value : U32}
    (feedback : plan.config.mode = .Feedback) (h : Selected im plan now x y flow payload f f' value) : Draw im plan now x y flow payload f f' value :=
  ⟨h.fresh, h.was, h.is, h.aims, by
    have eq : labelInputs f' = labelInputs f := congrArg (·.2.1) h.aims
    simp only [labelInputs, h.plain, Option.map_none, Option.map_eq_none_iff] at eq
    rw [eq, h.plain], by unfold nextChoice; rw [h.plain, feedback]; exact h.spec, h.drawn, h.others⟩

/-- A packet of a flow with PLB gets the label of the specification, in each mode. -/
theorem Labelled.draw {now : Nat} {flow : event.FlowId} {payload : event.PayloadId} {f : spray.SprayFlowState} {value : U32}
    (h : Labelled im x y flow payload f value) : Draw im plan now x y flow payload f f value :=
  ⟨h.fresh, h.was, (h.all flow).trans h.was, rfl, rfl, by
    obtain ⟨row, is, eq, _⟩ := h.spec
    unfold nextChoice; rw [is, eq], h.drawn, fun other _ => h.all other⟩

theorem Does.step {now : U64} {asks : Asks} (feedback : plan.config.mode = .Feedback) (h : Does im plan now asks x y) : SprayStep im plan now asks x y := by
  cases h with
  | rests all call => exact .rests all call
  | notes flow value r heard run does => exact .notes flow value r heard run (fun _ => does) fun other => absurd feedback other
  | follows flow ack r heard run does => exact .follows flow ack r heard run does
  | injects packet r run does =>
    refine .injects packet r run ?_
    cases does with
    | rests none' all => exact .rests none' all
    | selects f f' value selected => exact .draws f f' value (selected.draw feedback)
    | labels f value labelled => exact .draws f f value labelled.draw
    | refuses f was plain spec counts blocks e => exact .refuses f was (by unfold nextChoice; rw [plain, feedback]; exact spec) counts blocks e

theorem FeedbackTable.whole (feedback : plan.config.mode = .Feedback) (h : FeedbackTable im plan T x) : SprayTable im plan T x :=
  ⟨h.net, by obtain ⟨_, _, _, _, is, _⟩ := h; rw [is]; rfl, fun _ => h, fun other => absurd feedback other⟩

/-! ## The other modes -/

/-- **An injection in the other modes.** The state stays well formed, the packet gets the choice of the
    specification, and no other packet gets one. -/
theorem other_injected {flow : event.FlowId} {payload : event.PayloadId} {now : U64} {r} (table : SprayTable im plan T x) (woven : Woven im plan)
    (has : im.spray = some plan) (other : plan.config.mode ≠ .Feedback)
    (run : scalar.TransitionState.spray_commit_injection x flow payload now = ok (r, y)) :
    SprayTable im plan T y ∧ Injection im plan now.val x y flow payload r ∧
      ∀ p value, Held y p value → Held x p value ∨ payload = p ∧ r = .Ok () ∧ ∃ f f', Draw im plan now.val x y flow p f f' value := by
  have whole := table
  obtain ⟨net, live, _, choosing⟩ := table
  have choosing := choosing other
  obtain ⟨runtime, sprayer⟩ := Option.isSome_iff_exists.mp live
  have inv := choosing.table runtime sprayer
  obtain ⟨flows, caches, dense, size, aims, cached⟩ := choosing.steered plan runtime (net ▸ has) sprayer
  subst net
  unfold scalar.TransitionState.spray_commit_injection at run
  simp only [has, sprayer] at run
  rw [store_get choiceInst choiceCopy choiceOf choice_reads _ inv, bind_ok] at run
  split at run
  case isTrue there =>
    cases Completion.same run
    refine ⟨whole, .rests (.inl fun none' => ?_) fun _ => rfl, fun _ _ => .inl⟩
    simp only [choiceNow, sprayer, Option.bind_some] at none'
    cases entry : StoreProof.storeMap choiceOf runtime.packets payload.val with
    | none => rw [entry] at there; cases there
    | some _ => rw [entry] at none'; cases none'
  rename_i there
  have free : StoreProof.storeMap choiceOf runtime.packets payload.val = none := by
    cases entry : StoreProof.storeMap choiceOf runtime.packets payload.val with
    | none => rfl
    | some _ => rw [entry] at there; exact absurd rfl there
  obtain ⟨⟨o, back⟩, lent, run⟩ := Completion.bound run
  rw [dense] at lent
  -- The call writes back the flows and gives the packet no choice.
  have back' : ∀ sfs p value, Held { x with spray := some { runtime with flows := sfs } } p value → Held x p value := by
    rintro sfs p value (h | ⟨_, is, h⟩)
    · left; simpa only [choiceNow, sprayer, Option.bind_some] using h
    · cases is; exact .inr ⟨runtime, sprayer, h⟩
  obtain ⟨rfl, missing, still⟩ | ⟨f, c, rfl, atF, atC, put⟩ := flow_borrowed size lent
  · simp only [uncurry] at run
    cases Completion.same run
    refine ⟨⟨rfl, rfl, fun mode => absurd mode other, fun _ => ⟨fun _ eq => by cases eq; exact inv, .kept (x := x) rfl ?_ choosing.steered, choosing.memory.kept rfl (by rw [sprayer]; rfl)⟩⟩,
      .rests (.inr fun f here _ => ?_) fun _ => ?_, fun _ _ h => .inl (back' _ _ _ h)⟩
    · change some (back none) = Option.map _ x.spray; rw [sprayer, still, ← dense]; rfl
    · simp only [entryNow, sprayer, Option.bind_some, dense, missing] at here; cases here
    · simp only [entryNow, sprayer, Option.bind_some, still, dense]
  have here : entryNow x flow = some f := by simp only [entryNow, sprayer, Option.bind_some, dense, atF]
  have inF := (List.getElem?_eq_some_iff.mp atF).1
  have table : ∀ {f' c' ps}, StoreInv choiceOf ps → aim f' = aim f →
      (∀ m, Permutes plan f m → CacheValid x.image.seed.val f.flow_key.val m.val c') →
      SprayTable x.image plan T { x with spray := some { runtime with flows := back (some (f', c')), packets := ps } } ∧
      entryNow { x with spray := some { runtime with flows := back (some (f', c')), packets := ps } } flow = some f' ∧
      ∀ other : event.FlowId, UScalar.cast .Usize other ≠ UScalar.cast .Usize flow →
        entryNow { x with spray := some { runtime with flows := back (some (f', c')), packets := ps } } other = entryNow x other := by
    intro f' c' ps inv' aim' valid
    refine ⟨⟨rfl, rfl, fun mode => absurd mode other, fun _ => ⟨fun _ eq => by cases eq; exact inv',
      choosing.steered.wrote has sprayer dense rfl rfl (put f' c') atF atC aim' valid, choosing.memory.kept rfl (by rw [sprayer]; rfl)⟩⟩, ?_⟩
    obtain ⟨flows', caches', eq, set, _⟩ := put f' c'
    refine ⟨by simp only [entryNow, Option.bind_some, eq, set, List.getElem?_set_self inF], fun other ne => ?_⟩
    have ne : (UScalar.cast .Usize flow).val ≠ (UScalar.cast .Usize other).val := fun eq => ne (UScalar.eq_of_val_eq eq.symm)
    simp only [entryNow, sprayer, Option.bind_some, eq, dense, set, List.getElem?_set_ne ne]
  simp only [uncurry, HostArm.routed_read, bind_ok] at run
  split at run
  case isFalse off =>
    cases Completion.same run
    obtain ⟨table', is', others⟩ := table (f' := f) (c' := c) inv rfl fun m on => cached _ f c m atF atC on
    refine ⟨table', .rests (.inr fun g at' on => ?_) fun flow' => ?_, fun _ _ h => .inl (back' _ _ _ h)⟩
    · obtain rfl := Option.some.inj (here.symm.trans at'); exact off on
    · by_cases eq : UScalar.cast .Usize flow' = UScalar.cast .Usize flow
      · have : ∀ z, entryNow z flow' = entryNow z flow := fun z => by unfold entryNow; rw [eq]
        rw [this, this, here]; exact is'
      · exact others flow' eq
  rename_i routed
  -- The specification draws the value `value`, and `next` is the ordinal after it.
  have drew : ∀ {c' : spray.SprayEpochCache} {value : U32} {next : U64} {o' ps},
      nextChoice x.image plan now.val f = some (value.val, { stateOf f with sendOrdinal := next.val }) →
      (∀ m, Permutes plan f m → CacheValid x.image.seed.val f.flow_key.val m.val c') →
      packet_store.PacketStore.insert choiceInst choiceCopy runtime.packets ⟨payload, value⟩ = ok (o', ps) → r = .Ok () →
      y = { x with spray := some { runtime with flows := back (some ({ f with send_ordinal := next }, c')), packets := ps } } →
      SprayTable x.image plan T y ∧ Injection x.image plan now.val x y flow payload r ∧
      ∀ p value, Held y p value → Held x p value ∨ payload = p ∧ r = .Ok () ∧ ∃ f f', Draw x.image plan now.val x y flow p f f' value := by
    rintro c' value next o' ps spec valid insert rfl rfl
    obtain ⟨t, step, inv', view, _⟩ := store_insert choiceInst choiceCopy choiceOf choice_reads runtime.packets inv ⟨payload, value⟩
      (store_insert_room choiceInst choiceCopy choiceOf choice_reads runtime.packets inv ⟨payload, value⟩ insert)
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Completion.same (insert.symm.trans step))
    obtain ⟨table', is', others⟩ := table (f' := { f with send_ordinal := next }) (c' := c') inv' rfl valid
    have draw : Draw x.image plan now.val x { x with spray := some { runtime with flows := back (some ({ f with send_ordinal := next }, c')), packets := ps } }
        flow payload f { f with send_ordinal := next } value :=
      ⟨by simpa only [choiceNow, sprayer, Option.bind_some, Option.map_eq_none_iff] using free, here, is', rfl, rfl, spec, by simp only [choiceNow, Option.bind_some]; rw [view]; simp [StoreSpec.Map.put, choiceOf], others⟩
    refine ⟨table', .draws f _ value draw, ?_⟩
    rintro p v (h | ⟨_, is, h⟩)
    · by_cases eq : payload = p
      · subst eq
        obtain rfl := Option.some.inj (draw.drawn.symm.trans h)
        exact .inr ⟨rfl, rfl, f, _, draw⟩
      · left; left
        have ne : p.val ≠ payload.val := fun h => eq (UScalar.eq_of_val_eq h.symm)
        simp only [choiceNow, Option.bind_some, view] at h
        simp only [choiceNow, sprayer, Option.bind_some]
        simpa [StoreSpec.Map.put, choiceOf, ne] using h
    · cases is; exact .inl (.inr ⟨runtime, sprayer, h⟩)
  cases plbAt : f.plb with
  | some label =>
    obtain ⟨value, labelled, valueEq⟩ := PlbProof.label_of_refines x.image.seed f.flow_key label.state.moves
    simp only [plbAt, labelled, bind_ok] at run
    obtain ⟨⟨o', ps⟩, insert, run⟩ := Completion.bound run
    cases Completion.same run
    exact drew (next := f.send_ordinal) (by unfold nextChoice; rw [plbAt, valueEq]; rfl) (fun m on => cached _ f c m atF atC on) insert rfl rfl
  | none =>
  simp only [plbAt, lift, bind_ok] at run
  obtain ⟨sw1, one, run⟩ := Completion.bound run
  obtain ⟨sw2, two, run⟩ := Completion.bound run
  obtain ⟨m, counted, run⟩ := Completion.bound run
  have count : ways plan f = ok m := by unfold ways; rw [one, two, bind_ok, bind_ok, counted]
  obtain ⟨g, atG, aimG⟩ := (aimed aims _).2 f atF
  obtain ⟨routed', _, src, dst⟩ := aim_fields aimG
  have paths : pathCount plan f = some m.val :=
    ways_counted woven.joined.wired (by rw [← src, ← dst]; exact woven.charted.slots g (List.mem_of_getElem? atG) (routed'.trans routed)) count
  -- The specification draws no value.
  have refused : ∀ {c' : spray.SprayEpochCache} (e : scalar.ExecutionError), nextChoice x.image plan now.val f = none →
      (∀ m, Permutes plan f m → CacheValid x.image.seed.val f.flow_key.val m.val c') → r = .Err e →
      y = { x with spray := some { runtime with flows := back (some (f, c')) } } → SprayTable x.image plan T y ∧
      Injection x.image plan now.val x y flow payload r ∧
      ∀ p value, Held y p value → Held x p value ∨ payload = p ∧ r = .Ok () ∧ ∃ f f', Draw x.image plan now.val x y flow p f f' value := by
    rintro c' e spec valid rfl rfl
    obtain ⟨table', is', others⟩ := table (f' := f) (c' := c') inv rfl valid
    exact ⟨table', .refuses f here spec (.one here is' rfl others) (.one here is' (fun _ _ => le_rfl) others) e, fun _ _ h => .inl (back' _ _ _ h)⟩
  cases mode : plan.config.mode with
  | Feedback => exact absurd mode other
  | Adaptive =>
    simp only [mode, core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨⟨o', ps⟩, insert, run⟩ := Completion.bound run
    cases Completion.same run
    exact drew (next := f.send_ordinal) (value := 0#u32) (by unfold nextChoice; rw [plbAt, mode]; rfl)
      (fun m on => cached _ f c m atF atC on) insert rfl (by rw [plbAt])
  | Static =>
    simp only [mode] at run
    cases Completion.same run
    exact refused _ (by unfold nextChoice; rw [plbAt, mode]) (fun m on => cached _ f c m atF atC on) rfl rfl
  | Random =>
    simp only [mode] at run
    obtain ⟨o2, picked, run⟩ := Completion.bound run
    obtain ⟨res, ran, spec⟩ := select_random_refines x.image.seed f.flow_key m f.send_ordinal
    obtain rfl := Completion.same (ran.symm.trans picked)
    have spec' : nextChoice x.image plan now.val f = res.map fun p => (p.1.val, { stateOf f with sendOrdinal := p.2.val }) := by
      simp only [nextChoice, plbAt, mode, paths, Option.bind_some, ← spec, Option.map_map]; rfl
    have valid := fun m on => cached _ f c m atF atC on
    cases res with
    | none =>
      simp only [core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      obtain ⟨_, err, run⟩ := Completion.bound run
      obtain ⟨_, _, err⟩ := Completion.bound err
      cases Completion.same err
      cases Completion.same run
      exact refused _ spec' valid rfl rfl
    | some p =>
      obtain ⟨value, next⟩ := p
      simp only [core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at run
      obtain ⟨⟨o', ps⟩, insert, run⟩ := Completion.bound run
      cases Completion.same run
      exact drew spec' valid insert rfl (by rw [plbAt])
  | Permute =>
    simp only [mode] at run
    obtain ⟨⟨o2, c'⟩, picked, run⟩ := Completion.bound run
    obtain ⟨res, c2, ran, spec, valid⟩ := select_permute_refines x.image.seed f.flow_key m f.send_ordinal c (cached _ f c m atF atC (.inl ⟨mode, count⟩))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Completion.same (ran.symm.trans picked))
    have spec' : nextChoice x.image plan now.val f = res.map fun p => (p.1.val, { stateOf f with sendOrdinal := p.2.val }) := by
      simp only [nextChoice, plbAt, mode, paths, Option.bind_some, ← spec, Option.map_map]; rfl
    have valid : ∀ n, Permutes plan f n → CacheValid x.image.seed.val f.flow_key.val n.val c2 := fun n on => by
      rcases on with ⟨_, eq⟩ | ⟨eq, _⟩
      · rw [← Completion.same (count.symm.trans eq)]; exact valid
      · rw [mode] at eq; cases eq
    cases res with
    | none =>
      simp only [uncurry, core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      obtain ⟨_, err, run⟩ := Completion.bound run
      obtain ⟨_, _, err⟩ := Completion.bound err
      cases Completion.same err
      cases Completion.same run
      exact refused _ spec' valid rfl rfl
    | some p =>
      obtain ⟨value, next⟩ := p
      simp only [uncurry, core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at run
      obtain ⟨⟨o', ps⟩, insert, run⟩ := Completion.bound run
      cases Completion.same run
      exact drew spec' valid insert rfl (by rw [plbAt])
  | Ecmp =>
    simp only [mode] at run
    obtain ⟨⟨o2, c'⟩, picked, run⟩ := Completion.bound run
    obtain ⟨res, c2, ran, spec, valid⟩ := select_ecmp_refines x.image.seed f.flow_key plan.config.entropy_count f.send_ordinal c
      (cached _ f c _ atF atC (.inr ⟨mode, rfl⟩))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Completion.same (ran.symm.trans picked))
    have spec' : nextChoice x.image plan now.val f = res.map fun p => (p.1.val, { stateOf f with sendOrdinal := p.2.val }) := by
      simp only [nextChoice, plbAt, mode, ← spec, Option.map_map]; rfl
    have valid : ∀ n, Permutes plan f n → CacheValid x.image.seed.val f.flow_key.val n.val c2 := fun n on => by
      rcases on with ⟨eq, _⟩ | ⟨_, rfl⟩
      · rw [mode] at eq; cases eq
      · exact valid
    cases res with
    | none =>
      simp only [uncurry, core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      obtain ⟨_, err, run⟩ := Completion.bound run
      obtain ⟨_, _, err⟩ := Completion.bound err
      cases Completion.same err
      cases Completion.same run
      exact refused _ spec' valid rfl rfl
    | some p =>
      obtain ⟨value, next⟩ := p
      simp only [uncurry, core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at run
      obtain ⟨⟨o', ps⟩, insert, run⟩ := Completion.bound run
      cases Completion.same run
      exact drew spec' valid insert rfl (by rw [plbAt])

/-! ## One change of the sprayer, in each mode -/

/-- **Each change of the sprayer at the time `now` is a step of the specification**, in each mode. It keeps the table, and each new choice
    is one that the specification drew, or one that `asks` permits for a reply. -/
theorem SprayMove.stepped {now : U64} {asks : Asks} (table : SprayTable im plan now.val x) (woven : Woven im plan) (has : im.spray = some plan)
    (move : SprayMove now asks x y) : SprayTable im plan now.val y ∧ SprayStep im plan now asks x y ∧
      ∀ p value, Held y p value → Held x p value ∨ DrawnBy im plan now p value ∨ ∃ reply, reply.id = p ∧ asks reply value := by
  by_cases mode : plan.config.mode = .Feedback
  · have before := table.feedback mode
    obtain ⟨after, does⟩ := move.on_spec before has mode
    refine ⟨after.whole mode, does.step mode, fun p value held => (move.origin before has mode held).imp_right fun origin => ?_⟩
    cases origin with
    | selected is before selected run => exact .inl (.drawn is (before.whole mode) (selected.draw mode) run)
    | labelled is before labelled run => exact .inl (.drawn is (before.whole mode) labelled.draw run)
    | copied reply is asked => exact .inr ⟨reply, is, asked⟩
  have whole := table
  obtain ⟨net, live, _, choosing⟩ := table
  have choosing := choosing mode
  obtain ⟨runtime, sprayer⟩ := Option.isSome_iff_exists.mp live
  have inv := choosing.table runtime sprayer
  have still : ∀ {ps list}, StoreInv choiceOf ps → y = { x with spray := some { runtime with packets := ps, departed := list } } →
      SprayTable im plan now.val y ∧ ∀ flow, entryNow y flow = entryNow x flow := by
    rintro ps list inv' rfl
    exact ⟨⟨net, rfl, fun eq => absurd eq mode, fun _ => ⟨fun _ eq => by cases eq; exact inv', .kept (x := x) rfl (by rw [sprayer]; rfl) choosing.steered, choosing.memory.kept rfl (by rw [sprayer]; rfl)⟩⟩,
      fun _ => by simp only [entryNow, sprayer, Option.bind_some]⟩
  cases move with
  | still net' eq =>
    exact ⟨⟨net'.trans net, by rw [eq]; exact live, fun is => absurd is mode, fun _ => choosing.of net' eq⟩,
      .rests (fun _ => by unfold entryNow; rw [eq]) (.same eq), fun _ _ h => .inl (by unfold Held choiceNow at h ⊢; rw [eq] at h; exact h)⟩
  | inject packet r run =>
    obtain ⟨after, does, held⟩ := other_injected whole woven has mode run
    refine ⟨after, .injects packet r run does, fun p value h => (held p value h).imp_right ?_⟩
    rintro ⟨rfl, rfl, f, f', draw⟩
    exact .inl (.drawn rfl whole draw run)
  | note flow value r heard run =>
    have idle : r = .Ok () ∧ y = x := by
      have run := run
      unfold scalar.TransitionState.spray_record_marked_feedback at run
      simp only [net, has] at run
      cases kind : plan.config.mode with
      | Feedback => exact absurd kind mode
      | _ =>
        simp [kind, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
          spray.SprayMode.Insts.CoreCmpPartialEqSprayMode.eq] at run
        rw [ite_eq_right (by decide)] at run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Completion.same run)
        exact ⟨rfl, rfl⟩
    exact ⟨idle.2 ▸ whole, .notes flow value r heard run (fun is => absurd is mode) fun _ => idle, fun _ _ h => .inl (idle.2 ▸ h)⟩
  | label flow ack r heard run =>
    obtain ⟨flows, caches, dense, size, aims, cached⟩ := choosing.steered plan runtime (net ▸ has) sprayer
    refine ⟨?_, .follows flow ack r heard run (plb_follows sprayer dense size run), fun _ _ h => .inl (plb_held sprayer dense size run h)⟩
    rcases plb_written sprayer dense size run with ⟨rfl, _⟩ | ⟨f, c, row, next, moved, back, _, atF, atC, is, _, rfl, put⟩
    · exact whole
    · exact ⟨net, rfl, fun eq => absurd eq mode, fun _ => ⟨fun _ eq => by cases eq; exact inv,
        choosing.steered.wrote (net ▸ has) sprayer dense rfl rfl (put _ c) atF atC (by simp only [aim, usesPaths, labelInputs, is, Option.map_some])
          (fun m on => cached _ f c m atF atC on), choosing.memory.kept rfl (by rw [sprayer]; rfl)⟩⟩
  | drop _ payload gone run =>
    obtain ⟨⟨_, _, eq, inv'⟩, held⟩ := dropped_held sprayer inv run
    obtain ⟨after, all⟩ := still inv' eq
    exact ⟨after, .rests all (.drops payload gone run), fun p value h => .inl (held p value h)⟩
  | copy reply v asked made run =>
    obtain ⟨⟨_, eq, inv'⟩, held⟩ := copied_held sprayer inv run
    obtain ⟨after, all⟩ := still inv' eq
    refine ⟨after, .rests all (.copies reply v asked made run), fun p value h => (held p value h).imp_right ?_⟩
    rintro ⟨is, rfl⟩
    exact .inr ⟨reply, is, asked⟩

/-- Steps of the specification one after the other, each from a good table. -/
inductive SpraySteps (im : image.SimulationImage) (plan : spray.SprayImage) (now : U64) (asks : Asks) (x : scalar.TransitionState) : scalar.TransitionState → Prop
  | refl : SpraySteps im plan now asks x x
  | step {z y} (before : SpraySteps im plan now asks x z) (table : SprayTable im plan now.val z) (does : SprayStep im plan now asks z y) :
      SpraySteps im plan now asks x y

theorem SprayMoves.stepped {now : U64} {asks : Asks} (table : SprayTable im plan now.val x) (woven : Woven im plan) (has : im.spray = some plan)
    (chain : SprayMoves now asks x y) : SprayTable im plan now.val y ∧ SpraySteps im plan now asks x y ∧
      ∀ p value, Held y p value → Held x p value ∨ DrawnBy im plan now p value ∨ ∃ reply, reply.id = p ∧ asks reply value := by
  induction chain with
  | refl => exact ⟨table, .refl, fun _ _ => .inl⟩
  | step _ move ih =>
    obtain ⟨before, steps, held⟩ := ih
    obtain ⟨after, does, new⟩ := move.stepped before woven has
    exact ⟨after, .step steps before does, fun p value h => (new p value h).elim (held p value) .inr⟩

/-! ## What a call must do -/

/-- **A reply starts at zero under Adaptive and otherwise copies the choice.** The host `node` has the state `x`, and `a` is the packet of its event. The state
    supplies the label `value` for the reply to the data packet `packet` of the event, and `reply` answers it, with the next packet number of the host. -/
structure CopyFor (x : scalar.TransitionState) (node : image.NodeDescriptor) (a : event.PayloadId) (packet reply : image.PacketDescriptor) (value : U32) : Prop where
  there : x.packet a = ok (.Ok packet)
  data : HostArm.forward packet.kind = true
  had : replyLabel x.image (choiceNow x packet.id) = some value
  answers : ReplyTo packet reply
  number : NextNumber x node reply.id

/-- A labelled Falcon reply may use the label held by the receiver. A
    successful lookup of the PLB row is required even for a delayed ACK. -/
def LabelledReply (x : scalar.TransitionState) (node : image.NodeDescriptor) (a : event.PayloadId)
    (packet reply : image.PacketDescriptor) (value : U32) : Prop :=
  x.packet a = ok (.Ok packet) ∧ FalconCopy x node a packet reply value ∧ x.has_label reply.flow = ok true

def ReplyChoice (x : scalar.TransitionState) (node : image.NodeDescriptor) (a : event.PayloadId)
    (packet reply : image.PacketDescriptor) (value : U32) : Prop :=
  CopyFor x node a packet reply value ∨ LabelledReply x node a packet reply value

theorem LabelledReply.needs_plb {node : image.NodeDescriptor} {a packet reply value}
    (got : LabelledReply x node a packet reply value) (net : x.image = im) (has : im.spray = some plan) :
    ∃ f ∈ plan.flows.val, f.plb ≠ none := by
  have read := got.2.2
  simp only [scalar.TransitionState.has_label, net, has, lift, bind_ok, HostArm.flow_read] at read
  split at read
  · cases Completion.same read
  · rename_i row at'
    refine ⟨row, List.mem_of_getElem? at', ?_⟩
    intro plain
    rw [plain] at read
    cases Completion.same read

/-- **What the event of the call permits.** The host `node` has the state `z`, and `a` is the packet of its event. The reply to a data packet gets the
    label for its direction (`CopyFor`). If the packet tells of congestion (`Congested`), its flow hears of it on the path of the choice of this packet. If the
    packet is a reply to a Swift sender, its acknowledgment event goes to the PLB step of its flow. -/
def Permits (z : scalar.TransitionState) (node : image.NodeDescriptor) (a : event.PayloadId) : Asks where
  copy reply value := ∃ packet, ReplyChoice z node a packet reply value
  note flow value := ∃ packet, z.packet a = ok (.Ok packet) ∧ Congested z node packet ∧ choiceNow z packet.id = some value ∧ flow = packet.flow
  label := (Echo z node a).label
  drop := True

theorem SprayTable.choices (table : SprayTable im plan T x) : ∃ runtime, x.spray = some runtime ∧ StoreInv choiceOf runtime.packets := by
  by_cases mode : plan.config.mode = .Feedback
  · obtain ⟨_, runtime, _, _, is, _, _, _, inv, _⟩ := table.feedback mode
    exact ⟨runtime, is, inv⟩
  · obtain ⟨runtime, is⟩ := Option.isSome_iff_exists.mp table.live
    exact ⟨runtime, is, (table.other mode).table runtime is⟩

/-- The shipped look at the choice of a packet gives the choice that the sprayer has. -/
theorem SprayTable.reads_iff (table : SprayTable im plan T x) {p : event.PayloadId} {value : U32} :
    x.spray_packet_choice p = ok (some value) ↔ choiceNow x p = some value := by
  obtain ⟨runtime, is, inv⟩ := table.choices
  unfold scalar.TransitionState.spray_packet_choice
  rw [is]
  dsimp only
  rw [store_get choiceInst choiceCopy choiceOf choice_reads _ inv, bind_ok]
  simp only [choiceNow, is, Option.bind_some]
  cases entry : StoreProof.storeMap choiceOf runtime.packets p.val with
  | none => simp [core.option.Option.map]
  | some e =>
    simp [core.option.Option.map,
      scalar.TransitionState.spray_packet_choice.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SprayPacketEntryU32.call_once]

theorem SprayTable.reads (table : SprayTable im plan T x) {p : event.PayloadId} {value : U32} (run : x.spray_packet_choice p = ok (some value)) :
    choiceNow x p = some value := table.reads_iff.mp run

/-! ## The choices that stay -/

/-- The step from `x` to `y` writes the choice of the packet `p`: it forgets the choice because the packet is no longer stored, or `p` is a reply that gets a
    choice that `asks` permits. -/
inductive Rewrites (asks : Asks) (x y : scalar.TransitionState) (p : event.PayloadId) : Prop
  | drops (may : asks.drop)
      (gone : packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident
        scalar.ResidentPacket.Insts.CoreMarkerCopy x.packets p = ok none)
      (run : scalar.TransitionState.drop_spray_choice x p = ok y)
  | copies (reply : image.PacketDescriptor) (value : U32) (is : reply.id = p) (asked : asks reply value)
      (run : scalar.TransitionState.install_spray_choice x p value = ok y)

/-- **A choice stays** until its packet is no longer stored or a reply with the same number gets one. An injection of the same packet changes nothing. -/
theorem SprayMove.choice_stays {now : U64} {asks : Asks} {p : event.PayloadId} {value : U32} (table : SprayTable im plan T x) (spraying : im.spray = some plan)
    (move : SprayMove now asks x y) (has : choiceNow x p = some value) : choiceNow y p = some value ∨ Rewrites asks x y p := by
  obtain ⟨runtime, sprayer, inv⟩ := table.choices
  have net := table.net
  have look : (StoreProof.storeMap choiceOf runtime.packets p.val).map (·.value) = some value := by
    simpa only [choiceNow, sprayer, Option.bind_some] using has
  cases move with
  | still _ eq => left; unfold choiceNow at has ⊢; rw [eq]; exact has
  | drop may payload gone run =>
    by_cases eq : payload = p
    · subst eq; exact .inr (.drops may gone run)
    left
    unfold scalar.TransitionState.drop_spray_choice at run
    obtain ⟨full, _, run⟩ := Completion.bound run
    simp only [sprayer] at run
    obtain ⟨ps, removed, _, view, _⟩ := StoreProof.store_remove choiceInst choiceCopy choiceOf choice_reads runtime.packets inv payload
    rw [removed] at run
    simp only [bind_ok, uncurry] at run
    have other : (StoreProof.storeMap choiceOf ps p.val).map (·.value) = some value := by
      have ne : p.val ≠ payload.val := fun h => eq (UScalar.eq_of_val_eq h.symm)
      rw [view]; simpa [StoreSpec.Map.erase, ne] using look
    split at run
    · cases Completion.same run; exact other
    · split at run
      · obtain ⟨list, _, run⟩ := Completion.bound run
        cases Completion.same run; exact other
      · cases Completion.same run; exact other
  | copy reply v asked made run =>
    by_cases eq : reply.id = p
    · subst eq; exact .inr (.copies reply v rfl asked run)
    left
    unfold scalar.TransitionState.install_spray_choice at run
    simp only [sprayer] at run
    obtain ⟨⟨_, ps⟩, insert, run⟩ := Completion.bound run
    obtain ⟨t, step, _, view, _⟩ := store_insert choiceInst choiceCopy choiceOf choice_reads runtime.packets inv ⟨reply.id, v⟩
      (store_insert_room choiceInst choiceCopy choiceOf choice_reads runtime.packets inv ⟨reply.id, v⟩ insert)
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Completion.same (insert.symm.trans step))
    cases Completion.same run
    have ne : p.val ≠ reply.id.val := fun h => eq (UScalar.eq_of_val_eq h.symm)
    simp only [choiceNow, Option.bind_some]
    rw [view]; simpa [StoreSpec.Map.put, choiceOf, ne] using look
  | label flow ack r _ run =>
    left
    have ends : Yields (scalar.TransitionState.plb_ack x flow ack) fun a => choiceNow a.2 p = some value := by
      have keeps : ∀ sfs, choiceNow { x with spray := some { runtime with flows := sfs } } p = some value := fun _ => by
        simpa only [choiceNow, Option.bind_some] using look
      unfold scalar.TransitionState.plb_ack
      rw [sprayer]
      refine .skip ?_
      rintro ⟨o, back⟩
      cases o with
      | none => exact .ret (keeps _)
      | some p =>
      obtain ⟨sf, sec⟩ := p
      dsimp only [uncurry]
      cases sf.plb with
      | none => exact .ret (keeps _)
      | some row =>
        refine .skip ?_
        rintro ⟨_, _⟩
        exact .ret (keeps _)
    exact ends _ run
  | note flow v r _ run =>
    left
    have ends : Yields (scalar.TransitionState.spray_record_marked_feedback x flow now v) fun a => choiceNow a.2 p = some value := by
      have keeps : ∀ sfs, choiceNow { x with spray := some { runtime with flows := sfs } } p = some value := fun _ => by
        simpa only [choiceNow, Option.bind_some] using look
      unfold scalar.TransitionState.spray_record_marked_feedback
      rw [sprayer]
      split
      · exact .ret has
      refine .skip fun _ => .branch (.ret has) (.skip ?_)
      rintro ⟨o, back⟩
      cases o with
      | none => exact .ret (keeps _)
      | some p =>
      obtain ⟨sf, sec⟩ := p
      refine .skip fun _ => .branch (.skip ?_) (.ret (keeps _))
      rintro ⟨o, back'⟩
      cases o with
      | none => exact .ret (keeps _)
      | some fb =>
        refine .skip ?_
        rintro ⟨_, _⟩
        exact .branch (.ret (keeps _)) (.ret (keeps _))
    exact ends _ run
  | inject packet r run =>
    left
    have ends : Yields (scalar.TransitionState.spray_commit_injection x packet.flow packet.id now) fun a => choiceNow a.2 p = some value := by
      have keeps : ∀ ps sfs, (StoreProof.storeMap choiceOf ps p.val).map (·.value) = some value →
          choiceNow { x with spray := some { runtime with flows := sfs, packets := ps } } p = some value := fun _ _ look => by
        simpa only [choiceNow, Option.bind_some] using look
      have old : ∀ sfs, choiceNow { x with spray := some { runtime with flows := sfs } } p = some value := fun sfs => keeps runtime.packets sfs look
      unfold scalar.TransitionState.spray_commit_injection
      rw [sprayer, net, spraying]
      dsimp only
      rw [store_get choiceInst choiceCopy choiceOf choice_reads _ inv, bind_ok]
      split
      · exact .ret has
      rename_i free
      have ne : p.val ≠ packet.id.val := fun eq => by
        rw [← eq] at free
        cases entry : StoreProof.storeMap choiceOf runtime.packets p.val with
        | none => rw [entry] at look; cases look
        | some _ => rw [entry] at free; exact free rfl
      have put : ∀ v, Yields (packet_store.PacketStore.insert choiceInst choiceCopy runtime.packets ⟨packet.id, v⟩)
          fun a => (StoreProof.storeMap choiceOf a.2 p.val).map (·.value) = some value := by
        rintro v ⟨o', ps⟩ insert
        obtain ⟨t, step, _, view, _⟩ := store_insert choiceInst choiceCopy choiceOf choice_reads runtime.packets inv ⟨packet.id, v⟩
          (store_insert_room choiceInst choiceCopy choiceOf choice_reads runtime.packets inv ⟨packet.id, v⟩ insert)
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Completion.same (insert.symm.trans step))
        dsimp only
        rw [view]; simpa [StoreSpec.Map.put, choiceOf, ne] using look
      refine .skip ?_
      rintro ⟨o, back⟩
      cases o with
      | none => exact .ret (old _)
      | some e =>
      obtain ⟨sf, cache⟩ := e
      refine .skip fun _ => .branch ?_ (.ret (old _))
      split
      case h_2 => exact .skip fun v => .bind _ (put v) fun a now' => .ret (keeps _ _ now')
      refine .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => ?_
      split
      case h_5 => exact .ret (old _)
      case h_6 =>
        refine .skip fun _ => .skip fun cf => ?_
        cases cf with
        | Break => exact .skip fun _ => .ret (old _)
        | Continue v => exact .bind _ (put v.1) fun a now' => .ret (keeps _ _ now')
      case h_4 =>
        split
        · exact .ret (old _)
        refine .skip ?_
        rintro ⟨_, _, _⟩
        refine .skip fun _ => .skip fun cf => ?_
        cases cf with
        | Break => exact .skip fun _ => .ret (old _)
        | Continue v => exact .bind _ (put v.1) fun a now' => .ret (keeps _ _ now')
      case h_1 =>
        refine .skip fun _ => .skip fun _ => .skip fun cf => ?_
        cases cf with
        | Break => exact .skip fun _ => .ret (old _)
        | Continue v => exact .bind _ (put v.1) fun a now' => .ret (keeps _ _ now')
      all_goals
        refine .skip ?_
        rintro ⟨_, _⟩
        refine .skip fun _ => .skip fun cf => ?_
        cases cf with
        | Break => exact .skip fun _ => .ret (old _)
        | Continue v => exact .bind _ (put v.1) fun a now' => .ret (keeps _ _ now')
    exact ends _ run

/-- **A choice stays during a call**, until a step of the call writes it. -/
theorem SprayMoves.choice_stays {now : U64} {asks : Asks} {p : event.PayloadId} {value : U32} (table : SprayTable im plan now.val x) (woven : Woven im plan)
    (has : im.spray = some plan) (chain : SprayMoves now asks x y) (had : choiceNow x p = some value) :
    choiceNow y p = some value ∨ ∃ u w, SpraySteps im plan now asks x u ∧ Rewrites asks u w p ∧ SpraySteps im plan now asks w y := by
  induction chain with
  | refl => exact .inl had
  | step before move ih =>
    obtain ⟨table', steps, _⟩ := before.stepped table woven has
    obtain ⟨after, does, _⟩ := move.stepped table' woven has
    rcases ih with now' | ⟨u, w, one, writes, two⟩
    · exact (move.choice_stays table' has now').imp_right fun writes => ⟨_, _, steps, writes, .refl⟩
    · exact .inr ⟨u, w, one, writes, .step two table' does⟩

/-- **The call injects `packet`.** Before the injection the sprayer does not change. Then the specification draws the value of `nextChoice` for the
    flow of the packet, and the rest of the call takes further steps of the specification. -/
def Enters (im : image.SimulationImage) (plan : spray.SprayImage) (now : U64) (asks : Asks) (packet : image.PacketDescriptor) (x y : scalar.TransitionState) : Prop :=
  ∃ z w f f' value, SprayRests x z ∧ z.spray_commit_injection packet.flow packet.id now = ok (.Ok (), w) ∧
    Draw im plan now.val z w packet.flow packet.id f f' value ∧ SpraySteps im plan now asks w y

/-- The table has an entry for each flow of the plan, with the same route and ends. -/
theorem SprayTable.entry (table : SprayTable im plan T x) (has : im.spray = some plan) {flow : event.FlowId} {g : spray.SprayFlowState}
    (entry : entryOf plan flow = some g) : ∃ f, entryNow x flow = some f ∧ aim f = aim g := by
  obtain ⟨flows, caches, runtime, is, dense, aims⟩ : ∃ flows caches runtime, x.spray = some runtime ∧ runtime.flows = .Dense flows caches ∧
      flows.val.map aim = plan.flows.val.map aim := by
    by_cases mode : plan.config.mode = .Feedback
    · obtain ⟨_, runtime, flows, caches, is, dense, _, aims, _⟩ := table.feedback mode
      exact ⟨flows, caches, runtime, is, dense, aims⟩
    · obtain ⟨runtime, is⟩ := Option.isSome_iff_exists.mp table.live
      obtain ⟨flows, caches, dense, _, aims, _⟩ := (table.other mode).steered plan runtime (by rw [table.net]; exact has) is
      exact ⟨flows, caches, runtime, is, dense, aims⟩
  have at' := congrArg (·[(UScalar.cast .Usize flow).val]?) aims
  simp only [List.getElem?_map] at at'
  unfold entryOf at entry
  rw [entry] at at'
  obtain ⟨f, found, eq⟩ := Option.map_eq_some_iff.mp at'
  exact ⟨f, by simp only [entryNow, is, Option.bind_some, dense, found], eq⟩

theorem SprayTable.rested (table : SprayTable im plan T x) (rests : SprayRests x y) : SprayTable im plan T y where
  net := rests.1.trans table.net
  live := by rw [rests.2]; exact table.live
  feedback mode := (table.feedback mode).of rests.1 rests.2
  other mode := (table.other mode).of rests.1 rests.2

theorem Injected.draws {now : U64} {asks : Asks} (table : SprayTable im plan now.val x) (woven : Woven im plan) (has : im.spray = some plan)
    {packet : image.PacketDescriptor} (sprayed : sprays im packet = true) (none' : choiceNow x packet.id = none) (h : Injected now asks packet x y) :
    Enters im plan now asks packet x y := by
  obtain ⟨z, w, rests, run, moves⟩ := h
  have table := table.rested rests
  have none' : choiceNow z packet.id = none := by unfold choiceNow at none' ⊢; rw [rests.2]; exact none'
  obtain ⟨_, plan', g, has', entry, routed⟩ := sprays_iff.mp sprayed
  cases has.symm.trans has'
  obtain ⟨f, here, eq⟩ := table.entry has entry
  have routed : usesPaths f = true := (congrArg Prod.fst eq).trans routed
  obtain ⟨after, does, _⟩ := (SprayMove.inject packet _ run : SprayMove now asks z w).stepped table woven has
  have does : Injection im plan now.val z w packet.flow packet.id (.Ok ()) := by
    by_cases mode : plan.config.mode = .Feedback
    · have does := (feedback_injected (table.feedback mode) has mode run).2
      by_cases plain : f.plb = none
      · obtain ⟨f', value, selected⟩ := does.selected none' here routed plain
        exact .draws f f' value (selected.draw mode)
      · obtain ⟨value, labelled⟩ := does.labelled none' here routed plain
        exact .draws f f value labelled.draw
    · exact (other_injected table woven has mode run).2.1
  cases does with
  | rests idle =>
    rcases idle with has | off
    · exact absurd none' has
    · exact absurd routed (off f here)
  | draws f f' value draw => exact ⟨z, w, f, f', value, rests, run, draw, (moves.stepped after woven has).2.1⟩

/-- **The call notes the congestion that `packet` tells of.** Before the note the sprayer does not change. In the mode `Feedback` the specification blocks
    `value` for the flow of the packet (`onMarkedFeedback`). In the other modes the note does nothing. The rest of the call takes further steps. -/
def Hears (im : image.SimulationImage) (plan : spray.SprayImage) (now : U64) (asks : Asks) (packet : image.PacketDescriptor) (value : U32) (x y : scalar.TransitionState) : Prop :=
  ∃ z w, SprayRests x z ∧ z.spray_record_marked_feedback packet.flow now value = ok (.Ok (), w) ∧
    (plan.config.mode = .Feedback → ∃ f f', entryNow z packet.flow = some f ∧ entryNow w packet.flow = some f' ∧
      onMarkedFeedback plan.config.entropy_count.val plan.config.hold_ns.val now.val value.val (stateOf f) = some (stateOf f')) ∧
    (plan.config.mode ≠ .Feedback → w = z) ∧ SpraySteps im plan now asks w y

theorem Heard.hears {now : U64} {asks : Asks} {packet : image.PacketDescriptor} {value : U32} (table : SprayTable im plan now.val x) (woven : Woven im plan)
    (has : im.spray = some plan) (sprayed : ∃ g, entryOf plan packet.flow = some g ∧ usesPaths g = true) (heard : asks.note packet.flow value)
    (h : Heard now asks packet value x y) : Hears im plan now asks packet value x y := by
  obtain ⟨z, w, rests, run, moves⟩ := h
  have table := table.rested rests
  obtain ⟨g, entry, routed⟩ := sprayed
  obtain ⟨f, here, eq⟩ := table.entry has entry
  obtain ⟨after, does, _⟩ := (SprayMove.note packet.flow value _ heard run : SprayMove now asks z w).stepped table woven has
  refine ⟨z, w, rests, run, fun mode => ?_, fun mode => ?_, (moves.stepped after woven has).2.1⟩
  · cases (feedback_noted (table.feedback mode) has mode run).2 with
    | rests off => exact absurd ((congrArg Prod.fst eq).trans routed) (off f here)
    | learns f f' was is _ spec => exact ⟨f, f', was, is, spec⟩
  · have run := run
    unfold scalar.TransitionState.spray_record_marked_feedback at run
    simp only [table.net, has] at run
    split at run
    · obtain ⟨_, _, run⟩ := Completion.bound run
      split at run <;> exact (congrArg Prod.snd (Completion.same run)).symm
    cases kind : plan.config.mode with
    | Feedback => exact absurd kind mode
    | _ =>
      simp [kind, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        spray.SprayMode.Insts.CoreCmpPartialEqSprayMode.eq] at run
      rw [ite_eq_right (by decide)] at run
      exact (congrArg Prod.snd (Completion.same run)).symm

/-- **The call stores a reply to `packet`, and after the call the reply has the choice `value`.** -/
def Replied (im : image.SimulationImage) (plan : spray.SprayImage) (now : U64) (asks : Asks) (node : image.NodeDescriptor) (packet : image.PacketDescriptor)
    (value : U32) (x y : scalar.TransitionState) : Prop :=
  ∃ reply u z, ReplyTo packet reply ∧ NextNumber x node reply.id ∧ SpraySteps im plan now asks x u ∧
    u.insert_packet reply (some now) = ok (.Ok (), z) ∧ SpraySteps im plan now asks z y ∧ choiceNow y reply.id = some value

/-- To store a packet does not touch the sprayer. -/
theorem inserted_rests {packet : image.PacketDescriptor} {at' : Option U64} : Yields (x.insert_packet packet at') fun a => SprayRests x a.2 := by
  unfold scalar.TransitionState.insert_packet
  repeat' first
    | exact Yields.ret ⟨rfl, rfl⟩
    | (refine Yields.skip ?_; intro a)

theorem Copied.replied {now : U64} {asks : Asks} {node : image.NodeDescriptor} {packet : image.PacketDescriptor} {value : U32}
    (table : SprayTable im plan now.val x) (woven : Woven im plan) (has : im.spray = some plan)
    (asked : ∀ reply, ReplyTo packet reply → NextNumber x node reply.id → asks reply value)
    (h : Copied now asks node packet value x y) : Replied im plan now asks node packet value x y := by
  obtain ⟨reply, u, z, w, answers, number, before, insert, copy, after⟩ := h
  obtain ⟨table1, steps1, _⟩ := before.stepped table woven has
  have table2 := table1.rested (inserted_rests _ insert)
  have move : SprayMove now asks z w := .copy reply value (asked reply answers number) ⟨u, insert⟩ copy
  obtain ⟨table3, step, _⟩ := move.stepped table2 woven has
  have weaker : silent.Weaker asks := ⟨nofun, nofun, nofun, nofun⟩
  refine ⟨reply, u, z, answers, number, steps1, insert, ?_, ?_⟩
  · exact ((SprayMoves.trans (.step .refl move) (after.mono weaker)).stepped table2 woven has).2.1
  · have now' : choiceNow w reply.id = some value := by
      obtain ⟨runtime, sprayer, inv⟩ := table2.choices
      unfold scalar.TransitionState.install_spray_choice at copy
      rw [sprayer] at copy
      dsimp only at copy
      obtain ⟨⟨_, ps⟩, put, copy⟩ := Completion.bound copy
      obtain ⟨t, stored, _, view, _⟩ := store_insert choiceInst choiceCopy choiceOf choice_reads runtime.packets inv ⟨reply.id, value⟩
        (store_insert_room choiceInst choiceCopy choiceOf choice_reads runtime.packets inv ⟨reply.id, value⟩ put)
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Completion.same (put.symm.trans stored))
      cases Completion.same copy
      simp only [choiceNow, Option.bind_some]
      rw [view]; simp [StoreSpec.Map.put, choiceOf]
    rcases after.choice_stays table3 woven has now' with stays | ⟨_, _, _, writes, _⟩
    · exact stays
    · cases writes with
      | drops may => exact may.elim
      | copies _ _ _ asked => exact asked.elim

theorem Replies.data {SWIFT : Bool} {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} (h : Replies SWIFT x node parent packet) :
    HostArm.forward packet.kind = true := by
  cases h with
  | tcp kind => rw [kind]; rfl
  | selective kind => rw [kind]; rfl
  | trimmed kind => rw [kind]; rfl
  | swift kind => rw [kind]; rfl

end DispatchProof.OnSpec
