import Proof.Dispatch.OnSpec.SprayDraw
import Proof.Dispatch.OnSpec.SprayFeedbackRun

/-! # Spraying in a run of the shipped driver, in all four modes

`nextChoice` is the selection of the specification for a flow, with one case for each mode: `selectRandom`, `selectPermute`,
`selectEcmp` and `selectFeedback`. `spraying_on_spec` is the theorem about a run of an accepted image: each call of the run changes the
sprayer only by steps of the specification, each choice of the run is one of the specification, and the path of a packet is the one that
the specification gives to its choice.

`SprayMove.stepped` proves this of one change of the sprayer. In the mode `Feedback` it takes the theorems of
[SprayFeedback.lean](SprayFeedback.lean). The other modes read no time and no note, so what a run keeps of the sprayer is only that it is
well formed (`Choosing`). -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open SprayProof SpraySpec
open Model Completion SwitchArm Assembly Start
open HostArm (decodes sprays pathsOf)
open StoreProof (StoreInv store_get store_insert store_insert_room)

variable {im : image.SimulationImage} {plan : spray.SprayImage} {T : Nat} {x y : scalar.TransitionState}

/-- **The next choice of a flow in the specification**, at the time `now`, and the state of the flow after it. There is one case for each
    mode. Only the mode `Feedback` reads the time and the blocked values. The other modes only count the choices of the flow. -/
def nextChoice (im : image.SimulationImage) (plan : spray.SprayImage) (now : Nat) (f : spray.SprayFlowState) : Option (Nat × FeedbackState) :=
  match plan.config.mode with
  | .Random => (pathCount plan f).bind fun m =>
      (selectRandom im.seed.val f.flow_key.val m f.send_ordinal.val).map fun a => (a.1, { stateOf f with sendOrdinal := a.2 })
  | .Permute => (pathCount plan f).bind fun m =>
      (selectPermute im.seed.val f.flow_key.val m f.send_ordinal.val).map fun a => (a.1, { stateOf f with sendOrdinal := a.2 })
  | .Ecmp =>
      (selectEcmp im.seed.val f.flow_key.val plan.config.entropy_count.val f.send_ordinal.val).map fun a => (a.1, { stateOf f with sendOrdinal := a.2 })
  | .Feedback => selectFeedback im.seed.val f.flow_key.val plan.config.entropy_count.val plan.config.saturated_pct.val now (stateOf f)

/-- **What a run keeps of the sprayer**, at the time `T`. -/
structure SprayTable (im : image.SimulationImage) (plan : spray.SprayImage) (T : Nat) (x : scalar.TransitionState) : Prop where
  net : x.image = im
  live : x.spray.isSome = true
  feedback : plan.config.mode = .Feedback → FeedbackTable im plan T x
  other : plan.config.mode ≠ .Feedback → Choosing x

theorem SprayTable.later {T' : Nat} (h : SprayTable im plan T x) (le : T ≤ T') : SprayTable im plan T' x :=
  { h with feedback := fun mode => (h.feedback mode).later le }

/-- **The specification draws `value` for the next packet of a flow**: `f` and `f'` are the entries of the flow before and after, and the
    packet `payload` has the value. No other flow changes. -/
structure Draw (im : image.SimulationImage) (plan : spray.SprayImage) (now : Nat) (x y : scalar.TransitionState) (flow : event.FlowId)
    (payload : event.PayloadId) (f f' : spray.SprayFlowState) (value : U32) : Prop where
  was : entryNow x flow = some f
  is : entryNow y flow = some f'
  aims : aim f' = aim f
  spec : nextChoice im plan now f = some (value.val, stateOf f')
  drawn : choiceNow y payload = some value
  others : ∀ other : event.FlowId, UScalar.cast .Usize other ≠ UScalar.cast .Usize flow → entryNow y other = entryNow x other

/-- **What an injection does**, for each result of the shipped call. -/
inductive Injection (im : image.SimulationImage) (plan : spray.SprayImage) (now : Nat) (x y : scalar.TransitionState) (flow : event.FlowId)
    (payload : event.PayloadId) : core.result.Result Unit scalar.ExecutionError → Prop
  /-- The packet has a choice already, or its flow is not sprayed. No flow changes. -/
  | rests (none' : choiceNow x payload ≠ none ∨ ∀ f, entryNow x flow = some f → f.routed ≠ true)
      (all : ∀ flow, entryNow y flow = entryNow x flow) : Injection im plan now x y flow payload (.Ok ())
  /-- The specification draws a value, and the packet has it. -/
  | draws (f f' : spray.SprayFlowState) (value : U32) (draw : Draw im plan now x y flow payload f f' value) :
      Injection im plan now x y flow payload (.Ok ())
  /-- The specification draws no value, and the call returns an error. -/
  | refuses (f : spray.SprayFlowState) (was : entryNow x flow = some f) (spec : nextChoice im plan now f = none)
      (e : scalar.ExecutionError) : Injection im plan now x y flow payload (.Err e)

/-- **What one change of the sprayer does at the time `now`**, in the words of the specification. -/
inductive SprayStep (im : image.SimulationImage) (plan : spray.SprayImage) (now : U64) (x y : scalar.TransitionState) : Prop
  /-- No flow changes: the sprayer is the same, a packet leaves, or a reply gets a copy of a choice. -/
  | rests (all : ∀ flow, entryNow y flow = entryNow x flow)
      (call : y.spray = x.spray ∨ ∃ p, scalar.TransitionState.drop_spray_choice x p = ok y ∨
        ∃ value, scalar.TransitionState.install_spray_choice x p value = ok y)
  | injects (packet : image.PacketDescriptor) (r) (run : scalar.TransitionState.spray_commit_injection x packet.flow packet.id now = ok (r, y))
      (does : Injection im plan now.val x y packet.flow packet.id r)
  /-- Only the mode `Feedback` learns from a congestion note. In the other modes the shipped call does nothing. -/
  | notes (flow : event.FlowId) (value : U32) (r) (run : scalar.TransitionState.spray_record_marked_feedback x flow now value = ok (r, y))
      (learns : plan.config.mode = .Feedback → Notes plan now.val x y flow value r)
      (ignores : plan.config.mode ≠ .Feedback → r = .Ok () ∧ y = x)

/-- **Where the choice of a packet comes from**: the specification drew it at an injection of this packet, or it is a copy for a reply. -/
inductive DrawnBy (im : image.SimulationImage) (plan : spray.SprayImage) (now : U64) (p : event.PayloadId) (value : U32) : Prop
  | drawn {z w : scalar.TransitionState} {packet : image.PacketDescriptor} {f f' : spray.SprayFlowState} (is : packet.id = p)
      (table : SprayTable im plan now.val z) (draw : Draw im plan now.val z w packet.flow p f f' value)
      (run : scalar.TransitionState.spray_commit_injection z packet.flow p now = ok (.Ok (), w))
  | copied {z w : scalar.TransitionState} (run : scalar.TransitionState.install_spray_choice z p value = ok w)

/-! ## The mode `Feedback` -/

theorem Selected.draw {now : Nat} {flow : event.FlowId} {payload : event.PayloadId} {f f' : spray.SprayFlowState} {value : U32}
    (feedback : plan.config.mode = .Feedback) (h : Selected im plan now x y flow payload f f' value) : Draw im plan now x y flow payload f f' value :=
  ⟨h.was, h.is, h.aims, by unfold nextChoice; rw [feedback]; exact h.spec, h.drawn, h.others⟩

theorem Does.step {now : U64} (feedback : plan.config.mode = .Feedback) (h : Does im plan now x y) : SprayStep im plan now x y := by
  cases h with
  | rests all call => exact .rests all call
  | notes flow value r run does => exact .notes flow value r run (fun _ => does) fun other => absurd feedback other
  | injects packet r run does =>
    refine .injects packet r run ?_
    cases does with
    | rests none' all => exact .rests none' all
    | selects f f' value selected => exact .draws f f' value (selected.draw feedback)
    | refuses f was spec e => exact .refuses f was (by unfold nextChoice; rw [feedback]; exact spec) e

theorem FeedbackTable.whole (feedback : plan.config.mode = .Feedback) (h : FeedbackTable im plan T x) : SprayTable im plan T x :=
  ⟨h.net, by obtain ⟨_, _, _, _, is, _⟩ := h; rw [is]; rfl, fun _ => h, fun other => absurd feedback other⟩

/-! ## The other modes -/

/-- **An injection in the modes `Random`, `Permute` and `Ecmp`.** The state stays well formed, the packet gets the choice of the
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
    refine ⟨⟨rfl, rfl, fun mode => absurd mode other, fun _ => ⟨fun _ eq => by cases eq; exact inv, .kept (x := x) rfl ?_ choosing.steered⟩⟩,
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
      choosing.steered.wrote has sprayer dense rfl rfl (put f' c') atF atC aim' valid⟩⟩, ?_⟩
    obtain ⟨flows', caches', eq, set, _⟩ := put f' c'
    refine ⟨by simp only [entryNow, Option.bind_some, eq, set, List.getElem?_set_self inF], fun other ne => ?_⟩
    have ne : (UScalar.cast .Usize flow).val ≠ (UScalar.cast .Usize other).val := fun eq => ne (UScalar.eq_of_val_eq eq.symm)
    simp only [entryNow, sprayer, Option.bind_some, eq, dense, set, List.getElem?_set_ne ne]
  dsimp only [uncurry] at run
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
  simp only [lift, bind_ok] at run
  obtain ⟨sw1, one, run⟩ := Completion.bound run
  obtain ⟨sw2, two, run⟩ := Completion.bound run
  obtain ⟨m, counted, run⟩ := Completion.bound run
  have count : ways plan f = ok m := by unfold ways; rw [one, two, bind_ok, bind_ok, counted]
  obtain ⟨g, atG, aimG⟩ := (aimed aims _).2 f atF
  obtain ⟨routed', _, src, dst⟩ : g.routed = f.routed ∧ g.flow_key = f.flow_key ∧ g.src_slot = f.src_slot ∧ g.dst_slot = f.dst_slot := by
    simpa [aim] using aimG
  have paths : pathCount plan f = some m.val :=
    ways_counted woven.joined.wired (by rw [← src, ← dst]; exact woven.charted.slots g (List.mem_of_getElem? atG) (routed'.trans routed)) count
  -- The specification draws no value.
  have refused : ∀ {c' : spray.SprayEpochCache} (e : scalar.ExecutionError), nextChoice x.image plan now.val f = none →
      (∀ m, Permutes plan f m → CacheValid x.image.seed.val f.flow_key.val m.val c') → r = .Err e →
      y = { x with spray := some { runtime with flows := back (some (f, c')) } } → SprayTable x.image plan T y ∧
      Injection x.image plan now.val x y flow payload r ∧
      ∀ p value, Held y p value → Held x p value ∨ payload = p ∧ r = .Ok () ∧ ∃ f f', Draw x.image plan now.val x y flow p f f' value := by
    rintro c' e spec valid rfl rfl
    exact ⟨(table inv rfl valid).1, .refuses f here spec e, fun _ _ h => .inl (back' _ _ _ h)⟩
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
      ⟨here, is', rfl, spec, by simp only [choiceNow, Option.bind_some]; rw [view]; simp [StoreSpec.Map.put, choiceOf], others⟩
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
  cases mode : plan.config.mode with
  | Feedback => exact absurd mode other
  | Random =>
    simp only [mode] at run
    obtain ⟨o2, picked, run⟩ := Completion.bound run
    obtain ⟨res, ran, spec⟩ := select_random_refines x.image.seed f.flow_key m f.send_ordinal
    obtain rfl := Completion.same (ran.symm.trans picked)
    have spec' : nextChoice x.image plan now.val f = res.map fun p => (p.1.val, { stateOf f with sendOrdinal := p.2.val }) := by
      simp only [nextChoice, mode, paths, Option.bind_some, ← spec, Option.map_map]; rfl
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
      exact drew spec' valid insert rfl rfl
  | Permute =>
    simp only [mode] at run
    obtain ⟨⟨o2, c'⟩, picked, run⟩ := Completion.bound run
    obtain ⟨res, c2, ran, spec, valid⟩ := select_permute_refines x.image.seed f.flow_key m f.send_ordinal c (cached _ f c m atF atC (.inl ⟨mode, count⟩))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Completion.same (ran.symm.trans picked))
    have spec' : nextChoice x.image plan now.val f = res.map fun p => (p.1.val, { stateOf f with sendOrdinal := p.2.val }) := by
      simp only [nextChoice, mode, paths, Option.bind_some, ← spec, Option.map_map]; rfl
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
      exact drew spec' valid insert rfl rfl
  | Ecmp =>
    simp only [mode] at run
    obtain ⟨⟨o2, c'⟩, picked, run⟩ := Completion.bound run
    obtain ⟨res, c2, ran, spec, valid⟩ := select_ecmp_refines x.image.seed f.flow_key plan.config.entropy_count f.send_ordinal c
      (cached _ f c _ atF atC (.inr ⟨mode, rfl⟩))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Completion.same (ran.symm.trans picked))
    have spec' : nextChoice x.image plan now.val f = res.map fun p => (p.1.val, { stateOf f with sendOrdinal := p.2.val }) := by
      simp only [nextChoice, mode, ← spec, Option.map_map]; rfl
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
      exact drew spec' valid insert rfl rfl

/-! ## One change of the sprayer, in each mode -/

/-- **Each change of the sprayer at the time `now` is a step of the specification**, in each mode. It keeps the table, and each new choice
    comes from the specification or is a copy for a reply. -/
theorem SprayMove.stepped {now : U64} (table : SprayTable im plan now.val x) (woven : Woven im plan) (has : im.spray = some plan)
    (move : SprayMove now x y) : SprayTable im plan now.val y ∧ SprayStep im plan now x y ∧
      ∀ p value, Held y p value → Held x p value ∨ DrawnBy im plan now p value := by
  by_cases mode : plan.config.mode = .Feedback
  · have before := table.feedback mode
    obtain ⟨after, does⟩ := move.on_spec before has mode
    refine ⟨after.whole mode, does.step mode, fun p value held => (move.origin before has mode held).imp_right fun origin => ?_⟩
    cases origin with
    | selected is before selected run => exact .drawn is (before.whole mode) (selected.draw mode) run
    | copied run => exact .copied run
  have whole := table
  obtain ⟨net, live, _, choosing⟩ := table
  have choosing := choosing mode
  obtain ⟨runtime, sprayer⟩ := Option.isSome_iff_exists.mp live
  have inv := choosing.table runtime sprayer
  have still : ∀ {ps list}, StoreInv choiceOf ps → y = { x with spray := some { runtime with packets := ps, departed := list } } →
      SprayTable im plan now.val y ∧ ∀ flow, entryNow y flow = entryNow x flow := by
    rintro ps list inv' rfl
    exact ⟨⟨net, rfl, fun eq => absurd eq mode, fun _ => ⟨fun _ eq => by cases eq; exact inv', .kept (x := x) rfl (by rw [sprayer]; rfl) choosing.steered⟩⟩,
      fun _ => by simp only [entryNow, sprayer, Option.bind_some]⟩
  cases move with
  | still net' eq =>
    exact ⟨⟨net'.trans net, by rw [eq]; exact live, fun is => absurd is mode, fun _ => choosing.of net' eq⟩,
      .rests (fun _ => by unfold entryNow; rw [eq]) (.inl eq), fun _ _ h => .inl (by unfold Held choiceNow at h ⊢; rw [eq] at h; exact h)⟩
  | inject packet r run =>
    obtain ⟨after, does, held⟩ := other_injected whole woven has mode run
    refine ⟨after, .injects packet r run does, fun p value h => (held p value h).imp_right ?_⟩
    rintro ⟨rfl, rfl, f, f', draw⟩
    exact .drawn rfl whole draw run
  | note flow value r run =>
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
    exact ⟨idle.2 ▸ whole, .notes flow value r run (fun is => absurd is mode) fun _ => idle, fun _ _ h => .inl (idle.2 ▸ h)⟩
  | drop payload run =>
    obtain ⟨⟨_, _, eq, inv'⟩, held⟩ := dropped_held sprayer inv run
    obtain ⟨after, all⟩ := still inv' eq
    exact ⟨after, .rests all (.inr ⟨payload, .inl run⟩), fun p value h => .inl (held p value h)⟩
  | copy payload v run =>
    obtain ⟨⟨_, eq, inv'⟩, held⟩ := copied_held sprayer inv run
    obtain ⟨after, all⟩ := still inv' eq
    refine ⟨after, .rests all (.inr ⟨payload, .inr ⟨v, run⟩⟩), fun p value h => (held p value h).imp_right ?_⟩
    rintro ⟨rfl, rfl⟩
    exact .copied run

/-- Steps of the specification one after the other, each from a good table. -/
inductive SpraySteps (im : image.SimulationImage) (plan : spray.SprayImage) (now : U64) (x : scalar.TransitionState) : scalar.TransitionState → Prop
  | refl : SpraySteps im plan now x x
  | step {z y} (before : SpraySteps im plan now x z) (table : SprayTable im plan now.val z) (does : SprayStep im plan now z y) :
      SpraySteps im plan now x y

theorem SprayMoves.stepped {now : U64} (table : SprayTable im plan now.val x) (woven : Woven im plan) (has : im.spray = some plan)
    (chain : SprayMoves now x y) : SprayTable im plan now.val y ∧ SpraySteps im plan now x y ∧
      ∀ p value, Held y p value → Held x p value ∨ DrawnBy im plan now p value := by
  induction chain with
  | refl => exact ⟨table, .refl, fun _ _ => .inl⟩
  | step _ move ih =>
    obtain ⟨before, steps, held⟩ := ih
    obtain ⟨after, does, new⟩ := move.stepped before woven has
    exact ⟨after, .step steps before does, fun p value h => (new p value h).elim (held p value) .inr⟩

/-! ## The run -/

variable {HeapT M A Y : Type} {c : Containers HeapT M A} {d : Driver A Rust Y}

/-- **`new` gives an accepted image a good table**, whatever the time of the first event is. -/
theorem spray_start {mode : scalar.ObservationMode} {x : Rust} (woven : Woven im plan) (has : im.spray = some plan)
    (valid : plan.config.mode = .Feedback → spray.config_valid plan.config = ok true ∧ Unblocked plan)
    (few : plan.packet_choices.val.length ≤ 2 ^ 30) (run : scalar.TransitionState.new im mode = ok (.Ok x)) : SprayTable im plan 0 x := by
  obtain ⟨net, runtime, made, sprayer⟩ := new_runtime has run
  refine ⟨net, by rw [sprayer]; rfl, fun feedback => feedback_start woven has feedback (valid feedback).1 (valid feedback).2 few run, fun _ => ?_⟩
  obtain ⟨inv, caches, dense, size, off⟩ := runtime_flows few made
  refine ⟨fun _ eq => ?_, fun plan' _ is eq => ?_⟩
  · cases sprayer.symm.trans eq; exact inv
  · cases sprayer.symm.trans eq
    cases has.symm.trans (net ▸ is)
    exact ⟨_, caches, dense, size, rfl, fun i f c m _ atC _ on => by rw [off c (List.mem_of_getElem? atC)] at on; cases on⟩

/-- **One call of the dispatcher.** The driver gives the state `z`, whose table is good at the time of the event, to the dispatcher. The call
    leads to the state `next` by steps of the specification at this time. -/
def SprayCall (d : Driver A Rust Y) (im : image.SimulationImage) (plan : spray.SprayImage) (visit : Visit HeapT M Rust) : Prop :=
  ∃ z next node handler old ts ts', d.ops.dispatch_into z node handler visit.parent old = ok (.Ok (), visit.shown, visit.children) ∧
    d.ops.take_timers_into visit.shown ts = ok (next, ts') ∧
    SprayTable im plan visit.parent.key.time_ns.val z ∧ SpraySteps im plan visit.parent.key.time_ns z visit.shown ∧
    SpraySteps im plan visit.parent.key.time_ns z next

theorem calls_stepped {HPCC SPRAY SWIFT : Bool} (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT)
    (woven : Woven im plan) (has : im.spray = some plan) {q last : Queue HeapT M} {x final : Rust} {y : Y} {old ts}
    {log : List (Visit HeapT M Rust)} (calls : Calls c d q x y old ts log last final) :
    ∀ {T : Nat}, SprayTable im plan T x → (∀ v ∈ log, T ≤ v.parent.key.time_ns.val) →
      log.Pairwise (fun v w => v.parent.key.time_ns.val ≤ w.parent.key.time_ns.val) →
      (∀ v ∈ log, SprayCall d im plan v) ∧
      ∀ i visit, log[i]? = some visit → ∀ p value, Held visit.shown p value →
        Held x p value ∨ ∃ (j : Nat) (u : _), j ≤ i ∧ log[j]? = some u ∧ DrawnBy im plan u.parent.key.time_ns p value := by
  induction calls with
  | done => exact fun _ _ _ => ⟨fun _ mem => absurd mem List.not_mem_nil, fun i visit at' => by simp at at'⟩
  | @step q x y old timers a popped node h shown children y' next requests mid out rest last final _ _ _ dispatch _ take _ _ _ ih =>
    intro T table low sorted
    obtain ⟨first, sorted⟩ := List.pairwise_cons.mp sorted
    have here := table.later (low _ List.mem_cons_self)
    have dispatch' := dispatch
    have take' := take
    rw [ops] at dispatch' take'
    have moved := dispatch_moves dispatch'
    obtain ⟨net, same'⟩ := taken_still take'
    obtain ⟨_, steps, made⟩ := moved.stepped here woven has
    obtain ⟨after, steps', _⟩ := (moved.still net same').stepped here woven has
    obtain ⟨each, later⟩ := ih after first sorted
    refine ⟨List.forall_mem_cons.mpr ⟨⟨x, next, node, h, old, timers, requests, dispatch, take, here, steps, steps'⟩, each⟩, fun i visit at' p value held => ?_⟩
    cases i with
    | zero =>
      obtain rfl := Option.some.inj at'
      exact (made p value held).imp_right fun o => ⟨0, _, le_rfl, rfl, o⟩
    | succ i =>
      rcases later i visit at' p value held with old | ⟨j, u, le, there, o⟩
      · exact (made p value (by unfold Held choiceNow at old ⊢; rw [← same']; exact old)).imp_right fun o => ⟨0, _, Nat.zero_le _, rfl, o⟩
      · exact .inr ⟨j + 1, u, by omega, there, o⟩

/-! ## The paths -/

variable {r : Setting HeapT M A Y}

/-- **The path that the engine decodes for a stored packet is the path of the run, and it is `packetLinks` of the choice that the sprayer
    holds for the packet.** -/
theorem held_path (on : r.SPRAY = true) (woven : Woven r.net plan) (has : r.net.spray = some plan) {z : Rust} {t : MachineState Rows}
    (sync : Synced r.image r.shape z t) {packet : image.PacketDescriptor} {e : StoreSpec.Entry image.PacketDescriptor}
    (stored : SwitchArm.packets z packet.id.val = some e) (alike : Alike e.descriptor packet) {way : spray.DecodedPath}
    (run : decodes true z packet = ok (some way)) {value : U32} (drawn : drawnFor z packet.id = some value) :
    ∃ g, entryOf plan packet.flow = some g ∧ pathsOf r.values.chosen packet.id = some way ∧ Routes r.net plan g value way := by
  have still := (show r.During z t from by obtain ⟨_, _, _, _, inv⟩ := sync; exact inv.2.2.2.2.2.2.2).still
  have sprayed := HostArm.decoded_sprays run
  rw [Bool.and_eq_true, still.image] at sprayed
  obtain ⟨data, plan', g, has', entry, routed⟩ := sprays_iff.mp sprayed.2
  cases has.symm.trans has'
  obtain ⟨runtime, is⟩ := Option.isSome_iff_exists.mp (still.sprays.trans (by rw [has]; rfl))
  have leads' := run
  rw [decodes_choice still.choosing (by rw [still.image]; exact has) is data entry routed,
    show choiceAt runtime packet.id = some value by simpa only [drawnFor, is, Option.bind_some] using drawn, still.image] at leads'
  exact ⟨g, entry, fixed_path on sync stored alike run, OnSpec.routed woven (woven.charted.slots g (List.mem_of_getElem? entry) routed) leads'⟩

/-- A value that the specification draws in the modes `Random` and `Permute` is the number of a path. -/
theorem Draw.names {now : Nat} {flow : event.FlowId} {payload : event.PayloadId} {f f' : spray.SprayFlowState} {value : U32}
    (draw : Draw im plan now x y flow payload f f' value) (mode : plan.config.mode = .Random ∨ plan.config.mode = .Permute) :
    ∃ m, pathCount plan f = some m ∧ value.val < m := by
  have spec := draw.spec
  unfold nextChoice at spec
  rcases mode with mode | mode <;> simp only [mode] at spec
  · obtain ⟨m, count, spec⟩ := Option.bind_eq_some_iff.mp spec
    obtain ⟨a, spec, eq⟩ := Option.map_eq_some_iff.mp spec
    refine ⟨m, count, ?_⟩
    rw [← show a.1 = value.val from congrArg Prod.fst eq]
    unfold selectRandom at spec
    split at spec
    · cases spec
    · rename_i more
      have : 0 < m := by simp at more; omega
      cases spec
      dsimp only
      split
      · exact this
      · exact Nat.mod_lt _ this
  · obtain ⟨m, count, spec⟩ := Option.bind_eq_some_iff.mp spec
    obtain ⟨a, spec, eq⟩ := Option.map_eq_some_iff.mp spec
    refine ⟨m, count, ?_⟩
    rw [← show a.1 = value.val from congrArg Prod.fst eq]
    unfold selectPermute at spec
    split at spec
    · cases spec
    · rename_i more
      cases spec
      exact permute_lt (by simp at more; omega)

/-- **An injected packet has the path of its choice**, in each mode. The packet gets its choice at an injection from `z` to `w`. In the later
    state `y` it is stored and has the same choice. Then the run has a path for it, `packetLinks` of the choice. -/
theorem drawn_path (on : r.SPRAY = true) (woven : Woven r.net plan) (has : r.net.spray = some plan) {now : Nat} {z w : scalar.TransitionState}
    (table : SprayTable r.net plan T z) {packet : image.PacketDescriptor} {f f' : spray.SprayFlowState} {value : U32}
    (draw : Draw r.net plan now z w packet.flow packet.id f f' value) {y : Rust} {t : MachineState Rows}
    (sync : Synced r.image r.shape y t) {e : StoreSpec.Entry image.PacketDescriptor} (stored : SwitchArm.packets y packet.id.val = some e)
    (alike : Alike e.descriptor packet) (sprayed : sprays r.net packet = true) (kept : drawnFor y packet.id = some value) :
    ∃ way, pathsOf r.values.chosen packet.id = some way ∧ Routes r.net plan f value way := by
  have eq : ∀ g, entryOf plan packet.flow = some g → aim f = aim g := by
    intro g entry
    obtain ⟨flows, caches, runtime, is, dense, aims⟩ : ∃ flows caches runtime, z.spray = some runtime ∧ runtime.flows = .Dense flows caches ∧
        flows.val.map aim = plan.flows.val.map aim := by
      by_cases mode : plan.config.mode = .Feedback
      · obtain ⟨_, runtime, flows, caches, is, dense, _, aims, _⟩ := table.feedback mode
        exact ⟨flows, caches, runtime, is, dense, aims⟩
      · obtain ⟨runtime, is⟩ := Option.isSome_iff_exists.mp table.live
        obtain ⟨flows, caches, dense, _, aims, _⟩ := (table.other mode).steered plan runtime (by rw [table.net]; exact has) is
        exact ⟨flows, caches, runtime, is, dense, aims⟩
    have was := draw.was
    simp only [entryNow, is, Option.bind_some, dense] at was
    obtain ⟨g', at', same'⟩ := (aimed aims _).2 f was
    unfold entryOf at entry
    cases entry.symm.trans at'
    exact same'.symm
  obtain ⟨g, way, entry, path, routes⟩ := path_of_choice on woven has sync stored alike sprayed kept fun g m entry count mode => by
    obtain ⟨n, count', less⟩ := draw.names mode
    obtain ⟨data, plan', g', has', entry', routed⟩ := sprays_iff.mp sprayed
    cases has.symm.trans has'
    cases entry.symm.trans entry'
    have there := ways_counted woven.joined.wired (woven.charted.slots g (List.mem_of_getElem? entry) routed) count
    have : pathCount plan f = pathCount plan g := by
      obtain ⟨_, _, src, dst⟩ : f.routed = g.routed ∧ f.flow_key = g.flow_key ∧ f.src_slot = g.src_slot ∧ f.dst_slot = g.dst_slot := by
        simpa [aim] using eq g entry
      unfold pathCount; rw [src, dst]
    rw [this, there] at count'
    cases count'; exact less
  exact ⟨way, path, routes.aimed (eq g entry)⟩

/-- **Spraying is on its specification in a whole run, in each of the four modes.** The image is an accepted one, `new` made the first state from it,
    and in the mode `Feedback` no value is blocked at the start.

    * Each call of the run changes the sprayer only by steps of the specification at the time of its event. An injection takes the value of
      `nextChoice`, which has one case for each mode, and a congestion note is `onMarkedFeedback` in the mode `Feedback` and nothing in the others.
    * Let the sprayer hold a choice for the packet `p` after the call `i`. Then the image has this choice, or at this call or an earlier one the
      specification drew it for the packet, or it was copied for a reply.
    * If the engine decodes a path for the stored packet in this state, it is the path of the run for this packet, and it is `packetLinks` of
      the choice. -/
theorem spraying_on_spec (on : r.SPRAY = true) {HPCC SPRAY SWIFT : Bool}
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT)
    (woven : Woven r.net plan) (has : r.net.spray = some plan) (few : plan.packet_choices.val.length ≤ 2 ^ 30)
    (valid : plan.config.mode = .Feedback → spray.config_valid plan.config = ok true ∧ Unblocked plan)
    {S : StateFamily} {net : SimulationImage S} {body : Body S} {v : View S Rust}
    {mode : scalar.ObservationMode} {q last : Queue HeapT M} {before after : MachineState S} {x final : Rust} {y : Y}
    {log : List (Visit HeapT M Rust)} {frames : List (Frame S)}
    (made : scalar.TransitionState.new r.net mode = ok (.Ok x)) (run : Execution c d net body v q before x y last final log frames after) :
    (∀ visit ∈ log, SprayCall d r.net plan visit) ∧
    ∀ i visit, log[i]? = some visit → ∀ p value, drawnFor visit.shown p = some value →
      (⟨p, value⟩ ∈ plan.packet_choices.val ∨
        ∃ (j : Nat) (u : _), j ≤ i ∧ log[j]? = some u ∧ DrawnBy r.net plan u.parent.key.time_ns p value) ∧
      ∀ (z : Rust) (t : MachineState Rows) (packet : image.PacketDescriptor) (e : StoreSpec.Entry image.PacketDescriptor) (way : spray.DecodedPath),
        Synced r.image r.shape z t → z.spray = visit.shown.spray → packet.id = p → SwitchArm.packets z p.val = some e →
        Alike e.descriptor packet → decodes true z packet = ok (some way) →
        ∃ g, entryOf plan packet.flow = some g ∧ pathsOf r.values.chosen p = some way ∧ Routes r.net plan g value way := by
  obtain ⟨each, held⟩ := calls_stepped ops woven has run.calls (spray_start woven has valid few made) (fun _ _ => Nat.zero_le _) (times_sorted run)
  refine ⟨each, fun i visit at' p value drawn => ⟨(held i visit at' p value (drawn_held drawn)).imp_left (first_held has few made), ?_⟩⟩
  rintro z t packet e way sync sprayer rfl stored alike decoded
  exact held_path on woven has sync stored alike decoded (by unfold drawnFor at drawn ⊢; rw [sprayer]; exact drawn)

end DispatchProof.OnSpec
