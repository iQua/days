import Proof.Dispatch.OnSpec.SprayAnswers
import Proof.Dispatch.OnSpec.SprayOrder
import Proof.Dispatch.OnSpec.SprayFeedbackRun

/-! # Spraying in a run of the shipped driver, in all four modes

`nextChoice` is the selection of the specification for a flow, with one case for each mode: `selectRandom`, `selectPermute`,
`selectEcmp` and `selectFeedback`. `spraying_on_spec` is the theorem about a run of an accepted image: each call of the run changes the
sprayer only by steps of the specification, each choice of the run is one of the specification, and the path of a packet is the one that
the specification gives to its choice. The packets that each call draws for, and their order, come from the record of the call
([SprayOrder.lean](SprayOrder.lean)).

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

/-- **The specification draws `value` for the next packet of a flow**: `f` and `f'` are the entries of the flow before and after. The
    packet `payload` had no choice, and now it has the value. No other flow changes. -/
structure Draw (im : image.SimulationImage) (plan : spray.SprayImage) (now : Nat) (x y : scalar.TransitionState) (flow : event.FlowId)
    (payload : event.PayloadId) (f f' : spray.SprayFlowState) (value : U32) : Prop where
  fresh : choiceNow x payload = none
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
  /-- The specification draws no value, no flow counts a choice, and the call returns an error. -/
  | refuses (f : spray.SprayFlowState) (was : entryNow x flow = some f) (spec : nextChoice im plan now f = none)
      (counts : SameCounts x y) (blocks : KeepsBlocks now x y) (e : scalar.ExecutionError) : Injection im plan now x y flow payload (.Err e)

/-- **What one change of the sprayer does at the time `now`**, in the words of the specification. `asks` says which reply may get which choice, and
    which flow hears of congestion on which path. -/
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

/-- **The specification drew the choice `value` of the packet `p`**, at an injection of this packet at the time `now`. -/
inductive DrawnBy (im : image.SimulationImage) (plan : spray.SprayImage) (now : U64) (p : event.PayloadId) (value : U32) : Prop
  | drawn {z w : scalar.TransitionState} {packet : image.PacketDescriptor} {f f' : spray.SprayFlowState} (is : packet.id = p)
      (table : SprayTable im plan now.val z) (draw : Draw im plan now.val z w packet.flow p f f' value)
      (run : scalar.TransitionState.spray_commit_injection z packet.flow p now = ok (.Ok (), w))

/-! ## The mode `Feedback` -/

theorem Selected.draw {now : Nat} {flow : event.FlowId} {payload : event.PayloadId} {f f' : spray.SprayFlowState} {value : U32}
    (feedback : plan.config.mode = .Feedback) (h : Selected im plan now x y flow payload f f' value) : Draw im plan now x y flow payload f f' value :=
  ⟨h.fresh, h.was, h.is, h.aims, by unfold nextChoice; rw [feedback]; exact h.spec, h.drawn, h.others⟩

theorem Does.step {now : U64} {asks : Asks} (feedback : plan.config.mode = .Feedback) (h : Does im plan now asks x y) : SprayStep im plan now asks x y := by
  cases h with
  | rests all call => exact .rests all call
  | notes flow value r heard run does => exact .notes flow value r heard run (fun _ => does) fun other => absurd feedback other
  | injects packet r run does =>
    refine .injects packet r run ?_
    cases does with
    | rests none' all => exact .rests none' all
    | selects f f' value selected => exact .draws f f' value (selected.draw feedback)
    | refuses f was spec counts blocks e => exact .refuses f was (by unfold nextChoice; rw [feedback]; exact spec) counts blocks e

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
    obtain ⟨table', is', others⟩ := table (f' := f) (c' := c') inv rfl valid
    exact ⟨table', .refuses f here spec (.one here is' rfl others) (.one here is' (fun _ _ => le_rfl) others) e, fun _ _ h => .inl (back' _ _ _ h)⟩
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
      ⟨by simpa only [choiceNow, sprayer, Option.bind_some, Option.map_eq_none_iff] using free, here, is', rfl, spec, by simp only [choiceNow, Option.bind_some]; rw [view]; simp [StoreSpec.Map.put, choiceOf], others⟩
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
    | copied reply is asked => exact .inr ⟨reply, is, asked⟩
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

/-- **A reply gets the choice of the packet that it answers.** The host `node` has the state `x`, and `a` is the packet of its event. The state
    holds the choice `value` for the data packet `packet` of the event, and `reply` answers it, with the next packet number of the host. -/
structure CopyFor (x : scalar.TransitionState) (node : image.NodeDescriptor) (a : event.PayloadId) (packet reply : image.PacketDescriptor) (value : U32) : Prop where
  there : x.packet a = ok (.Ok packet)
  data : HostArm.forward packet.kind = true
  had : choiceNow x packet.id = some value
  answers : ReplyTo packet reply
  number : NextNumber x node reply.id

/-- **What the event of the call permits.** The host `node` has the state `z`, and `a` is the packet of its event. The reply to a data packet gets the
    choice of this packet (`CopyFor`). If the packet tells of congestion (`Congested`), its flow hears of it on the path of the choice of this packet. -/
def Permits (z : scalar.TransitionState) (node : image.NodeDescriptor) (a : event.PayloadId) : Asks where
  copy reply value := ∃ packet, CopyFor z node a packet reply value
  note flow value := ∃ packet, z.packet a = ok (.Ok packet) ∧ Congested packet ∧ choiceNow z packet.id = some value ∧ flow = packet.flow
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
      refine .branch (.skip ?_) (.ret (keeps _))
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
      refine .branch (.skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => ?_) (.ret (old _))
      split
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
  have routed : f.routed = true := (congrArg Prod.fst eq).trans routed
  obtain ⟨after, does, _⟩ := (SprayMove.inject packet _ run : SprayMove now asks z w).stepped table woven has
  have does : Injection im plan now.val z w packet.flow packet.id (.Ok ()) := by
    by_cases mode : plan.config.mode = .Feedback
    · obtain ⟨f', value, selected⟩ := (feedback_injected (table.feedback mode) has mode run).2.selected none' here routed
      exact .draws f f' value (selected.draw mode)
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
    (has : im.spray = some plan) (sprayed : ∃ g, entryOf plan packet.flow = some g ∧ g.routed = true) (heard : asks.note packet.flow value)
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
  have weaker : silent.Weaker asks := ⟨nofun, nofun, nofun⟩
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

theorem Replies.data {node : image.NodeDescriptor} {packet : image.PacketDescriptor} (h : Replies x node packet) :
    HostArm.forward packet.kind = true := by
  cases h with
  | tcp kind => rw [kind]; rfl
  | selective kind => rw [kind]; rfl

/-! ## The run -/

variable {HeapT M A Y : Type} {c : Containers HeapT M A} {d : Driver A Rust Y}

/-- **`new` gives an accepted image a good table** at the time of the earliest pending event. -/
theorem spray_start {mode : scalar.ObservationMode} {x : Rust} (woven : Woven im plan) (has : im.spray = some plan)
    (valid : plan.config.mode = .Feedback → spray.config_valid plan.config = ok true)
    (few : plan.packet_choices.val.length ≤ 2 ^ 30) (run : scalar.TransitionState.new im mode = ok (.Ok x)) {first : Option U64}
    (least : validate.spray.earliest im.initial_events.deref = ok first) : SprayTable im plan (cutTime first) x := by
  obtain ⟨net, runtime, made, sprayer⟩ := new_runtime has run
  refine ⟨net, by rw [sprayer]; rfl, fun feedback => feedback_start woven has feedback (valid feedback) few run least, fun _ => ?_⟩
  obtain ⟨inv, caches, dense, size, off⟩ := runtime_flows few made
  refine ⟨fun _ eq => ?_, fun plan' _ is eq => ?_⟩
  · cases sprayer.symm.trans eq; exact inv
  · cases sprayer.symm.trans eq
    cases has.symm.trans (net ▸ is)
    exact ⟨_, caches, dense, size, rfl, fun i f c m _ atC _ on => by rw [off c (List.mem_of_getElem? atC)] at on; cases on⟩

/-- **One call of the dispatcher**, from the state `z`. `frame` is the model's record of this call. -/
structure SprayCall (d : Driver A Rust Y) (im : image.SimulationImage) (plan : spray.SprayImage) (z : Rust) (visit : Visit HeapT M Rust)
    (node : image.NodeDescriptor) (handler : model.TransitionHandler) (frame : Frame Rows) : Prop where
  /-- The record is one of this event. -/
  event : frame.parent.payload = visit.parent.payload.val ∧ frame.parent.kind = EventProof.kind visit.parent.kind
  /-- The LP and the handler of the event. -/
  target : scalar.dispatch_target d.nodes visit.parent = ok (.Ok (node, handler))
  ran : ∃ old, d.ops.dispatch_into z node handler visit.parent old = ok (.Ok (), visit.shown, visit.children)
  table : SprayTable im plan visit.parent.key.time_ns.val z
  /-- The call changes the sprayer only by steps of the specification at the time of the event. `Permits` ties each copy and each
      congestion note to the packet of the event. -/
  steps : SpraySteps im plan visit.parent.key.time_ns (Permits z node visit.parent.payload) z visit.shown
  /-- **The call draws for the packets that it sends for the first time, for each once and in the order of the record**, and it draws for no other packet
      (`InOrder`). These are the data packets of the record without the packet that the event brings from a link or takes to one. -/
  order : InOrder im plan z visit.shown frame.parent frame.result.observedPackets
  /-- If a data packet of a sprayed flow enters at its source and has no choice yet, the call injects this packet, and the specification draws its choice. -/
  enters : handler = .HostPacketArrival → ∀ packet, z.packet visit.parent.payload = ok (.Ok packet) →
    HostArm.forward packet.kind = true → sprays im packet = true → choiceNow z packet.id = none →
    Enters im plan visit.parent.key.time_ns (Permits z node visit.parent.payload) packet z visit.shown
  /-- If a packet with a choice arrives at a host, the host acts on the congestion that the packet tells of (`ActsOn`), and the flow is sprayed, then the
      call notes this congestion for this flow on the path of this choice. -/
  hears : handler = .HostRemoteArrival → ∀ packet value, z.packet visit.parent.payload = ok (.Ok packet) → ActsOn z packet → choiceNow z packet.id = some value →
    (∃ g, entryOf plan packet.flow = some g ∧ g.routed = true) →
    Hears im plan visit.parent.key.time_ns (Permits z node visit.parent.payload) packet value z visit.shown
  /-- If a data packet with a choice arrives at a host and its receiver replies (`Replies`), then the call stores the reply, and after the call the reply has
      the choice of the data packet. -/
  answers : handler = .HostRemoteArrival → ∀ packet value, z.packet visit.parent.payload = ok (.Ok packet) → Replies z node packet →
    choiceNow z packet.id = some value → Replied im plan visit.parent.key.time_ns (Permits z node visit.parent.payload) node packet value z visit.shown
  /-- Each other choice stays: a choice changes only if its packet is no longer stored, or if a reply with the same number gets one. -/
  stays : ∀ p value, choiceNow z p = some value → choiceNow visit.shown p = some value ∨
    ∃ u w, SpraySteps im plan visit.parent.key.time_ns (Permits z node visit.parent.payload) z u ∧ Rewrites (Permits z node visit.parent.payload) u w p ∧
      SpraySteps im plan visit.parent.key.time_ns (Permits z node visit.parent.payload) w visit.shown

theorem calls_stepped {HPCC : Bool} (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC true false)
    (woven : Woven im plan) (has : im.spray = some plan) {q last : Queue HeapT M} {x final : Rust} {y : Y} {old ts}
    {log : List (Visit HeapT M Rust)} (calls : Calls c d q x y old ts log last final) :
    ∀ {T : Nat}, SprayTable im plan T x → (∀ v ∈ log, T ≤ v.parent.key.time_ns.val) →
      log.Pairwise (fun v w => v.parent.key.time_ns.val ≤ w.parent.key.time_ns.val) →
      ∀ i visit, log[i]? = some visit → ∃ z node handler, StartsAt d x log i z ∧
        (∀ frame : Frame Rows, (frame.parent.payload = visit.parent.payload.val ∧ frame.parent.kind = EventProof.kind visit.parent.kind) →
          InOrder im plan z visit.shown frame.parent frame.result.observedPackets → SprayCall d im plan z visit node handler frame) ∧
        ∀ p value, Held visit.shown p value → Held z p value ∨ DrawnBy im plan visit.parent.key.time_ns p value ∨
          ∃ packet reply, reply.id = p ∧ CopyFor z node visit.parent.payload packet reply value := by
  induction calls with
  | done => exact fun _ _ _ i visit at' => by simp at at'
  | @step q x y old timers a popped node h shown children y' next requests mid out rest last final _ _ target dispatch _ take _ _ _ ih =>
    intro T table low sorted i visit at'
    obtain ⟨first, sorted⟩ := List.pairwise_cons.mp sorted
    have here := table.later (low _ List.mem_cons_self)
    have dispatch' := dispatch
    have take' := take
    rw [ops] at dispatch' take'
    have weaker : (Echo x node a.payload).Weaker (Permits x node a.payload) :=
      ⟨fun _ _ ⟨packet, there, data, had, answers, number⟩ => ⟨packet, there, data, here.reads had, answers, number⟩,
        fun _ _ ⟨packet, there, tells, had, flow⟩ => ⟨packet, there, tells, here.reads had, flow⟩, id⟩
    have moved : SprayMoves a.key.time_ns (Permits x node a.payload) x shown := (dispatch_moves dispatch').mono weaker
    obtain ⟨net, same'⟩ := taken_still take'
    obtain ⟨_, steps, made⟩ := moved.stepped here woven has
    obtain ⟨after, _, _⟩ := (moved.still net same').stepped here woven has
    cases i with
    | zero =>
      obtain rfl := Option.some.inj at'
      refine ⟨x, node, h, rfl, fun frame event order => ⟨event, target, ⟨old, dispatch⟩, here, steps, order, ?_, ?_, ?_, fun p value => moved.choice_stays here woven has⟩, fun p value held => (made p value held).imp_right fun o => o.imp_right ?_⟩
      · rintro rfl packet there data sprayed none'
        exact (dispatch_injects there data dispatch').draws here woven has sprayed none'
      · rintro rfl packet value there heeds had sprayed
        exact (dispatch_hears (asks := Permits x node a.payload) trivial there heeds (here.reads_iff.mpr had) dispatch').hears here woven has sprayed
          ⟨packet, there, heeds.congested, had, rfl⟩
      · rintro rfl packet value there replies had
        exact (dispatch_copies (asks := Permits x node a.payload) trivial there replies (here.reads_iff.mpr had) dispatch').replied here woven has
          fun reply answers number => ⟨packet, there, replies.data, had, answers, number⟩
      · rintro ⟨reply, is, packet, answers⟩; exact ⟨packet, reply, is, answers⟩
    | succ i =>
      obtain ⟨z, node, handler, entry, call, held⟩ := ih after first sorted i visit at'
      refine ⟨z, node, handler, ?_, call, held⟩
      cases i with
      | zero => cases entry; exact ⟨_, timers, requests, rfl, take⟩
      | succ i => exact entry

/-- **Where the choice of a packet comes from**, for the choices that the sprayer holds after the first `n` calls of the log. A chain of copies ends
    at a draw or at a choice of the image, because each copy takes the choice that a packet had before the call. -/
inductive ChoiceOf (d : Driver A Rust Y) (im : image.SimulationImage) (plan : spray.SprayImage) (x : Rust) (log : List (Visit HeapT M Rust)) :
    Nat → event.PayloadId → U32 → Prop
  | image {n p value} (mem : ⟨p, value⟩ ∈ plan.packet_choices.val) : ChoiceOf d im plan x log n p value
  | drawn {n j u p value} (before : j < n) (at' : log[j]? = some u) (drawn : DrawnBy im plan u.parent.key.time_ns p value) :
      ChoiceOf d im plan x log n p value
  | copied {n j u z node handler packet reply value} (before : j < n) (at' : log[j]? = some u) (entry : StartsAt d x log j z)
      (target : scalar.dispatch_target d.nodes u.parent = ok (.Ok (node, handler))) (answers : CopyFor z node u.parent.payload packet reply value)
      (origin : ChoiceOf d im plan x log j packet.id value) : ChoiceOf d im plan x log n reply.id value

theorem ChoiceOf.later {x : Rust} {log : List (Visit HeapT M Rust)} {n m : Nat} {p : event.PayloadId} {value : U32} (h : ChoiceOf d im plan x log n p value)
    (le : n ≤ m) : ChoiceOf d im plan x log m p value := by
  cases h with
  | image mem => exact .image mem
  | drawn before at' drawn => exact .drawn (by omega) at' drawn
  | copied before at' entry target answers origin => exact .copied (by omega) at' entry target answers origin

theorem choices_traced {HPCC SPRAY SWIFT : Bool} (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT) {x : Rust}
    {log : List (Visit HeapT M Rust)} (start : ∀ p value, Held x p value → ⟨p, value⟩ ∈ plan.packet_choices.val)
    (calls : ∀ i visit, log[i]? = some visit → ∃ z node handler frame, StartsAt d x log i z ∧ SprayCall d im plan z visit node handler frame ∧
      ∀ p value, Held visit.shown p value → Held z p value ∨ DrawnBy im plan visit.parent.key.time_ns p value ∨
        ∃ packet reply, reply.id = p ∧ CopyFor z node visit.parent.payload packet reply value) :
    ∀ i visit, log[i]? = some visit → ∀ p value, Held visit.shown p value → ChoiceOf d im plan x log (i + 1) p value := by
  intro i
  induction i with
  | zero =>
    intro visit at' p value held
    obtain ⟨z, node, handler, _, rfl, call, made⟩ := calls 0 visit at'
    rcases made p value held with old | drawn | ⟨packet, reply, rfl, answers⟩
    · exact .image (start p value old)
    · exact .drawn Nat.zero_lt_one at' drawn
    · exact .copied Nat.zero_lt_one at' rfl call.target answers (.image (start _ _ (.inl answers.had)))
  | succ i ih =>
    intro visit at' p value held
    obtain ⟨z, node, handler, _, entry, call, made⟩ := calls (i + 1) visit at'
    obtain ⟨u, ts, ts', there, take⟩ := entry
    rw [ops] at take
    have same' := (taken_still take).2
    have back : ∀ p value, Held z p value → ChoiceOf d im plan x log (i + 1) p value := fun p value h =>
      ih u there p value (by unfold Held choiceNow at h ⊢; rw [← same']; exact h)
    rcases made p value held with old | drawn | ⟨packet, reply, rfl, answers⟩
    · exact (back p value old).later (Nat.le_succ _)
    · exact .drawn (Nat.lt_succ_self _) at' drawn
    · exact .copied (Nat.lt_succ_self _) at' ⟨u, ts, ts', there, by rw [ops]; exact take⟩ call.target answers (back _ _ (.inl answers.had))

/-! ## The paths -/

variable {r : Setting HeapT M A Y}

/-- **The path that the engine decodes for a stored packet is the path of the run, and it is the path in its direction for the choice that the sprayer
    holds for the packet.** -/
theorem held_path (on : r.SPRAY = true) (woven : Woven r.net plan) (has : r.net.spray = some plan) {z : Rust} {t : MachineState Rows}
    (sync : Synced r.image r.shape z t) {packet : image.PacketDescriptor} {e : StoreSpec.Entry image.PacketDescriptor}
    (stored : SwitchArm.packets z packet.id.val = some e) (alike : Alike e.descriptor packet) {way : spray.DecodedPath}
    (run : decodes true z packet = ok (some way)) {value : U32} (drawn : drawnFor z packet.id = some value) :
    ∃ g, entryOf plan packet.flow = some g ∧ pathsOf r.values.chosen packet.id = some way ∧ Routes r.net plan g value (HostArm.forward packet.kind) way := by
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
    ∃ way, pathsOf r.values.chosen packet.id = some way ∧ Routes r.net plan f value (HostArm.forward packet.kind) way := by
  have eq : ∀ g, entryOf plan packet.flow = some g → aim f = aim g := fun g entry => by
    obtain ⟨f₀, here, eq⟩ := table.entry has entry
    cases here.symm.trans draw.was
    exact eq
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

/-- The state from which a call starts is the same but for the timers that the driver took. -/
theorem starts_same {HPCC SPRAY SWIFT : Bool} (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT) {x : Rust}
    {log : List (Visit HeapT M Rust)} {i : Nat} {z z' : Rust} (one : StartsAt d x log i z) (two : StartsAt d x log i z') : z'.spray = z.spray := by
  cases i with
  | zero => cases one; cases two; rfl
  | succ i =>
    obtain ⟨u, _, _, at', take⟩ := one
    obtain ⟨u', _, _, at'', take'⟩ := two
    cases at'.symm.trans at''
    rw [ops] at take take'
    exact (taken_still take').2.trans (taken_still take).2.symm

/-- **Each call of a run draws in the order of its record** (`InOrder`). -/
theorem run_in_order {HPCC SPRAY SWIFT : Bool} (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT) (woven : Woven r.net plan)
    (has : r.net.spray = some plan) {body : Body Rows} {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust} {y : Y}
    {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)} (run : Execution c d r.image body r.shape q before x y last final log frames after)
    {i : Nat} {visit : Visit HeapT M Rust} (at' : log[i]? = some visit) {z : Rust} (entry : StartsAt d x log i z) :
    ∃ frame, frames[i]? = some frame ∧ (frame.parent.payload = visit.parent.payload.val ∧ frame.parent.kind = EventProof.kind visit.parent.kind) ∧
      InOrder r.net plan z visit.shown frame.parent frame.result.observedPackets := by
  have view := congrArg (·[i]?) run.batches
  simp only [List.getElem?_map, at', Option.map_some] at view
  obtain ⟨frame, there, eq⟩ := Option.map_eq_some_iff.mp view.symm
  have parent : frame.parent = project c.marks visit.parent := congrArg Prod.fst eq
  refine ⟨frame, there, by rw [parent]; exact ⟨rfl, rfl⟩, ?_⟩
  obtain ⟨z', w, s, first, next, sync, _, _, drew⟩ := run.told i frame there
  have still := (show r.During z' s from by obtain ⟨_, _, _, _, inv⟩ := sync; exact inv.2.2.2.2.2.2.2).still
  obtain ⟨u, _, _, at'', take⟩ := next
  cases at'.symm.trans at''
  rw [ops] at take
  exact (drew_in_order woven has still.choosing still.image (still.sprays.trans (by rw [has]; rfl)) drew).of (starts_same ops first entry)
    (taken_still take).2.symm

/-- **Spraying is on its specification in a whole run, in each of the four modes.** The image is an accepted one, `new` made the first state from it,
    and each pending event of the start is one of the image (`starts`). Values can be blocked at the start, as in a checkpoint.

    * Each call of the run changes the sprayer only by steps of the specification at the time of its event (`SprayCall`). An injection takes the
      value of `nextChoice`, which has one case for each mode, and a congestion note of the packet of the event is `onMarkedFeedback` in the mode `Feedback` and nothing in the
      others. A copy goes to the reply that the call makes, and it is the choice of the data packet of the event (`CopyFor`). A call that lets a
      sprayed packet without a choice enter at its source injects this packet. The draws of the call are those for the data packets that the model records as
      sent for the first time, one for each and in the order of the record (`SprayCall.order`). In the mode `Feedback` this fixes the number and the order of
      the draws, and not that each packet has the value of its own place. If the packet of the event arrives at a host and tells of congestion that the
      host acts on (`ActsOn`), the call makes the congestion note. If a data packet arrives and its receiver replies (`Replies`), the reply has the choice of the
      data packet after the call. Each other choice stays as it is until its packet is no longer stored.
    * Let the sprayer hold a choice for the packet `p` after the call `i`. Then `ChoiceOf` traces it back: the image has it, or the specification
      drew it for the packet, or the packet is a reply and has the choice of the packet that it answers, which is traced back in the same way.
    * If the engine decodes a path for the stored packet in this state, it is the path of the run for this packet, and it is `packetLinks` of
      the choice. In the modes `Ecmp` and `Feedback` each stored packet of a sprayed flow has such a path. -/
theorem spraying_on_spec (on : r.SPRAY = true) {HPCC : Bool} (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC true false)
    (woven : Woven r.net plan) (has : r.net.spray = some plan) (few : plan.packet_choices.val.length ≤ 2 ^ 30)
    (valid : plan.config.mode = .Feedback → spray.config_valid plan.config = ok true)
    {body : Body Rows} {mode : scalar.ObservationMode} {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust} {y : Y}
    {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)}
    (starts : ∀ b ∈ before.pending, ∃ e ∈ r.net.initial_events.val, b.key.timeNs = e.key.time_ns.val)
    (made : scalar.TransitionState.new r.net mode = ok (.Ok x)) (run : Execution c d r.image body r.shape q before x y last final log frames after) :
    ∀ i visit, log[i]? = some visit → (∃ z node handler frame, frames[i]? = some frame ∧ StartsAt d x log i z ∧ SprayCall d r.net plan z visit node handler frame) ∧
      ∀ p value, drawnFor visit.shown p = some value → ChoiceOf d r.net plan x log (i + 1) p value ∧
        ∀ (z : Rust) (t : MachineState Rows) (packet : image.PacketDescriptor) (e : StoreSpec.Entry image.PacketDescriptor),
          Synced r.image r.shape z t → z.spray = visit.shown.spray → packet.id = p → SwitchArm.packets z p.val = some e →
          Alike e.descriptor packet →
          (∀ way, decodes true z packet = ok (some way) →
            ∃ g, entryOf plan packet.flow = some g ∧ pathsOf r.values.chosen p = some way ∧ Routes r.net plan g value (HostArm.forward packet.kind) way) ∧
          (plan.config.mode = .Ecmp ∨ plan.config.mode = .Feedback → sprays r.net packet = true →
            ∃ g way, entryOf plan packet.flow = some g ∧ pathsOf r.values.chosen p = some way ∧ Routes r.net plan g value (HostArm.forward packet.kind) way) := by
  obtain ⟨first, least, _⟩ := woven.flows
  have early : ∀ b ∈ before.pending, cutTime first ≤ b.key.timeNs := fun b mem => by
    obtain ⟨e, inE, is⟩ := starts b mem
    rw [is]
    exact cutTime_least least e (by rwa [slice_val])
  have calls := calls_stepped ops woven has run.calls (spray_start woven has valid few made least) (times_from run early) (times_sorted run)
  have calls : ∀ i visit, log[i]? = some visit → ∃ z node handler frame, frames[i]? = some frame ∧ StartsAt d x log i z ∧
      SprayCall d r.net plan z visit node handler frame ∧ ∀ p value, Held visit.shown p value → Held z p value ∨
        DrawnBy r.net plan visit.parent.key.time_ns p value ∨ ∃ packet reply, reply.id = p ∧ CopyFor z node visit.parent.payload packet reply value := by
    intro i visit at'
    obtain ⟨z, node, handler, entry, call, made⟩ := calls i visit at'
    obtain ⟨frame, there, event, order⟩ := run_in_order ops woven has run at' entry
    exact ⟨z, node, handler, frame, there, entry, call frame event order, made⟩
  have traced := choices_traced (plan := plan) ops (fun p value => first_held has few made) fun i visit at' =>
    have ⟨z, node, handler, frame, _, rest⟩ := calls i visit at'
    ⟨z, node, handler, frame, rest⟩
  intro i visit at'
  obtain ⟨z, node, handler, frame, there, entry, call, _⟩ := calls i visit at'
  refine ⟨⟨z, node, handler, frame, there, entry, call⟩, fun p value drawn => ⟨traced i visit at' p value (drawn_held drawn), ?_⟩⟩
  rintro z t packet e sync sprayer rfl stored alike
  have drawn : drawnFor z packet.id = some value := by unfold drawnFor at drawn ⊢; rw [sprayer]; exact drawn
  exact ⟨fun way decoded => held_path on woven has sync stored alike decoded drawn, fun mode sprayed =>
    path_of_choice on woven has sync stored alike sprayed drawn fun _ _ _ _ other => by rcases mode with mode | mode <;> rw [mode] at other <;> rcases other with h | h <;> cases h⟩

/-! ## Two facts of the run that complete the statement -/

/-- **A packet whose arrival at its source is pending has no choice yet.** So `SprayCall.enters` speaks of each sprayed packet that enters. -/
theorem entering_unchosen {x : Rust} {s : MachineState Rows} (sync : Synced r.image r.shape x s) {b : Event} (pending : b ∈ s.pending)
    (arrives : b.kind = .packetArrival) {p : event.PayloadId} (is : b.payload = p.val) : choiceNow x p = none := by
  obtain ⟨_, _, _, _, inv⟩ := sync
  by_contra held
  obtain ⟨value, held⟩ := Option.ne_none_iff_exists'.mp held
  exact (inv.2.2.2.2.2.2.2.noted p.val ⟨p, rfl, by rw [choiceNow_drawn held]; nofun⟩).2 b pending (.inr arrives) is

/-- **A packet number that the run has not given out has no choice.** So no call of a run can draw a choice for a packet that no call has made, and leave it
    with this choice. -/
theorem unissued_unchosen {x : Rust} {s : MachineState Rows} (sync : Synced r.image r.shape x s) {p : event.PayloadId}
    (new : ¬ Below r.image r.facts.counter s p.val) : choiceNow x p = none := by
  obtain ⟨_, _, _, _, inv⟩ := sync
  by_contra held
  obtain ⟨value, held⟩ := Option.ne_none_iff_exists'.mp held
  exact new (inv.2.2.2.2.2.2.2.noted p.val ⟨p, rfl, by rw [choiceNow_drawn held]; nofun⟩).1

/-- **A sprayed data packet that waits in a queue has a choice**, also a segment that a timer or an acknowledgement released. `ChoiceOf` says
    where the choice comes from. -/
theorem waiting_chosen (on : r.SPRAY = true) {x : Rust} {s : MachineState Rows} (sync : Synced r.image r.shape x s) {m : NodeDescriptor}
    (mem : m ∈ r.image.nodes) {e : StoreSpec.Entry image.PacketDescriptor} (waits : e.descriptor.id.val ∈ (s.localState m).serviceQueue)
    (stored : SwitchArm.packets x e.descriptor.id.val = some e) (sprayed : sprays x.image e.descriptor = true) :
    drawnFor x e.descriptor.id ≠ none := by
  obtain ⟨_, _, _, _, inv⟩ := sync
  have stage := inv.2.2.2.2.2.2.2
  have still := stage.still
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, chose, waited⟩ := stage.here
  obtain ⟨z, inside, is⟩ := waited m mem _ waits
  obtain ⟨w, eq⟩ := Option.ne_none_iff_exists'.mp is
  have now := chose z inside _ w eq (by rw [show r.facts.identity x _ = _ from rfl]; simp [Setting.facts, SwitchArm.reads, stored])
  intro none'
  change chosenPath r.SPRAY x _ = some w at now
  rw [on, chosenPath, stored, Option.bind_some] at now
  cases run : (decodes true x e.descriptor).match with
  | ok o =>
    cases o with
    | none => simp [run, sprayed] at now
    | some path => exact undrawn still.choosing none' (show decodes true x e.descriptor = ok (some path) by
        cases d : decodes true x e.descriptor <;> simp_all)
  | _ => simp [run] at now

end DispatchProof.OnSpec
