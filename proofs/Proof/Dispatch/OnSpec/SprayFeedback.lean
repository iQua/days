import Proof.Dispatch.Injection
import Proof.Dispatch.OnSpec.SprayMoves
import Proof.Spray.Feedback

/-! # The mode `Feedback` of spraying

In this mode a flow avoids the paths whose packets came back marked. Each note blocks one entropy value for the hold time, and each
injection takes the next value of the permutation that is not blocked. The shipped code keeps the blocked values in a queue, linked
through three vectors, and removes from its head those that are over.

`FeedbackTable` is what a run keeps of this: the vectors of each flow are such a queue, and no value is blocked for longer than the hold
time after `T`. The order of the queue depends on this bound, so a run needs that its events come in the order of time. `Does` says
what one shipped call does with the state of a flow, in the words of the specification: `selectFeedback` for an injection, and
`onMarkedFeedback` for a note. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime SprayProof SpraySpec
open Completion hiding bound same
open StoreProof (StoreInv store_get store_insert store_insert_room store_remove)

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

private theorem bound {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : (do let a ← m; f a) = ok b) : ∃ a, m = ok a ∧ f a = ok b := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k => cases e; simp at h
  | div => simp at h

private theorem same {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

/-- The state of the specification for a flow: its ordinal, its cursor, and the time until which each value is blocked. -/
def stateOf (f : spray.SprayFlowState) : FeedbackState where
  sendOrdinal := f.send_ordinal.val
  cursor := (f.feedback.map (·.cursor.val)).getD 0
  blockedUntil v := ((f.feedback.bind fun fb => fb.blocked_until.val[v]?).map (·.val)).getD 0

/-- The vectors of `fb` are a queue of blocked values, and none is blocked for longer than `hold` after `T`. -/
def Blocks (E hold T : Nat) (fb : spray.SprayFeedbackState) : Prop :=
  ∃ q, ConcreteFifoInv E fb q ∧ ∀ e ∈ q, e.untilNs ≤ T + hold

theorem Blocks.later {E hold T T' : Nat} {fb : spray.SprayFeedbackState} (h : Blocks E hold T fb) (le : T ≤ T') : Blocks E hold T' fb :=
  h.imp fun _ h => ⟨h.1, fun e mem => Nat.le_trans (h.2 e mem) (by omega)⟩

/-- The queue holds what the state of the specification says. -/
theorem state_blocked {E : Nat} {f : spray.SprayFlowState} {fb : spray.SprayFeedbackState} {q : List FifoEntry} (is : f.feedback = some fb)
    (inv : ConcreteFifoInv E fb q) : stateOf f = { sendOrdinal := f.send_ordinal.val, cursor := fb.cursor.val, blockedUntil := fifoLookup q } := by
  unfold stateOf
  congr 1
  · simp [is]
  · funext v
    simp only [is, Option.bind_some]
    by_cases inside : v < fb.blocked_until.val.length
    · rw [List.getElem?_eq_getElem inside]; exact inv.until_eq v inside
    · rw [List.getElem?_eq_none (Nat.not_lt.mp inside)]
      have none' : q.find? (fun e => e.ev == v) = none := by
        rw [List.find?_eq_none]
        intro e mem eq
        have : e.ev = v := by simpa using eq
        have less := (inv.links.valid.1 e mem).1
        have len : fb.blocked_until.val.length = E := inv.len_until
        omega
      simp [fifoLookup, none']

variable {im : image.SimulationImage} {plan : spray.SprayImage} {T : Nat} {x y : scalar.TransitionState}

/-- **What a run keeps of the sprayer in the mode `Feedback`**, at the time `T`. -/
structure FeedbackTable (im : image.SimulationImage) (plan : spray.SprayImage) (T : Nat) (x : scalar.TransitionState) : Prop where
  net : x.image = im
  table : ∃ runtime flows caches, x.spray = some runtime ∧ runtime.flows = .Dense flows caches ∧ caches.val.length = flows.val.length ∧
    flows.val.map aim = plan.flows.val.map aim ∧ StoreInv choiceOf runtime.packets ∧
    ∀ (i : Nat) f c, flows.val[i]? = some f → caches.val[i]? = some c → f.routed = true →
      (∃ fb, f.feedback = some fb ∧ Blocks plan.config.entropy_count.val plan.config.hold_ns.val T fb) ∧
      CacheValid im.seed.val f.flow_key.val plan.config.entropy_count.val c

theorem FeedbackTable.later {T' : Nat} (h : FeedbackTable im plan T x) (le : T ≤ T') : FeedbackTable im plan T' x := by
  obtain ⟨net, runtime, flows, caches, has, dense, size, aims, inv, each⟩ := h
  exact ⟨net, runtime, flows, caches, has, dense, size, aims, inv, fun i f c one two on =>
    (each i f c one two on).imp_left fun ⟨fb, is, h⟩ => ⟨fb, is, h.later le⟩⟩

theorem FeedbackTable.of (h : FeedbackTable im plan T x) (net : y.image = x.image) (same : y.spray = x.spray) : FeedbackTable im plan T y :=
  ⟨net.trans h.net, by rw [same]; exact h.table⟩

/-- **The specification selects `value` for the next packet of a flow**: `f` and `f'` are the entries of the flow before and after, and the
    packet `payload` has the value. -/
structure Selected (im : image.SimulationImage) (plan : spray.SprayImage) (now : Nat) (x y : scalar.TransitionState) (flow : event.FlowId)
    (payload : event.PayloadId) (f f' : spray.SprayFlowState) (value : U32) : Prop where
  was : entryNow x flow = some f
  is : entryNow y flow = some f'
  aims : aim f' = aim f
  spec : selectFeedback im.seed.val f.flow_key.val plan.config.entropy_count.val plan.config.saturated_pct.val now (stateOf f) =
    some (value.val, stateOf f')
  drawn : drawnFor y payload = some value
  others : ∀ other : event.FlowId, UScalar.cast .Usize other ≠ UScalar.cast .Usize flow → entryNow y other = entryNow x other

/-- **What a shipped call does with the state of one flow at the time `now`**, in the words of the specification. -/
inductive Does (im : image.SimulationImage) (plan : spray.SprayImage) (now : Nat) (x y : scalar.TransitionState) : Prop
  /-- No flow changes. -/
  | rests (all : ∀ flow, entryNow y flow = entryNow x flow)
  /-- An injection: the specification selects `value`, and the packet has it. -/
  | selects (flow : event.FlowId) (payload : event.PayloadId) (f f' : spray.SprayFlowState) (value : U32)
      (selected : Selected im plan now x y flow payload f f' value)
  /-- A note: the specification blocks `value`. -/
  | learns (flow : event.FlowId) (f f' : spray.SprayFlowState) (value : U32)
      (was : entryNow x flow = some f) (is : entryNow y flow = some f') (aims : aim f' = aim f)
      (spec : onMarkedFeedback plan.config.entropy_count.val plan.config.hold_ns.val now value.val (stateOf f) = some (stateOf f'))
      (others : ∀ other : event.FlowId, UScalar.cast .Usize other ≠ UScalar.cast .Usize flow → entryNow y other = entryNow x other)
  /-- The specification has no next state, and the shipped call returns an error. -/
  | refuses (flow : event.FlowId) (f : spray.SprayFlowState) (was : entryNow x flow = some f)
      (spec : selectFeedback im.seed.val f.flow_key.val plan.config.entropy_count.val plan.config.saturated_pct.val now (stateOf f) = none ∨
        ∃ value : U32, onMarkedFeedback plan.config.entropy_count.val plan.config.hold_ns.val now value.val (stateOf f) = none)
      (fails : (∃ payload t e, scalar.TransitionState.spray_commit_injection x flow payload t = ok (.Err e, y)) ∨
        ∃ t value e, scalar.TransitionState.spray_record_marked_feedback x flow t value = ok (.Err e, y))

/-- To write back one flow with a queue of its own keeps the table. -/
theorem FeedbackTable.wrote {runtime runtime' : scalar.SprayRuntime} {flows caches} {flow : event.FlowId}
    {f f' : spray.SprayFlowState} {c c' : spray.SprayEpochCache}
    {back : Option (spray.SprayFlowState × spray.SprayEpochCache) → scalar.SprayFlowStore}
    (before : FeedbackTable im plan T x) (has : x.spray = some runtime) (dense : runtime.flows = .Dense flows caches)
    (net : y.image = x.image) (has' : y.spray = some runtime') (is : runtime'.flows = back (some (f', c')))
    (put : ∃ flows' caches', back (some (f', c')) = scalar.SprayFlowStore.Dense flows' caches' ∧
      flows'.val = flows.val.set (UScalar.cast .Usize flow).val f' ∧ caches'.val = caches.val.set (UScalar.cast .Usize flow).val c')
    (atF : flows.val[(UScalar.cast .Usize flow).val]? = some f) (atC : caches.val[(UScalar.cast .Usize flow).val]? = some c)
    (aims' : aim f' = aim f) (inv : StoreInv choiceOf runtime'.packets)
    (kept : f.routed = true → (∃ fb, f'.feedback = some fb ∧ Blocks plan.config.entropy_count.val plan.config.hold_ns.val T fb) ∧
      CacheValid im.seed.val f.flow_key.val plan.config.entropy_count.val c') :
    FeedbackTable im plan T y ∧ entryNow y flow = some f' ∧
      ∀ other : event.FlowId, UScalar.cast .Usize other ≠ UScalar.cast .Usize flow → entryNow y other = entryNow x other := by
  obtain ⟨net', rt, fs, cs, has2, dense', size, aims, _, each⟩ := before
  obtain rfl := Option.some.inj (has.symm.trans has2)
  obtain ⟨rfl, rfl⟩ : flows = fs ∧ caches = cs := by simpa using dense.symm.trans dense'
  obtain ⟨flows', caches', eq, flows'', caches''⟩ := put
  have inF := (List.getElem?_eq_some_iff.mp atF).1
  have inC := (List.getElem?_eq_some_iff.mp atC).1
  have dense2 := is.trans eq
  obtain ⟨routed, key, _, _⟩ : f'.routed = f.routed ∧ f'.flow_key = f.flow_key ∧ f'.src_slot = f.src_slot ∧ f'.dst_slot = f.dst_slot := by
    simpa [aim] using aims'
  refine ⟨⟨net.trans net', runtime', flows', caches', has', dense2, by rw [caches'', flows'', List.length_set, List.length_set, size], ?_, inv, ?_⟩,
    by simp only [entryNow, has', Option.bind_some, dense2, flows'', List.getElem?_set_self inF], fun other ne => ?_⟩
  · rw [flows'', List.map_set, aims', ← aims]
    refine List.ext_getElem? fun j => ?_
    by_cases eq : (UScalar.cast .Usize flow).val = j
    · subst eq
      rw [List.getElem?_set_self (by simpa using inF), List.getElem?_map, atF]; rfl
    · rw [List.getElem?_set_ne eq]
  · intro i g d at1 at2 on
    rw [flows''] at at1
    rw [caches''] at at2
    by_cases eq : (UScalar.cast .Usize flow).val = i
    · subst eq
      rw [List.getElem?_set_self inF] at at1
      rw [List.getElem?_set_self inC] at at2
      obtain rfl := Option.some.inj at1
      obtain rfl := Option.some.inj at2
      rw [key]; exact kept (routed ▸ on)
    · rw [List.getElem?_set_ne eq] at at1 at2
      exact each i g d at1 at2 on
  · have ne : (UScalar.cast .Usize flow).val ≠ (UScalar.cast .Usize other).val := fun eq => ne (UScalar.eq_of_val_eq eq.symm)
    simp only [entryNow, has, has', Option.bind_some, dense2, dense, flows'', List.getElem?_set_ne ne]

/-- A selection that the shipped code refuses leaves a queue, perhaps without the values whose time is over. -/
theorem refused_blocks {E hold : Nat} {seed key now ordinal : U64} {count : U32} {pct : U8} {fb fb' : spray.SprayFeedbackState}
    {c c' : spray.SprayEpochCache} (blocks : Blocks E hold T fb)
    (run : spray.feedback_select seed key count pct now ordinal fb c = ok (none, fb', c')) : Blocks E hold T fb' := by
  obtain ⟨q, inv, le⟩ := blocks
  obtain ⟨fb1, expire, _, inv1⟩ := feedback_expire_refines inv now
  have later : Blocks E hold T fb1 := ⟨_, inv1, fun e mem => le e ((List.dropWhile_sublist _).subset mem)⟩
  have ends : Ends (spray.feedback_select seed key count pct now ordinal fb c) fun a => a.1 = none → Blocks E hold T a.2.1 := by
    have old : ∀ c : spray.SprayEpochCache, Ends (ok ((none : Option (U32 × U64)), fb, c)) fun a => a.1 = none → Blocks E hold T a.2.1 :=
      fun _ => .ret fun _ => ⟨q, inv, le⟩
    have new : ∀ c : spray.SprayEpochCache, Ends (ok ((none : Option (U32 × U64)), fb1, c)) fun a => a.1 = none → Blocks E hold T a.2.1 :=
      fun _ => .ret fun _ => later
    have taken : ∀ (v : U32 × U64) fb (c : spray.SprayEpochCache), Ends (ok (some v, fb, c)) fun a => a.1 = none → Blocks E hold T a.2.1 :=
      fun _ _ _ => .ret nofun
    unfold spray.feedback_select
    refine .branch (old _) (.branch (old _) (.branch (old _) (.skip fun _ => .branch (old _) (.skip fun o => ?_))))
    cases o with
    | none => exact old _
    | some next =>
    refine .bind (fun a => a = fb1) (fun a run => same (run.symm.trans expire)) ?_
    rintro _ rfl
    refine .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => .skip ?_
    rintro ⟨⟨_, _⟩, _⟩
    refine .skip fun _ => .branch (.skip fun o => ?_) (.skip fun o => ?_)
    · cases o with
      | none => exact new _
      | some _ => exact .skip fun _ => taken _ _ _
    · cases o with
      | none => exact new _
      | some p =>
      obtain ⟨_, _⟩ := p
      refine .skip fun _ => .skip fun _ => .skip fun o => ?_
      cases o with
      | none => exact new _
      | some _ => exact taken _ _ _
  exact ends _ run rfl

private theorem set_same {α : Type} {l : List α} {i : Nat} {a : α} (at' : l[i]? = some a) : l.set i a = l := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp at'
  exact List.set_getElem_self inside

/-- **An injection in the mode `Feedback`.** It keeps the table, and it selects the value of the specification at its time. -/
theorem feedback_injected {flow : event.FlowId} {payload : event.PayloadId} {now : U64} {r} (table : FeedbackTable im plan T x)
    (has : im.spray = some plan) (mode : plan.config.mode = .Feedback)
    (run : scalar.TransitionState.spray_commit_injection x flow payload now = ok (r, y)) :
    FeedbackTable im plan T y ∧ Does im plan now.val x y ∧
      (r = .Ok () → drawnFor x payload = none → ∀ f, entryNow x flow = some f → f.routed = true →
        ∃ f' value, Selected im plan now.val x y flow payload f f' value) := by
  have whole := run
  obtain ⟨net, runtime, flows, caches, sprayer, dense, size, aims, inv, each⟩ := table
  subst net
  have table : FeedbackTable x.image plan T x := ⟨rfl, runtime, flows, caches, sprayer, dense, size, aims, inv, each⟩
  unfold scalar.TransitionState.spray_commit_injection at run
  simp only [has, sprayer] at run
  obtain ⟨o, look, run⟩ := bound run
  split at run
  case isTrue there =>
    cases same run
    refine ⟨table, .rests fun _ => rfl, fun _ none' => ?_⟩
    rw [store_get choiceInst choiceCopy choiceOf choice_reads _ inv] at look
    cases same look
    simp only [drawnFor, sprayer, Option.bind_some, choiceAt] at none'
    cases entry : StoreProof.storeMap choiceOf runtime.packets payload.val with
    | none => rw [entry] at there; cases there
    | some _ => rw [entry] at none'; cases none'
  obtain ⟨⟨o, back⟩, lent, run⟩ := bound run
  rw [dense] at lent
  have idle : (∀ f, entryNow x flow = some f → f.routed = true → False) →
      ∀ {sfs}, sfs = scalar.SprayFlowStore.Dense flows caches → y = { x with spray := some { runtime with flows := sfs } } →
      FeedbackTable x.image plan T y ∧ Does x.image plan now.val x y ∧
      (r = .Ok () → drawnFor x payload = none → ∀ f, entryNow x flow = some f → f.routed = true →
        ∃ f' value, Selected x.image plan now.val x y flow payload f f' value) := by
    rintro off _ rfl rfl
    have still : { x with spray := some { runtime with flows := .Dense flows caches } } = x := by
      rw [← dense, ← sprayer]
    rw [still]
    exact ⟨table, .rests fun _ => rfl, fun _ _ f here on => (off f here on).elim⟩
  obtain ⟨rfl, missing, back'⟩ | ⟨f, c, rfl, atF, atC, put⟩ := flow_borrowed size lent
  · simp only [uncurry] at run
    cases same run
    exact idle (fun f here _ => by simp only [entryNow, sprayer, Option.bind_some, dense, missing] at here; cases here) back' rfl
  have own : back (some (f, c)) = .Dense flows caches := by
    obtain ⟨flows', caches', eq, one, two⟩ := put f c
    rw [eq, show flows' = flows from alloc.vec.Vec.ext _ _ (one.trans (set_same atF)), show caches' = caches from alloc.vec.Vec.ext _ _ (two.trans (set_same atC))]
  simp only [uncurry] at run
  split at run
  case isFalse off =>
    cases same run
    exact idle (fun g here on => by
      simp only [entryNow, sprayer, Option.bind_some, dense, atF] at here
      cases here; exact off on) own rfl
  rename_i routed
  obtain ⟨i, _, run⟩ := bound run
  obtain ⟨src, _, run⟩ := bound run
  obtain ⟨j, _, run⟩ := bound run
  obtain ⟨dst, _, run⟩ := bound run
  obtain ⟨m, _, run⟩ := bound run
  simp only [mode] at run
  obtain ⟨⟨fb, is, q, fifo, le⟩, valid⟩ := each _ f c atF atC routed
  have here : entryNow x flow = some f := by simp only [entryNow, sprayer, Option.bind_some, dense, atF]
  simp only [is] at run
  obtain ⟨res, fb', c', select, valid', spec⟩ := feedback_select_refines x.image.seed f.flow_key plan.config.entropy_count
    plan.config.saturated_pct now f.send_ordinal c rfl fifo valid
  rw [select, bind_ok] at run
  rw [← state_blocked is fifo] at spec
  cases chosen : selectFeedback x.image.seed.val f.flow_key.val plan.config.entropy_count.val plan.config.saturated_pct.val now.val (stateOf f) with
  | none =>
    rw [chosen] at spec
    subst spec
    simp only [uncurry, core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨_, err, run⟩ := bound run
    obtain ⟨_, _, err⟩ := bound err
    cases same err
    cases same run
    refine ⟨(table.wrote (y := { x with spray := some { runtime with flows := back (some ({ f with feedback := some fb' }, c')) } })
      sprayer dense rfl rfl rfl (put _ _) atF atC rfl inv fun _ => ⟨⟨fb', rfl, refused_blocks ⟨q, fifo, le⟩ select⟩, valid'⟩).1,
      .refuses flow f here (.inl chosen) (.inl ⟨payload, now, _, whole⟩), nofun⟩
  | some p =>
    obtain ⟨v, st⟩ := p
    rw [chosen] at spec
    obtain ⟨value, next, rfl, value', next', cursor', fifo', blocked⟩ := spec
    simp only [uncurry, core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨⟨o', ps⟩, insert, run⟩ := bound run
    obtain ⟨t, step, inv', view, _⟩ := store_insert choiceInst choiceCopy choiceOf choice_reads runtime.packets inv ⟨payload, value⟩
      (store_insert_room choiceInst choiceCopy choiceOf choice_reads runtime.packets inv ⟨payload, value⟩ insert)
    obtain ⟨-, rfl⟩ := Prod.mk.inj (same (insert.symm.trans step))
    cases same run
    obtain ⟨table', is', others⟩ := table.wrote
      (y := { x with spray := some { runtime with flows := back (some ({ f with send_ordinal := next, feedback := some fb' }, c')), packets := ps } })
      sprayer dense rfl rfl rfl (put _ _) atF atC rfl inv' fun _ =>
        ⟨⟨fb', rfl, _, fifo', fun e mem => le e ((List.dropWhile_sublist _).subset mem)⟩, valid'⟩
    have selected : Selected x.image plan now.val x
        { x with spray := some { runtime with flows := back (some ({ f with send_ordinal := next, feedback := some fb' }, c')), packets := ps } }
        flow payload f { f with send_ordinal := next, feedback := some fb' } value := by
      refine ⟨here, is', rfl, ?_, ?_, others⟩
      · rw [chosen, state_blocked (f := { f with send_ordinal := next, feedback := some fb' }) rfl fifo', value']
        congr 2
        cases st
        simp only [FeedbackState.mk.injEq] at *
        exact ⟨next'.symm, cursor'.symm, funext fun v => (blocked v).symm⟩
      · simp only [drawnFor, Option.bind_some, choiceAt]
        rw [view]
        simp [StoreSpec.Map.put, choiceOf]
    refine ⟨table', .selects flow payload f _ value selected, fun _ _ g here' _ => ?_⟩
    obtain rfl := Option.some.inj (here.symm.trans here')
    exact ⟨_, value, selected⟩

/-- **A congestion note in the mode `Feedback`.** Its time is not before the time of the table. It keeps the table, and it blocks the
    value as the specification does. -/
theorem feedback_noted {flow : event.FlowId} {value : U32} {now : U64} {r} (table : FeedbackTable im plan now.val x)
    (has : im.spray = some plan) (run : scalar.TransitionState.spray_record_marked_feedback x flow now value = ok (r, y)) :
    FeedbackTable im plan now.val y ∧ Does im plan now.val x y := by
  have whole := run
  obtain ⟨net, runtime, flows, caches, sprayer, dense, size, aims, inv, each⟩ := table
  subst net
  have table : FeedbackTable x.image plan now.val x := ⟨rfl, runtime, flows, caches, sprayer, dense, size, aims, inv, each⟩
  unfold scalar.TransitionState.spray_record_marked_feedback at run
  simp only [has, sprayer] at run
  obtain ⟨b, _, run⟩ := bound run
  split at run
  case isTrue => cases same run; exact ⟨table, .rests fun _ => rfl⟩
  obtain ⟨⟨o, back⟩, lent, run⟩ := bound run
  rw [dense] at lent
  have idle : ∀ {sfs}, sfs = scalar.SprayFlowStore.Dense flows caches → y = { x with spray := some { runtime with flows := sfs } } → y = x := by
    rintro _ rfl rfl
    rw [← dense, ← sprayer]
  have rest : y = x → FeedbackTable x.image plan now.val y ∧ Does x.image plan now.val x y := by
    intro eq; rw [eq]; exact ⟨table, .rests fun _ => rfl⟩
  obtain ⟨rfl, _, back'⟩ | ⟨f, c, rfl, atF, atC, put⟩ := flow_borrowed size lent
  · simp only [uncurry] at run
    cases same run
    exact rest (idle back' rfl)
  have own : back (some (f, c)) = .Dense flows caches := by
    obtain ⟨flows', caches', eq, one, two⟩ := put f c
    rw [eq, show flows' = flows from alloc.vec.Vec.ext _ _ (one.trans (set_same atF)), show caches' = caches from alloc.vec.Vec.ext _ _ (two.trans (set_same atC))]
  simp only [uncurry] at run
  split at run
  case isFalse => cases same run; exact rest (idle own rfl)
  rename_i routed
  obtain ⟨⟨fb, is, q, fifo, le⟩, valid⟩ := each _ f c atF atC routed
  have here : entryNow x flow = some f := by simp only [entryNow, sprayer, Option.bind_some, dense, atF]
  simp only [is, core.option.Option.as_mut, bind_ok] at run
  have spec := feedback_penalize_refines fifo plan.config.hold_ns now value le
  simp only at spec
  have state := state_blocked is fifo
  have ordinal : onMarkedFeedback plan.config.entropy_count.val plan.config.hold_ns.val now.val value.val (stateOf f) =
      (onMarkedFeedback plan.config.entropy_count.val plan.config.hold_ns.val now.val value.val
        { sendOrdinal := 0, cursor := fb.cursor.val, blockedUntil := fifoLookup q }).map fun st => { st with sendOrdinal := f.send_ordinal.val } := by
    rw [state]; unfold onMarkedFeedback; dsimp only; split <;> rfl
  cases chosen : onMarkedFeedback plan.config.entropy_count.val plan.config.hold_ns.val now.val value.val
      { sendOrdinal := 0, cursor := fb.cursor.val, blockedUntil := fifoLookup q } with
  | none =>
    rw [chosen] at spec ordinal
    simp only [spec, bind_ok, uncurry, Bool.false_eq_true, ↓reduceIte] at run
    have none' : y = x := by
      cases same run
      exact idle (sfs := back (some ({ f with feedback := some fb }, c))) (by rw [← is]; exact own) rfl
    refine ⟨(rest none').1, .refuses flow f here (.inr ⟨value, ordinal⟩) (.inr ⟨now, value, .GeneratorTimeOverflow flow, ?_⟩)⟩
    rw [whole]; cases same run; rfl
  | some st =>
    rw [chosen] at spec ordinal
    obtain ⟨fb', q', penal, cursor', fifo', blocked, le'⟩ := spec
    simp only [penal, bind_ok, uncurry, ↓reduceIte] at run
    cases same run
    obtain ⟨table', is', others⟩ := table.wrote
      (y := { x with spray := some { runtime with flows := back (some ({ f with feedback := some fb' }, c)) } })
      sprayer dense rfl rfl rfl (put _ _) atF atC rfl inv fun _ => ⟨⟨fb', rfl, _, fifo', le'⟩, valid⟩
    refine ⟨table', .learns flow f _ value here is' rfl ?_ others⟩
    rw [ordinal, state_blocked (f := { f with feedback := some fb' }) rfl fifo']
    have cursor : st.cursor = fb.cursor.val := by
      unfold onMarkedFeedback at chosen
      split at chosen
      · cases chosen
      · cases chosen; rfl
    simp only [Option.map_some, cursor', cursor]
    congr 2
    exact funext fun v => (blocked v).symm

/-- **Each change of the sprayer at the time `now` is on its specification**, and it keeps the table. -/
theorem Move.on_spec {now : U64} (table : FeedbackTable im plan now.val x) (has : im.spray = some plan) (mode : plan.config.mode = .Feedback)
    (move : Move now x y) : FeedbackTable im plan now.val y ∧ Does im plan now.val x y := by
  cases move with
  | still net eq => exact ⟨table.of net eq, .rests fun _ => by unfold entryNow; rw [eq]⟩
  | inject _ _ run => exact ⟨(feedback_injected table has mode run).1, (feedback_injected table has mode run).2.1⟩
  | note _ _ _ run => exact feedback_noted table has run
  | drop payload run =>
    obtain ⟨net, runtime, flows, caches, sprayer, dense, size, aims, inv, each⟩ := table
    unfold scalar.TransitionState.drop_spray_choice at run
    obtain ⟨full, _, run⟩ := bound run
    simp only [sprayer] at run
    obtain ⟨ps, removed, inv', _, _⟩ := store_remove choiceInst choiceCopy choiceOf choice_reads runtime.packets inv payload
    rw [removed] at run
    simp only [bind_ok, uncurry] at run
    have done : ∀ list, y = { x with spray := some { runtime with packets := ps, departed := list } } →
        FeedbackTable im plan now.val y ∧ Does im plan now.val x y := by
      rintro list rfl
      exact ⟨⟨net, _, flows, caches, rfl, dense, size, aims, inv', each⟩, .rests fun _ => by simp only [entryNow, sprayer, Option.bind_some]⟩
    split at run
    · cases same run; exact done _ rfl
    · split at run
      · obtain ⟨list, _, run⟩ := bound run
        cases same run; exact done _ rfl
      · cases same run; exact done _ rfl
  | copy payload value run =>
    obtain ⟨net, runtime, flows, caches, sprayer, dense, size, aims, inv, each⟩ := table
    unfold scalar.TransitionState.install_spray_choice at run
    simp only [sprayer] at run
    obtain ⟨⟨_, ps⟩, insert, run⟩ := bound run
    obtain ⟨t, step, inv', _, _⟩ := store_insert choiceInst choiceCopy choiceOf choice_reads runtime.packets inv ⟨payload, value⟩
      (store_insert_room choiceInst choiceCopy choiceOf choice_reads runtime.packets inv ⟨payload, value⟩ insert)
    obtain ⟨-, rfl⟩ := Prod.mk.inj (same (insert.symm.trans step))
    cases same run
    exact ⟨⟨net, _, flows, caches, rfl, dense, size, aims, inv', each⟩, .rests fun _ => by simp only [entryNow, sprayer, Option.bind_some]⟩

/-- Changes of the sprayer one after the other, each on its specification from a good table. -/
inductive DoesAll (im : image.SimulationImage) (plan : spray.SprayImage) (now : U64) (x : scalar.TransitionState) : scalar.TransitionState → Prop
  | refl : DoesAll im plan now x x
  | step {z y} (before : DoesAll im plan now x z) (table : FeedbackTable im plan now.val z) (move : Move now z y) (does : Does im plan now.val z y) :
      DoesAll im plan now x y

theorem Moves.keeps {now : U64} (table : FeedbackTable im plan now.val x) (has : im.spray = some plan) (mode : plan.config.mode = .Feedback)
    (chain : Moves now x y) : FeedbackTable im plan now.val y ∧ DoesAll im plan now x y := by
  induction chain with
  | refl => exact ⟨table, .refl⟩
  | step _ move ih =>
    obtain ⟨after, does⟩ := move.on_spec ih.1 has mode
    exact ⟨after, .step ih.2 ih.1 move does⟩

end DispatchProof.OnSpec
