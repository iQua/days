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

/-- The choice that the sprayer has in its table for a packet on its way. -/
def choiceNow (x : scalar.TransitionState) (p : U64) : Option U32 :=
  x.spray.bind fun runtime => (StoreProof.storeMap choiceOf runtime.packets p.val).map (·.value)

theorem choiceNow_drawn {p : U64} {value : U32} (h : choiceNow x p = some value) : drawnFor x p = some value := by
  unfold choiceNow at h
  cases is : x.spray with
  | none => rw [is] at h; cases h
  | some runtime =>
    rw [is] at h
    obtain ⟨e, entry, eq⟩ := Option.map_eq_some_iff.mp h
    simp only [drawnFor, is, Option.bind_some, choiceAt, entry, eq]

/-- **The specification selects `value` for the next packet of a flow**: `f` and `f'` are the entries of the flow before and after, and the
    packet `payload` has the value. -/
structure Selected (im : image.SimulationImage) (plan : spray.SprayImage) (now : Nat) (x y : scalar.TransitionState) (flow : event.FlowId)
    (payload : event.PayloadId) (f f' : spray.SprayFlowState) (value : U32) : Prop where
  was : entryNow x flow = some f
  is : entryNow y flow = some f'
  aims : aim f' = aim f
  spec : selectFeedback im.seed.val f.flow_key.val plan.config.entropy_count.val plan.config.saturated_pct.val now (stateOf f) =
    some (value.val, stateOf f')
  drawn : choiceNow y payload = some value
  others : ∀ other : event.FlowId, UScalar.cast .Usize other ≠ UScalar.cast .Usize flow → entryNow y other = entryNow x other

/-- **What an injection does**, for each result of the shipped call. -/
inductive Injects (im : image.SimulationImage) (plan : spray.SprayImage) (now : Nat) (x y : scalar.TransitionState) (flow : event.FlowId)
    (payload : event.PayloadId) : core.result.Result Unit scalar.ExecutionError → Prop
  /-- The packet has a choice already, or its flow is not sprayed. No flow changes. -/
  | rests (none' : choiceNow x payload ≠ none ∨ ∀ f, entryNow x flow = some f → f.routed ≠ true)
      (all : ∀ flow, entryNow y flow = entryNow x flow) : Injects im plan now x y flow payload (.Ok ())
  /-- The specification selects a value, and the packet has it. -/
  | selects (f f' : spray.SprayFlowState) (value : U32) (selected : Selected im plan now x y flow payload f f' value) :
      Injects im plan now x y flow payload (.Ok ())
  /-- The specification selects no value, and the call returns an error. -/
  | refuses (f : spray.SprayFlowState) (was : entryNow x flow = some f)
      (spec : selectFeedback im.seed.val f.flow_key.val plan.config.entropy_count.val plan.config.saturated_pct.val now (stateOf f) = none)
      (e : scalar.ExecutionError) : Injects im plan now x y flow payload (.Err e)

theorem Injects.selected {now : Nat} {flow : event.FlowId} {payload : event.PayloadId} (does : Injects im plan now x y flow payload (.Ok ()))
    (missing : choiceNow x payload = none) {f : spray.SprayFlowState} (here : entryNow x flow = some f) (routed : f.routed = true) :
    ∃ f' value, Selected im plan now x y flow payload f f' value := by
  cases does with
  | rests none' => exact (none'.elim (· missing) (· f here routed)).elim
  | selects g f' value selected => obtain rfl := Option.some.inj (here.symm.trans selected.was); exact ⟨f', value, selected⟩

/-- **What a congestion note of `value` does**, for each result of the shipped call. -/
inductive Notes (plan : spray.SprayImage) (now : Nat) (x y : scalar.TransitionState) (flow : event.FlowId) (value : U32) :
    core.result.Result Unit scalar.ExecutionError → Prop
  /-- The flow is not sprayed. No flow changes. -/
  | rests (none' : ∀ f, entryNow x flow = some f → f.routed ≠ true) (all : ∀ flow, entryNow y flow = entryNow x flow) :
      Notes plan now x y flow value (.Ok ())
  /-- The specification blocks the value. -/
  | learns (f f' : spray.SprayFlowState) (was : entryNow x flow = some f) (is : entryNow y flow = some f') (aims : aim f' = aim f)
      (spec : onMarkedFeedback plan.config.entropy_count.val plan.config.hold_ns.val now value.val (stateOf f) = some (stateOf f'))
      (others : ∀ other : event.FlowId, UScalar.cast .Usize other ≠ UScalar.cast .Usize flow → entryNow y other = entryNow x other) :
      Notes plan now x y flow value (.Ok ())
  /-- The specification has no next state, and the call returns an error. -/
  | refuses (f : spray.SprayFlowState) (was : entryNow x flow = some f)
      (spec : onMarkedFeedback plan.config.entropy_count.val plan.config.hold_ns.val now value.val (stateOf f) = none)
      (e : scalar.ExecutionError) : Notes plan now x y flow value (.Err e)

/-- **What one change of the sprayer does at the time `now`**, in the words of the specification. -/
inductive Does (im : image.SimulationImage) (plan : spray.SprayImage) (now : U64) (x y : scalar.TransitionState) : Prop
  /-- No flow changes: the sprayer is the same, a packet leaves, or a reply gets a copy of a choice. -/
  | rests (all : ∀ flow, entryNow y flow = entryNow x flow)
      (call : y.spray = x.spray ∨ ∃ p, scalar.TransitionState.drop_spray_choice x p = ok y ∨
        ∃ value, scalar.TransitionState.install_spray_choice x p value = ok y)
  | injects (packet : image.PacketDescriptor) (r) (run : scalar.TransitionState.spray_commit_injection x packet.flow packet.id now = ok (r, y))
      (does : Injects im plan now.val x y packet.flow packet.id r)
  | notes (flow : event.FlowId) (value : U32) (r) (run : scalar.TransitionState.spray_record_marked_feedback x flow now value = ok (r, y))
      (does : Notes plan now.val x y flow value r)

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
  have ends : Yields (spray.feedback_select seed key count pct now ordinal fb c) fun a => a.1 = none → Blocks E hold T a.2.1 := by
    have old : ∀ c : spray.SprayEpochCache, Yields (ok ((none : Option (U32 × U64)), fb, c)) fun a => a.1 = none → Blocks E hold T a.2.1 :=
      fun _ => .ret fun _ => ⟨q, inv, le⟩
    have new : ∀ c : spray.SprayEpochCache, Yields (ok ((none : Option (U32 × U64)), fb1, c)) fun a => a.1 = none → Blocks E hold T a.2.1 :=
      fun _ => .ret fun _ => later
    have taken : ∀ (v : U32 × U64) fb (c : spray.SprayEpochCache), Yields (ok (some v, fb, c)) fun a => a.1 = none → Blocks E hold T a.2.1 :=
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
    FeedbackTable im plan T y ∧ Injects im plan now.val x y flow payload r := by
  obtain ⟨net, runtime, flows, caches, sprayer, dense, size, aims, inv, each⟩ := table
  subst net
  have table : FeedbackTable x.image plan T x := ⟨rfl, runtime, flows, caches, sprayer, dense, size, aims, inv, each⟩
  unfold scalar.TransitionState.spray_commit_injection at run
  simp only [has, sprayer] at run
  obtain ⟨o, look, run⟩ := bound run
  split at run
  case isTrue there =>
    cases same run
    refine ⟨table, .rests (.inl fun none' => ?_) fun _ => rfl⟩
    rw [store_get choiceInst choiceCopy choiceOf choice_reads _ inv] at look
    cases same look
    simp only [choiceNow, sprayer, Option.bind_some] at none'
    cases entry : StoreProof.storeMap choiceOf runtime.packets payload.val with
    | none => rw [entry] at there; cases there
    | some _ => rw [entry] at none'; cases none'
  obtain ⟨⟨o, back⟩, lent, run⟩ := bound run
  rw [dense] at lent
  have idle : (∀ f, entryNow x flow = some f → f.routed ≠ true) →
      ∀ {sfs}, sfs = scalar.SprayFlowStore.Dense flows caches → y = { x with spray := some { runtime with flows := sfs } } →
      FeedbackTable x.image plan T y ∧ Injects x.image plan now.val x y flow payload (.Ok ()) := by
    rintro off _ rfl rfl
    have still : { x with spray := some { runtime with flows := .Dense flows caches } } = x := by
      rw [← dense, ← sprayer]
    rw [still]
    exact ⟨table, .rests (.inr off) fun _ => rfl⟩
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
      .refuses f here chosen _⟩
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
      · simp only [choiceNow, Option.bind_some]
        rw [view]
        simp [StoreSpec.Map.put, choiceOf]
    exact ⟨table', .selects f _ value selected⟩

/-- **A congestion note in the mode `Feedback`.** Its time is not before the time of the table. It keeps the table, and it blocks the
    value as the specification does. -/
theorem feedback_noted {flow : event.FlowId} {value : U32} {now : U64} {r} (table : FeedbackTable im plan now.val x)
    (has : im.spray = some plan) (mode : plan.config.mode = .Feedback)
    (run : scalar.TransitionState.spray_record_marked_feedback x flow now value = ok (r, y)) :
    FeedbackTable im plan now.val y ∧ Notes plan now.val x y flow value r := by
  obtain ⟨net, runtime, flows, caches, sprayer, dense, size, aims, inv, each⟩ := table
  subst net
  have table : FeedbackTable x.image plan now.val x := ⟨rfl, runtime, flows, caches, sprayer, dense, size, aims, inv, each⟩
  unfold scalar.TransitionState.spray_record_marked_feedback at run
  simp only [has, sprayer] at run
  obtain ⟨b, differs, run⟩ := bound run
  obtain rfl : b = false := by rw [mode] at differs; simpa [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    spray.SprayMode.Insts.CoreCmpPartialEqSprayMode.eq] using differs.symm
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨⟨o, back⟩, lent, run⟩ := bound run
  rw [dense] at lent
  have idle : ∀ {sfs}, sfs = scalar.SprayFlowStore.Dense flows caches → y = { x with spray := some { runtime with flows := sfs } } → y = x := by
    rintro _ rfl rfl
    rw [← dense, ← sprayer]
  have rest : (∀ f, entryNow x flow = some f → f.routed ≠ true) → y = x →
      FeedbackTable x.image plan now.val y ∧ Notes plan now.val x y flow value (.Ok ()) := by
    intro off eq; rw [eq]; exact ⟨table, .rests off fun _ => rfl⟩
  obtain ⟨rfl, missing, back'⟩ | ⟨f, c, rfl, atF, atC, put⟩ := flow_borrowed size lent
  · simp only [uncurry] at run
    cases same run
    exact rest (fun f here => by simp only [entryNow, sprayer, Option.bind_some, dense, missing] at here; cases here) (idle back' rfl)
  have own : back (some (f, c)) = .Dense flows caches := by
    obtain ⟨flows', caches', eq, one, two⟩ := put f c
    rw [eq, show flows' = flows from alloc.vec.Vec.ext _ _ (one.trans (set_same atF)), show caches' = caches from alloc.vec.Vec.ext _ _ (two.trans (set_same atC))]
  simp only [uncurry] at run
  split at run
  case isFalse off =>
    cases same run
    exact rest (fun g here on => by
      simp only [entryNow, sprayer, Option.bind_some, dense, atF] at here
      cases here; exact off on) (idle own rfl)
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
    refine ⟨none' ▸ table, ?_⟩
    cases same run
    exact .refuses f here ordinal _
  | some st =>
    rw [chosen] at spec ordinal
    obtain ⟨fb', q', penal, cursor', fifo', blocked, le'⟩ := spec
    simp only [penal, bind_ok, uncurry, ↓reduceIte] at run
    cases same run
    obtain ⟨table', is', others⟩ := table.wrote
      (y := { x with spray := some { runtime with flows := back (some ({ f with feedback := some fb' }, c)) } })
      sprayer dense rfl rfl rfl (put _ _) atF atC rfl inv fun _ => ⟨⟨fb', rfl, _, fifo', le'⟩, valid⟩
    refine ⟨table', .learns f _ here is' rfl ?_ others⟩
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
theorem SprayMove.on_spec {now : U64} (table : FeedbackTable im plan now.val x) (has : im.spray = some plan) (mode : plan.config.mode = .Feedback)
    (move : SprayMove now x y) : FeedbackTable im plan now.val y ∧ Does im plan now x y := by
  cases move with
  | still net eq => exact ⟨table.of net eq, .rests (fun _ => by unfold entryNow; rw [eq]) (.inl eq)⟩
  | inject packet r run => exact (feedback_injected table has mode run).imp_right (.injects packet r run)
  | note flow value r run => exact (feedback_noted table has mode run).imp_right (.notes flow value r run)
  | drop payload run =>
    have whole := run
    obtain ⟨net, runtime, flows, caches, sprayer, dense, size, aims, inv, each⟩ := table
    unfold scalar.TransitionState.drop_spray_choice at run
    obtain ⟨full, _, run⟩ := bound run
    simp only [sprayer] at run
    obtain ⟨ps, removed, inv', _, _⟩ := store_remove choiceInst choiceCopy choiceOf choice_reads runtime.packets inv payload
    rw [removed] at run
    simp only [bind_ok, uncurry] at run
    have done : ∀ list, y = { x with spray := some { runtime with packets := ps, departed := list } } →
        FeedbackTable im plan now.val y ∧ Does im plan now x y := by
      rintro list rfl
      exact ⟨⟨net, _, flows, caches, rfl, dense, size, aims, inv', each⟩,
        .rests (fun _ => by simp only [entryNow, sprayer, Option.bind_some]) (.inr ⟨payload, .inl whole⟩)⟩
    split at run
    · cases same run; exact done _ rfl
    · split at run
      · obtain ⟨list, _, run⟩ := bound run
        cases same run; exact done _ rfl
      · cases same run; exact done _ rfl
  | copy payload value run =>
    have whole := run
    obtain ⟨net, runtime, flows, caches, sprayer, dense, size, aims, inv, each⟩ := table
    unfold scalar.TransitionState.install_spray_choice at run
    simp only [sprayer] at run
    obtain ⟨⟨_, ps⟩, insert, run⟩ := bound run
    obtain ⟨t, step, inv', _, _⟩ := store_insert choiceInst choiceCopy choiceOf choice_reads runtime.packets inv ⟨payload, value⟩
      (store_insert_room choiceInst choiceCopy choiceOf choice_reads runtime.packets inv ⟨payload, value⟩ insert)
    obtain ⟨-, rfl⟩ := Prod.mk.inj (same (insert.symm.trans step))
    cases same run
    exact ⟨⟨net, _, flows, caches, rfl, dense, size, aims, inv', each⟩,
      .rests (fun _ => by simp only [entryNow, sprayer, Option.bind_some]) (.inr ⟨payload, .inr ⟨value, whole⟩⟩)⟩

/-- Changes of the sprayer one after the other, each on its specification from a good table. -/
inductive DoesAll (im : image.SimulationImage) (plan : spray.SprayImage) (now : U64) (x : scalar.TransitionState) : scalar.TransitionState → Prop
  | refl : DoesAll im plan now x x
  | step {z y} (before : DoesAll im plan now x z) (table : FeedbackTable im plan now.val z) (move : SprayMove now z y) (does : Does im plan now z y) :
      DoesAll im plan now x y

theorem SprayMoves.keeps {now : U64} (table : FeedbackTable im plan now.val x) (has : im.spray = some plan) (mode : plan.config.mode = .Feedback)
    (chain : SprayMoves now x y) : FeedbackTable im plan now.val y ∧ DoesAll im plan now x y := by
  induction chain with
  | refl => exact ⟨table, .refl⟩
  | step _ move ih =>
    obtain ⟨after, does⟩ := move.on_spec ih.1 has mode
    exact ⟨after, .step ih.2 ih.1 move does⟩

/-- A call of the shipped functions that write the choice of one packet: a drop, or the copy for a reply. -/
def Rewrites (x y : scalar.TransitionState) (p : event.PayloadId) : Prop :=
  scalar.TransitionState.drop_spray_choice x p = ok y ∨ ∃ value, scalar.TransitionState.install_spray_choice x p value = ok y

/-- **A choice stays** until a call drops it or writes it again for a reply. An injection of the same packet changes nothing. -/
theorem SprayMove.choice_stays {now : U64} {p : event.PayloadId} {value : U32} (table : FeedbackTable im plan T x) (spraying : im.spray = some plan)
    (mode : plan.config.mode = .Feedback) (move : SprayMove now x y) (has : choiceNow x p = some value) : choiceNow y p = some value ∨ Rewrites x y p := by
  obtain ⟨net, runtime, flows, caches, sprayer, _, _, _, inv, _⟩ := table
  have look : (StoreProof.storeMap choiceOf runtime.packets p.val).map (·.value) = some value := by
    simpa only [choiceNow, sprayer, Option.bind_some] using has
  cases move with
  | still _ eq => left; unfold choiceNow at has ⊢; rw [eq]; exact has
  | drop payload run =>
    by_cases eq : payload = p
    · subst eq; exact .inr (.inl run)
    left
    unfold scalar.TransitionState.drop_spray_choice at run
    obtain ⟨full, _, run⟩ := bound run
    simp only [sprayer] at run
    obtain ⟨ps, removed, _, view, _⟩ := store_remove choiceInst choiceCopy choiceOf choice_reads runtime.packets inv payload
    rw [removed] at run
    simp only [bind_ok, uncurry] at run
    have other : ps = ps → (StoreProof.storeMap choiceOf ps p.val).map (·.value) = some value := fun _ => by
      have ne : p.val ≠ payload.val := fun h => eq (UScalar.eq_of_val_eq h.symm)
      rw [view]; simpa [StoreSpec.Map.erase, ne] using look
    split at run
    · cases same run; exact other rfl
    · split at run
      · obtain ⟨list, _, run⟩ := bound run
        cases same run; exact other rfl
      · cases same run; exact other rfl
  | copy payload v run =>
    by_cases eq : payload = p
    · subst eq; exact .inr (.inr ⟨v, run⟩)
    left
    unfold scalar.TransitionState.install_spray_choice at run
    simp only [sprayer] at run
    obtain ⟨⟨_, ps⟩, insert, run⟩ := bound run
    obtain ⟨t, step, _, view, _⟩ := store_insert choiceInst choiceCopy choiceOf choice_reads runtime.packets inv ⟨payload, v⟩
      (store_insert_room choiceInst choiceCopy choiceOf choice_reads runtime.packets inv ⟨payload, v⟩ insert)
    obtain ⟨-, rfl⟩ := Prod.mk.inj (same (insert.symm.trans step))
    cases same run
    have ne : p.val ≠ payload.val := fun h => eq (UScalar.eq_of_val_eq h.symm)
    simp only [choiceNow, Option.bind_some]
    rw [view]; simpa [StoreSpec.Map.put, choiceOf, ne] using look
  | note flow v r run =>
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
      refine .skip ?_
      rintro ⟨o, back⟩
      cases o with
      | none => exact .ret (old _)
      | some e =>
      obtain ⟨sf, cache⟩ := e
      refine .branch (.skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => ?_) (.ret (old _))
      rw [mode]
      dsimp only
      split
      · exact .ret (old _)
      refine .skip ?_
      rintro ⟨_, _, _⟩
      refine .skip fun _ => .skip fun cf => ?_
      cases cf with
      | Break => exact .skip fun _ => .ret (old _)
      | Continue v =>
      obtain ⟨v, _⟩ := v
      refine .bind (fun a => (StoreProof.storeMap choiceOf a.2 p.val).map (·.value) = some value) ?_ ?_
      · rintro ⟨o', ps⟩ insert
        obtain ⟨t, step, _, view, _⟩ := store_insert choiceInst choiceCopy choiceOf choice_reads runtime.packets inv ⟨packet.id, v⟩
          (store_insert_room choiceInst choiceCopy choiceOf choice_reads runtime.packets inv ⟨packet.id, v⟩ insert)
        obtain ⟨-, rfl⟩ := Prod.mk.inj (same (insert.symm.trans step))
        dsimp only
        rw [view]; simpa [StoreSpec.Map.put, choiceOf, ne] using look
      · rintro ⟨_, _⟩ now'; exact .ret (keeps _ _ now')
    exact ends _ run

/-- The sprayer holds the choice `value` for the packet `p`: in the table of the packets on their way, or in the list of the departed ones. -/
def Held (x : scalar.TransitionState) (p : event.PayloadId) (value : U32) : Prop :=
  choiceNow x p = some value ∨ ∃ runtime, x.spray = some runtime ∧ ∃ c ∈ runtime.departed.val, c.payload = p ∧ c.value = value

theorem drawn_held {p : event.PayloadId} {value : U32} (h : drawnFor x p = some value) : Held x p value := by
  unfold drawnFor at h
  cases is : x.spray with
  | none => rw [is] at h; cases h
  | some runtime =>
    rw [is] at h
    simp only [Option.bind_some, choiceAt] at h
    cases entry : StoreProof.storeMap choiceOf runtime.packets p.val with
    | some e =>
      rw [entry] at h
      left
      simpa only [choiceNow, is, Option.bind_some, entry, Option.map_some] using h
    | none =>
      rw [entry] at h
      obtain ⟨c, found, eq⟩ := Option.map_eq_some_iff.mp h
      right
      exact ⟨runtime, is, c, by simpa using List.mem_of_find?_eq_some found, by simpa using List.find?_some found, eq⟩

/-- **A drop** changes only the choices, and the sprayer holds no new one. -/
theorem dropped_held {runtime : scalar.SprayRuntime} {payload : event.PayloadId} (sprayer : x.spray = some runtime)
    (inv : StoreInv choiceOf runtime.packets) (run : scalar.TransitionState.drop_spray_choice x payload = ok y) :
    (∃ ps list, y = { x with spray := some { runtime with packets := ps, departed := list } } ∧ StoreInv choiceOf ps) ∧
      ∀ p value, Held y p value → Held x p value := by
  unfold scalar.TransitionState.drop_spray_choice at run
  obtain ⟨full, _, run⟩ := bound run
  simp only [sprayer] at run
  obtain ⟨ps, removed, inv', view, _⟩ := store_remove choiceInst choiceCopy choiceOf choice_reads runtime.packets inv payload
  rw [removed] at run
  simp only [bind_ok, uncurry] at run
  have active : ∀ {p value}, (StoreProof.storeMap choiceOf ps p.val).map (·.value) = some value → Held x p value := fun {p _} h => by
    left
    simp only [choiceNow, sprayer, Option.bind_some]
    rw [view] at h
    by_cases eq : p.val = payload.val
    · simp [StoreSpec.Map.erase, eq] at h
    · simpa [StoreSpec.Map.erase, eq] using h
  have same' : ∀ {d}, d = runtime.departed → y = { x with spray := some { runtime with packets := ps, departed := d } } →
      ∀ p value, Held y p value → Held x p value := by
    rintro _ rfl rfl p value (h | ⟨_, is, h⟩)
    · exact active (by simpa only [choiceNow, Option.bind_some] using h)
    · cases is; exact .inr ⟨runtime, sprayer, h⟩
  split at run
  · cases same run; exact ⟨⟨_, _, rfl, inv'⟩, same' rfl rfl⟩
  · rename_i e found
    split at run
    · obtain ⟨list, push, run⟩ := bound run
      cases same run
      refine ⟨⟨_, _, rfl, inv'⟩, ?_⟩
      have grown : list.val = runtime.departed.val ++ [{ payload, value := e.value }] := by
        unfold alloc.vec.Vec.push at push
        dsimp only at push
        split at push
        · rw [← same push]; simp [List.concat_eq_append]
        · simp at push
      rintro p value (h | ⟨_, is, c, mem, eq, v⟩)
      · exact active (by simpa only [choiceNow, Option.bind_some] using h)
      · cases is
        rw [grown] at mem
        rcases List.mem_append.mp mem with old | new
        · exact .inr ⟨runtime, sprayer, c, old, eq, v⟩
        · obtain rfl := List.mem_singleton.mp new
          subst eq; subst v
          left
          simp only [choiceNow, sprayer, Option.bind_some, found, Option.map_some]
    · cases same run; exact ⟨⟨_, _, rfl, inv'⟩, same' rfl rfl⟩

/-- **A copy for a reply** changes only the choices, and the choice of the reply is the only new one. -/
theorem copied_held {runtime : scalar.SprayRuntime} {payload : event.PayloadId} {v : U32} (sprayer : x.spray = some runtime)
    (inv : StoreInv choiceOf runtime.packets) (run : scalar.TransitionState.install_spray_choice x payload v = ok y) :
    (∃ ps, y = { x with spray := some { runtime with packets := ps } } ∧ StoreInv choiceOf ps) ∧
      ∀ p value, Held y p value → Held x p value ∨ payload = p ∧ v = value := by
  unfold scalar.TransitionState.install_spray_choice at run
  simp only [sprayer] at run
  obtain ⟨⟨_, ps⟩, insert, run⟩ := bound run
  obtain ⟨t, step, inv', view, _⟩ := store_insert choiceInst choiceCopy choiceOf choice_reads runtime.packets inv ⟨payload, v⟩
    (store_insert_room choiceInst choiceCopy choiceOf choice_reads runtime.packets inv ⟨payload, v⟩ insert)
  obtain ⟨-, rfl⟩ := Prod.mk.inj (same (insert.symm.trans step))
  cases same run
  refine ⟨⟨_, rfl, inv'⟩, ?_⟩
  rintro p value (h | ⟨_, is, h⟩)
  · simp only [choiceNow, Option.bind_some] at h
    rw [view] at h
    by_cases eq : p.val = payload.val
    · obtain rfl := UScalar.eq_of_val_eq eq
      exact .inr ⟨rfl, by simpa [StoreSpec.Map.put, choiceOf] using h⟩
    · left; left
      simp only [choiceNow, sprayer, Option.bind_some]
      simpa [StoreSpec.Map.put, choiceOf, eq] using h
  · cases is; exact .inl (.inr ⟨runtime, sprayer, h⟩)

/-- **Where the choice of a packet comes from**: the specification selected it at an injection of this packet, or it is a copy for a reply. -/
inductive Origin (im : image.SimulationImage) (plan : spray.SprayImage) (now : U64) (p : event.PayloadId) (value : U32) : Prop
  | selected {z w : scalar.TransitionState} {packet : image.PacketDescriptor} {f f' : spray.SprayFlowState} (is : packet.id = p)
      (table : FeedbackTable im plan now.val z) (selected : Selected im plan now.val z w packet.flow p f f' value)
      (run : scalar.TransitionState.spray_commit_injection z packet.flow p now = ok (.Ok (), w))
  | copied {z w : scalar.TransitionState} (run : scalar.TransitionState.install_spray_choice z p value = ok w)

theorem SprayMove.origin {now : U64} {p : event.PayloadId} {value : U32} (table : FeedbackTable im plan now.val x) (spraying : im.spray = some plan)
    (mode : plan.config.mode = .Feedback) (move : SprayMove now x y) (has : Held y p value) : Held x p value ∨ Origin im plan now p value := by
  have whole := table
  obtain ⟨net, runtime, flows, caches, sprayer, dense, size, _, inv, _⟩ := table
  cases move with
  | still _ eq => left; unfold Held choiceNow at has ⊢; rw [eq] at has; exact has
  | drop payload run => exact .inl ((dropped_held sprayer inv run).2 _ _ has)
  | copy payload v run =>
    rcases (copied_held sprayer inv run).2 _ _ has with old | ⟨rfl, rfl⟩
    · exact .inl old
    · exact .inr (.copied run)
  | note flow v r run =>
    left
    have back : ∀ sfs, Held { x with spray := some { runtime with flows := sfs } } p value → Held x p value := by
      rintro sfs (h | ⟨_, is, h⟩)
      · left; simpa only [choiceNow, sprayer, Option.bind_some] using h
      · cases is; exact .inr ⟨runtime, sprayer, h⟩
    have ends : Yields (scalar.TransitionState.spray_record_marked_feedback x flow now v) fun a => Held a.2 p value → Held x p value := by
      unfold scalar.TransitionState.spray_record_marked_feedback
      rw [sprayer]
      split
      · exact .ret id
      refine .skip fun _ => .branch (.ret id) (.skip ?_)
      rintro ⟨o, back'⟩
      cases o with
      | none => exact .ret (back _)
      | some p =>
      obtain ⟨sf, sec⟩ := p
      refine .branch (.skip ?_) (.ret (back _))
      rintro ⟨o, back''⟩
      cases o with
      | none => exact .ret (back _)
      | some fb =>
        refine .skip ?_
        rintro ⟨_, _⟩
        exact .branch (.ret (back _)) (.ret (back _))
    exact ends _ run has
  | inject packet r run =>
    have back : ∀ sfs, Held { x with spray := some { runtime with flows := sfs } } p value → Held x p value := by
      rintro sfs (h | ⟨_, is, h⟩)
      · left; simpa only [choiceNow, sprayer, Option.bind_some] using h
      · cases is; exact .inr ⟨runtime, sprayer, h⟩
    have ends : Yields (scalar.TransitionState.spray_commit_injection x packet.flow packet.id now) fun a => Held a.2 p value → Held x p value ∨
        packet.id = p ∧ a.1 = .Ok () ∧ choiceNow x p = none ∧ choiceNow a.2 p = some value ∧ ∃ f, entryNow x packet.flow = some f ∧ f.routed = true := by
      unfold scalar.TransitionState.spray_commit_injection
      rw [sprayer, net, spraying]
      dsimp only
      rw [store_get choiceInst choiceCopy choiceOf choice_reads _ inv, bind_ok]
      split
      · exact .ret .inl
      rename_i free
      refine .bind (fun a => a.1.elim True fun e => entryNow x packet.flow = some e.1) ?_ ?_
      · rintro ⟨o, put⟩ lent
        rw [dense] at lent
        obtain ⟨rfl, _⟩ | ⟨f, c, rfl, atF, _⟩ := flow_borrowed size lent
        · trivial
        · simp only [entryNow, sprayer, Option.bind_some, dense, atF, Option.elim]
      rintro ⟨o, put⟩ entry
      cases o with
      | none => exact .ret fun h => .inl (back _ h)
      | some e =>
      obtain ⟨sf, cache⟩ := e
      simp only [Option.elim] at entry
      dsimp only [uncurry]
      split
      swap; · exact .ret fun h => .inl (back _ h)
      rename_i routed
      refine .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => ?_
      rw [mode]
      dsimp only
      split
      · exact .ret fun h => .inl (back _ h)
      refine .skip ?_
      rintro ⟨_, _, _⟩
      refine .skip fun _ => .skip fun cf => ?_
      cases cf with
      | Break => exact .skip fun _ => .ret fun h => .inl (back _ h)
      | Continue v =>
      obtain ⟨v, _⟩ := v
      refine .bind (fun a => StoreProof.storeMap choiceOf a.2 = (StoreProof.storeMap choiceOf runtime.packets).put (choiceOf ⟨packet.id, v⟩) ⟨packet.id, v⟩) ?_ ?_
      · rintro ⟨o', ps⟩ insert
        obtain ⟨t, step, _, view, _⟩ := store_insert choiceInst choiceCopy choiceOf choice_reads runtime.packets inv ⟨packet.id, v⟩
          (store_insert_room choiceInst choiceCopy choiceOf choice_reads runtime.packets inv ⟨packet.id, v⟩ insert)
        obtain ⟨-, rfl⟩ := Prod.mk.inj (same (insert.symm.trans step))
        exact view
      · rintro ⟨_, ps⟩ view
        refine .ret fun h => ?_
        by_cases eq : packet.id = p
        · subst eq
          rcases h with h | ⟨_, is, h⟩
          · refine .inr ⟨rfl, rfl, ?_, h, sf, entry, routed⟩
            simp only [choiceNow, sprayer, Option.bind_some]
            cases there : StoreProof.storeMap choiceOf runtime.packets packet.id.val with
            | none => rfl
            | some _ => rw [there] at free; exact absurd rfl free
          · cases is; exact .inl (.inr ⟨runtime, sprayer, h⟩)
        · left
          rcases h with h | ⟨_, is, h⟩
          · left
            have ne : p.val ≠ packet.id.val := fun h => eq (UScalar.eq_of_val_eq h.symm)
            simp only [choiceNow, Option.bind_some, view] at h
            simp only [choiceNow, sprayer, Option.bind_some]
            simpa [StoreSpec.Map.put, choiceOf, ne] using h
          · cases is; exact .inr ⟨runtime, sprayer, h⟩
    rcases ends _ run has with old | ⟨rfl, ok', none', now', f, here, routed⟩
    · exact .inl old
    · dsimp only at ok' now'
      subst ok'
      obtain ⟨f', v, selected⟩ := (feedback_injected whole spraying mode run).2.selected none' here routed
      obtain rfl := Option.some.inj (selected.drawn.symm.trans now')
      exact .inr (.selected rfl whole selected run)

theorem DoesAll.origin {now : U64} {p : event.PayloadId} {value : U32} (spraying : im.spray = some plan) (mode : plan.config.mode = .Feedback)
    (does : DoesAll im plan now x y) (has : Held y p value) : Held x p value ∨ Origin im plan now p value := by
  induction does with
  | refl => exact .inl has
  | step _ table move _ ih => exact (move.origin table spraying mode has).elim ih .inr

end DispatchProof.OnSpec
