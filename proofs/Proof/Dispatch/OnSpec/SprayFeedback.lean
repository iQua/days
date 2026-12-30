import Proof.Dispatch.Injection
import Proof.Dispatch.OnSpec.SprayMoves
import Proof.Spray.Feedback
import Proof.Plb.Source
import Proof.Plb.Step

/-! # The mode `Feedback` of spraying

In this mode a flow avoids the paths whose packets came back marked. Each note blocks one entropy value for the hold time, and each
injection takes the next value of the permutation that is not blocked. The shipped code keeps the blocked values in a queue, linked
through three vectors, and removes from its head those that are over.

`FeedbackTable` is what a run keeps of this: the vectors of each flow are such a queue, and no value is blocked for longer than the hold
time after `T`. The order of the queue depends on this bound, so a run needs that its events come in the order of time. `Does` says
what one shipped call does with the state of a flow, in the words of the specification: `selectFeedback` for an injection, and
`onMarkedFeedback` for a note. A labelled flow (PLB) in the same table has no such queue: an injection gives its packet the current label, and
`LabelFollows` says what an acknowledgment event does with its counters. -/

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

/-- What a run keeps of one flow that uses paths. A flow of this mode has a queue of blocked values and a cache of its epoch. A labelled flow (PLB)
    has neither: its label comes from its counters alone. -/
structure Row (im : image.SimulationImage) (plan : spray.SprayImage) (T : Nat) (f : spray.SprayFlowState) (c : spray.SprayEpochCache) : Prop where
  plain : f.plb = none → (∃ fb, f.feedback = some fb ∧ Blocks plan.config.entropy_count.val plan.config.hold_ns.val T fb) ∧
    CacheValid im.seed.val f.flow_key.val plan.config.entropy_count.val c
  labelled : f.plb ≠ none → f.feedback = none

theorem Row.later {T' : Nat} {f c} (h : Row im plan T f c) (le : T ≤ T') : Row im plan T' f c :=
  ⟨fun off => (h.plain off).imp_left fun ⟨fb, is, h⟩ => ⟨fb, is, h.later le⟩, h.labelled⟩

/-- **What a run keeps of the sprayer in the mode `Feedback`**, at the time `T`. -/
structure FeedbackTable (im : image.SimulationImage) (plan : spray.SprayImage) (T : Nat) (x : scalar.TransitionState) : Prop where
  net : x.image = im
  table : ∃ runtime flows caches, x.spray = some runtime ∧ runtime.flows = .Dense flows caches ∧ caches.val.length = flows.val.length ∧
    flows.val.map aim = plan.flows.val.map aim ∧ StoreInv choiceOf runtime.packets ∧
    ∀ (i : Nat) f c, flows.val[i]? = some f → caches.val[i]? = some c → usesPaths f = true → Row im plan T f c

theorem FeedbackTable.later {T' : Nat} (h : FeedbackTable im plan T x) (le : T ≤ T') : FeedbackTable im plan T' x := by
  obtain ⟨net, runtime, flows, caches, has, dense, size, aims, inv, each⟩ := h
  exact ⟨net, runtime, flows, caches, has, dense, size, aims, inv, fun i f c one two on =>
    (each i f c one two on).later le⟩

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
  fresh : choiceNow x payload = none
  was : entryNow x flow = some f
  is : entryNow y flow = some f'
  aims : aim f' = aim f
  spec : selectFeedback im.seed.val f.flow_key.val plan.config.entropy_count.val plan.config.saturated_pct.val now (stateOf f) =
    some (value.val, stateOf f')
  plain : f.plb = none
  drawn : choiceNow y payload = some value
  others : ∀ other : event.FlowId, UScalar.cast .Usize other ≠ UScalar.cast .Usize flow → entryNow y other = entryNow x other

/-- **The packet `payload` gets the current label of its flow**, by the rule of PLB: the hash of the flow at its count of moves. The entries of the
    flows stay. -/
structure Labelled (im : image.SimulationImage) (x y : scalar.TransitionState) (flow : event.FlowId) (payload : event.PayloadId)
    (f : spray.SprayFlowState) (value : U32) : Prop where
  fresh : choiceNow x payload = none
  was : entryNow x flow = some f
  spec : ∃ row, f.plb = some row ∧ value.val = PlbSpec.labelOf im.seed.val f.flow_key.val row.state.moves.val ∧ value.val < PlbSpec.labelCount
  all : ∀ other, entryNow y other = entryNow x other
  drawn : choiceNow y payload = some value

/-- No flow counts a new choice. -/
def SameCounts (x y : scalar.TransitionState) : Prop := ∀ flow, (entryNow y flow).map (·.send_ordinal) = (entryNow x flow).map (·.send_ordinal)

theorem SameCounts.one {flow : event.FlowId} {f f' : spray.SprayFlowState} (here : entryNow x flow = some f) (is : entryNow y flow = some f')
    (count : f'.send_ordinal = f.send_ordinal)
    (others : ∀ other : event.FlowId, UScalar.cast .Usize other ≠ UScalar.cast .Usize flow → entryNow y other = entryNow x other) : SameCounts x y := by
  intro other
  by_cases eq : UScalar.cast .Usize other = UScalar.cast .Usize flow
  · have same : ∀ z, entryNow z other = entryNow z flow := fun z => by unfold entryNow; rw [eq]
    rw [same, same, here, is, Option.map_some, Option.map_some, count]
  · rw [others other eq]

/-- No value that is blocked beyond `now` becomes free earlier. -/
def KeepsBlocks (now : Nat) (x y : scalar.TransitionState) : Prop := ∀ flow f f' v, entryNow x flow = some f → entryNow y flow = some f' →
  now < (stateOf f).blockedUntil v → (stateOf f).blockedUntil v ≤ (stateOf f').blockedUntil v

theorem KeepsBlocks.one {now : Nat} {flow : event.FlowId} {f f' : spray.SprayFlowState} (here : entryNow x flow = some f) (is : entryNow y flow = some f')
    (keeps : ∀ v, now < (stateOf f).blockedUntil v → (stateOf f).blockedUntil v ≤ (stateOf f').blockedUntil v)
    (others : ∀ other : event.FlowId, UScalar.cast .Usize other ≠ UScalar.cast .Usize flow → entryNow y other = entryNow x other) : KeepsBlocks now x y := by
  intro other g g' v was now' blocked
  by_cases eq : UScalar.cast .Usize other = UScalar.cast .Usize flow
  · have same : ∀ z, entryNow z other = entryNow z flow := fun z => by unfold entryNow; rw [eq]
    cases here.symm.trans ((same x).symm.trans was)
    cases is.symm.trans ((same y).symm.trans now')
    exact keeps v blocked
  · cases was.symm.trans ((others other eq).symm.trans now')
    exact le_rfl

/-- **What an injection does**, for each result of the shipped call. -/
inductive Injects (im : image.SimulationImage) (plan : spray.SprayImage) (now : Nat) (x y : scalar.TransitionState) (flow : event.FlowId)
    (payload : event.PayloadId) : core.result.Result Unit scalar.ExecutionError → Prop
  /-- The packet has a choice already, or its flow is not sprayed. No flow changes. -/
  | rests (none' : choiceNow x payload ≠ none ∨ ∀ f, entryNow x flow = some f → usesPaths f ≠ true)
      (all : ∀ flow, entryNow y flow = entryNow x flow) : Injects im plan now x y flow payload (.Ok ())
  /-- The specification selects a value, and the packet has it. -/
  | selects (f f' : spray.SprayFlowState) (value : U32) (selected : Selected im plan now x y flow payload f f' value) :
      Injects im plan now x y flow payload (.Ok ())
  /-- The flow has a label (PLB), and the packet gets it. No flow changes. -/
  | labels (f : spray.SprayFlowState) (value : U32) (labelled : Labelled im x y flow payload f value) :
      Injects im plan now x y flow payload (.Ok ())
  /-- The specification selects no value for a flow without a label, and the call returns an error. -/
  | refuses (f : spray.SprayFlowState) (was : entryNow x flow = some f) (plain : f.plb = none)
      (spec : selectFeedback im.seed.val f.flow_key.val plan.config.entropy_count.val plan.config.saturated_pct.val now (stateOf f) = none)
      (counts : SameCounts x y) (blocks : KeepsBlocks now x y) (e : scalar.ExecutionError) : Injects im plan now x y flow payload (.Err e)

theorem Injects.selected {now : Nat} {flow : event.FlowId} {payload : event.PayloadId} (does : Injects im plan now x y flow payload (.Ok ()))
    (missing : choiceNow x payload = none) {f : spray.SprayFlowState} (here : entryNow x flow = some f) (routed : usesPaths f = true) (plain : f.plb = none) :
    ∃ f' value, Selected im plan now x y flow payload f f' value := by
  cases does with
  | rests none' => exact (none'.elim (· missing) (· f here routed)).elim
  | selects g f' value selected => obtain rfl := Option.some.inj (here.symm.trans selected.was); exact ⟨f', value, selected⟩
  | labels g value labelled =>
    obtain rfl := Option.some.inj (here.symm.trans labelled.was)
    obtain ⟨row, is, _⟩ := labelled.spec
    rw [plain] at is; cases is

/-- A packet of a labelled flow gets the label. -/
theorem Injects.labelled {now : Nat} {flow : event.FlowId} {payload : event.PayloadId} (does : Injects im plan now x y flow payload (.Ok ()))
    (missing : choiceNow x payload = none) {f : spray.SprayFlowState} (here : entryNow x flow = some f) (routed : usesPaths f = true) (label : f.plb ≠ none)
    :
    ∃ value, Labelled im x y flow payload f value := by
  cases does with
  | rests none' => exact (none'.elim (· missing) (· f here routed)).elim
  | selects g f' value selected => obtain rfl := Option.some.inj (here.symm.trans selected.was); exact (label selected.plain).elim
  | labels g value labelled => obtain rfl := Option.some.inj (here.symm.trans labelled.was); exact ⟨value, labelled⟩

/-- **What a congestion note of `value` does**, for each result of the shipped call. -/
inductive Notes (plan : spray.SprayImage) (now : Nat) (x y : scalar.TransitionState) (flow : event.FlowId) (value : U32) :
    core.result.Result Unit scalar.ExecutionError → Prop
  /-- The flow is not sprayed. No flow changes. -/
  | rests (none' : ∀ f, entryNow x flow = some f → usesPaths f ≠ true) (all : ∀ flow, entryNow y flow = entryNow x flow) :
      Notes plan now x y flow value (.Ok ())
  /-- The specification blocks the value. -/
  | learns (f f' : spray.SprayFlowState) (was : entryNow x flow = some f) (is : entryNow y flow = some f') (aims : aim f' = aim f)
      (spec : onMarkedFeedback plan.config.entropy_count.val plan.config.hold_ns.val now value.val (stateOf f) = some (stateOf f'))
      (others : ∀ other : event.FlowId, UScalar.cast .Usize other ≠ UScalar.cast .Usize flow → entryNow y other = entryNow x other) :
      Notes plan now x y flow value (.Ok ())
  /-- The flow has a label (PLB) and hears of congestion only through its acknowledgment events. The call returns an error. -/
  | labelled (f : spray.SprayFlowState) (was : entryNow x flow = some f) (is : f.plb ≠ none) (all : ∀ flow, entryNow y flow = entryNow x flow)
      (e : scalar.ExecutionError) : Notes plan now x y flow value (.Err e)
  /-- The specification has no next state, and the call returns an error. -/
  | refuses (f : spray.SprayFlowState) (was : entryNow x flow = some f)
      (spec : onMarkedFeedback plan.config.entropy_count.val plan.config.hold_ns.val now value.val (stateOf f) = none)
      (counts : SameCounts x y) (blocks : KeepsBlocks now x y) (e : scalar.ExecutionError) : Notes plan now x y flow value (.Err e)

/-- **What the PLB step does**, for each result of the shipped call. -/
inductive LabelFollows (x y : scalar.TransitionState) (flow : event.FlowId) (ack : plb.AckEvent) : core.result.Result Unit scalar.ExecutionError → Prop
  /-- The flow has no label, or it does not exist. No flow changes. -/
  | rests (none' : ∀ f, entryNow x flow = some f → f.plb = none) (all : ∀ flow, entryNow y flow = entryNow x flow) (r) : LabelFollows x y flow ack r
  /-- Only the counters of the row change, by the shipped `compute_plb`. This is `PlbSpec.computePlb` for a row and a window in their ranges. -/
  | counts (f : spray.SprayFlowState) (row : plb.PlbFlow) (next : plb.PlbState) (moved : Bool) (was : entryNow x flow = some f) (is : f.plb = some row)
      (now' : entryNow y flow = some { f with plb := some { row with state := next } })
      (step : plb.compute_plb row.config row.state ack = ok (next, moved))
      (spec : (PlbProof.stateOf row.state).valid (PlbProof.configOf row.config) = true → ack.old_window_q16.val ≤ 2 ^ 48 → row.state.moves.val + 1 < 2 ^ 64 →
        (PlbProof.stateOf next, moved) = PlbSpec.computePlb (PlbProof.configOf row.config) (PlbProof.stateOf row.state) (PlbProof.eventOf ack))
      (others : ∀ other : event.FlowId, UScalar.cast .Usize other ≠ UScalar.cast .Usize flow → entryNow y other = entryNow x other) :
      LabelFollows x y flow ack (.Ok ())

/-- **What one change of the sprayer does at the time `now`**, in the words of the specification. -/
inductive Does (im : image.SimulationImage) (plan : spray.SprayImage) (now : U64) (asks : Asks) (x y : scalar.TransitionState) : Prop
  /-- No flow changes. -/
  | rests (all : ∀ flow, entryNow y flow = entryNow x flow) (call : Passes now asks x y)
  | injects (packet : image.PacketDescriptor) (r) (run : scalar.TransitionState.spray_commit_injection x packet.flow packet.id now = ok (r, y))
      (does : Injects im plan now.val x y packet.flow packet.id r)
  | notes (flow : event.FlowId) (value : U32) (r) (heard : asks.note flow value) (run : scalar.TransitionState.spray_record_marked_feedback x flow now value = ok (r, y))
      (does : Notes plan now.val x y flow value r)
  | follows (flow : event.FlowId) (ack : plb.AckEvent) (r) (heard : asks.label flow ack) (run : scalar.TransitionState.plb_ack x flow ack = ok (r, y))
      (does : LabelFollows x y flow ack r)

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
    (kept : usesPaths f = true → Row im plan T f' c') :
    FeedbackTable im plan T y ∧ entryNow y flow = some f' ∧
      ∀ other : event.FlowId, UScalar.cast .Usize other ≠ UScalar.cast .Usize flow → entryNow y other = entryNow x other := by
  obtain ⟨net', rt, fs, cs, has2, dense', size, aims, _, each⟩ := before
  obtain rfl := Option.some.inj (has.symm.trans has2)
  obtain ⟨rfl, rfl⟩ : flows = fs ∧ caches = cs := by simpa using dense.symm.trans dense'
  obtain ⟨flows', caches', eq, flows'', caches''⟩ := put
  have inF := (List.getElem?_eq_some_iff.mp atF).1
  have inC := (List.getElem?_eq_some_iff.mp atC).1
  have dense2 := is.trans eq
  obtain ⟨routed, key, _, _⟩ := aim_fields aims'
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
      exact kept (routed ▸ on)
    · rw [List.getElem?_set_ne eq] at at1 at2
      exact each i g d at1 at2 on
  · have ne : (UScalar.cast .Usize flow).val ≠ (UScalar.cast .Usize other).val := fun eq => ne (UScalar.eq_of_val_eq eq.symm)
    simp only [entryNow, has, has', Option.bind_some, dense2, dense, flows'', List.getElem?_set_ne ne]

/-- A selection that the shipped code refuses leaves the queue, perhaps without the values whose time is over. -/
theorem refused_blocks {E hold : Nat} {seed key now ordinal : U64} {count : U32} {pct : U8} {fb fb' : spray.SprayFeedbackState}
    {c c' : spray.SprayEpochCache} (blocks : Blocks E hold T fb)
    (run : spray.feedback_select seed key count pct now ordinal fb c = ok (none, fb', c')) :
    Blocks E hold T fb' ∧ (fb' = fb ∨ spray.feedback_expire fb now = ok fb') := by
  obtain ⟨q, inv, le⟩ := blocks
  obtain ⟨fb1, expire, _, inv1⟩ := feedback_expire_refines inv now
  have later : Blocks E hold T fb1 := ⟨_, inv1, fun e mem => le e ((List.dropWhile_sublist _).subset mem)⟩
  have ends : Yields (spray.feedback_select seed key count pct now ordinal fb c) fun a => a.1 = none → Blocks E hold T a.2.1 ∧ (a.2.1 = fb ∨ spray.feedback_expire fb now = ok a.2.1) := by
    have old : ∀ c : spray.SprayEpochCache, Yields (ok ((none : Option (U32 × U64)), fb, c)) fun a => a.1 = none → Blocks E hold T a.2.1 ∧ (a.2.1 = fb ∨ spray.feedback_expire fb now = ok a.2.1) :=
      fun _ => .ret fun _ => ⟨⟨q, inv, le⟩, .inl rfl⟩
    have new : ∀ c : spray.SprayEpochCache, Yields (ok ((none : Option (U32 × U64)), fb1, c)) fun a => a.1 = none → Blocks E hold T a.2.1 ∧ (a.2.1 = fb ∨ spray.feedback_expire fb now = ok a.2.1) :=
      fun _ => .ret fun _ => ⟨later, .inr expire⟩
    have taken : ∀ (v : U32 × U64) (g : spray.SprayFeedbackState) (c : spray.SprayEpochCache), Yields (ok (some v, g, c)) fun a => a.1 = none → Blocks E hold T a.2.1 ∧ (a.2.1 = fb ∨ spray.feedback_expire fb now = ok a.2.1) :=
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
  have free : choiceNow x payload = none := by
    rename_i free
    rw [store_get choiceInst choiceCopy choiceOf choice_reads _ inv] at look
    cases same look
    simp only [choiceNow, sprayer, Option.bind_some]
    cases entry : StoreProof.storeMap choiceOf runtime.packets payload.val with
    | none => rfl
    | some _ => rw [entry] at free; exact absurd rfl free
  obtain ⟨⟨o, back⟩, lent, run⟩ := bound run
  rw [dense] at lent
  have idle : (∀ f, entryNow x flow = some f → usesPaths f ≠ true) →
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
  simp only [uncurry, HostArm.routed_read, bind_ok] at run
  split at run
  case isFalse off =>
    cases same run
    exact idle (fun g here on => by
      simp only [entryNow, sprayer, Option.bind_some, dense, atF] at here
      cases here; exact off on) own rfl
  rename_i routed
  have here : entryNow x flow = some f := by simp only [entryNow, sprayer, Option.bind_some, dense, atF]
  have row := each _ f c atF atC routed
  cases plbAt : f.plb with
  | some label =>
    obtain ⟨value, labelled, valueEq⟩ := PlbProof.label_of_refines x.image.seed f.flow_key label.state.moves
    simp only [plbAt, labelled, bind_ok] at run
    obtain ⟨⟨o', ps⟩, insert, run⟩ := bound run
    obtain ⟨t, step, inv', view, _⟩ := store_insert choiceInst choiceCopy choiceOf choice_reads runtime.packets inv ⟨payload, value⟩
      (store_insert_room choiceInst choiceCopy choiceOf choice_reads runtime.packets inv ⟨payload, value⟩ insert)
    obtain ⟨-, rfl⟩ := Prod.mk.inj (same (insert.symm.trans step))
    simp only [uncurry] at run
    cases same run
    rw [own]
    refine ⟨⟨rfl, _, flows, caches, rfl, rfl, size, aims, inv', each⟩, .labels f value ⟨free, here, ⟨label, plbAt, valueEq, valueEq.symm ▸ PlbSpec.labelOf_lt _ _ _⟩, fun _ => ?_, ?_⟩⟩
    · simp only [entryNow, sprayer, Option.bind_some, dense]
    · simp only [choiceNow, Option.bind_some]
      rw [view]
      simp [StoreSpec.Map.put, choiceOf]
  | none =>
  simp only [plbAt] at run
  obtain ⟨i, _, run⟩ := bound run
  obtain ⟨src, _, run⟩ := bound run
  obtain ⟨j, _, run⟩ := bound run
  obtain ⟨dst, _, run⟩ := bound run
  obtain ⟨m, _, run⟩ := bound run
  simp only [mode] at run
  obtain ⟨⟨fb, is, q, fifo, le⟩, valid⟩ := row.plain plbAt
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
    obtain ⟨table', is', others⟩ := table.wrote (y := { x with spray := some { runtime with flows := back (some ({ f with feedback := some fb' }, c')) } })
      sprayer dense rfl rfl rfl (put _ _) atF atC rfl inv fun _ => ⟨fun _ => ⟨⟨fb', rfl, (refused_blocks ⟨q, fifo, le⟩ select).1⟩, valid'⟩, fun on => absurd plbAt on⟩
    rw [← plbAt]
    refine ⟨table', .refuses f here plbAt chosen (.one here is' rfl others) (.one here is' (fun v blocked => ?_) others) _⟩
    rcases (refused_blocks ⟨q, fifo, le⟩ select).2 with rfl | expire
    · exact le_of_eq (by unfold stateOf; rw [is])
    · obtain ⟨_, expire', _, fifo'⟩ := feedback_expire_refines fifo now
      cases same (expire'.symm.trans expire)
      rw [state_blocked is fifo] at blocked ⊢
      rw [state_blocked (f := { f with feedback := some fb' }) rfl fifo']
      dsimp only at blocked ⊢
      rw [fifoExpire_lookup fifo.links.valid, expirePenalties, ite_eq_right (by omega)]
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
        ⟨fun _ => ⟨⟨fb', rfl, _, fifo', fun e mem => le e ((List.dropWhile_sublist _).subset mem)⟩, valid'⟩, fun on => absurd plbAt on⟩
    rw [← plbAt]
    have selected : Selected x.image plan now.val x
        { x with spray := some { runtime with flows := back (some ({ f with send_ordinal := next, feedback := some fb' }, c')), packets := ps } }
        flow payload f { f with send_ordinal := next, feedback := some fb' } value := by
      refine ⟨free, here, is', rfl, ?_, plbAt, ?_, others⟩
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
  have rest : (∀ f, entryNow x flow = some f → usesPaths f ≠ true) → y = x →
      FeedbackTable x.image plan now.val y ∧ Notes plan now.val x y flow value (.Ok ()) := by
    intro off eq; rw [eq]; exact ⟨table, .rests off fun _ => rfl⟩
  obtain ⟨rfl, missing, back'⟩ | ⟨f, c, rfl, atF, atC, put⟩ := flow_borrowed size lent
  · simp only [uncurry] at run
    cases same run
    exact rest (fun f here => by simp only [entryNow, sprayer, Option.bind_some, dense, missing] at here; cases here) (idle back' rfl)
  have own : back (some (f, c)) = .Dense flows caches := by
    obtain ⟨flows', caches', eq, one, two⟩ := put f c
    rw [eq, show flows' = flows from alloc.vec.Vec.ext _ _ (one.trans (set_same atF)), show caches' = caches from alloc.vec.Vec.ext _ _ (two.trans (set_same atC))]
  simp only [uncurry, HostArm.routed_read, bind_ok] at run
  split at run
  case isFalse off =>
    cases same run
    exact rest (fun g here on => by
      simp only [entryNow, sprayer, Option.bind_some, dense, atF] at here
      cases here; exact off on) (idle own rfl)
  rename_i routed
  have here : entryNow x flow = some f := by simp only [entryNow, sprayer, Option.bind_some, dense, atF]
  have row := each _ f c atF atC routed
  by_cases plbAt : f.plb = none
  swap
  · have off := row.labelled plbAt
    simp only [off, core.option.Option.as_mut, bind_ok] at run
    have none' : y = x := by
      cases same run
      exact idle (sfs := back (some ({ f with feedback := none }, c))) (by rw [← off]; exact own) rfl
    cases same run
    rw [none']
    exact ⟨table, .labelled f here plbAt (fun _ => rfl) _⟩
  obtain ⟨⟨fb, is, q, fifo, le⟩, valid⟩ := row.plain plbAt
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
    exact .refuses f here ordinal (fun _ => by rw [none']) (fun _ _ _ _ was now' _ => by rw [none', was] at now'; cases now'; exact le_rfl) _
  | some st =>
    rw [chosen] at spec ordinal
    obtain ⟨fb', q', penal, cursor', fifo', blocked, le'⟩ := spec
    simp only [penal, bind_ok, uncurry, ↓reduceIte] at run
    cases same run
    obtain ⟨table', is', others⟩ := table.wrote
      (y := { x with spray := some { runtime with flows := back (some ({ f with feedback := some fb' }, c)) } })
      sprayer dense rfl rfl rfl (put _ _) atF atC rfl inv fun _ => ⟨fun _ => ⟨⟨fb', rfl, _, fifo', le'⟩, valid⟩, fun on => absurd plbAt on⟩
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

/-- **The PLB step of a flow** writes at most the counters of its row. It holds in each mode. -/
theorem plb_written {runtime : scalar.SprayRuntime} {flows caches} {flow : event.FlowId} {ack : plb.AckEvent} {r}
    (sprayer : x.spray = some runtime) (dense : runtime.flows = .Dense flows caches) (size : caches.val.length = flows.val.length)
    (run : scalar.TransitionState.plb_ack x flow ack = ok (r, y)) :
    (y = x ∧ ∀ f, entryNow x flow = some f → f.plb = none) ∨
    ∃ f c row next moved, ∃ back : Option (spray.SprayFlowState × spray.SprayEpochCache) → scalar.SprayFlowStore,
      r = .Ok () ∧ flows.val[(UScalar.cast .Usize flow).val]? = some f ∧ caches.val[(UScalar.cast .Usize flow).val]? = some c ∧ f.plb = some row ∧
      plb.compute_plb row.config row.state ack = ok (next, moved) ∧
      y = { x with spray := some { runtime with flows := back (some ({ f with plb := some { row with state := next } }, c)) } } ∧
      ∀ f' c', ∃ flows' caches', back (some (f', c')) = scalar.SprayFlowStore.Dense flows' caches' ∧
        flows'.val = flows.val.set (UScalar.cast .Usize flow).val f' ∧ caches'.val = caches.val.set (UScalar.cast .Usize flow).val c' := by
  unfold scalar.TransitionState.plb_ack at run
  simp only [sprayer] at run
  obtain ⟨⟨o, back⟩, lent, run⟩ := bound run
  rw [dense] at lent
  have idle : ∀ {sfs}, sfs = scalar.SprayFlowStore.Dense flows caches → y = { x with spray := some { runtime with flows := sfs } } → y = x := by
    rintro _ rfl rfl
    rw [← dense, ← sprayer]
  obtain ⟨rfl, missing, back'⟩ | ⟨f, c, rfl, atF, atC, put⟩ := flow_borrowed size lent
  · simp only [uncurry] at run
    cases same run
    exact .inl ⟨idle back' rfl, fun f here => by simp only [entryNow, sprayer, Option.bind_some, dense, missing] at here; cases here⟩
  simp only [uncurry] at run
  cases plbAt : f.plb with
  | none =>
    simp only [plbAt] at run
    have own : back (some (f, c)) = .Dense flows caches := by
      obtain ⟨flows', caches', eq, one, two⟩ := put f c
      rw [eq, show flows' = flows from alloc.vec.Vec.ext _ _ (one.trans (set_same atF)), show caches' = caches from alloc.vec.Vec.ext _ _ (two.trans (set_same atC))]
    cases same run
    refine .inl ⟨idle own rfl, fun g here => ?_⟩
    simp only [entryNow, sprayer, Option.bind_some, dense, atF] at here
    cases here; exact plbAt
  | some row =>
    simp only [plbAt] at run
    obtain ⟨⟨next, moved⟩, step, run⟩ := bound run
    simp only [uncurry] at run
    cases same run
    exact .inr ⟨f, c, row, next, moved, back, rfl, atF, atC, plbAt, step, rfl, put⟩

/-- What the PLB step does, from what it writes. -/
theorem plb_follows {runtime : scalar.SprayRuntime} {flows caches} {flow : event.FlowId} {ack : plb.AckEvent} {r}
    (sprayer : x.spray = some runtime) (dense : runtime.flows = .Dense flows caches) (size : caches.val.length = flows.val.length)
    (run : scalar.TransitionState.plb_ack x flow ack = ok (r, y)) : LabelFollows x y flow ack r := by
  obtain ⟨rfl, off⟩ | ⟨f, c, row, next, moved, back, rfl, atF, _, is, step, rfl, put⟩ := plb_written sprayer dense size run
  · exact .rests off (fun _ => rfl) _
  · obtain ⟨flows', caches', eq, set, _⟩ := put { f with plb := some { row with state := next } } c
    have inF := (List.getElem?_eq_some_iff.mp atF).1
    refine .counts f row next moved (by simp only [entryNow, sprayer, Option.bind_some, dense, atF]) is
      (by simp only [entryNow, Option.bind_some, eq, set, List.getElem?_set_self inF]) step (fun valid window room => ?_) fun other ne => ?_
    · obtain ⟨_, step', spec⟩ := PlbProof.compute_plb_refines row.config row.state ack valid window room
      cases same (step.symm.trans step')
      exact spec
    · have ne : (UScalar.cast .Usize flow).val ≠ (UScalar.cast .Usize other).val := fun eq => ne (UScalar.eq_of_val_eq eq.symm)
      simp only [entryNow, sprayer, Option.bind_some, eq, dense, set, List.getElem?_set_ne ne]

/-- **Each change of the sprayer at the time `now` is on its specification**, and it keeps the table. -/
theorem SprayMove.on_spec {now : U64} {asks : Asks} (table : FeedbackTable im plan now.val x) (has : im.spray = some plan) (mode : plan.config.mode = .Feedback)
    (move : SprayMove now asks x y) : FeedbackTable im plan now.val y ∧ Does im plan now asks x y := by
  cases move with
  | still net eq => exact ⟨table.of net eq, .rests (fun _ => by unfold entryNow; rw [eq]) (.same eq)⟩
  | inject packet r run => exact (feedback_injected table has mode run).imp_right (.injects packet r run)
  | note flow value r heard run => exact (feedback_noted table has mode run).imp_right (.notes flow value r heard run)
  | label flow ack r heard run =>
    have whole := table
    obtain ⟨net, runtime, flows, caches, sprayer, dense, size, aims, inv, each⟩ := table
    refine ⟨?_, .follows flow ack r heard run (plb_follows sprayer dense size run)⟩
    obtain ⟨rfl, _⟩ | ⟨f, c, row, next, _, back, _, atF, atC, is, _, rfl, put⟩ := plb_written sprayer dense size run
    · exact whole
    · refine (whole.wrote (y := { x with spray := some { runtime with flows := back (some ({ f with plb := some { row with state := next } }, c)) } })
        sprayer dense rfl rfl rfl (put _ _) atF atC (by simp only [aim, usesPaths, labelInputs, is, Option.map_some]) inv fun on => ?_).1
      exact ⟨nofun, fun _ => (each _ f c atF atC on).labelled (by rw [is]; nofun)⟩
  | drop _ payload gone run =>
    have whole := run
    obtain ⟨net, runtime, flows, caches, sprayer, dense, size, aims, inv, each⟩ := table
    unfold scalar.TransitionState.drop_spray_choice at run
    obtain ⟨full, _, run⟩ := bound run
    simp only [sprayer] at run
    obtain ⟨ps, removed, inv', _, _⟩ := store_remove choiceInst choiceCopy choiceOf choice_reads runtime.packets inv payload
    rw [removed] at run
    simp only [bind_ok, uncurry] at run
    have done : ∀ list, y = { x with spray := some { runtime with packets := ps, departed := list } } →
        FeedbackTable im plan now.val y ∧ Does im plan now asks x y := by
      rintro list rfl
      exact ⟨⟨net, _, flows, caches, rfl, dense, size, aims, inv', each⟩,
        .rests (fun _ => by simp only [entryNow, sprayer, Option.bind_some]) (.drops payload gone whole)⟩
    split at run
    · cases same run; exact done _ rfl
    · split at run
      · obtain ⟨list, _, run⟩ := bound run
        cases same run; exact done _ rfl
      · cases same run; exact done _ rfl
  | copy reply value asked made run =>
    have whole := run
    obtain ⟨net, runtime, flows, caches, sprayer, dense, size, aims, inv, each⟩ := table
    unfold scalar.TransitionState.install_spray_choice at run
    simp only [sprayer] at run
    obtain ⟨⟨_, ps⟩, insert, run⟩ := bound run
    obtain ⟨t, step, inv', _, _⟩ := store_insert choiceInst choiceCopy choiceOf choice_reads runtime.packets inv ⟨reply.id, value⟩
      (store_insert_room choiceInst choiceCopy choiceOf choice_reads runtime.packets inv ⟨reply.id, value⟩ insert)
    obtain ⟨-, rfl⟩ := Prod.mk.inj (same (insert.symm.trans step))
    cases same run
    exact ⟨⟨net, _, flows, caches, rfl, dense, size, aims, inv', each⟩,
      .rests (fun _ => by simp only [entryNow, sprayer, Option.bind_some]) (.copies reply value asked made whole)⟩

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

/-- **An injection in the mode `Feedback`** gives a choice to no packet but its own, and this is the one that the specification selects. -/
theorem feedback_held {now : U64} {flow : event.FlowId} {payload p : event.PayloadId} {value : U32} {r} (table : FeedbackTable im plan now.val x)
    (spraying : im.spray = some plan) (mode : plan.config.mode = .Feedback)
    (run : scalar.TransitionState.spray_commit_injection x flow payload now = ok (r, y)) (has : Held y p value) :
    Held x p value ∨ payload = p ∧ r = .Ok () ∧ ((∃ f f', Selected im plan now.val x y flow p f f' value) ∨ ∃ f, Labelled im x y flow p f value) := by
  have whole := table
  obtain ⟨rfl, runtime, flows, caches, sprayer, dense, size, _, inv, _⟩ := table
  have back : ∀ sfs, Held { x with spray := some { runtime with flows := sfs } } p value → Held x p value := by
    rintro sfs (h | ⟨_, is, h⟩)
    · left; simpa only [choiceNow, sprayer, Option.bind_some] using h
    · cases is; exact .inr ⟨runtime, sprayer, h⟩
  have ends : Yields (scalar.TransitionState.spray_commit_injection x flow payload now) fun a => Held a.2 p value → Held x p value ∨
      payload = p ∧ a.1 = .Ok () ∧ choiceNow x p = none ∧ choiceNow a.2 p = some value ∧ ∃ f, entryNow x flow = some f ∧ usesPaths f = true := by
    unfold scalar.TransitionState.spray_commit_injection
    rw [sprayer, spraying]
    dsimp only
    rw [store_get choiceInst choiceCopy choiceOf choice_reads _ inv, bind_ok]
    split
    · exact .ret .inl
    rename_i free
    refine .bind (fun a => a.1.elim True fun e => entryNow x flow = some e.1) ?_ ?_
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
    rw [HostArm.routed_read, bind_ok]
    split
    swap; · exact .ret fun h => .inl (back _ h)
    rename_i routed
    -- Both kinds of flows put the choice of the packet into the store.
    have stored : ∀ (v : U32) (sfs : scalar.SprayFlowStore), Yields (do
        let (_, ps) ← packet_store.PacketStore.insert scalar.SprayPacketEntry.Insts.Days_executorPacket_storeResident
          scalar.SprayPacketEntry.Insts.CoreMarkerCopy runtime.packets { payload, value := v }
        ok ((core.result.Result.Ok () : core.result.Result Unit scalar.ExecutionError), { x with spray := some { runtime with flows := sfs, packets := ps } }))
        fun a => Held a.2 p value → Held x p value ∨
          payload = p ∧ a.1 = .Ok () ∧ choiceNow x p = none ∧ choiceNow a.2 p = some value ∧ ∃ f, entryNow x flow = some f ∧ usesPaths f = true := by
      intro v sfs
      refine .bind (fun a => StoreProof.storeMap choiceOf a.2 = (StoreProof.storeMap choiceOf runtime.packets).put (choiceOf ⟨payload, v⟩) ⟨payload, v⟩) ?_ ?_
      · rintro ⟨o', ps⟩ insert
        obtain ⟨t, step, _, view, _⟩ := store_insert choiceInst choiceCopy choiceOf choice_reads runtime.packets inv ⟨payload, v⟩
          (store_insert_room choiceInst choiceCopy choiceOf choice_reads runtime.packets inv ⟨payload, v⟩ insert)
        obtain ⟨-, rfl⟩ := Prod.mk.inj (same (insert.symm.trans step))
        exact view
      · rintro ⟨_, ps⟩ view
        refine .ret fun h => ?_
        by_cases eq : payload = p
        · subst eq
          rcases h with h | ⟨_, is, h⟩
          · refine .inr ⟨rfl, rfl, ?_, h, sf, entry, routed⟩
            simp only [choiceNow, sprayer, Option.bind_some]
            cases there : StoreProof.storeMap choiceOf runtime.packets payload.val with
            | none => rfl
            | some _ => rw [there] at free; exact absurd rfl free
          · cases is; exact .inl (.inr ⟨runtime, sprayer, h⟩)
        · left
          rcases h with h | ⟨_, is, h⟩
          · left
            have ne : p.val ≠ payload.val := fun h => eq (UScalar.eq_of_val_eq h.symm)
            simp only [choiceNow, Option.bind_some, view] at h
            simp only [choiceNow, sprayer, Option.bind_some]
            simpa [StoreSpec.Map.put, choiceOf, ne] using h
          · cases is; exact .inr ⟨runtime, sprayer, h⟩
    split
    swap; · exact .skip fun _ => stored _ _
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
      exact stored v _
  rcases ends _ run has with old | ⟨rfl, ok', none', now', f, here, routed⟩
  · exact .inl old
  · dsimp only at ok' now'
    subst ok'
    have does := (feedback_injected whole spraying mode run).2
    by_cases plain : f.plb = none
    · obtain ⟨f', v, selected⟩ := does.selected none' here routed plain
      obtain rfl := Option.some.inj (selected.drawn.symm.trans now')
      exact .inr ⟨rfl, rfl, .inl ⟨f, f', selected⟩⟩
    · obtain ⟨v, labelled⟩ := does.labelled none' here routed plain
      obtain rfl := Option.some.inj (labelled.drawn.symm.trans now')
      exact .inr ⟨rfl, rfl, .inr ⟨f, labelled⟩⟩


/-- **A congestion note** gives no packet a choice. -/
theorem noted_held {runtime : scalar.SprayRuntime} {now : U64} {flow : event.FlowId} {v value : U32} {p : event.PayloadId} {r}
    (sprayer : x.spray = some runtime) (run : scalar.TransitionState.spray_record_marked_feedback x flow now v = ok (r, y)) (has : Held y p value) :
    Held x p value := by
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
    dsimp only [uncurry]
    rw [HostArm.routed_read, bind_ok]
    refine .branch (.skip ?_) (.ret (back _))
    rintro ⟨o, back''⟩
    cases o with
    | none => exact .ret (back _)
    | some fb =>
      refine .skip ?_
      rintro ⟨_, _⟩
      exact .branch (.ret (back _)) (.ret (back _))
  exact ends _ run has

/-- **The PLB step** gives no packet a choice. -/
theorem plb_held {runtime : scalar.SprayRuntime} {flows caches} {flow : event.FlowId} {ack : plb.AckEvent} {r} {p : event.PayloadId} {value : U32}
    (sprayer : x.spray = some runtime) (dense : runtime.flows = .Dense flows caches) (size : caches.val.length = flows.val.length)
    (run : scalar.TransitionState.plb_ack x flow ack = ok (r, y)) (has : Held y p value) : Held x p value := by
  obtain ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := plb_written sprayer dense size run
  · exact has
  · rcases has with h | ⟨_, is, h⟩
    · left; simpa only [choiceNow, sprayer, Option.bind_some] using h
    · cases is; exact .inr ⟨runtime, sprayer, h⟩

/-- **Where the choice of a packet comes from**: the specification selected it at an injection of this packet, or it was the label of its flow
    (PLB) at this injection, or the packet is a reply
    and `asks` permits the choice for it. -/
inductive Origin (im : image.SimulationImage) (plan : spray.SprayImage) (now : U64) (asks : Asks) (p : event.PayloadId) (value : U32) : Prop
  | selected {z w : scalar.TransitionState} {packet : image.PacketDescriptor} {f f' : spray.SprayFlowState} (is : packet.id = p)
      (table : FeedbackTable im plan now.val z) (selected : Selected im plan now.val z w packet.flow p f f' value)
      (run : scalar.TransitionState.spray_commit_injection z packet.flow p now = ok (.Ok (), w))
  | labelled {z w : scalar.TransitionState} {packet : image.PacketDescriptor} {f : spray.SprayFlowState} (is : packet.id = p)
      (table : FeedbackTable im plan now.val z) (labelled : Labelled im z w packet.flow p f value)
      (run : scalar.TransitionState.spray_commit_injection z packet.flow p now = ok (.Ok (), w))
  | copied (reply : image.PacketDescriptor) (is : reply.id = p) (asked : asks reply value)

theorem SprayMove.origin {now : U64} {asks : Asks} {p : event.PayloadId} {value : U32} (table : FeedbackTable im plan now.val x) (spraying : im.spray = some plan)
    (mode : plan.config.mode = .Feedback) (move : SprayMove now asks x y) (has : Held y p value) : Held x p value ∨ Origin im plan now asks p value := by
  have whole := table
  obtain ⟨net, runtime, flows, caches, sprayer, dense, size, _, inv, _⟩ := table
  cases move with
  | still _ eq => left; unfold Held choiceNow at has ⊢; rw [eq] at has; exact has
  | drop _ payload _ run => exact .inl ((dropped_held sprayer inv run).2 _ _ has)
  | copy reply v asked _ run =>
    rcases (copied_held sprayer inv run).2 _ _ has with old | ⟨is, rfl⟩
    · exact .inl old
    · exact .inr (.copied reply is asked)
  | note flow v r _ run => exact .inl (noted_held sprayer run has)
  | inject packet r run =>
    rcases feedback_held whole spraying mode run has with old | ⟨is, rfl, ⟨f, f', selected⟩ | ⟨f, labelled⟩⟩
    · exact .inl old
    · subst is; exact .inr (.selected rfl whole selected run)
    · subst is; exact .inr (.labelled rfl whole labelled run)
  | label flow ack r _ run => exact .inl (plb_held sprayer dense size run has)

end DispatchProof.OnSpec
