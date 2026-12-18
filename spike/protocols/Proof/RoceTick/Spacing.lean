import Proof.RoceTick.Execute

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof
open LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row)
open LeanGuard.Days

private theorem on_grid_step (c : SenderConfig) (rate now due : Nat) (inside : Bool)
    (s : SenderState) (why : Option TickPark) :
    let out := (reference c rate now due inside s why).state
    out.gridAnchorNs = s.gridAnchorNs ∧
      (out.pacer = .armed → out.nextTickNs = some (now + c.pacingIntervalNs)) := by
  have anchor : (debit c rate now s).1.gridAnchorNs = s.gridAnchorNs := by
    simp only [debit]
    split_ifs <;> rfl
  match why with
  | some .ClassPaused | some .WindowBlocked =>
    simp [reference, onPausedTick, onWindowBlockedTick, settle]
    split <;> simp
  | none =>
    rw [reference, factor, finish_cases]
    simp only
    split_ifs <;> refine ⟨anchor, ?_⟩
    all_goals simp [park_state, (keep_state _ _ _ _).1, (keep_state _ _ _ _).2, stop, settle]
    split <;> simp

/-- The state, class and config at the next tick of the same generator
    are exactly the ones carried by the current tick. -/
structure Successor (w x : SenderRow) : Prop where
  flow : x.flowId = w.flowId
  host : x.nodeId = w.nodeId
  dataClass : x.dataClass = w.dataClass
  config : x.config = w.config
  state : x.before = w.after
  armed : w.after.pacer = .armed
  anchor : x.before.gridAnchorNs = w.before.gridAnchorNs
  grid : x.key.timeNs = w.key.timeNs + w.config.pacingIntervalNs
  key : w.key < x.key

def forPair (id : Nat) (rows : List SenderRow) : List SenderRow :=
  rows.filter fun w => w.flowId == id

structure AtHead (d : Network) (s : World) (id : Nat) (w : SenderRow) : Prop where
  node : w.nodeId = owner d id
  flow : w.flowId = id
  armed : w.before.pacer = .armed
  due : w.before.nextTickNs = some w.key.timeNs
  comes : match s.pairs id with
    | none => w.key.timeNs = w.before.gridAnchorNs
    | some a => w.before = a.view ∧ w.config = a.config ∧ w.dataClass = a.dataClass.val

theorem first_step {d : Network} {s : World} {a : Pair} {k : event.EventKey} {o : Output}
    (line : Nat) (stable : Stable s) (arrival : Dispatch d s a k) :
    AtHead d s a.flow (projected d s a k o line) := by
  have ready := (arrival.ready stable).2
  refine ⟨rfl, rfl, ready.next.1, ready.next.2, ?_⟩
  have prev := arrival.previous
  cases earlier : s.pairs a.flow with
  | none =>
    rw [earlier] at prev
    have clock : a.view.nextTickNs = some a.view.gridAnchorNs :=
      congrArg SenderState.nextTickNs prev.2
    exact Option.some.inj (ready.next.2.symm.trans clock)
  | some b =>
    rw [earlier] at prev
    change b = a at prev
    subst b
    exact ⟨rfl, rfl, rfl⟩

theorem next_step {d : Network} {s : World} {a : Pair} {k : event.EventKey}
    {o : Output} {x : SenderRow} (line : Nat) (active : Steady a)
    (h : Faithful (params d s a k) a.g a.r false o)
    (head : AtHead d (write d s a o) a.flow x) :
    Successor (projected d s a k o line) x := by
  have saved := head.comes
  simp only [write, ite_true] at saved
  obtain ⟨state, config, dataClass⟩ := saved
  have same : (advance a o).config = a.config := by
    simp only [Pair.config, advance, h.scheduled.config]
    match reason a.g a.r false with | none | some .ClassPaused | some .WindowBlocked => rfl
  have out : x.before = (predicted (params d s a k) a.g a.r false).state :=
    state.trans h.scheduled.observed.state
  have armed := head.armed
  have live := head.due
  rw [out] at live armed
  have pair := on_grid_step (senderConfig a.r) a.rate k.time_ns.val
    (controllerDue a.r.controller) (within (params d s a k) a.config) a.view (reason a.g a.r false)
  have time : x.key.timeNs = k.time_ns.val + a.config.pacingIntervalNs :=
    Option.some.inj (live.symm.trans (pair.2 armed))
  have cfg := active.config
  simp only [validSenderConfig, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at cfg
  have spacing : k.time_ns.val < x.key.timeNs := by
    rw [time]
    exact Nat.lt_add_of_pos_right cfg.2.2.2.2.1
  exact ⟨head.flow, head.node, dataClass, config.trans same, state,
    (congrArg SenderState.pacer state).symm.trans head.armed,
    (congrArg SenderState.gridAnchorNs out).trans pair.1, time, Or.inl spacing⟩

/-- Each flow separately forms a chain even if the surrounding global
    sequence was not assumed ordered. Other senders may intervene. -/
theorem History.spaced {d : Network} {s z : World} {rows : List SenderRow}
    (steps : History d s rows z) (stable : Stable s) (id : Nat) :
    (forPair id rows).IsChain Successor ∧
      ∀ w, (forPair id rows).head? = some w → AtHead d s id w := by
  induction steps with
  | done => simp [forPair]
  | @step s z a k o rec ws line arrive run observed _ ih =>
    obtain ⟨steady, ready⟩ := arrive.toDispatch.ready stable
    obtain ⟨h, actual, call, fields⟩ :=
      tick_record _ _ _ a.r.controller _ a.dataClass false ready _ run
    simp only [observed, ok.injEq, mechanism_trace.MechanismTransitionRecord.Roce.injEq,
      RoceTransitionRecord.Sender.injEq] at call
    subst actual
    have eq : senderRow rec line = projected d s a k o line := (fields line).fields
    obtain ⟨chain, front⟩ := ih (stable.after arrive.toDispatch h)
    have flow : (senderRow rec line).flowId = a.flow := by rw [eq]; rfl
    by_cases own : a.flow = id
    · subst id
      have listed : forPair a.flow (senderRow rec line :: ws) =
          projected d s a k o line :: forPair a.flow ws := by
        simp [forPair, eq, projected, row, Pair.flow]
      rw [listed]
      refine ⟨?_, ?_⟩
      · cases rest : forPair a.flow ws with
        | nil => exact .singleton _
        | cons w tail =>
          rw [rest] at chain
          exact List.isChain_cons_cons.mpr
            ⟨next_step line steady h (front w (by rw [rest]; rfl)), chain⟩
      · intro w first
        cases first
        exact first_step line stable arrive.toDispatch
    · have skip : forPair id (senderRow rec line :: ws) = forPair id ws := by
        simp [forPair, flow, own]
      rw [skip]
      refine ⟨chain, ?_⟩
      intro w first
      obtain ⟨node, flowId, armed, due, prev⟩ := front w first
      refine ⟨node, flowId, armed, due, ?_⟩
      simpa [write, Ne.symm own] using prev

private theorem numbered (rows : List SenderRow) (chain : rows.IsChain Successor) (base : Nat)
    (start : ∀ w, rows.head? = some w →
      w.key.timeNs = w.before.gridAnchorNs + base * w.config.pacingIntervalNs)
    (n : Nat) (x : SenderRow) (atIndex : rows[n]? = some x) :
    x.key.timeNs = x.before.gridAnchorNs + (base + n) * x.config.pacingIntervalNs := by
  induction rows generalizing n base with
  | nil => simp at atIndex
  | cons w ws ih =>
    have first := start w rfl
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atIndex
      subst x
      exact first
    | succ n =>
      rw [List.getElem?_cons_succ] at atIndex
      have next : ∀ u, ws.head? = some u →
          u.key.timeNs = u.before.gridAnchorNs + (base + 1) * u.config.pacingIntervalNs := by
        intro u head
        cases ws with
        | nil => contradiction
        | cons v vs =>
          cases head
          have step := (List.isChain_cons_cons.mp chain).1
          rw [step.grid, step.anchor, step.config, first, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      rw [show base + n.succ = base + 1 + n by omega]
      exact ih chain.tail (base + 1) next n atIndex

/-- Zero-based tick number within one flow, including its final tick. -/
theorem History.grid {d : Network} {z : World} {rows : List SenderRow}
    {hosts : Nat → Counters} (steps : History d (start hosts) rows z) (id n : Nat)
    (w : SenderRow) (atIndex : (forPair id rows)[n]? = some w) :
    w.key.timeNs = w.before.gridAnchorNs + n * w.config.pacingIntervalNs := by
  obtain ⟨chain, first⟩ := steps.spaced (stable_start _) id
  have anchored : ∀ x, (forPair id rows).head? = some x →
      x.key.timeNs = x.before.gridAnchorNs + 0 * x.config.pacingIntervalNs := by
    intro x head
    simp only [Nat.zero_mul, Nat.add_zero]
    exact (first x head).comes
  simpa using numbered _ chain 0 anchored n w atIndex

theorem History.ordered_flow {d : Network} {z : World} {rows : List SenderRow}
    {hosts : Nat → Counters} (steps : History d (start hosts) rows z) (id : Nat) :
    (forPair id rows).IsChain fun w x => w.key < x.key := by
  exact (steps.spaced (stable_start _) id).1.imp fun _ _ step => step.key

/-- For a single flow the arithmetic already forces the global key order. -/
theorem History.single_iff {d : Network} {z : World} {rows : List SenderRow}
    {hosts : Nat → Counters} (steps : History d (start hosts) rows z)
    (count : 0 < d.count.val) (id : Nat) (single : ∀ w ∈ rows, w.flowId = id) :
    checkTrace (some d.stop.val) d.horizon rows [] [] (some []) = .ok () ↔ Ends d z := by
  have allRows : forPair id rows = rows :=
    List.filter_eq_self.mpr fun w hw => beq_iff_eq.mpr (single w hw)
  have ordered := steps.ordered_flow id
  rw [allRows] at ordered
  rw [steps.trace_iff count]
  exact and_iff_right ordered

end RoceTickProof
