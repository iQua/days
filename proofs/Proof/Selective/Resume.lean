import Proof.Selective.Held
import Proof.Selective.Control

/-! # The resume of a parked sender

`resume_refines`: the shipped `scalar.selective.resume_one`, after the end of a pause or the return
of a credit, is `onResume` of the specification, with the rate of the controller after its advance
to this instant. -/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce RustTime.event
  RustTime.roce_selective RustTime.scalar RustTime.scalar.selective SelectiveSpec
open PfcControl.Grid (senderConfig status)
open LeanGuard.Days.Roce (Pacer Status restartTime)

/-- The last call of each step after the choice of the pacer: it only predicts the status again. -/
theorem settles {g r s G} {parked : GeneratorStatus} (h : SenderInv g r s) (cursor : CursorLeMin s) (ack : Nat)
    (keeps : s.exhausted = false → parked = g.next_emission.status)
    (run : settle_selective_sender g r s parked = ok G) (k : FlowGeneratorKind) :
    selectiveSenderState {G with kind := k} r s = settleSelective (selectiveConfig r s ack) (rate r)
        (selectiveSenderState g r s) (selectiveSenderState g r s).status ∧
      SenderInv {G with kind := k} r s := by
  obtain ⟨⟨st, out, rfl⟩, same⟩ := settle_run h cursor parked ack (selectiveSenderState g r s).pacer
    (selectiveSenderState g r s).nextTickNs (selectiveSenderState g r s).status state_armed (by
      simp only [selectiveSenderState, selectivePacer]
      rintro (on | ⟨live, stop⟩)
      · simp [on]
      · rw [keeps live] at stop
        cases armed : r.pacer_armed <;> simp [live, stop]) run
  refine ⟨(same k).trans ?_, facts_iff.mpr {h.facts with}⟩
  change settleSelective _ _ (selectiveSenderState g r s) _ = _
  cases ended : s.exhausted with
  | false => rw [keeps ended]; rfl
  | true =>
    have : (selectiveSenderState g r s).exhausted = true := ended
    simp only [settleSelective, this, ite_true]

theorem Restarted.live {g g' r r' s} (h : Restarted g g' r r') (l : Live g r s) : Live g' r' s := by
  obtain ⟨⟨e, d, rfl⟩, ⟨a, p, w, rfl⟩, parked⟩ := h
  exact ⟨⟨facts_iff.mpr {l.valid.inv.facts with}, l.valid.cursor, parked⟩,
    l.ready.follows rfl rfl rfl l.ready.alpha l.ready.dormant l.ready.fixed⟩

/-- The controller of a live sender changes only its own state. -/
theorem Controlled.live {g r s d x} (h : Controlled r d x) (l : Live g r s) : Live g {r with controller := d} s :=
  ⟨⟨facts_iff.mpr {l.valid.inv.facts with rate := by rw [h.config]; exact l.valid.inv.facts.rate},
    l.valid.cursor, l.valid.parked⟩, h.ready⟩

theorem Controlled.selective {r s d x} (h : Controlled r d x) (ack : Nat) :
    selectiveConfig {r with controller := d} s ack = selectiveConfig r s ack := by
  unfold selectiveConfig
  rw [show senderConfig {r with controller := d} = senderConfig r from RoceProof.same_config r d h.config]

/-- The step asks one question of the end of the run, and the answer does not change the question. -/
theorem answered {f : Bool → Option Nat} (same : ∀ w, f w = f false) (stop : Nat) :
    ∃ w, ∀ q, f w = some q → w = decide (q ≤ stop) := by
  cases h : f false with
  | none => exact ⟨false, fun q asks => by rw [h] at asks; cases asks⟩
  | some q => exact ⟨decide (q ≤ stop), fun q' asks => by rw [same, h] at asks; cases asks; rfl⟩

theorem restart_question (c : Config) (now : Nat) (w clocked : Bool) (s : SelectiveSenderState) :
    (restartSelective c now w clocked s).2 = (restartSelective c now false clocked s).2 := by
  unfold restartSelective
  split
  · rfl
  · cases w <;> rfl

theorem restartFeedback_grid (c : Config) (b now d : Nat) (w : Bool) (s : SelectiveSenderState) :
    restartFeedback c b now d w none s = restartSelective c now w false s := by
  unfold restartFeedback restartSelective
  split <;> rfl

/-- The size of an ACK is not a part of the sender. -/
theorem config_any {r r' s s'} {ack : Nat} (same : selectiveConfig r' s' ack = selectiveConfig r s ack) :
    ∀ n, selectiveConfig r' s' n = selectiveConfig r s n := by
  intro n
  simp only [selectiveConfig, Config.mk.injEq, true_and] at same ⊢
  exact same

/-- The state after a resume, a timeout, an ACK or a NACK, against the result of the specification. -/
structure Reacted (g g' : FlowGeneratorState) (r r' : RoceGenerator) (s s' : RoceSelectiveSenderState)
    (stop : Nat) (within : Bool) (tick : Option U64) (out : SelectiveSenderResult) : Prop where
  state : selectiveSenderState g' r' s' = out.state
  tick : tick.map UScalar.val = armedTick (selectiveSenderState g r s) out.state
  stop : ∀ q, out.stopQuery = some q → within = decide (q ≤ stop)
  live : Live g' r' s'
  kind : g'.kind = .Roce r'
  /-- The step does not change the configuration, so the next step starts from the same one. -/
  config : ∀ ack, selectiveConfig r' s' ack = selectiveConfig r s ack
  /-- The pair waits for the link afterwards exactly if it waited before and still has data to send and no next tick. -/
  held : Held g' r' s' ↔ Held g r s ∧ waitsOn (selectiveConfig r s 0) out.state = true

theorem armedTick_settle (c : Config) (b : Nat) (before x : SelectiveSenderState) (q : Status) :
    armedTick before (settleSelective c b x q) = armedTick before x := by
  unfold armedTick
  by_cases on : x.pacer = .armed
  · have : (settleSelective c b x q).nextTickNs = x.nextTickNs := by simp [settleSelective, on]
    simp only [settle_armed, this]
  · simp only [settle_armed, on, and_false, ite_false]

theorem resume_refines {T : Type} {inst : core.ops.function.Fn T FlowId (core.result.Result U8 ExecutionError)}
    {parent : Event} {stop : U64} {g g' : FlowGeneratorState} {r : RoceGenerator} {s : RoceSelectiveSenderState}
    {priority : T} {records records' : alloc.vec.Vec mechanism_trace.MechanismTransitionRecord}
    {o : Option (PayloadId × U64)} (ack : Nat) (l : Live g r s) (kind : g.kind = .Roce r)
    (run : resume_one inst parent stop g s priority records = ok (.Ok o, g', records')) :
    ∃ r' t within,
      Reacted g g' r r' s s stop.val within t
        (onResume (selectiveConfig r s ack) (rate r') parent.key.time_ns.val within (selectiveSenderState g r s)) ∧
      o = t.map (fun t => (r.pacing_timer_payload, t)) ∧
      Controlled r r'.controller (if isComplete (selectiveConfig r s ack) (selectiveSenderState g r s) || s.exhausted
        then DcqcnProof.state r.controller
        else (LeanGuard.Days.Dcqcn.materialize (DcqcnProof.cfg r.controller.config)
          (DcqcnProof.state r.controller) parent.key.time_ns.val).1) := by
  unfold resume_one at run
  rw [kind] at run
  dsimp only at run
  obtain ⟨before, _, run⟩ := bind_eq_ok run
  rw [is_complete_refines (ackSize := ack) l.valid.inv] at run
  simp only [bind_ok] at run
  obtain ⟨⟨s1, fixed⟩, choice, run⟩ := bind_eq_ok run
  have choice : s1 = s ∧ fixed = (isComplete (selectiveConfig r s ack) (selectiveSenderState g r s) || s.exhausted) := by
    cases done : isComplete (selectiveConfig r s ack) (selectiveSenderState g r s) <;>
      simp only [done, Bool.false_eq_true, ite_false, ite_true, ok.injEq, Prod.mk.injEq] at choice <;>
      simp [← choice.1, ← choice.2]
  obtain ⟨rfl, rfl⟩ := choice
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨a, c⟩, advanced, run⟩ := bind_eq_ok run
  obtain ⟨control, -⟩ := advance_refines l.ready advanced
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨records1, c1⟩, noted, run⟩ := bind_eq_ok run
  have : c = c1 := by
    cases a with
    | none => simp only [ok.injEq, Prod.mk.injEq] at noted; exact noted.2
    | some p =>
      obtain ⟨p, q⟩ := p
      obtain ⟨_, _, noted⟩ := bind_eq_ok noted
      obtain ⟨_, _, noted⟩ := bind_eq_ok noted
      simp only [ok.injEq, Prod.mk.injEq] at noted
      exact noted.2
  subst this
  try simp only [uncurry_apply_pair] at run
  obtain ⟨⟨t, g1, r1⟩, restarted, run⟩ := bind_eq_ok run
  try simp only [uncurry_apply_pair] at run
  cases t with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok t =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨g2, parked⟩, chosen, run⟩ := bind_eq_ok run
  have chosen : g1 = g2 ∧ (s1.exhausted = false → parked = g1.next_emission.status) := by
    cases ended : s1.exhausted <;>
      simp only [ended, Bool.false_eq_true, ite_false, ite_true, ok.injEq, Prod.mk.injEq] at chosen <;>
      simp [← chosen.1, ← chosen.2]
  obtain ⟨rfl, keeps⟩ := chosen
  try simp only [uncurry_apply_pair] at run
  obtain ⟨G, settled, run⟩ := bind_eq_ok run
  obtain ⟨p, _, run⟩ := bind_eq_ok run
  cases p with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok p =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨o', mapped, run⟩ := bind_eq_ok run
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
  obtain ⟨rfl, rfl, -⟩ := run
  have moved := control.live l
  obtain ⟨within, answer⟩ := answered (f := fun w => (restartSelective (selectiveConfig r s1 ack)
    parent.key.time_ns.val w false (selectiveSenderState g r s1)).2)
    (fun w => restart_question _ _ w _ _) stop.val
  obtain ⟨state, tick, after, -⟩ := restart_refines (within := within) ack moved.valid.inv moved.valid.parked restarted (by
    rw [ite_eq_right (by simp), restartFeedback_grid, control.selective]
    exact answer)
  rw [ite_eq_right (by simp), restartFeedback_grid, control.selective] at state
  have live := after.live moved
  obtain ⟨view, inv⟩ := settles live.valid.inv live.valid.cursor ack keeps settled (.Roce r1)
  obtain ⟨⟨e, d, shape⟩, ⟨an, p', w, rfl⟩, parks⟩ := after
  have same : selectiveConfig {{r with controller := c} with
      pacer := {r.pacer with first_pacing_time_ns := an}, pacer_armed := p', window_parked := w} s1 ack =
      selectiveConfig r s1 ack := control.selective ack
  rw [same, ← state] at view
  refine ⟨_, t, within, ⟨view, ?_, answer, ⟨⟨inv, live.valid.cursor, live.valid.parked⟩, live.ready⟩, rfl, config_any same, ?_⟩, ?_, control⟩
  · unfold onResume
    dsimp only
    rw [armedTick_settle]
    exact tick.trans (congrArg (armedTick _) state.symm)
  · exact held_off view (config_any same 0) fun waits => restart_never _ _ _ _ _ (settle_waits waits)
  · cases t <;> simpa [core.option.Option.map,
      resume_one.closure.Insts.CoreOpsFunctionFnOnceTupleU64PairPayloadIdU64.call_once] using mapped.symm

end SelectiveProof
