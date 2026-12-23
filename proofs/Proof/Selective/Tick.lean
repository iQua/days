import Proof.Selective.Send
import Proof.Dcqcn.Materialize

/-! # The pacing tick of a selective sender

`pace_refines`: a tick that no pause and no missing credit stops is the `onTick` of the
specification: the packet, the credit, the timer that it arms, the next tick, and the state. The
sender is the one that the host passes: the tick was consumed, so the pacer is not armed. -/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce RustTime.event
  RustTime.roce_selective RustTime.scalar RustTime.scalar.selective SelectiveSpec
open PfcControl.Grid (senderConfig status)
open LeanGuard.Days.Roce (Pacer Status Emission packetCost tickCredit)
open RoceProof (check_add emitted)

/-- The next rate instant of the controller, as the specification reads it. -/
abbrev due (r : RoceGenerator) : Nat :=
  min (LeanGuard.Days.Dcqcn.increaseDue (DcqcnProof.state r.controller))
    (LeanGuard.Days.Dcqcn.decreaseDue (DcqcnProof.state r.controller))

/-- The earliest instant of the next send of a sender that a window parked, as the ACK and NACK
steps of the specification read it. -/
def floor (g : FlowGeneratorState) (r : RoceGenerator) : Option Nat :=
  if r.window_parked then some g.next_emission.departure_time_ns.val else none

/-- The floor after a tick, a function of the result of the specification (the rule of
LeanGuard's `replayFloor`): this tick, or the instant that a closing send would have had. -/
def tickFloor (c : Config) (rateBps nowNs : Nat) (out : SelectiveSenderResult) : Option Nat :=
  if out.state.pacer = .parked ∧ hasSendWork c out.state ∧ selectiveWindowBound c rateBps out.state then
    some (out.stopQuery.getD nowNs)
  else none

theorem tickFloor_parked {c : Config} {b now : Nat} {x : SelectiveSenderState} {q : Status} {e tc query}
    (work : hasSendWork c x = true) (window : selectiveWindowBound c b x = true)
    (off : x.pacer ≠ .armed) (open' : q ≠ .stopped) :
    tickFloor c b now ⟨settleSelective c b x q, e, tc, query⟩ = some (query.getD now) := by
  unfold tickFloor
  dsimp only
  rw [settle_work, settle_window, settle_parked c b x q work off, ite_eq_right open']
  exact ite_eq_left ⟨rfl, work, window⟩

theorem tickFloor_idle {c : Config} {b now : Nat} {x : SelectiveSenderState} {q : Status} {e tc query}
    (idle : hasSendWork c x = false) :
    tickFloor c b now ⟨settleSelective c b x q, e, tc, query⟩ = none := by
  unfold tickFloor
  dsimp only
  rw [settle_work, idle]
  exact ite_eq_right (by simp)

theorem tickFloor_on {c : Config} {b now : Nat} {x : SelectiveSenderState} {q : Status} {e tc query}
    (on : x.pacer = .armed ∨ q = .stopped) :
    tickFloor c b now ⟨settleSelective c b x q, e, tc, query⟩ = none := by
  unfold tickFloor
  dsimp only
  apply ite_eq_right
  rintro ⟨parked, work, _⟩
  rw [settle_work] at work
  rcases on with on | rfl
  · rw [(settle_armed c b x q).mpr on] at parked; cases parked
  · by_cases a : x.pacer = .armed
    · rw [(settle_armed c b x .stopped).mpr a] at parked; cases parked
    · rw [settle_parked c b x .stopped work a] at parked; cases parked

theorem onTick_still {c : Config} {rateBps now due : Nat} {within : Bool} {s : SelectiveSenderState}
    (ended : (isComplete c s || s.exhausted) = true) :
    onTick c rateBps now due within s =
      ⟨settleSelective c rateBps {s with pacer := .parked, nextTickNs := none}
        (if s.exhausted then .stopped else .blocked), none, ⟨none, none⟩, none⟩ := by
  unfold onTick
  dsimp only
  rw [ite_eq_left ended]

theorem onTick_window {c : Config} {rateBps now due : Nat} {within : Bool} {s : SelectiveSenderState}
    (busy : isComplete c s = false) (live : s.exhausted = false)
    (window : selectiveWindowBound c rateBps s = true) :
    onTick c rateBps now due within s =
      ⟨settleSelective c rateBps {s with pacer := .parked, nextTickNs := none} .blocked,
        none, ⟨none, none⟩, none⟩ := by
  unfold onTick
  dsimp only
  rw [ite_eq_right (by simp [busy, live]), ite_eq_left window]

theorem onTick_send {c : Config} {rateBps now due : Nat} {within : Bool} {s : SelectiveSenderState}
    (busy : isComplete c s = false) (live : s.exhausted = false)
    (window : selectiveWindowBound c rateBps s = false) :
    onTick c rateBps now due within s =
      let (sent, emission, armedTimer) := sendStep c rateBps now s
      let (scheduled, query, parkedStatus) :=
        if hasSendWork c sent then
          let tick := now + c.sender.pacingIntervalNs
          if within then
            let closePark :=
              emission.isSome &&
                selectiveWindowBound c rateBps sent &&
                !(c.sender.variableWindow && due ≤ tick) &&
                (sent.activeTimer.map ActiveTimer.deadlineNs != some tick)
            if closePark then
              ({ sent with pacer := .parked, nextTickNs := none }, some tick, Status.blocked)
            else
              ({ sent with pacer := .armed, nextTickNs := some tick }, some tick, Status.blocked)
          else
            ({ sent with pacer := .stopped, nextTickNs := some tick }, some tick, Status.stopped)
        else
          ({ sent with pacer := .parked, nextTickNs := none }, none, Status.blocked)
      { state := settleSelective c rateBps scheduled parkedStatus
        emission := emission
        timerChange := ⟨none, armedTimer⟩
        stopQuery := query } := by
  unfold onTick
  dsimp only
  rw [ite_eq_right (by simp [busy, live]), ite_eq_right (by simp [window])]
  rfl

theorem closing_refines {g r s} (h : SenderInv g r s) (ack : Nat) (t : U64) :
    closing_send_should_park_selective r s t = ok
      (selectiveWindowBound (selectiveConfig r s ack) (rate r) (selectiveSenderState g r s) &&
        !((selectiveConfig r s ack).sender.variableWindow && due r ≤ t.val) &&
        ((selectiveSenderState g r s).activeTimer.map ActiveTimer.deadlineNs != some t.val)) := by
  obtain ⟨d, hd, vd⟩ := DcqcnProof.due_ns_refines r.controller
  have timer : ((selectiveSenderState g r s).activeTimer.map ActiveTimer.deadlineNs != some t.val) =
      !(s.active_timer_generation != 0#u64 && decide (r.rto_deadline_ns = t)) := by
    have on : (s.active_timer_generation != 0#u64) = decide (s.active_timer_generation.val ≠ 0) := by
      rw [Bool.eq_iff_iff]; simp [UScalar.eq_equiv]
    simp only [selectiveSenderState, on, UScalar.eq_equiv]
    by_cases z : s.active_timer_generation.val = 0
    · simp [z]
    · simp only [z, ne_eq, not_false_eq_true, ite_true, decide_true, Bool.true_and, Option.map_some]
      rw [Bool.eq_iff_iff]; simp
  rw [timer]
  unfold closing_send_should_park_selective
  rw [selective_window_bound_refines (ackSize := ack) h]
  simp only [bind_ok, hd, UScalar.le_equiv, vd, selectiveConfig, senderConfig]
  cases selectiveWindowBound _ _ _ <;> cases r.variable_window <;>
    by_cases early : due r ≤ t.val <;> cases (s.active_timer_generation != 0#u64) <;>
    simp [early]

/-- The two endings of a tick: with a trace record, or without one. The record changes nothing. -/
theorem recorded {G g' : FlowGeneratorState} {R r' : RoceGenerator} {S s' : RoceSelectiveSenderState}
    {N Q next' sourced' : U64} {step : SelectiveTick} {e : Option RoceEmission} {t w : Option U64}
    {before : Option RoceSelectiveSenderView} {call : Result (core.result.Result U8 ExecutionError)}
    {view : Result RoceSelectiveSenderView}
    {make : U8 → RoceSelectiveSenderView → RoceSelectiveSenderView →
      Result mechanism_trace.MechanismTransitionRecord}
    (run : (match before with
      | none => ok (core.result.Result.Ok (⟨e, t, w, none⟩ : SelectiveTick), G, R, S, N, Q)
      | some b => do
        let a ← call
        let cf ← core.result.Result.Insts.CoreOpsTry.branch a
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val => do
          let v ← view
          let m ← make val b v
          ok (core.result.Result.Ok (⟨e, t, w, some m⟩ : SelectiveTick), G, R, S, N, Q)
        | core.ops.control_flow.ControlFlow.Break residual => do
          let x ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            SelectiveTick (core.convert.FromSame ExecutionError) residual
          ok (x, G, R, S, N, Q)) = ok (.Ok step, g', r', s', next', sourced')) :
    step.emission = e ∧ step.tick_ns = t ∧ step.timer_ns = w ∧ g' = G ∧ r' = R ∧ S = s' ∧
      N = next' ∧ Q = sourced' := by
  cases before with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := run
    simp
  | some b =>
    obtain ⟨a, _, run⟩ := bind_eq_ok run
    cases a with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨v, _, run⟩ := bind_eq_ok run
      obtain ⟨m, _, run⟩ := bind_eq_ok run
      simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := run
      simp

/-- `recorded` where the priority was read earlier. -/
theorem recorded_view {G g' : FlowGeneratorState} {R r' : RoceGenerator} {S s' : RoceSelectiveSenderState}
    {N Q next' sourced' : U64} {step : SelectiveTick} {e : Option RoceEmission} {t w : Option U64}
    {before : Option RoceSelectiveSenderView} {view : Result RoceSelectiveSenderView}
    {make : RoceSelectiveSenderView → RoceSelectiveSenderView →
      Result mechanism_trace.MechanismTransitionRecord}
    (run : (match before with
      | none => ok (core.result.Result.Ok (⟨e, t, w, none⟩ : SelectiveTick), G, R, S, N, Q)
      | some b => do
        let v ← view
        let m ← make b v
        ok (core.result.Result.Ok (⟨e, t, w, some m⟩ : SelectiveTick), G, R, S, N, Q)) =
      ok ((.Ok step : core.result.Result SelectiveTick ExecutionError), g', r', s', next', sourced')) :
    step.emission = e ∧ step.tick_ns = t ∧ step.timer_ns = w ∧ g' = G ∧ r' = R ∧ S = s' ∧
      N = next' ∧ Q = sourced' := by
  cases before with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := run
    simp
  | some b =>
    obtain ⟨v, _, run⟩ := bind_eq_ok run
    obtain ⟨m, _, run⟩ := bind_eq_ok run
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := run
    simp

/-- What a tick of the host does, against a result of the specification. -/
structure Ticked (g g' : FlowGeneratorState) (r r' : RoceGenerator) (s s' : RoceSelectiveSenderState)
    (ack : Nat) (node : NodeId) (count next sourced next' sourced' : U64)
    (step : SelectiveTick) (out : SelectiveSenderResult) (floored : Option Nat) : Prop where
  state : selectiveSenderState g' r' s' = out.state
  packet : step.emission.map emitted = out.emission
  timer : step.timer_ns.map UScalar.val = out.timerChange.armedDeadlineNs
  tick : step.tick_ns.map UScalar.val = if out.state.pacer = .armed then out.state.nextTickNs else none
  floor : floor g' r' = floored
  charged : Charged node count next sourced next' sourced' step.emission
  valid : Valid g' r' s'
  frame : Frame g g' r r' s s'
  kind : g'.kind = .Roce r'

theorem pace_refines {T : Type _} {inst : core.ops.function.FnOnce T Unit (core.result.Result U8 ExecutionError)}
    {key : T} {g r s g' r' s'} {next sourced next' sourced' count stop : U64} {node : NodeId}
    {parent : Event} {flow : FlowId} {before : Option RoceSelectiveSenderView} {step : SelectiveTick}
    (ack : Nat) (v : Valid g r s) (consumed : r.pacer_armed = false)
    (time : g.next_emission.departure_time_ns = parent.key.time_ns)
    (run : pace inst g r s next sourced node count parent flow stop before key =
      ok (.Ok step, g', r', s', next', sourced')) :
    let out := onTick (selectiveConfig r s ack) (rate r) parent.key.time_ns.val (due r)
      (decide (parent.key.time_ns.val + r.pacer.pacing_interval_ns.val ≤ stop.val))
      (selectiveSenderState g r s)
    Ticked g g' r r' s s' ack node count next sourced next' sourced' step out
      (tickFloor (selectiveConfig r s ack) (rate r) parent.key.time_ns.val out) := by
  obtain ⟨h, cursor, _⟩ := v
  have f := h.facts
  intro out
  unfold pace at run
  rw [is_complete_refines (ackSize := ack) h] at run
  simp only [bind_ok] at run
  have config : ∀ w, selectiveConfig {r with window_parked := w} s ack = selectiveConfig r s ack := fun _ => rfl
  -- A tick that sends nothing and ends the pacing: a complete or an exhausted sender.
  have still : ∀ st : GeneratorStatus, status st = (if s.exhausted then .stopped else .blocked) →
      ∀ {G : FlowGeneratorState}, settle_selective_sender g {r with window_parked := false} s st = ok G →
      (isComplete (selectiveConfig r s ack) (selectiveSenderState g r s) || s.exhausted) = true →
      ∀ g₁, g₁ = {G with kind := .Roce {r with window_parked := false}} →
      ∀ step : SelectiveTick, step.emission = none → step.tick_ns = none → step.timer_ns = none →
      Ticked g g₁ r {r with window_parked := false} s s ack node count next
        sourced next sourced step out
        (tickFloor (selectiveConfig r s ack) (rate r) parent.key.time_ns.val out) := by
    intro st hst G settled ended g₁ hg step he ht hw
    subst hg
    obtain ⟨⟨_, _, rfl⟩, eq⟩ := settle_run (r := {r with window_parked := false}) h cursor st ack .parked none
      (selectiveSenderState g r s).status (by simp [consumed]) (by
        rintro (on | ⟨live, on⟩)
        · rw [consumed] at on; cases on
        · rw [hst, live] at on; cases on) settled
    dsimp only [out]
    rw [onTick_still ended]
    have idle : hasSendWork (selectiveConfig r s ack) (selectiveSenderState g r s) = false := by
      simp only [hasSendWork]
      change (!s.exhausted && _ && _) = false
      cases dead : s.exhausted <;> simp_all
    refine ⟨(eq _).trans (by rw [hst]; rfl), by rw [he]; rfl, by rw [hw]; rfl, ?_, ?_, by rw [he]; exact ⟨rfl, rfl⟩,
      ⟨h, cursor, fun off => by cases off⟩, ⟨⟨_, _, _, _, _, rfl⟩, ⟨_, _, _, _, _, rfl⟩,
        ⟨_, _, _, _, _, _, _, rfl⟩⟩, rfl⟩
    · rw [ht, ite_eq_right (by rw [settle_armed]; simp)]; rfl
    · rw [tickFloor_idle (by exact idle)]; rfl
  have parkedStatus : (if s.exhausted then ok GeneratorStatus.Stopped else ok GeneratorStatus.Blocked) =
      ok (if s.exhausted then GeneratorStatus.Stopped else GeneratorStatus.Blocked) := by
    cases s.exhausted <;> rfl
  have parkedView : status (if s.exhausted then GeneratorStatus.Stopped else GeneratorStatus.Blocked) =
      (if s.exhausted then Status.stopped else Status.blocked) := by cases s.exhausted <;> rfl
  cases busy : isComplete (selectiveConfig r s ack) (selectiveSenderState g r s) with
  | true =>
    simp only [busy, ite_true, parkedStatus, bind_ok] at run
    obtain ⟨G, settled, run⟩ := bind_eq_ok run
    obtain ⟨e, t, w, rfl, rfl, rfl, rfl, rfl⟩ := recorded run
    exact still _ parkedView settled (by rw [busy]; rfl) _ rfl _ e t w
  | false =>
  cases live : s.exhausted with
  | true =>
    simp only [busy, live, ite_true, Bool.false_eq_true, ite_false, bind_ok] at run
    obtain ⟨G, settled, run⟩ := bind_eq_ok run
    obtain ⟨e, t, w, rfl, rfl, rfl, rfl, rfl⟩ := recorded run
    exact still _ (by rw [live]; rfl) settled (by rw [live, Bool.or_true]) _ rfl _ e t w
  | false =>
  simp only [busy, live, Bool.false_eq_true, ite_false] at run
  rw [selective_window_bound_refines (ackSize := ack) h] at run
  simp only [bind_ok] at run
  cases window : selectiveWindowBound (selectiveConfig r s ack) (rate r) (selectiveSenderState g r s) with
  | true =>
    simp only [window, ite_true] at run
    obtain ⟨a, _, run⟩ := bind_eq_ok run
    cases a with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨G, settled, run⟩ := bind_eq_ok run
    obtain ⟨⟨_, _, rfl⟩, eq⟩ := settle_run (r := {r with window_parked := true}) h cursor .Blocked ack .parked none
      (selectiveSenderState g r s).status (by simp [consumed]) (by
        rintro (on | ⟨_, on⟩)
        · rw [consumed] at on; cases on
        · cases on) settled
    obtain ⟨he, ht, hw, rfl, rfl, rfl, rfl, rfl⟩ := recorded_view run
    have work : hasSendWork (selectiveConfig r s ack) (selectiveSenderState g r s) = true := by
      simp only [selectiveWindowBound, Bool.and_eq_true] at window
      simp only [hasSendWork, busy, window.1.2]
      change (!s.exhausted && _ && _) = true
      simp [live]
    dsimp only [out]
    rw [onTick_window busy live window]
    refine ⟨eq _, by rw [he]; rfl, by rw [hw]; rfl, ?_, ?_, by rw [he]; exact ⟨rfl, rfl⟩,
      ⟨h, cursor, fun _ => consumed⟩, ⟨⟨_, _, _, _, _, rfl⟩, ⟨_, _, _, _, _, rfl⟩,
        ⟨_, _, _, _, _, _, _, rfl⟩⟩, rfl⟩
    · rw [ht, ite_eq_right (by rw [settle_armed]; simp)]; rfl
    · rw [tickFloor_parked (by exact work) (by exact window) (by simp) (by simp), ← time]
      rfl
  | false =>
    simp only [window, Bool.false_eq_true, ite_false] at run
    obtain ⟨⟨a, g₁, r₁, s₁, n₁, q₁⟩, sent, run⟩ := bind_eq_ok run
    cases a with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok val =>
    obtain ⟨e, t⟩ := val
    obtain ⟨spec, h₁, cursor₁, charged, frame, same, off, _⟩ := send_refines ack h cursor window sent
    rw [consumed] at off
    obtain ⟨⟨_, _, _, pk, by', rfl⟩, ⟨cr, np, dl, ar, wp, rfl⟩, ⟨pr, pc, rc, ho, tg, ag, fs, rfl⟩⟩ := frame
    dsimp only at same off
    subst same off
    dsimp only [out]
    rw [onTick_send busy live window, spec]
    dsimp only
    set g₁ : FlowGeneratorState := {g with
      next_emission := g.next_emission, kind := _, feedback := _, packets_emitted := pk, bytes_emitted := by'}
    set r₁ : RoceGenerator := {r with
      pacer := {r.pacer with credit_quanta := cr}, next_psn := np, rto_deadline_ns := dl
      pacer_armed := false, window_parked := wp}
    set s₁ : RoceSelectiveSenderState := {s with
      pending_repairs := pr, pending_repair_count := pc, repair_cursor := rc, high_ord := ho
      timer_generation := tg, active_timer_generation := ag, first_send_time_ns := fs}
    -- Every ending settles the state after the send with a pacer, a tick and a parked status.
    have finish : ∀ (b3 b4 : Bool) (P : GeneratorStatus) (D : U64) (p : Pacer) (n query : Option Nat)
        (step : SelectiveTick) {G : FlowGeneratorState},
        settle_selective_sender {g₁ with next_emission := {g₁.next_emission with departure_time_ns := D}}
          {r₁ with pacer_armed := b3, window_parked := b4} s₁ P = ok G →
        (p = .armed ↔ b3 = true) → (b3 = true ∨ status P = .stopped → n = some D.val) →
        step.tick_ns.map UScalar.val = (if b3 then n else none) → (b4 = true → b3 = false) →
        step.emission = e → step.timer_ns = t →
        (if b4 then some D.val else none) = tickFloor (selectiveConfig r s ack) (rate r) parent.key.time_ns.val
          ⟨settleSelective (selectiveConfig r s ack) (rate r)
            {selectiveSenderState g₁ r₁ s₁ with pacer := p, nextTickNs := n} (status P),
            e.map emitted, ⟨none, t.map UScalar.val⟩, query⟩ →
        Ticked g {G with kind := .Roce {r₁ with pacer_armed := b3, window_parked := b4}} r
          {r₁ with pacer_armed := b3, window_parked := b4} s s₁ ack node count
          next sourced n₁ q₁ step
          ⟨settleSelective (selectiveConfig r s ack) (rate r)
            {selectiveSenderState g₁ r₁ s₁ with pacer := p, nextTickNs := n} (status P),
            e.map emitted, ⟨none, t.map UScalar.val⟩, query⟩
          (tickFloor (selectiveConfig r s ack) (rate r) parent.key.time_ns.val
            ⟨settleSelective (selectiveConfig r s ack) (rate r)
              {selectiveSenderState g₁ r₁ s₁ with pacer := p, nextTickNs := n} (status P),
              e.map emitted, ⟨none, t.map UScalar.val⟩, query⟩) := by
      intro b3 b4 P D p n query step G settled arm tick ht park he hw hf
      obtain ⟨⟨_, _, rfl⟩, eq⟩ := settle_run
        (g := {g₁ with next_emission := {g₁.next_emission with departure_time_ns := D}})
        (r := {r₁ with pacer_armed := b3, window_parked := b4}) h₁ cursor₁ P ack p n
        (selectiveSenderState g₁ r₁ s₁).status arm (fun on => tick (on.imp id And.right)) settled
      refine ⟨eq _, by rw [he], by rw [hw], ?_, hf, by rw [he]; exact charged,
        ⟨h₁, cursor₁, park⟩, ⟨⟨_, _, _, _, _, rfl⟩, ⟨_, _, _, _, _, rfl⟩,
          ⟨_, _, _, _, _, _, _, rfl⟩⟩, rfl⟩
      rw [ht]
      dsimp only
      by_cases on : b3 = true
      · rw [ite_eq_left on, ite_eq_left ((settle_armed _ _ _ _).mpr (arm.mpr on))]
        have : (settleSelective (selectiveConfig r s ack) (rate r)
          {selectiveSenderState g₁ r₁ s₁ with pacer := p, nextTickNs := n} (status P)).pacer ≠ .parked := by
          rw [(settle_armed _ _ _ _).mpr (arm.mpr on)]; simp
        change n = if (settleSelective (selectiveConfig r s ack) (rate r)
          {selectiveSenderState g₁ r₁ s₁ with pacer := p, nextTickNs := n} (status P)).pacer = .parked
            then none else n
        rw [ite_eq_right this]
      · rw [ite_eq_right on, ite_eq_right (fun x => on (arm.mp ((settle_armed _ _ _ _).mp x)))]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_apply_pair] at run
    rw [has_send_work_refines (ackSize := ack) h₁] at run
    have config₁ : selectiveConfig r₁ s₁ ack = selectiveConfig r s ack := rfl
    rw [config₁] at run
    simp only [bind_ok] at run
    cases work : hasSendWork (selectiveConfig r s ack) (selectiveSenderState g₁ r₁ s₁) with
    | false =>
      simp only [work, Bool.false_eq_true, ite_false] at run ⊢
      obtain ⟨G, settled, run⟩ := bind_eq_ok run
      obtain ⟨he, ht, hw, rfl, rfl, rfl, rfl, rfl⟩ := recorded run
      refine finish false false .Blocked g.next_emission.departure_time_ns .parked none none step settled
        (by simp) (by rintro (on | on) <;> cases on) (by rw [ht]; rfl) (fun on => by cases on) he hw ?_
      rw [tickFloor_idle (by exact work)]; rfl
    | true =>
      simp only [work, ite_true] at run ⊢
      cases next_tick : U64.checked_add parent.key.time_ns r.pacer.pacing_interval_ns with
      | none =>
        rw [show r₁.pacer.pacing_interval_ns = r.pacer.pacing_interval_ns from rfl] at run
        simp [lift, next_tick, core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | some tick =>
      have vtick := check_add parent.key.time_ns r.pacer.pacing_interval_ns
      rw [next_tick] at vtick
      replace vtick : tick.val = parent.key.time_ns.val + r.pacer.pacing_interval_ns.val := by
        split at vtick
        · obtain ⟨z, e, v⟩ := vtick; cases e; exact v
        · cases vtick
      have interval : r₁.pacer.pacing_interval_ns = r.pacer.pacing_interval_ns := rfl
      have interval' : (selectiveConfig r s ack).sender.pacingIntervalNs = r.pacer.pacing_interval_ns.val := rfl
      simp only [interval, next_tick, core.option.Option.ok_or, lift, bind_ok, gt_iff_lt, UScalar.lt_equiv] at run
      rw [interval', ← vtick]
      have armed₁ : r₁.pacer_armed = false := rfl
      by_cases late : stop.val < tick.val
      · simp only [late, ite_true, bind_ok, uncurry_apply_pair, armed₁] at run
        obtain ⟨G, settled, run⟩ := bind_eq_ok run
        obtain ⟨he, ht, hw, rfl, rfl, rfl, rfl, rfl⟩ := recorded run
        rw [ite_eq_right (by simpa using late)]
        exact finish false false .Stopped tick .stopped (some tick.val) (some tick.val) step settled
          (by simp) (fun _ => rfl) (by rw [ht]; rfl) (fun on => by cases on) he hw
          (tickFloor_on (x := {selectiveSenderState g₁ r₁ s₁ with pacer := .stopped, nextTickNs := some tick.val})
            (q := status .Stopped) (.inr rfl)).symm
      · simp only [late, ite_false] at run
        rw [ite_eq_left (by simpa using late)]
        rw [closing_refines h₁ ack tick] at run
        have config₁ : selectiveConfig r₁ s₁ ack = selectiveConfig r s ack := rfl
        have due₁ : due r₁ = due r := rfl
        have rate₁ : rate r₁ = rate r := rfl
        rw [config₁, due₁, rate₁] at run
        cases e with
        | none =>
          simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false,
            bind_ok, uncurry_apply_pair, Option.map_none, Bool.false_and] at run ⊢
          obtain ⟨G, settled, run⟩ := bind_eq_ok run
          obtain ⟨he, ht, hw, rfl, rfl, rfl, rfl, rfl⟩ := recorded run
          exact finish true false .Blocked tick .armed (some tick.val) (some tick.val) step settled
            (by simp) (fun _ => rfl) (by rw [ht]; rfl) (fun on => by cases on) he hw
            (tickFloor_on (x := {selectiveSenderState g₁ r₁ s₁ with pacer := .armed, nextTickNs := some tick.val}) (.inl rfl)).symm
        | some packet =>
          simp only [core.option.Option.is_some, Option.isSome_some, ite_true, bind_ok,
            Option.map_some, Bool.true_and] at run ⊢
          split at run
          · rename_i close
            simp only [bind_ok, uncurry_apply_pair, armed₁, close] at run
            rw [ite_eq_left close]
            obtain ⟨G, settled, run⟩ := bind_eq_ok run
            obtain ⟨he, ht, hw, rfl, rfl, rfl, rfl, rfl⟩ := recorded run
            simp only [Bool.and_eq_true] at close
            exact finish false true .Blocked tick .parked none (some tick.val) step settled
              (by simp) (by rintro (on | on) <;> cases on) (by rw [ht]; rfl) (fun _ => rfl) he hw
              (tickFloor_parked (x := {selectiveSenderState g₁ r₁ s₁ with pacer := .parked, nextTickNs := none})
                (q := status .Blocked) (query := some tick.val) work close.1.1 (by simp) (fun on => by cases on)).symm
          · rename_i close
            have close' := Bool.eq_false_iff.mpr close
            simp only [bind_ok, uncurry_apply_pair, close'] at run
            rw [ite_eq_right close]
            obtain ⟨G, settled, run⟩ := bind_eq_ok run
            obtain ⟨he, ht, hw, rfl, rfl, rfl, rfl, rfl⟩ := recorded run
            exact finish true false .Blocked tick .armed (some tick.val) (some tick.val) step settled
              (by simp) (fun _ => rfl) (by rw [ht]; rfl) (fun on => by cases on) he hw
              (tickFloor_on (x := {selectiveSenderState g₁ r₁ s₁ with pacer := .armed, nextTickNs := some tick.val}) (.inl rfl)).symm

end SelectiveProof
