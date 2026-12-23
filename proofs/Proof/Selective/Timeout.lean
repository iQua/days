import Proof.Selective.Apply
import Proof.Selective.Resume

/-! # The retransmission timeout

`timeout_refines`: the shipped `scalar.selective.timeout` is `onTimeout` of the specification. A
timeout that is not live changes nothing. A live timeout queues every packet that is not
acknowledged again, starts the next timer and restarts the pacer; after the last retry the sender
stops. -/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce RustTime.event
  RustTime.roce_selective RustTime.scalar RustTime.scalar.selective SelectiveSpec
open PfcControl.Grid (senderConfig status)
open LeanGuard.Days.Roce (Pacer Status)

theorem Applied.live {g r r1 s s1} (h : Applied r r1 s s1) (inv : SenderInv g r1 s1) (cursor : CursorLeMin s1)
    (l : Live g r s) : Live g r1 s1 := by
  obtain ⟨⟨a, b, w, rfl, parks⟩, -⟩ := h
  exact ⟨⟨inv, cursor, fun on => l.valid.parked (parks on)⟩,
    l.ready.follows rfl rfl rfl l.ready.alpha l.ready.dormant l.ready.fixed⟩

theorem Applied.config {r r1 s s1} (h : Applied r r1 s s1) (ack : Nat) :
    selectiveConfig r1 s1 ack = selectiveConfig r s ack := by
  obtain ⟨⟨a, b, w, rfl, -⟩, ⟨_, _, _, _, _, _, _, _, _, rfl⟩⟩ := h
  rfl

theorem Applied.armed {r r1 s s1} (h : Applied r r1 s s1) : r1.pacer_armed = r.pacer_armed := by
  obtain ⟨⟨a, b, w, rfl, -⟩, -⟩ := h
  rfl

/-- The last call of a step that stops the sender. -/
theorem settles_end {g r1 s1 G} {x : SelectiveSenderState} {cancel : Bool} (ack : Nat) (inv : SenderInv g r1 s1)
    (cursor : CursorLeMin s1) (dead : s1.exhausted = true) (arm : x.pacer = .armed ↔ r1.pacer_armed = true)
    (next : r1.pacer_armed = true → x.nextTickNs = some g.next_emission.departure_time_ns.val)
    (state : ∃ p n, selectiveSenderState g r1 s1 = {(endUpdate cancel x).1 with pacer := p, nextTickNs := n})
    (run : settle_selective_sender g r1 s1 .Stopped = ok G) (k : FlowGeneratorKind) :
    selectiveSenderState {G with kind := k} r1 s1 =
        settleSelective (selectiveConfig r1 s1 ack) (rate r1) (endUpdate cancel x).1 .stopped ∧
      SenderInv {G with kind := k} r1 s1 := by
  obtain ⟨⟨st, out, rfl⟩, same⟩ := settle_run inv cursor .Stopped ack x.pacer x.nextTickNs x.status arm (by
      rintro (on | ⟨live, -⟩)
      · exact next on
      · rw [dead] at live; cases live) run
  refine ⟨(same k).trans ?_, facts_iff.mpr {inv.facts with}⟩
  obtain ⟨p, n, state⟩ := state
  rw [state]
  rfl

/-- The next tick of an armed sender is the departure of its next packet. -/
theorem next_armed {g r s} (on : r.pacer_armed = true) :
    (selectiveSenderState g r s).nextTickNs = some g.next_emission.departure_time_ns.val := by
  simp [selectiveSenderState, selectivePacer, on]

/-- The step does not start an armed pacer again. -/
theorem armedTick_kept {before after : SelectiveSenderState} (same : after.pacer = .armed ↔ before.pacer = .armed) :
    armedTick before after = none := by
  unfold armedTick
  rw [ite_eq_right (fun h => h.1 (same.mp h.2))]

/-- `onTimeout` of a live timeout, in the parts that the shipped code computes one by one. -/
theorem onTimeout_parts {c : Config} {b now gen : Nat} {within : Bool} {x : SelectiveSenderState}
    (live : liveTimeout x now gen = true) :
    onTimeout c b now gen within x = if x.retryCount ≥ c.retryLimit
      then ⟨settleSelective c b (endUpdate false x).1 .stopped, none, (endUpdate false x).2, none⟩
      else
        let q := restartSelective c now within false (timeoutUpdate c now x).1
        ⟨settleSelective c b q.1 q.1.status, none, (timeoutUpdate c now x).2, q.2⟩ := by
  unfold onTimeout
  rw [live, ite_eq_right (by simp)]
  rfl

theorem mode_test (r : RoceGenerator) :
    RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq r.congestion_control .Dcqcn =
      ok (RoceProof.enabled r) := by
  cases kind : r.congestion_control <;> simp [RoceProof.enabled, senderConfig, kind,
    RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq, RoceCongestionControl.read_discriminant]

theorem timeout_refines {parent : Event} {stop : U64} {g g' : FlowGeneratorState} {r r' : RoceGenerator}
    {s s' : RoceSelectiveSenderState} {node : NodeId} {flow : FlowId} {cls : U8} {full : Bool}
    {o : Option SelectiveTimeoutResult} (ack : Nat) (l : Live g r s)
    (run : timeout g r s node parent flow cls stop full = ok (.Ok o, g', r', s')) :
    let x := selectiveSenderState g r s
    let now := parent.key.time_ns.val
    match o with
    | none => (liveTimeout x now s.timer_generation.val && decide (r.pacing_timer_payload = parent.payload)) = false ∧
        g' = g ∧ r' = r ∧ s' = s
    | some w => liveTimeout x now s.timer_generation.val = true ∧ r.pacing_timer_payload = parent.payload ∧
        ∃ within,
          let out := onTimeout (selectiveConfig r s ack) (rate r') now s.timer_generation.val within x
          Reacted g g' r r' s s' stop.val within w.tick_ns out ∧
          ⟨none, w.timer_ns.map UScalar.val⟩ = out.timerChange ∧
          let moved := (LeanGuard.Days.Dcqcn.materialize (DcqcnProof.cfg r.controller.config)
            (DcqcnProof.state r.controller) (LeanGuard.Days.Dcqcn.later now 1)).1
          Controlled r r'.controller (if s'.exhausted && RoceProof.enabled r
            then (LeanGuard.Days.Dcqcn.settle (DcqcnProof.cfg r.controller.config) moved now).1 else moved) := by
  intro x now
  unfold timeout at run
  rw [live_selective_timeout_refines (g := g)] at run
  simp only [bind_ok] at run
  by_cases live : (liveTimeout x now s.timer_generation.val &&
      decide (r.pacing_timer_payload = parent.payload)) = true
  rotate_left
  · rw [ite_eq_right live] at run
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    obtain ⟨rfl, rfl, rfl, rfl⟩ := run
    exact ⟨Bool.eq_false_iff.mpr live, rfl, rfl, rfl⟩
  rw [ite_eq_left live] at run
  obtain ⟨live, token⟩ := Bool.and_eq_true_iff.mp live
  have token := of_decide_eq_true token
  obtain ⟨before, -, run⟩ := bind_eq_ok run
  obtain ⟨bound, clock, run⟩ := bind_eq_ok run
  have clock : bound.val = LeanGuard.Days.Dcqcn.later now 1 := by
    simp only [lift, ok.injEq] at clock
    rw [← clock, DcqcnProof.sat_val]
    rfl
  obtain ⟨⟨a, c⟩, advanced, run⟩ := bind_eq_ok run
  obtain ⟨control, late⟩ := advance_refines l.ready advanced
  simp only [Bool.false_eq_true, ite_false] at control
  have late := late rfl
  rw [clock] at control late
  have early : now ≤ due {r with controller := c} := by
    refine le_trans ?_ late
    have := U64.le_max parent.key.time_ns
    simp only [LeanGuard.Days.Dcqcn.later, LeanGuard.Days.Dcqcn.maxU64]
    omega
  try simp only [uncurry_apply_pair] at run
  obtain ⟨advance, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨u, r1, s1⟩, applied, run⟩ := bind_eq_ok run
  try simp only [uncurry_apply_pair] at run
  cases u with
  | Err e => simp at run
  | Ok u =>
  dsimp only at run
  have moved := control.live l
  have alive : s.exhausted = false ∧ s.una_ord.val < s.high_ord.val := by
    simp only [liveTimeout, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at live
    exact ⟨live.1.1.1, live.1.1.2⟩
  obtain ⟨inv, cur, same, last, dead, final, again⟩ := timeout_applied ack moved.valid alive.1 alive.2 applied
  have after := same.live inv cur moved
  have config := (same.config ack).trans (control.selective ack)
  by_cases ends : u.exhausted_now = true
  · rw [ite_eq_left ends] at run
    obtain ⟨timer, una, state⟩ := final ends
    rw [mode_test] at run
    simp only [bind_ok] at run
    obtain ⟨⟨d, advance1⟩, chosen, run⟩ := bind_eq_ok run
    try simp only [uncurry_apply_pair] at run
    have mode : RoceProof.enabled r1 = RoceProof.enabled r := by
      obtain ⟨⟨a, b, w, rfl, -⟩, -⟩ := same
      rfl
    have held : r1.controller = c := by
      obtain ⟨⟨a, b, w, rfl, -⟩, -⟩ := same
      rfl
    have closed : Controlled {r with controller := c} d (if RoceProof.enabled r
          then (LeanGuard.Days.Dcqcn.settle (DcqcnProof.cfg r.controller.config) (DcqcnProof.state c) now).1
          else DcqcnProof.state c) ∧ d.current_rate_bps.val = rate {r with controller := c} := by
      cases on : RoceProof.enabled r with
      | false =>
        simp only [mode, on, Bool.false_eq_true, ite_false, ok.injEq, Prod.mk.injEq] at chosen
        obtain ⟨rfl, -⟩ := chosen
        rw [held]
        exact ⟨⟨rfl, rfl, control.ready⟩, rfl⟩
      | true =>
        simp only [mode, on, ite_true] at chosen
        obtain ⟨⟨_, d'⟩, ended, chosen⟩ := bind_eq_ok chosen
        try simp only [uncurry_apply_pair] at chosen
        obtain ⟨_, -, chosen⟩ := bind_eq_ok chosen
        obtain ⟨_, -, chosen⟩ := bind_eq_ok chosen
        obtain ⟨_, -, chosen⟩ := bind_eq_ok chosen
        simp only [ok.injEq, Prod.mk.injEq] at chosen
        obtain ⟨rfl, -⟩ := chosen
        rw [held] at ended
        have := settle_controller (r := {r with controller := c}) control.ready early ended
        rw [show ({r with controller := c} : RoceGenerator).controller.config = r.controller.config from control.config] at this
        exact this
    obtain ⟨closed, still⟩ := closed
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    rw [show s1.exhausted = true from dead.trans ends] at run
    simp only [ite_true, bind_ok, uncurry_apply_pair] at run
    obtain ⟨G, settled, run⟩ := bind_eq_ok run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    have finish : ∃ dtr rec b, o = some ⟨u.armed_deadline_ns, none, dtr, rec, b⟩ ∧
        g' = {G with kind := .Roce {r1 with controller := d}} ∧ r' = {r1 with controller := d} ∧ s' = s1 := by
      cases before with
      | none =>
        simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
        obtain ⟨rfl, rfl, rfl, rfl⟩ := run
        exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩
      | some b =>
        obtain ⟨_, -, run⟩ := bind_eq_ok run
        obtain ⟨_, -, run⟩ := bind_eq_ok run
        simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
        obtain ⟨rfl, rfl, rfl, rfl⟩ := run
        exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩
    clear run
    obtain ⟨dtr, rec, b, rfl, rfl, rfl, rfl⟩ := finish
    have at' : Controlled r d (if RoceProof.enabled r
        then (LeanGuard.Days.Dcqcn.settle (DcqcnProof.cfg r.controller.config) (DcqcnProof.state c) now).1
        else DcqcnProof.state c) := ⟨closed.config.trans control.config, closed.view, closed.ready⟩
    have swapped : Applied {r with controller := d} {r1 with controller := d} s s' := by
      obtain ⟨⟨a, b, w, rfl, parks⟩, rest⟩ := same
      exact ⟨⟨a, b, w, rfl, parks⟩, rest⟩
    have inv' : SenderInv g {r1 with controller := d} s' :=
      facts_iff.mpr {inv.facts with rate := by rw [closed.config, ← held]; exact inv.facts.rate}
    have final := swapped.live inv' cur (at'.live l)
    have config := (swapped.config ack).trans (at'.selective ack)
    have arm := same.armed
    have dead := dead.trans ends
    have old : (selectiveSenderState g r s).pacer = .armed ↔ r1.pacer_armed = true := by
      rw [arm]; exact state_armed
    obtain ⟨view, fine⟩ := settles_end (r1 := {r1 with controller := d}) (x := x) (cancel := false) ack inv' cur dead
      old (fun on => next_armed (arm ▸ on)) ⟨_, _, state⟩ settled (.Roce {r1 with controller := d})
    rw [config] at view
    have spent : x.retryCount ≥ (selectiveConfig r s ack).retryLimit := of_decide_eq_true (last.symm.trans ends)
    refine ⟨live, token, false, ⟨?_, ?_, ?_, ⟨⟨fine, cur, final.valid.parked⟩, final.ready⟩, rfl, config_any config, ?_⟩, ?_, ?_⟩
    · rw [view, onTimeout_parts live, ite_eq_left spent]
    · rw [onTimeout_parts live, ite_eq_left spent]
      exact (armedTick_kept (before := x) (settle_armed _ _ (endUpdate false x).1 _)).symm
    · rw [onTimeout_parts live, ite_eq_left spent]
      intro q no; cases no
    · rw [onTimeout_parts live, ite_eq_left spent]
      exact held_off view (config_any config 0) (view ▸ dead_waits _ dead)
    · rw [onTimeout_parts live, ite_eq_left spent, timer]
      rfl
    · dsimp only
      rw [show s'.exhausted = true from dead, Bool.true_and, ← control.view]
      exact at'
  · rw [ite_eq_right ends] at run
    obtain ⟨parks, state, timer⟩ := again (Bool.eq_false_iff.mpr ends)
    obtain ⟨⟨t, g1, r2⟩, restarted, run⟩ := bind_eq_ok run
    try simp only [uncurry_apply_pair] at run
    cases t with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok t =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨g2, r3, dtr⟩, noted, run⟩ := bind_eq_ok run
    have noted : g1 = g2 ∧ r2 = r3 := by
      cases full with
      | false =>
        simp only [Bool.false_eq_true, ite_false, ok.injEq, Prod.mk.injEq] at noted
        exact ⟨noted.1, noted.2.1⟩
      | true =>
        simp only [ite_true] at noted
        obtain ⟨b, -, noted⟩ := bind_eq_ok noted
        obtain ⟨⟨rg, o1⟩, wrote, noted⟩ := bind_eq_ok noted
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at noted
        refine ⟨noted.1, Eq.trans ?_ noted.2.1⟩
        cases b with
        | false => simp only [Bool.false_eq_true, ite_false, ok.injEq, Prod.mk.injEq] at wrote; exact wrote.1
        | true =>
          simp only [ite_true] at wrote
          obtain ⟨_, -, wrote⟩ := bind_eq_ok wrote
          simp only [ok.injEq, Prod.mk.injEq] at wrote
          exact wrote.1
    obtain ⟨rfl, rfl⟩ := noted
    try simp only [uncurry_apply_pair] at run
    obtain ⟨⟨g2, parked⟩, chosen, run⟩ := bind_eq_ok run
    have chosen : g1 = g2 ∧ (s1.exhausted = false → parked = g1.next_emission.status) := by
      cases ended : s1.exhausted <;>
        simp only [ended, Bool.false_eq_true, ite_false, ite_true, ok.injEq, Prod.mk.injEq] at chosen <;>
        simp [← chosen.1, ← chosen.2]
    obtain ⟨rfl, keeps⟩ := chosen
    try simp only [uncurry_apply_pair] at run
    obtain ⟨G, settled, run⟩ := bind_eq_ok run
    obtain ⟨_, -, run⟩ := bind_eq_ok run
    have finish : ∃ rec b, o = some ⟨u.armed_deadline_ns, t, dtr, rec, b⟩ ∧
        g' = {G with kind := .Roce r2} ∧ r' = r2 ∧ s' = s1 := by
      cases before with
      | none =>
        simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
        obtain ⟨rfl, rfl, rfl, rfl⟩ := run
        exact ⟨_, _, rfl, rfl, rfl, rfl⟩
      | some b =>
        obtain ⟨_, -, run⟩ := bind_eq_ok run
        obtain ⟨_, -, run⟩ := bind_eq_ok run
        simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
        obtain ⟨rfl, rfl, rfl, rfl⟩ := run
        exact ⟨_, _, rfl, rfl, rfl, rfl⟩
    clear run
    obtain ⟨rec, b, rfl, rfl, rfl, rfl⟩ := finish
    obtain ⟨within, answer⟩ := answered (f := fun w => (restartSelective (selectiveConfig r s ack) now w false
      (timeoutUpdate (selectiveConfig r s ack) now x).1).2) (fun w => restart_question _ _ w _ _) stop.val
    rw [show selectiveSenderState g {r with controller := c} s = x from rfl, control.selective] at state timer
    obtain ⟨view, tick, rests, -⟩ := restart_refines (within := within) ack inv after.valid.parked restarted (by
      rw [ite_eq_right (by simp), restartFeedback_grid, config, state]
      exact answer)
    rw [ite_eq_right (by simp), restartFeedback_grid, config, state] at view
    rw [state] at tick
    have final := rests.live after
    obtain ⟨view', inv'⟩ := settles final.valid.inv final.valid.cursor ack keeps settled (.Roce r')
    have config' : selectiveConfig r' s' ack = selectiveConfig r s ack := by
      obtain ⟨-, ⟨an, p', w, rfl⟩, -⟩ := rests
      exact config
    have held : r'.controller = c := by
      obtain ⟨-, ⟨an, p', w, rfl⟩, -⟩ := rests
      obtain ⟨⟨a, b, w, rfl, -⟩, -⟩ := same
      rfl
    rw [config', ← view] at view'
    have early' : ¬ x.retryCount ≥ (selectiveConfig r s ack).retryLimit :=
      fun yes => ends (last.trans (decide_eq_true yes))
    refine ⟨live, token, within, ⟨?_, ?_, ?_, ⟨⟨inv', final.valid.cursor, final.valid.parked⟩, final.ready⟩, rfl, config_any config', ?_⟩, ?_, ?_⟩
    · rw [view', onTimeout_parts live, ite_eq_right early']
    · rw [onTimeout_parts live, ite_eq_right early']
      dsimp only
      rw [armedTick_settle, view]
      exact tick
    · rw [onTimeout_parts live, ite_eq_right early']
      exact answer
    · rw [onTimeout_parts live, ite_eq_right early']
      exact held_off view' (config_any config' 0) fun waits => restart_never _ _ _ _ _ (settle_waits waits)
    · rw [onTimeout_parts live, ite_eq_right early']
      exact timer
    · dsimp only
      rw [show s'.exhausted = false from dead.trans (Bool.eq_false_iff.mpr ends), Bool.false_and, held]
      exact control

end SelectiveProof
