import Proof.Selective.Tick
import Proof.Pfc.GridTick

/-! # The restart of a parked pacer

`restart_refines`: the shipped `restart_selective_pacer` is `restartFeedback`, the restart rule of
the specification: `restartSelective` on the pacing grid, or, after feedback for a sender that a
window parked, the instant of the parked tick, or this instant. -/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce RustTime.event
  RustTime.roce_selective RustTime.scalar RustTime.scalar.selective SelectiveSpec
open PfcControl.Grid (senderConfig status)
open LeanGuard.Days.Roce (Pacer Status restartTime)

/-- The restart that `onAck` states when the cumulative frontier advances. The other steps use a
part of it: `onNack` when a repair is queued, `onTimeout` and `onResume` with no floor. -/
def restartFeedback (c : Config) (rateBps nowNs dueNs : Nat) (within : Bool) (floor : Option Nat)
    (s : SelectiveSenderState) : SelectiveSenderState × Option Nat :=
  if s.pacer = .armed || !hasSendWork c s then (s, none)
  else
    match floor with
    | some floor =>
        if nowNs ≤ floor then
          let dueRearm := c.sender.variableWindow && dueNs ≤ floor
          if selectiveWindowBound c rateBps s && !dueRearm then (s, none)
          else if within then ({ s with pacer := .armed, nextTickNs := some floor }, some floor)
          else ({ s with pacer := .stopped, nextTickNs := some floor, status := .stopped }, some floor)
        else restartSelective c nowNs within true s
    | none => restartSelective c nowNs within false s

/-- The tick that a step arms: the next tick of a pacer that the step armed. -/
def armedTick (before after : SelectiveSenderState) : Option Nat :=
  if before.pacer ≠ .armed ∧ after.pacer = .armed then after.nextTickNs else none

theorem state_armed {g r s} : (selectiveSenderState g r s).pacer = .armed ↔ r.pacer_armed = true := by
  simp only [selectiveSenderState, selectivePacer]
  cases r.pacer_armed <;> simp
  split <;> (try split) <;> simp

/-- The fields that a restart changes. -/
structure Restarted (g g' : FlowGeneratorState) (r r' : RoceGenerator) : Prop where
  generator : ∃ e d, g' = {g with
    next_emission := {g.next_emission with status := e, departure_time_ns := d}}
  sender : ∃ a p w, r' = {r with
    pacer := {r.pacer with first_pacing_time_ns := a}, pacer_armed := p, window_parked := w}
  parked : r'.window_parked = true → r'.pacer_armed = false

/-- What a restart leaves for an echo that follows it. A sender that stays parked is the one whose
window is full and whose next rate change is late. In every other case an earlier rate change does
not change the restart. -/
def Rests (g g' : FlowGeneratorState) (r r' : RoceGenerator) (s : RoceSelectiveSenderState) (now : Nat)
    (feedback within : Bool) (ack : Nat) : Prop :=
  if r'.window_parked = true then
    feedback = true ∧ r.window_parked = true ∧ r'.pacer_armed = false ∧ g' = g ∧
      now ≤ g.next_emission.departure_time_ns.val ∧
      hasSendWork (selectiveConfig r s ack) (selectiveSenderState g r s) = true ∧
      selectiveWindowBound (selectiveConfig r s ack) (rate r) (selectiveSenderState g r s) = true ∧
      (r.variable_window && decide (due r ≤ g.next_emission.departure_time_ns.val)) = false
  else ∀ d, d ≤ due r →
    restartFeedback (selectiveConfig r s ack) (rate r) now d within
        (if feedback then floor g r else none) (selectiveSenderState g r s) =
      restartFeedback (selectiveConfig r s ack) (rate r) now (due r) within
        (if feedback then floor g r else none) (selectiveSenderState g r s)

theorem restart_time_ok {r : RoceGenerator} {now : U64} {t : U64}
    (run : roce.restart_time_ns r now = ok (some t)) :
    t.val = restartTime (senderConfig r) r.pacer.first_pacing_time_ns.val now.val := by
  have interval : r.pacer.first_pacing_time_ns.val ≤ now.val → 0 < r.pacer.pacing_interval_ns.val := by
    intro late
    by_contra zero
    have z : r.pacer.pacing_interval_ns.val = 0 := by omega
    unfold roce.restart_time_ns at run
    simp only [UScalar.lt_equiv, show ¬ now.val < r.pacer.first_pacing_time_ns.val by omega, ite_false] at run
    obtain ⟨d, _, run⟩ := bind_eq_ok run
    obtain ⟨k, hk, _⟩ := bind_eq_ok run
    have zero' : r.pacer.pacing_interval_ns.bv = 0#64 := BitVec.eq_of_toNat_eq (by simpa using z)
    simp [HDiv.hDiv, UScalar.div, zero'] at hk
  obtain ⟨t', run', value⟩ := PfcControl.Grid.restart_time_refines r now interval
  rw [run'] at run
  obtain rfl : t' = some t := by simpa using run
  simp only [Option.map_some, PfcControl.Grid.limit] at value
  split at value
  · simpa using value
  · cases value

/-- The state after a restart that arms the pacer at `d`, or stops it there. -/
theorem state_at {g r s} (live : s.exhausted = false) (d a : U64) (on : Bool) :
    selectiveSenderState
        {g with next_emission := {g.next_emission with
          departure_time_ns := d, status := if on then g.next_emission.status else .Stopped}}
        {r with pacer := {r.pacer with first_pacing_time_ns := a}, pacer_armed := on, window_parked := false} s =
      let x := {selectiveSenderState g r s with gridAnchorNs := a.val}
      if on then {x with pacer := .armed, nextTickNs := some d.val}
      else {x with pacer := .stopped, nextTickNs := some d.val, status := .stopped} := by
  cases on <;> simp [selectiveSenderState, selectivePacer, live, status]

theorem armedTick_same (x : SelectiveSenderState) : armedTick x x = none := by
  unfold armedTick
  split
  · rename_i h; exact absurd h.2 h.1
  · rfl

theorem restart_refines {g r s g' r'} {now stop : U64} {feedback within : Bool} {t : Option U64} (ack : Nat)
    (h : SenderInv g r s) (parked : r.window_parked = true → r.pacer_armed = false)
    (run : restart_selective_pacer g r s now stop feedback = ok (.Ok t, g', r'))
    (answer : ∀ q, (restartFeedback (selectiveConfig r s ack) (rate r) now.val (due r) within
        (if feedback then floor g r else none) (selectiveSenderState g r s)).2 = some q →
      within = decide (q ≤ stop.val)) :
    (restartFeedback (selectiveConfig r s ack) (rate r) now.val (due r) within
        (if feedback then floor g r else none) (selectiveSenderState g r s)).1 = selectiveSenderState g' r' s ∧
      t.map UScalar.val = armedTick (selectiveSenderState g r s) (selectiveSenderState g' r' s) ∧
      Restarted g g' r r' ∧ Rests g g' r r' s now.val feedback within ack := by
  have config : ∀ w p, selectiveConfig {r with window_parked := w, pacer_armed := p} s ack = selectiveConfig r s ack :=
    fun _ _ => rfl
  have view : ∀ w, selectiveSenderState g {r with window_parked := w} s = selectiveSenderState g r s := fun _ => rfl
  -- The result of a restart at `d` with the anchor `a`, as the shipped code writes it.
  let steady : Prop := ∀ d, d ≤ due r →
    restartFeedback (selectiveConfig r s ack) (rate r) now.val d within
        (if feedback then floor g r else none) (selectiveSenderState g r s) =
      restartFeedback (selectiveConfig r s ack) (rate r) now.val (due r) within
        (if feedback then floor g r else none) (selectiveSenderState g r s)
  have done : ∀ (d a : U64) (x : SelectiveSenderState), steady → s.exhausted = false →
      r.pacer_armed = false → x = {selectiveSenderState g r s with gridAnchorNs := a.val} →
      (if within then ({x with pacer := .armed, nextTickNs := some d.val}, some d.val)
        else ({x with pacer := .stopped, nextTickNs := some d.val, status := .stopped}, some d.val)) =
        restartFeedback (selectiveConfig r s ack) (rate r) now.val (due r) within
          (if feedback then floor g r else none) (selectiveSenderState g r s) →
      (if d.val ≤ stop.val then
        ok (.Ok (some d), {g with next_emission := {g.next_emission with departure_time_ns := d}},
          {r with pacer := {r.pacer with first_pacing_time_ns := a}, pacer_armed := true, window_parked := false})
      else
        ok (.Ok none, {g with next_emission := {g.next_emission with status := .Stopped, departure_time_ns := d}},
          {r with pacer := {r.pacer with first_pacing_time_ns := a}, window_parked := false})) =
        ok ((.Ok t : core.result.Result (Option U64) ExecutionError), g', r') →
      (restartFeedback (selectiveConfig r s ack) (rate r) now.val (due r) within
        (if feedback then floor g r else none) (selectiveSenderState g r s)).1 = selectiveSenderState g' r' s ∧
      t.map UScalar.val = armedTick (selectiveSenderState g r s) (selectiveSenderState g' r' s) ∧
      Restarted g g' r r' ∧ Rests g g' r r' s now.val feedback within ack := by
    intro d a x same live off hx spec run
    have fit : within = decide (d.val ≤ stop.val) := by
      apply answer
      rw [← spec]
      cases within <;> rfl
    rw [← spec]
    have before : (selectiveSenderState g r s).pacer ≠ .armed := by
      rw [ne_eq, state_armed, off]; simp
    by_cases soon : d.val ≤ stop.val
    · rw [ite_eq_left soon] at run
      simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
      obtain ⟨rfl, rfl, rfl⟩ := run
      have state := state_at (g := g) (r := r) (s := s) live d a true
      simp only [ite_true] at state
      rw [fit, ite_eq_left (by simpa using soon), state, hx]
      exact ⟨rfl, by simp [armedTick, before], ⟨⟨_, _, rfl⟩, ⟨_, _, _, rfl⟩, fun on => by cases on⟩,
        by unfold Rests; rw [ite_eq_right (by simp), ← fit]; exact same⟩
    · rw [ite_eq_right soon] at run
      simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
      obtain ⟨rfl, rfl, rfl⟩ := run
      have state := state_at (g := g) (r := r) (s := s) live d a false
      simp only [Bool.false_eq_true, ite_false] at state
      have state' : selectiveSenderState
          {g with next_emission := {g.next_emission with status := .Stopped, departure_time_ns := d}}
          {r with pacer := {r.pacer with first_pacing_time_ns := a}, window_parked := false} s =
          {selectiveSenderState g r s with
            gridAnchorNs := a.val, pacer := .stopped, nextTickNs := some d.val, status := .stopped} := by
        rw [← state]; simp only [selectiveSenderState, off]
      rw [fit, ite_eq_right (by simpa using soon), state', hx]
      exact ⟨rfl, by simp [armedTick], ⟨⟨_, _, rfl⟩, ⟨_, _, _, rfl⟩, fun on => by cases on⟩,
        by unfold Rests; rw [ite_eq_right (by simp), ← fit]; exact same⟩
  -- A sender that stays as it is.
  have stays : ∀ w, (w = true → r.pacer_armed = false) →
      Rests g g r {r with window_parked := w} s now.val feedback within ack →
      restartFeedback (selectiveConfig r s ack) (rate r) now.val (due r) within
        (if feedback then floor g r else none) (selectiveSenderState g r s) = (selectiveSenderState g r s, none) →
      ok (.Ok none, g, {r with window_parked := w}) =
        ok ((.Ok t : core.result.Result (Option U64) ExecutionError), g', r') →
      (restartFeedback (selectiveConfig r s ack) (rate r) now.val (due r) within
        (if feedback then floor g r else none) (selectiveSenderState g r s)).1 = selectiveSenderState g' r' s ∧
      t.map UScalar.val = armedTick (selectiveSenderState g r s) (selectiveSenderState g' r' s) ∧
      Restarted g g' r r' ∧ Rests g g' r r' s now.val feedback within ack := by
    intro w off rests spec run
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    rw [spec, view]
    exact ⟨rfl, (armedTick_same _).symm, ⟨⟨_, _, rfl⟩, ⟨_, _, _, rfl⟩, off⟩, rests⟩
  unfold restart_selective_pacer at run
  cases armed : r.pacer_armed with
  | true =>
    rw [ite_eq_left armed] at run
    have rests : ∀ d fl, restartFeedback (selectiveConfig r s ack) (rate r) now.val d within fl
        (selectiveSenderState g r s) = (selectiveSenderState g r s, none) := fun d fl => by
      unfold restartFeedback; rw [ite_eq_left (by simp [state_armed.mpr armed])]
    exact stays false (fun on => by cases on) (fun d _ => (rests d _).trans (rests _ _).symm) (rests _ _) run
  | false =>
  have unarmed : (selectiveSenderState g r s).pacer ≠ .armed := by rw [ne_eq, state_armed, armed]; simp
  rw [ite_eq_right (by simp [armed]),
    has_send_work_refines (r := {r with window_parked := false}) (ackSize := ack) h] at run
  simp only [bind_ok] at run
  cases work : hasSendWork (selectiveConfig r s ack) (selectiveSenderState g r s) with
  | false =>
    rw [ite_eq_right (by intro on; exact absurd (work.symm.trans on) (by simp))] at run
    have rests : ∀ d fl, restartFeedback (selectiveConfig r s ack) (rate r) now.val d within fl
        (selectiveSenderState g r s) = (selectiveSenderState g r s, none) := fun d fl => by
      unfold restartFeedback; rw [ite_eq_left (by simp [work])]
    exact stays false (fun on => by cases on) (fun d _ => (rests d _).trans (rests _ _).symm) (rests _ _) run
  | true =>
  rw [ite_eq_left (by exact work)] at run
  have live : s.exhausted = false := by
    have w := work
    simp only [hasSendWork, Bool.and_eq_true, Bool.not_eq_true'] at w
    exact w.1.1
  have start : (decide ((selectiveSenderState g r s).pacer = .armed) ||
      !hasSendWork (selectiveConfig r s ack) (selectiveSenderState g r s)) = false := by
    simp [unarmed, work]
  have open_spec : ∀ D fl, restartFeedback (selectiveConfig r s ack) (rate r) now.val D within fl
      (selectiveSenderState g r s) = (match fl with
        | some floor =>
            if now.val ≤ floor then
              let dueRearm := (selectiveConfig r s ack).sender.variableWindow && D ≤ floor
              if selectiveWindowBound (selectiveConfig r s ack) (rate r) (selectiveSenderState g r s) && !dueRearm then
                (selectiveSenderState g r s, none)
              else if within then
                ({ selectiveSenderState g r s with pacer := .armed, nextTickNs := some floor }, some floor)
              else ({ selectiveSenderState g r s with
                pacer := .stopped, nextTickNs := some floor, status := .stopped }, some floor)
            else restartSelective (selectiveConfig r s ack) now.val within true (selectiveSenderState g r s)
        | none => restartSelective (selectiveConfig r s ack) now.val within false (selectiveSenderState g r s)) := by
    intro D fl
    unfold restartFeedback
    rw [ite_eq_right (by simp only [start]; simp)]
  have grid_spec : ∀ clocked, restartSelective (selectiveConfig r s ack) now.val within clocked (selectiveSenderState g r s) =
      (let anchor := if clocked then now.val else r.pacer.first_pacing_time_ns.val
      let tick := if clocked then now.val else restartTime (senderConfig r) anchor now.val
      let x := { selectiveSenderState g r s with gridAnchorNs := anchor }
      if within then ({ x with pacer := .armed, nextTickNs := some tick }, some tick)
      else ({ x with pacer := .stopped, nextTickNs := some tick, status := .stopped }, some tick)) := by
    intro clocked
    unfold restartSelective
    rw [ite_eq_right (by simp only [start]; simp)]
    rfl
  -- The grid restart, for every step without a parked window.
  have grid : ∀ r₀ : RoceGenerator, roce.restart_time_ns r₀ now = roce.restart_time_ns r now →
      (if feedback then floor g r else none) = none → ∀ A B : RoceGenerator,
      A = {r with pacer_armed := true, window_parked := false} → B = {r with window_parked := false} →
      ∀ E, (do
        let o ← roce.restart_time_ns r₀ now
        let a ← core.option.Option.ok_or o (ExecutionError.GeneratorTimeOverflow g.flow)
        let cf ← core.result.Result.Insts.CoreOpsTry.branch a
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          if val ≤ stop then
            ok (core.result.Result.Ok (some val),
              {g with next_emission := {g.next_emission with departure_time_ns := val}}, A)
          else
            ok (core.result.Result.Ok none,
              {g with next_emission := {g.next_emission with status := .Stopped, departure_time_ns := val}}, B)
        | core.ops.control_flow.ControlFlow.Break residual => do
          let x ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option U64) (core.convert.FromSame ExecutionError) residual
          ok (x, g, E)) = ok ((.Ok t : core.result.Result (Option U64) ExecutionError), g', r') →
      (restartFeedback (selectiveConfig r s ack) (rate r) now.val (due r) within
        (if feedback then floor g r else none) (selectiveSenderState g r s)).1 = selectiveSenderState g' r' s ∧
      t.map UScalar.val = armedTick (selectiveSenderState g r s) (selectiveSenderState g' r' s) ∧
      Restarted g g' r r' ∧ Rests g g' r r' s now.val feedback within ack := by
    intro r₀ same none' A B hA hB E run
    rw [same] at run
    obtain ⟨o, time, run⟩ := bind_eq_ok run
    cases o with
    | none =>
      simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | some d =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      UScalar.le_equiv, hA, hB] at run
    refine done d r.pacer.first_pacing_time_ns (selectiveSenderState g r s) (fun D _ => by rw [none', open_spec, open_spec])
      live armed rfl ?_ run
    rw [none', open_spec, restart_time_ok time]
    simp only [grid_spec, Bool.false_eq_true, ite_false]
    rfl
  cases feedback with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    exact grid {r with window_parked := false} rfl (by simp) _ _ rfl rfl _ run
  | true =>
  simp only [ite_true] at run
  cases wp : r.window_parked with
  | false =>
    rw [ite_eq_right (by simp [wp]), ite_eq_right (by simp [wp])] at run
    exact grid r rfl (by simp [floor, wp]) _ _ (by rw [← wp]) (by rw [← wp]) _ run
  | true =>
    rw [ite_eq_left wp] at run
    have fl : (if (true : Bool) = true then floor g r else none) = some g.next_emission.departure_time_ns.val := by
      simp [floor, wp]
    by_cases early : now.val ≤ g.next_emission.departure_time_ns.val
    · rw [ite_eq_left (by exact early),
        selective_window_bound_refines (r := {r with window_parked := false}) (ackSize := ack) h] at run
      simp only [bind_ok] at run
      obtain ⟨dv, hd, vd⟩ := DcqcnProof.due_ns_refines r.controller
      have wide : (selectiveConfig r s ack).sender.variableWindow = r.variable_window := rfl
      -- The tick that the window parked, when the window is open or a rate change is due.
      have again : (selectiveWindowBound (selectiveConfig r s ack) (rate r) (selectiveSenderState g r s) &&
            !((selectiveConfig r s ack).sender.variableWindow &&
              due r ≤ g.next_emission.departure_time_ns.val)) = false →
          (if g.next_emission.departure_time_ns ≤ stop then
            ok (core.result.Result.Ok (some g.next_emission.departure_time_ns), g,
              {r with pacer_armed := true, window_parked := false})
          else
            ok (core.result.Result.Ok none, {g with next_emission := {g.next_emission with status := .Stopped}},
              {r with window_parked := false})) =
            ok ((.Ok t : core.result.Result (Option U64) ExecutionError), g', r') → _ := fun go run =>
        done g.next_emission.departure_time_ns r.pacer.first_pacing_time_ns (selectiveSenderState g r s)
          (fun D near => by
            rw [fl, open_spec, open_spec]
            dsimp only
            rw [ite_eq_left early, ite_eq_left early, go]
            have go' : (selectiveWindowBound (selectiveConfig r s ack) (rate r) (selectiveSenderState g r s) &&
                !((selectiveConfig r s ack).sender.variableWindow &&
                  D ≤ g.next_emission.departure_time_ns.val)) = false := by
              revert go
              cases selectiveWindowBound (selectiveConfig r s ack) (rate r) (selectiveSenderState g r s) <;>
                cases (selectiveConfig r s ack).sender.variableWindow <;> simp
              exact fun late => near.trans (by rw [min_le_iff]; omega)
            rw [go'])
          live armed rfl (by rw [fl, open_spec]; dsimp only; rw [ite_eq_left early, go]; rfl) run
      cases bound : selectiveWindowBound (selectiveConfig r s ack) (rate r) (selectiveSenderState g r s) with
      | false =>
        rw [ite_eq_right (by intro on; exact absurd (bound.symm.trans on) (by simp))] at run
        exact again (by rw [bound]; rfl) run
      | true =>
        rw [ite_eq_left (by exact bound)] at run
        have park : ok ((.Ok none : core.result.Result (Option U64) ExecutionError), g, r) =
              ok ((.Ok t : core.result.Result (Option U64) ExecutionError), g', r') →
            (r.variable_window && decide (due r ≤ g.next_emission.departure_time_ns.val)) = false → _ :=
          fun run no => stays true (fun _ => armed)
            (by
              unfold Rests
              rw [ite_eq_left rfl]
              exact ⟨rfl, wp, armed, rfl, early, work, bound, no⟩) (by
            rw [fl, open_spec]; dsimp only; rw [ite_eq_left early, wide, no, bound]; rfl) (by rw [← run, ← wp])
        cases var : r.variable_window with
        | false =>
          rw [ite_eq_right (by simp [var])] at run
          exact park run (by rw [var]; rfl)
        | true =>
          rw [ite_eq_left var, hd] at run
          simp only [bind_ok] at run
          by_cases soon : due r ≤ g.next_emission.departure_time_ns.val
          · rw [ite_eq_left (by rw [UScalar.le_equiv, vd]; exact soon)] at run
            exact again (by rw [wide, var, bound]; simp [soon]) run
          · rw [ite_eq_right (by rw [UScalar.le_equiv, vd]; exact soon)] at run
            exact park run (by rw [var]; simp [soon])
    · rw [ite_eq_right (by exact early), ite_eq_left wp] at run
      refine done now now {selectiveSenderState g r s with gridAnchorNs := now.val}
        (fun D _ => by rw [fl, open_spec, open_spec]; dsimp only; rw [ite_eq_right early, ite_eq_right early])
        live armed rfl ?_ run
      rw [fl, open_spec]
      dsimp only
      rw [ite_eq_right early, grid_spec]
      rfl

end SelectiveProof
