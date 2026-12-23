import Proof.Selective.Steps

/-! # The pacer and the controller after the feedback of an ACK or of a NACK

The shipped code restarts the pacer first, with the next rate change that it knows then. An echo can
make the rate change earlier, so the code looks at a tick that the window parked again
(`scalar.recheck_window_park_due`). The specification decides once, with the final rate change.
`Chosen` says that both decide the same. -/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce RustTime.event
  RustTime.roce_selective RustTime.scalar RustTime.scalar.selective SelectiveSpec
open dcqcn (DcqcnController)
open PfcControl.Grid (senderConfig status)
open LeanGuard.Days.Roce (Pacer Status)
open LeanGuard.Days.Dcqcn (State)

/-- The state of the controller after a step that settles it or gives it an echo. -/
def reactTo (r : RoceGenerator) (froze fed : Bool) (now : Nat) (x : State) : State :=
  if froze then (LeanGuard.Days.Dcqcn.settle (DcqcnProof.cfg r.controller.config) x now).1
  else if fed then (LeanGuard.Days.Dcqcn.onFeedback (DcqcnProof.cfg r.controller.config) x now).1
  else x

theorem control_steps {r : RoceGenerator} {c d0 d : DcqcnController} {x : State} {froze fed : Bool} {now : U64}
    (control : Controlled r c x) (early : (froze || fed) = true → now.val ≤ due {r with controller := c})
    (apart : froze = true → fed = false) (on : fed = true → r.congestion_control = .Dcqcn)
    (one : if froze then ∃ a, DcqcnController.settle c now = ok (a, d0) else d0 = c)
    (two : if fed then ∃ a, DcqcnController.on_feedback d0 now = ok (a, d) else d = d0) :
    Controlled r d (reactTo r froze fed now.val x) ∧ d.current_rate_bps.val = c.current_rate_bps.val ∧
      (froze = false → due {r with controller := d} ≤ due {r with controller := c}) := by
  obtain ⟨config, rfl, ready⟩ := control
  unfold reactTo
  cases froze with
  | true =>
    rw [apart rfl] at two
    simp only [Bool.false_eq_true, ite_false, ite_true] at one two ⊢
    subst two
    obtain ⟨a, one⟩ := one
    obtain ⟨done, still⟩ := settle_controller (r := {r with controller := c}) ready (early rfl) one
    dsimp only at done
    rw [config] at done
    exact ⟨⟨done.config.trans config, done.view, done.ready⟩, still, fun no => by cases no⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at one two ⊢
    subst one
    cases fed with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at two ⊢
      subst two
      exact ⟨⟨config, rfl, ready⟩, rfl, fun _ => le_refl _⟩
    | true =>
      simp only [ite_true] at two ⊢
      obtain ⟨a, two⟩ := two
      obtain ⟨done, still, sooner⟩ := echo_controller (r := {r with controller := d0}) ready (early rfl) (on rfl) two
      dsimp only at done
      rw [config] at done
      exact ⟨⟨done.config.trans config, done.view, done.ready⟩, still, fun _ => sooner⟩

/-- What the code does when it looks at the parked tick again, from the sender `r` with the final
controller. -/
structure Looked (g g' : FlowGeneratorState) (r r' : RoceGenerator) (fed : Bool) (now stop : Nat)
    (before after : Option U64) : Prop where
  on : (fed && r.variable_window && r.window_parked &&
      decide (now ≤ g.next_emission.departure_time_ns.val) &&
      decide (due r ≤ g.next_emission.departure_time_ns.val)) = true →
    let q := decide (g.next_emission.departure_time_ns.val ≤ stop)
    g' = {g with next_emission := {g.next_emission with status := if q then g.next_emission.status else .Stopped}} ∧
      r' = {r with pacer_armed := q || r.pacer_armed, window_parked := false} ∧
      after = if q then some g.next_emission.departure_time_ns else none
  off : (fed && r.variable_window && r.window_parked &&
      decide (now ≤ g.next_emission.departure_time_ns.val) &&
      decide (due r ≤ g.next_emission.departure_time_ns.val)) = false → g' = g ∧ r' = r ∧ after = before

theorem Looked.same (g : FlowGeneratorState) (r : RoceGenerator) (now stop : Nat) (t : Option U64) :
    Looked g g r r false now stop t t :=
  ⟨fun no => by simp at no, fun _ => ⟨rfl, rfl, rfl⟩⟩

theorem recheck_refines {g g' : FlowGeneratorState} {r r' : RoceGenerator} {now stop : U64} {t : Option U64}
    (parked : r.window_parked = true)
    (run : scalar.recheck_window_park_due g r now stop = ok (t, g', r')) :
    Looked g g' r r' true now.val stop.val none t := by
  unfold scalar.recheck_window_park_due at run
  obtain ⟨d, known, value⟩ := DcqcnProof.due_ns_refines r.controller
  simp only [known, bind_ok, UScalar.le_equiv, value] at run
  by_cases vary : r.variable_window = true <;>
  by_cases early : now.val ≤ g.next_emission.departure_time_ns.val <;>
  by_cases soon : due r ≤ g.next_emission.departure_time_ns.val <;>
  by_cases inside : g.next_emission.departure_time_ns.val ≤ stop.val <;>
  simp only [vary, early, show DcqcnProof.due r.controller = due r from rfl, soon, inside, ite_true, ite_false,
    Bool.false_eq_true, ok.injEq, Prod.mk.injEq] at run <;>
  obtain ⟨rfl, rfl, rfl⟩ := run <;>
  constructor <;> simp [vary, early, soon, inside, parked]

/-- The choice of the pacer in the code, against the choice `y` of the specification. -/
structure Chosen (g g' : FlowGeneratorState) (r r' : RoceGenerator) (d : DcqcnController)
    (s : RoceSelectiveSenderState) (stop : Nat) (within : Bool) (t : Option U64)
    (y : SelectiveSenderState × Option Nat) : Prop where
  state : selectiveSenderState g' r' s = y.1
  tick : t.map UScalar.val = armedTick (selectiveSenderState g r s) y.1
  stop : ∀ q, y.2 = some q → within = decide (q ≤ stop)
  live : Live g' r' s
  sender : ∃ a p w, r' = {r with
    controller := d, pacer := {r.pacer with first_pacing_time_ns := a}, pacer_armed := p, window_parked := w}
  /-- A sender that is left with data to send and no next tick is as it was. -/
  rests : Rested (selectiveConfig r s 0) y.1 → r'.window_parked = r.window_parked ∧ y.1 = selectiveSenderState g r s

theorem Live.moved {g g' : FlowGeneratorState} {r r' : RoceGenerator} {s} (l : Live g r s)
    (generator : ∃ e d, g' = {g with
      next_emission := {g.next_emission with status := e, departure_time_ns := d}})
    (sender : ∃ a p w, r' = {r with
      pacer := {r.pacer with first_pacing_time_ns := a}, pacer_armed := p, window_parked := w})
    (parked : r'.window_parked = true → r'.pacer_armed = false) : Live g' r' s :=
  Restarted.live ⟨generator, sender, parked⟩ l

/-- The state after the code armed the parked tick, or stopped at it. -/
theorem Looked.state {g g' r r' s fed now stop before after} (h : Looked g g' r r' fed now stop before after)
    (live : s.exhausted = false) (idle : r.pacer_armed = false)
    (on : (fed && r.variable_window && r.window_parked &&
      decide (now ≤ g.next_emission.departure_time_ns.val) &&
      decide (due r ≤ g.next_emission.departure_time_ns.val)) = true) :
    let q := decide (g.next_emission.departure_time_ns.val ≤ stop)
    let x := selectiveSenderState g r s
    let y := if q then {x with pacer := .armed, nextTickNs := some g.next_emission.departure_time_ns.val}
      else {x with pacer := .stopped, nextTickNs := some g.next_emission.departure_time_ns.val, status := .stopped}
    selectiveSenderState g' r' s = y ∧ after.map UScalar.val = armedTick x y ∧ due r' = due r := by
  intro q x y
  obtain ⟨rfl, rfl, rfl⟩ := h.on on
  have armed : x.pacer ≠ .armed := fun yes => by rw [state_armed.mp yes] at idle; cases idle
  refine ⟨?_, ?_, rfl⟩
  · have := state_at (g := g) (r := r) live g.next_emission.departure_time_ns r.pacer.first_pacing_time_ns q
    rw [idle, Bool.or_false]
    exact this
  · change (if q then _ else _ : Option U64).map _ = _
    cases inside : q <;> simp [y, inside, armedTick, armed]

/-- The specification arms the parked tick, or stops at it. -/
def parkedAt (within : Bool) (d : Nat) (x : SelectiveSenderState) : SelectiveSenderState × Option Nat :=
  (if within then {x with pacer := .armed, nextTickNs := some d}
    else {x with pacer := .stopped, nextTickNs := some d, status := .stopped}, some d)

theorem parkedAt_never (c : Config) (w : Bool) (d : Nat) (x : SelectiveSenderState) : ¬Rested c (parkedAt w d x).1 := by
  rintro ⟨off, _, going⟩
  cases w
  · exact going rfl
  · exact off rfl

theorem echoRearm_eq (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState) (ack now sooner : Nat)
    (fed within : Bool) (x : SelectiveSenderState) :
    echoRearm (selectiveConfig r s ack) now sooner fed within (floor g r) x =
      if (fed && r.variable_window && r.window_parked && decide (now ≤ g.next_emission.departure_time_ns.val) &&
        decide (sooner ≤ g.next_emission.departure_time_ns.val)) = true
      then parkedAt within g.next_emission.departure_time_ns.val x else (x, none) := by
  unfold echoRearm floor parkedAt
  change (match (if r.window_parked = true then _ else _ : Option Nat) with
    | some f => if (fed && r.variable_window && decide (now ≤ f) && decide (sooner ≤ f)) = true then _ else _
    | none => _) = _
  cases r.window_parked <;> cases fed <;> cases r.variable_window <;> cases within <;>
    by_cases early : now ≤ g.next_emission.departure_time_ns.val <;>
    by_cases soon : sooner ≤ g.next_emission.departure_time_ns.val <;> simp [early, soon]

/-- The code armed the parked tick, and the specification does the same. -/
theorem Looked.chosen {g g' r0 r r'} {d : DcqcnController} {s fed} {now stop : Nat} {before after}
    (h : Looked g g' r r' fed now stop before after) (l : Live g r s)
    (live : s.exhausted = false) (idle : r.pacer_armed = false)
    (before' : r0.pacer_armed = false)
    (same : selectiveSenderState g r s = selectiveSenderState g r0 s)
    (sender : ∃ a p w, r = {r0 with
      controller := d, pacer := {r0.pacer with first_pacing_time_ns := a}, pacer_armed := p, window_parked := w})
    (on : (fed && r.variable_window && r.window_parked &&
      decide (now ≤ g.next_emission.departure_time_ns.val) &&
      decide (due r ≤ g.next_emission.departure_time_ns.val)) = true) :
    Chosen g g' r0 r' d s stop (decide (g.next_emission.departure_time_ns.val ≤ stop)) after
      (parkedAt (decide (g.next_emission.departure_time_ns.val ≤ stop)) g.next_emission.departure_time_ns.val
        (selectiveSenderState g r0 s)) := by
  obtain ⟨state, tick, -⟩ := h.state live idle on
  obtain ⟨made, sent, -⟩ := h.on on
  rw [same] at state tick
  refine ⟨state, tick, ?_, l.moved ⟨_, _, made⟩ ⟨_, _, _, sent⟩ (fun no => by rw [sent] at no; cases no), ?_,
    fun rested => absurd rested (parkedAt_never _ _ _ _)⟩
  · intro q asks
    cases asks
    rfl
  · obtain ⟨a, p, w, rfl⟩ := sender
    exact ⟨_, _, _, sent⟩

/-- The frontier did not move: only an echo can start the pacer. -/
theorem chosen_echo {g g' r r'} {d : DcqcnController} {s fed} {now stop : Nat} {t} (ack : Nat)
    (l : Live g r s) (control : Live g {r with controller := d} s) (live : fed = true → s.exhausted = false)
    (h : Looked g g' {r with controller := d} r' fed now stop none t) :
    ∃ within, Chosen g g' r r' d s stop within t
      (echoRearm (selectiveConfig r s ack) now (due r') fed within (floor g r) (selectiveSenderState g r s)) := by
  by_cases on : (fed && r.variable_window && r.window_parked &&
      decide (now ≤ g.next_emission.departure_time_ns.val) &&
      decide (due {r with controller := d} ≤ g.next_emission.departure_time_ns.val)) = true
  · have parts := on
    simp only [Bool.and_eq_true] at parts
    have idle : r.pacer_armed = false := l.valid.parked parts.1.1.2
    have chosen := h.chosen control (live parts.1.1.1.1) idle idle rfl ⟨_, _, _, rfl⟩ on
    refine ⟨decide (g.next_emission.departure_time_ns.val ≤ stop), ?_⟩
    rw [echoRearm_eq, (h.state (live parts.1.1.1.1) idle on).2.2, ite_eq_left on]
    exact chosen
  · obtain ⟨rfl, rfl, rfl⟩ := h.off (Bool.eq_false_iff.mpr on)
    refine ⟨false, ?_⟩
    rw [echoRearm_eq, ite_eq_right on]
    exact ⟨rfl, (armedTick_same _).symm, fun q no => (by cases no), control, ⟨_, _, _, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

/-- The pacer is armed, or there is nothing to send: the code leaves the pacer alone. -/
theorem chosen_keep {g r} {d : DcqcnController} {s} {stop : Nat} (w : Bool) (l : Live g r s)
    (control : Live g {r with controller := d} s) (parks : w = true → r.window_parked = true)
    (still : w = r.window_parked ∨ hasSendWork (selectiveConfig r s 0) (selectiveSenderState g r s) = false) :
    Chosen g g r {r with controller := d, window_parked := w} d s stop false none (selectiveSenderState g r s, none) :=
  ⟨rfl, (armedTick_same _).symm, fun q no => (by cases no),
    control.moved ⟨_, _, rfl⟩ ⟨_, _, _, rfl⟩ (fun on => l.valid.parked (parks on)), ⟨_, _, _, rfl⟩,
    fun rested => ⟨still.elim id fun none' => absurd (rested.2.1.symm.trans none') (by simp), rfl⟩⟩

theorem restartFeedback_question (c : Config) (b now sooner : Nat) (w : Bool) (f : Option Nat) (x : SelectiveSenderState) :
    (restartFeedback c b now sooner w f x).2 = (restartFeedback c b now sooner false f x).2 := by
  unfold restartFeedback
  split
  · rfl
  · cases f with
    | none => exact restart_question _ _ w _ _
    | some f =>
      dsimp only
      split
      · split
        · rfl
        · cases w <;> rfl
      · exact restart_question _ _ w _ _

/-- The pacer was parked and there is a packet to send. The code restarts the pacer before the echo;
the specification uses the rate change after the echo. -/
theorem chosen_restart {g g1 g' r r1 r'} {d : DcqcnController} {s fed} {now stop : U64} {t o} (ack : Nat)
    (l : Live g r s) (control : Live g1 {r1 with controller := d} s) (live : s.exhausted = false)
    (sooner : due {r with controller := d} ≤ due r) (steady : fed = false → d = r.controller)
    (run : restart_selective_pacer g r s now stop true = ok (.Ok o, g1, r1))
    (h : Looked g1 g' {r1 with controller := d} r' fed now.val stop.val o t) :
    ∃ within, Chosen g g' r r' d s stop.val within t
      (restartFeedback (selectiveConfig r s ack) (rate r) now.val (due r') within (floor g r)
        (selectiveSenderState g r s)) := by
  obtain ⟨w0, answer⟩ := answered (f := fun w => (restartFeedback (selectiveConfig r s ack) (rate r) now.val (due r) w
    (floor g r) (selectiveSenderState g r s)).2) (fun w => restartFeedback_question _ _ _ _ w _ _) stop.val
  obtain ⟨state, tick, after, rests⟩ := restart_refines (within := w0) ack l.valid.inv l.valid.parked run (by
    simp only [ite_true]; exact answer)
  simp only [ite_true] at state
  have shape := after.sender
  unfold Rests at rests
  by_cases parked : r1.window_parked = true
  · rw [ite_eq_left parked] at rests
    obtain ⟨-, was, idle, rfl, early, work, bound, late⟩ := rests
    have before : r.pacer_armed = false := l.valid.parked was
    have armed : (selectiveSenderState g1 r s).pacer ≠ .armed := fun yes => by
      rw [state_armed.mp yes] at before; cases before
    have chosen : ∀ w sooner, restartFeedback (selectiveConfig r s ack) (rate r) now.val sooner w (floor g1 r)
        (selectiveSenderState g1 r s) =
          if (r.variable_window && decide (sooner ≤ g1.next_emission.departure_time_ns.val)) = true
          then parkedAt w g1.next_emission.departure_time_ns.val (selectiveSenderState g1 r s)
          else (selectiveSenderState g1 r s, none) := by
      intro w sooner
      unfold restartFeedback floor parkedAt
      rw [ite_eq_right (by simp [armed, work]), ite_eq_left was]
      dsimp only
      rw [ite_eq_left early, bound]
      change (if (true && !(r.variable_window && decide (sooner ≤ g1.next_emission.departure_time_ns.val))) = true
        then _ else _) = _
      cases (r.variable_window && decide (sooner ≤ g1.next_emission.departure_time_ns.val)) <;> cases w <;> rfl
    have same : selectiveSenderState g1 r1 s = selectiveSenderState g1 r s := by
      rw [← state, chosen, ite_eq_right (by rw [late]; simp)]
    rw [same, armedTick_same] at tick
    have none' : o = none := by cases o with
      | none => rfl
      | some _ => cases tick
    subst none'
    have vary : r1.variable_window = r.variable_window := by obtain ⟨_, _, _, rfl⟩ := shape; rfl
    have full : ∃ a p w, ({r1 with controller := d} : RoceGenerator) = {r with
        controller := d, pacer := {r.pacer with first_pacing_time_ns := a}, pacer_armed := p, window_parked := w} := by
      obtain ⟨_, _, _, rfl⟩ := shape
      exact ⟨_, _, _, rfl⟩
    by_cases on : (fed && r1.variable_window && r1.window_parked &&
        decide (now.val ≤ g1.next_emission.departure_time_ns.val) &&
        decide (due {r1 with controller := d} ≤ g1.next_emission.departure_time_ns.val)) = true
    · refine ⟨decide (g1.next_emission.departure_time_ns.val ≤ stop.val), ?_⟩
      have parts := on
      simp only [Bool.and_eq_true] at parts
      rw [chosen, (h.state live idle on).2.2, ite_eq_left (by rw [← vary, parts.1.1.1.2, parts.2]; rfl)]
      exact h.chosen control live idle before same full on
    · obtain ⟨rfl, rfl, rfl⟩ := h.off (Bool.eq_false_iff.mpr on)
      refine ⟨false, ?_⟩
      rw [chosen, ite_eq_right]
      · exact ⟨same, (armedTick_same _).symm, fun q no => (by cases no), control, full, fun _ => ⟨parked.trans was.symm, rfl⟩⟩
      · intro yes
        cases fed with
        | true =>
          simp only [Bool.and_eq_true] at yes
          exact on (by rw [vary, yes.1, parked, decide_eq_true early, yes.2]; rfl)
        | false =>
          rw [show due {r1 with controller := d} = due r from by rw [steady rfl], late] at yes
          cases yes
  · rw [ite_eq_right parked] at rests
    obtain ⟨rfl, rfl, rfl⟩ := h.off (by
      rw [show ({r1 with controller := d} : RoceGenerator).window_parked = false from Bool.eq_false_iff.mpr parked]
      simp)
    refine ⟨w0, ?_⟩
    have same := rests _ sooner
    simp only [ite_true] at same
    rw [show due {r1 with controller := d} = due {r with controller := d} from rfl, same]
    obtain ⟨a, p, w, rfl⟩ := shape
    exact ⟨state.symm, by rw [state]; exact tick, answer, control, ⟨_, _, _, rfl⟩, fun rested => by
      obtain ⟨window, was⟩ := restart_leaves ack l.valid.inv run (state ▸ rested)
      exact absurd (window.trans was) parked⟩

/-- The fields that the restart of the code leaves, before the echo. -/
theorem restart_shape {g g1 r r1 s} {now stop : U64} {o} (l : Live g r s) (feedback : Bool)
    (run : restart_selective_pacer g r s now stop feedback = ok (.Ok o, g1, r1)) :
    Restarted g g1 r r1 ∧ (r1.window_parked = true → o = none) := by
  obtain ⟨w0, answer⟩ := answered (f := fun w => (restartFeedback (selectiveConfig r s 0) (rate r) now.val (due r) w
    (if feedback then floor g r else none) (selectiveSenderState g r s)).2)
    (fun w => restartFeedback_question _ _ _ _ w _ _) stop.val
  obtain ⟨-, tick, after, -⟩ := restart_refines (within := w0) 0 l.valid.inv l.valid.parked run answer
  refine ⟨after, fun parked => ?_⟩
  have idle : (selectiveSenderState g1 r1 s).pacer ≠ .armed := fun yes => by
    have := state_armed.mp yes
    rw [after.parked parked] at this; cases this
  unfold armedTick at tick
  rw [ite_eq_right (fun yes => idle yes.2)] at tick
  cases o with
  | none => rfl
  | some _ => cases tick

end SelectiveProof
