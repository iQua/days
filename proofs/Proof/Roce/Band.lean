import Proof.Roce.Alarm
import Proof.Roce.HostFeedback

/-! Two lower bounds for the next tick. The first constrains every
tick. The second constrains a tick that can find a closed window.
After a window block they differ by a period. An equal-frontier NACK
permits an immediate restart but resets the cursor to the frontier,
where even a variable window is open. -/

namespace RoceProof

open LeanGuard.Days.Roce
open RoceSpec (slots packets)

structure ClockState where
  una : Nat
  cursor : Nat
  anchor : Nat
  tick : Option Nat
  floor : Option Nat
  timer : Option Nat
  deriving Repr, DecidableEq

def clocksOf (s : SenderState) (floor : Option Nat) : ClockState :=
  ⟨s.sndUna, s.nextPsn, s.gridAnchorNs, pendingTick s, floor, s.rtoDeadlineNs⟩

/-- The cut supplies the lower time of any subsequent event and the
lower time of phase-zero replies, respectively. An armed time beyond
the stop is allowed at entry. -/
structure Band (c : SenderConfig) (x : ClockState) (cut phase lo hi : Nat) : Prop where
  lower : lo ≤ hi
  upper : hi ≤ lo + c.pacingIntervalNs
  scheduled : ∀ t, x.tick = some t → onGrid c x.anchor t = true ∧ lo ≤ t ∧
    (x.cursor ≠ x.una → hi ≤ t)
  parked : x.tick = none → x.una < c.totalBytes → hi ≤ restartTime c x.anchor cut
  held : ∀ f, x.floor = some f → x.tick = none ∧ onGrid c x.anchor f = true ∧
    lo ≤ max cut f ∧ (phase ≤ f → hi ≤ f)

/-- Classification of a response without a pacing tick. An absent
output tick on a restart means that the stop comparison denied it. -/
inductive Drift (c : SenderConfig) (x y : ClockState) (n phase : Nat) : Prop where
  | stay (base : y.anchor = x.anchor) (same : y.tick = x.tick)
      (retain : y.floor = none ∨ y.floor = x.floor) :
      Drift c x y n phase
  | grid (idle : x.tick = none) (live : x.una < c.totalBytes) (base : y.anchor = x.anchor)
      (schedule : y.tick = none ∨ y.tick = some (restartTime c x.anchor n))
      (clear : y.floor = none) : Drift c x y n phase
  | floor {f} (saved : x.floor = some f) (arrival : phase ≤ n) (early : n ≤ f)
      (base : y.anchor = x.anchor) (schedule : y.tick = none ∨ y.tick = some f)
      (clear : y.floor = none) : Drift c x y n phase
  | anchor {f} (saved : x.floor = some f) (late : f < n)
      (reset : y.anchor = n) (schedule : y.tick = none ∨ y.tick = some n)
      (rewound : x.una < y.una ∨ y.cursor = y.una)
      (clear : y.floor = none) : Drift c x y n phase

def nextBound (x y : ClockState) (lo hi : Nat) : Nat := if x.una < y.una then lo else hi

variable {c : SenderConfig} {x y : ClockState} {cut phase n lo hi : Nat}

theorem Band.drift (h : Band c x cut phase lo hi) (hp : 0 < c.pacingIntervalNs)
    (time : cut ≤ n) (step : Drift c x y n phase) (order : x.una ≤ y.una)
    (head : x.una = y.una → x.cursor = x.una → y.cursor = y.una) :
    Band c y n phase lo (nextBound x y lo hi) := by
  have large := h.lower
  have small := h.upper
  have bound : lo ≤ nextBound x y lo hi ∧ nextBound x y lo hi ≤ hi := by
    unfold nextBound; split <;> omega
  refine ⟨bound.1, bound.2.trans small, ?_, ?_, ?_⟩
  · intro t ht
    cases step with
    | stay base same =>
      have old := h.scheduled t (same.symm.trans ht)
      rw [base]
      refine ⟨old.1, old.2.1, fun far => ?_⟩
      unfold nextBound
      split
      · exact old.2.1
      · exact old.2.2 (mt (head (by omega)) far)
    | grid idle live base schedule _ =>
      have ts : restartTime c x.anchor n = t := by grind
      have earliest := (h.parked idle live).trans (grid_mono hp x.anchor time)
      rw [base, ← ts]
      exact ⟨(grid_least hp _ _).2.1, large.trans earliest, fun _ => bound.2.trans earliest⟩
    | floor saved arrival early base schedule _ =>
      obtain ⟨_, grid, start, block⟩ := h.held _ saved
      rw [base]
      rcases schedule with none | some
      · grind
      · cases Option.some.inj (some.symm.trans ht)
        exact ⟨grid, large.trans (block (arrival.trans early)),
          fun _ => bound.2.trans (block (arrival.trans early))⟩
    | anchor saved late reset schedule rewound _ =>
      have ts : n = t := by grind
      have earliest := (h.held _ saved).2.2.1.trans (max_le time late.le)
      rw [reset, ← ts]
      refine ⟨by simp [onGrid], earliest, fun far => ?_⟩
      rw [nextBound, ite_eq_left (rewound.resolve_right far)]
      exact earliest
  · intro idle live
    cases step with
    | anchor saved late reset _ _ _ =>
      have grid : onGrid c n n = true := by simp [onGrid]
      rw [reset, grid_next grid]
      exact (bound.2.trans small).trans (Nat.add_le_add_right
        ((h.held _ saved).2.2.1.trans (max_le time late.le)) _)
    | stay base same _ =>
      rw [base]
      exact bound.2.trans ((h.parked (same.symm.trans idle) (order.trans_lt live)).trans
        (grid_mono hp _ time))
    | grid off _ base _ _ =>
      rw [base]
      exact bound.2.trans ((h.parked off (order.trans_lt live)).trans (grid_mono hp _ time))
    | floor saved _ _ base _ _ =>
      rw [base]
      exact bound.2.trans ((h.parked (h.held _ saved).1 (order.trans_lt live)).trans
        (grid_mono hp _ time))
  · intro f saved
    cases step with
    | stay base same retain =>
      have old : x.floor = some f := by grind
      obtain ⟨off, grid, start, first⟩ := h.held f old
      rw [same, base]
      exact ⟨off, grid, start.trans (by omega), fun early => bound.2.trans (first early)⟩
    | _ => grind

end RoceProof
