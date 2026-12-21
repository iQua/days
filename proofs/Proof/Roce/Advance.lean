import Proof.Roce.Band

/-! A window-blocked tick spends only a window opportunity. Every
other tick, including a PAUSE or an exhausted send, can spend a full
slot because the next restart must respect the pacing period. -/

namespace RoceProof

open LeanGuard.Days.Roce
open RoceSpec (slots packets)

structure Firing (c : SenderConfig) (x y : ClockState) (n : Nat) (blocked : Bool) : Prop where
  armed : x.tick = some n
  base : y.anchor = x.anchor
  kept : y.una = x.una
  closed : blocked = true → c.windowBytes ≠ 0 ∧ x.cursor ≠ x.una ∧ y.tick = none ∧ y.floor = some n
  opened : blocked = false →
    (y.tick = none ∧ (y.floor = none ∨ y.floor = some (n + c.pacingIntervalNs))) ∨
    (y.tick = some (n + c.pacingIntervalNs) ∧ y.floor = none)

def afterTick (c : SenderConfig) (n : Nat) (blocked : Bool) :=
  if blocked then n else n + c.pacingIntervalNs

variable {c : SenderConfig} {x y : ClockState} {cut phase n lo hi : Nat} {blocked : Bool}

theorem Band.firing (h : Band c x cut phase lo hi) (hp : 0 < c.pacingIntervalNs)
    (step : Firing c x y n blocked) :
    Band c y n (n + 1) (afterTick c n blocked) (n + c.pacingIntervalNs) := by
  have grid := (h.scheduled n step.armed).1
  refine ⟨by unfold afterTick; split <;> omega, by unfold afterTick; split <;> omega, ?_, ?_, ?_⟩
  · intro t ht
    cases blocked
    · have time : t = n + c.pacingIntervalNs := by have := step.opened rfl; grind
      rw [time, step.base]
      exact ⟨next_grid hp grid, le_rfl, fun _ => le_rfl⟩
    · have off := (step.closed rfl).2.2.1
      grind
  · intro _ _
    rw [step.base, grid_next grid]
  · intro f held
    rw [step.base]
    cases blocked
    · have live := step.opened rfl
      have time : f = n + c.pacingIntervalNs := by grind
      rw [time]
      exact ⟨by grind, next_grid hp grid, le_max_right _ _, fun _ => le_rfl⟩
    · obtain ⟨_, _, off, floor⟩ := step.closed rfl
      have time := Option.some.inj (held.symm.trans floor)
      rw [time]
      exact ⟨off, grid, le_max_right _ _, fun h => by omega⟩

theorem window_ne_head {c : SenderConfig} {rate : Nat} {s : SenderState}
    (held : windowBound c rate s = true) : c.windowBytes ≠ 0 ∧ s.nextPsn ≠ s.sndUna := by
  simp only [windowBound, window] at held
  split_ifs at held <;> simp at held <;> omega

end RoceProof
