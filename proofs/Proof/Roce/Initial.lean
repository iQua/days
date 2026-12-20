import Proof.Roce.Ledger
import Proof.Roce.Admission

/-! Initial lower bounds from the imported schedule, before any
timer is selected. The first admissible event can postdate a floor. -/

namespace RoceProof

open LeanGuard.Days.Roce
open RoceSpec (slots packets)

def openingClock (s : SenderState) (departure : Nat) (held : Bool) : ClockState :=
  clocksOf s (if held then some departure else none)

def startOf (c : SenderConfig) (s : SenderState) (d stop first : Nat) (held : Bool) :=
  if s.pacer = .armed then d
  else if s.status = .blocked then
    if held && first ≥ d then first else restartTime c s.gridAnchorNs first
  else stop + 1

theorem opening_slots (c : SenderConfig) (s : SenderState) (d stop first : Nat) (held : Bool) :
    slots (startOf c s d stop first held) stop c.pacingIntervalNs =
      RoceSpec.opportunities c s d stop (some first) false held := by
  simp only [RoceSpec.opportunities, startOf, Bool.false_or]
  split_ifs <;> simp [slots]

theorem initial_band (c : SenderConfig) (s : SenderState) (d stop first : Nat) (held : Bool)
    (hp : 0 < c.pacingIntervalNs)
    (armed : s.pacer = .armed → s.nextTickNs = some d)
    (floor : held = true → RoceSpec.parked c s = true)
    (done : s.status = .finished → s.sndUna = c.totalBytes)
    (safe : RoceSpec.stopSafe c s d stop (some first) held = true)
    {rate atTime pending : Nat} {link : Bool}
    (valid : RoceSpec.schedule c s rate d atTime pending false held link = true) :
    let t := startOf c s d stop first held
    Band c (openingClock s d held) first first t t := by
  have prior := grid_least hp s.gridAnchorNs first
  simp only [RoceSpec.parked, Bool.and_eq_true, decide_eq_true_eq] at floor
  simp only [RoceSpec.stopSafe, Option.all_some, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at safe
  simp only [RoceSpec.schedule] at valid
  by_cases live : s.pacer = .armed
  · have clear : held = false := by grind
    have grid : onGrid c s.gridAnchorNs d = true := by grind
    simp only [startOf, live, ite_true, openingClock, clear, Bool.false_eq_true, ite_false]
    refine ⟨le_rfl, Nat.le_add_right _ _, ?_, ?_, ?_⟩
    · simp [clocksOf, pendingTick, live, armed live, grid]
    · simp [clocksOf, pendingTick, live, armed live]
    · simp [clocksOf]
  · rw [ite_eq_right live] at valid
    have off : (openingClock s d held).tick = none := by
      simp [openingClock, clocksOf, pendingTick, live]
    refine ⟨le_rfl, Nat.le_add_right _ _, fun _ h => by simp [off] at h, ?_, ?_⟩
    · intro _ h
      change s.sndUna < c.totalBytes at h
      change startOf c s d stop first held ≤ restartTime c s.gridAnchorNs first
      simp only [startOf, ite_eq_right live]
      cases status : s.status <;> simp only [reduceCtorEq, ite_false, ite_true]
      all_goals first | (split; exact prior.1.le; exact le_rfl) | grind
    · intro f hf
      change (if held then some d else none) = some f at hf
      split at hf <;> simp at hf
      rename_i hw
      subst f
      have status : s.status = .blocked := by grind
      have grid : onGrid c s.gridAnchorNs d = true := by grind
      refine ⟨off, grid, ?_, ?_⟩
      all_goals
        simp only [startOf, ite_eq_right live, status, ite_true, hw, Bool.true_and,
          decide_eq_true_eq, ge_iff_le]
        by_cases past : d ≤ first
        · rw [ite_eq_left past]
          omega
        · rw [ite_eq_right past]
          have := prior.2.2 d grid (Nat.lt_of_not_ge past)
          omega

theorem release_band (c : SenderConfig) (first now : Nat) (time : first ≤ now) :
    Band c ⟨0, 0, now, some now, none, none⟩ first first first first := by
  refine ⟨le_rfl, Nat.le_add_right _ _, ?_, by simp, by simp⟩
  simp [onGrid, time]

end RoceProof
