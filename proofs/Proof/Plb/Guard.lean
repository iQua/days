import Proof.Plb.Spec
import Proof.Spray.Guard
import LeanGuard.Days.PlbEventLog

/-!
# The rule and path computations of the executable replay

The input to a replay step is the observed Swift sample. The replay checks
the label even on paths where different labels visit the same switches.
-/

namespace PlbProof.Guard

open LeanGuard.Days.MechanismEventLog
open SprayProof.Guard (fabricToGuard)

def config (c : PlbSpec.Config) : PlbLog.Config :=
  { multiplier := c.targetMultiplierQ16, threshold := c.congestionThresholdQ16, attempts := c.attemptThreshold }

def counters (s : PlbSpec.State) : PlbLog.Counters :=
  { acked := s.acked, congested := s.congested, rounds := s.congestedRounds, moves := s.moves }

def sample (n : Nat) (v : PlbLog.Sample) : PlbSpec.AckEvent :=
  { numAcked := n, smoothedDelayNs := v.delayNs, delayTargetNs := v.targetNs, oldWindowQ16 := min v.fcwnd v.ncwnd }

theorem step_agrees (c : PlbSpec.Config) (s : PlbSpec.State) (n : Nat) (v : PlbLog.Sample) :
    PlbLog.step (config c) (counters s) n v = counters (PlbSpec.computePlb c s (sample n v)).1 := by
  have delay : PlbSpec.congestedAck c (sample n v) = true ↔
      v.delayNs * 65536 > v.targetNs * c.targetMultiplierQ16 := by
    rw [PlbSpec.congestedAck, decide_eq_true_eq]
    rfl
  have ends (a w : Nat) : PlbSpec.roundEnds a w = true ↔ ¬ a * 65536 < w := by
    rw [PlbSpec.roundEnds, decide_eq_true_eq, Nat.not_lt]
    rfl
  have congested (a k : Nat) : PlbSpec.roundCongested c a k = true ↔
      ¬ k * 65536 < a * c.congestionThresholdQ16 := by
    unfold PlbSpec.roundCongested
    rw [Bool.not_eq_true', decide_eq_false_iff_not]
    rfl
  unfold PlbLog.step PlbSpec.computePlb
  simp only [delay, ends, congested, ite_not]
  have project (p : Prop) [Decidable p] (a b : PlbSpec.State × Bool) :
      counters (if p then a else b).1 = if p then counters a.1 else counters b.1 := by
    split <;> rfl
  rw [project, project, project]
  rfl

theorem label_agrees (seed key moves : Nat) :
    PlbLog.labelOf seed key moves = PlbSpec.labelOf seed key moves := by
  rw [PlbLog.labelOf, SprayProof.Guard.hashWords_agrees]
  rfl

/-- The sequence tested by the checker, for either directional key. -/
theorem path_agrees (f : SpraySpec.Fabric) (seed key src dst label : Nat) :
    ((fabricToGuard f).ecmpRank seed key src dst label).bind ((fabricToGuard f).switchPath src dst) =
      f.ecmpSwitchPath seed key src dst label := by
  rw [SprayProof.Guard.ecmpRank_agrees, SpraySpec.Fabric.ecmpSwitchPath]
  cases f.ecmpRank seed key src dst label <;> simp [SprayProof.Guard.switchPath_agrees]

end PlbProof.Guard
