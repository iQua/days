import Proof.Time.Funs
import LeanGuard.Days.Dcqcn.Semantics

/-!
Projections and controller arithmetic ported from the protocol campaign
(`proof/protocols` at `97493f6f`, `Proof/DcqcnHost`). The extraction here
starts at the host's PFC reception. Its exclusive bound and row decision
are specified in `Proof.Pfc.Host`.
-/
namespace DcqcnProof

open Aeneas Aeneas.Std Result RustTime.dcqcn LeanGuard.Days.Dcqcn

/-- Interpret each unsigned word by its exact natural value. No clamping,
    normalization of flags or restriction to states reached by a trace. -/
def cfg (c : DcqcnControllerConfig) : Config where
  initialRateBps := c.initial_rate_bps.val
  minimumRateBps := c.minimum_rate_bps.val
  maximumRateBps := c.maximum_rate_bps.val
  additiveRateBps := c.additive_rate_bps.val
  hyperRateBps := c.hyper_rate_bps.val
  gQ63 := c.g_q63.val
  alphaIntervalNs := c.alpha_interval_ns.val
  decreaseIntervalNs := c.decrease_interval_ns.val
  increaseIntervalNs := c.increase_interval_ns.val
  fastRecoverySteps := c.fast_recovery_steps.val
  clampTargetRate := c.clamp_target_rate

def state (s : DcqcnController) : State where
  alphaQ63 := s.alpha_q63.val
  currentRateBps := s.current_rate_bps.val
  targetRateBps := s.target_rate_bps.val
  nextAlphaNs := s.next_alpha_ns.val
  nextDecreaseNs := s.next_decrease_ns.val
  nextIncreaseNs := s.next_increase_ns.val
  stage := s.stage.val
  armed := s.armed
  alphaPending := s.alpha_pending
  decreasePending := s.decrease_pending
  increaseArmed := s.increase_armed

def counts (a : DcqcnAdvance) : Counts where
  alphaTicks := a.alpha_ticks.val
  increaseFires := a.increase_fires.val
  decreaseCuts := a.decrease_cuts.val

/-- Aeneas returns the result first and the mutated receiver second.
    Require success (including termination), unchanged config, preservation
    of the alpha bound, and equality of all state fields and diagnostics. -/
def Refines (s : DcqcnController) (run : Result (DcqcnAdvance × DcqcnController))
    (spec : State × Counts) : Prop :=
  ∃ a t, run = ok (a, t) ∧ t.config = s.config ∧
    t.alpha_q63.val ≤ alphaOne ∧ (state t, counts a) = spec

/-- Turn an Aeneas total-correctness specification into an equation. -/
theorem success {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ x, m = ok x ∧ p x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis => simp at h
  | div => simp at h

theorem u64_le (x : U64) : x.val ≤ maxU64 := U64.le_max x

theorem max_val : core.num.U64.MAX.val = maxU64 := rfl

theorem alpha_one_eq : DCQCN_ALPHA_ONE = ok (9223372036854775808#u64) := by
  unfold DCQCN_ALPHA_ONE
  rfl

theorem sat_val (x y : U64) :
    (core.num.U64.saturating_add x y).val = later x.val y.val := by
  simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val,
    BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq, UScalar.max_UScalarTy_U64_eq, U64.max_eq]
  exact Nat.mod_eq_of_lt (by omega)

end DcqcnProof
