import Proof.Selective.Tick
import Proof.Roce.Stability
import Proof.Dcqcn.Freeze

/-! # The congestion controller of a selective sender

A reaction advances the controller to its instant, and then settles it (the last byte is
acknowledged, or the retries are used up) or gives it an echo. These lemmas give the state of the
controller after each call. After an advance, an echo keeps the rate and does not delay the next
rate change; a settled controller keeps the rate. -/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce RustTime.event
  RustTime.roce_selective RustTime.scalar RustTime.scalar.selective SelectiveSpec
open DcqcnProof LeanGuard.Days.Dcqcn
open RoceProof (Ready)

/-- A sender whose own state and whose congestion controller are valid. -/
structure Live (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState) : Prop where
  valid : Valid g r s
  ready : Ready r

/-- `d` is the controller of `r` in the state `x`, and it is valid. -/
structure Controlled (r : RoceGenerator) (d : dcqcn.DcqcnController) (x : State) : Prop where
  config : d.config = r.controller.config
  view : DcqcnProof.state d = x
  ready : Ready {r with controller := d}

theorem Controlled.of {r : RoceGenerator} {d x} (ready : Ready r) (config : d.config = r.controller.config)
    (view : DcqcnProof.state d = x) (alpha : d.alpha_q63.val ≤ alphaOne)
    (dormant : x.armed = false → x = pristine (cfg r.controller.config))
    (fixed : RoceProof.enabled r = false → x.armed = false) : Controlled r d x := by
  subst view
  exact ⟨config, rfl, ready.follows (RoceProof.same_config r d config) rfl config alpha dormant fixed⟩

private theorem asleep (v : LeanGuard.Days.Dcqcn.Config) (n : Nat) :
    LeanGuard.Days.Dcqcn.materialize v (pristine v) n = (pristine v, {}) := by
  rw [LeanGuard.Days.Dcqcn.materialize, dite_eq_left (Or.inr (Or.inl (by simp [pristine, increaseDue, decreaseDue])))]

theorem advance_refines {r : RoceGenerator} {fixed : Bool} {b : U64} {o c} (ready : Ready r)
    (run : scalar.dcqcn_materialize r.controller fixed b = ok (o, c)) :
    Controlled r c (if fixed then DcqcnProof.state r.controller else
      (LeanGuard.Days.Dcqcn.materialize (cfg r.controller.config) (DcqcnProof.state r.controller) b.val).1) ∧
      (fixed = false → b.val ≤ due {r with controller := c}) := by
  have host := materialize_host r.controller fixed b (fun _ _ => ⟨ready.valid, ready.alpha⟩)
  split at host
  · rename_i skip
    rw [host] at run
    simp only [ok.injEq, Prod.mk.injEq] at run
    obtain ⟨-, rfl⟩ := run
    have same : (if fixed then DcqcnProof.state r.controller else
        (LeanGuard.Days.Dcqcn.materialize (cfg r.controller.config) (DcqcnProof.state r.controller) b.val).1) =
        DcqcnProof.state r.controller := by
      split
      · rfl
      · rename_i off
        rw [materialize_skip _ _ _ _ (skip.resolve_left off)]
    rw [same]
    exact ⟨⟨rfl, rfl, ready⟩, fun off => skip.resolve_left (by simp [off])⟩
  · rename_i late
    obtain ⟨a, t, made, config, view, _, alpha, stop⟩ := host
    rw [made] at run
    simp only [ok.injEq, Prod.mk.injEq] at run
    obtain ⟨-, rfl⟩ := run
    rw [ite_eq_right (not_or.mp late).1]
    have view := congrArg Prod.fst view
    dsimp only at view
    refine ⟨.of ready config view alpha ?_ ?_, fun _ => stop⟩
    · rw [RoceProof.armed_materialize]
      intro off
      rw [ready.dormant off, asleep]
    · rw [RoceProof.armed_materialize]
      exact ready.fixed

/-- A controller that ends after an advance to `now`. -/
theorem settle_controller {r : RoceGenerator} {now : U64} {a d} (ready : Ready r) (early : now.val ≤ due r)
    (run : dcqcn.DcqcnController.settle r.controller now = ok (a, d)) :
    Controlled r d (LeanGuard.Days.Dcqcn.settle (cfg r.controller.config) (DcqcnProof.state r.controller) now.val).1 ∧
      d.current_rate_bps.val = rate r := by
  obtain ⟨a', d', made, config, alpha, view⟩ := settle_refines r.controller now ready.valid ready.alpha
  rw [made] at run
  simp only [ok.injEq, Prod.mk.injEq] at run
  obtain ⟨-, rfl⟩ := run
  have view := congrArg Prod.fst view
  dsimp only at view
  have still := materialize_skip (cfg r.controller.config) (DcqcnProof.state r.controller) now.val {} early
  have parts : ((LeanGuard.Days.Dcqcn.settle (cfg r.controller.config) (DcqcnProof.state r.controller) now.val).1.armed =
        r.controller.armed) ∧
      (r.controller.armed = false → (LeanGuard.Days.Dcqcn.settle (cfg r.controller.config)
        (DcqcnProof.state r.controller) now.val).1 = DcqcnProof.state r.controller) ∧
      (LeanGuard.Days.Dcqcn.settle (cfg r.controller.config) (DcqcnProof.state r.controller) now.val).1.currentRateBps =
        rate r := by
    unfold LeanGuard.Days.Dcqcn.settle
    split
    · exact ⟨rfl, fun _ => rfl, rfl⟩
    · rename_i on
      have on : r.controller.armed = true := by
        change ¬ ((!r.controller.armed) = true) at on
        simpa using on
      rw [still]
      simp only [alphaThrough]
      refine ⟨?_, fun off => absurd (on.symm.trans off) (by simp), ?_⟩ <;> split_ifs <;> rfl
  refine ⟨.of ready config view alpha (fun off => ?_) (fun off => ?_), ?_⟩
  · rw [parts.1] at off
    rw [parts.2.1 off]
    exact ready.dormant off
  · rw [parts.1]
    exact ready.fixed off
  · exact (congrArg State.currentRateBps view).trans parts.2.2

/-- An echo after an advance to `now`. -/
theorem echo_controller {r : RoceGenerator} {now : U64} {a d} (ready : Ready r) (early : now.val ≤ due r)
    (on : r.congestion_control = .Dcqcn)
    (run : dcqcn.DcqcnController.on_feedback r.controller now = ok (a, d)) :
    Controlled r d (onFeedback (cfg r.controller.config) (DcqcnProof.state r.controller) now.val).1 ∧
      d.current_rate_bps.val = rate r ∧ due {r with controller := d} ≤ due r := by
  obtain ⟨a', d', made, config, alpha, view⟩ := on_feedback_refines r.controller now ready.valid ready.alpha
  rw [made] at run
  simp only [ok.injEq, Prod.mk.injEq] at run
  obtain ⟨-, rfl⟩ := run
  have view := congrArg Prod.fst view
  dsimp only at view
  have clocks := RoceProof.feedback_clocks (cfg r.controller.config) (DcqcnProof.state r.controller) now.val early
    ready.dormant (u64_le _)
  have active : (onFeedback (cfg r.controller.config) (DcqcnProof.state r.controller) now.val).1.armed = true := by
    unfold onFeedback
    split
    · rfl
    · rename_i on
      have yes : (DcqcnProof.state r.controller).armed = true := by simpa using on
      simp only [alphaThrough]
      split_ifs <;> exact (RoceProof.armed_materialize _ _ _ _).trans yes
  refine ⟨.of ready config view alpha (fun off => ?_) (fun off => ?_), ?_, ?_⟩
  · rw [active] at off; cases off
  · simp [RoceProof.enabled, PfcControl.Grid.senderConfig, on] at off
  · exact (congrArg State.currentRateBps view).trans clocks.1
  · have := clocks.2
    rw [← view] at this
    exact this

end SelectiveProof
