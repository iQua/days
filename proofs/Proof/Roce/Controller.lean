import Proof.Dcqcn.Bridge
import Proof.Roce.Opportunities
import Proof.Roce.Cadence

/-! Admission of fixed and unreleased pairs. Compare the whole reaction
point, including dormant clocks, pending flags and the recovery stage. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.validate RustTime.dcqcn
open LeanGuard.Days LeanGuard.Days.Roce
open PfcControl.Grid (status)

theorem rejectL {α ε : Type} (p : Prop) [Decidable p] (e : ε)
    (m : Result (core.result.Result α ε)) (v : α) :
    (if p then ok (core.result.Result.Err e) else m) = ok (.Ok v) ↔
      ¬p ∧ m = ok (.Ok v) := by
  split <;> simp_all

theorem rejectR {α ε : Type} (p : Prop) [Decidable p] (e : ε)
    (m : Result (core.result.Result α ε)) (v : α) :
    (if p then m else ok (core.result.Result.Err e)) = ok (.Ok v) ↔
      p ∧ m = ok (.Ok v) := by
  split <;> simp_all

private theorem config_eq (x y : DcqcnControllerConfig) :
    ∃ b, DcqcnControllerConfig.Insts.CoreCmpPartialEqDcqcnControllerConfig.eq x y = ok b ∧
      (b = true ↔ DcqcnProof.cfg x = DcqcnProof.cfg y) := by
  simp only [DcqcnControllerConfig.Insts.CoreCmpPartialEqDcqcnControllerConfig.eq, branch]
  refine ⟨_, rfl, ?_⟩
  simp [DcqcnProof.cfg, UScalar.eq_equiv]

private theorem controller_diff (x y : DcqcnController) :
    ∃ b, core.cmp.PartialEq.ne.trait_default DcqcnController.Insts.CoreCmpPartialEqDcqcnController
      x y = ok b ∧ (b = false ↔ DcqcnProof.state x = DcqcnProof.state y ∧
        DcqcnProof.cfg x.config = DcqcnProof.cfg y.config) := by
  obtain ⟨b, hb, vb⟩ := config_eq x.config y.config
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    DcqcnController.Insts.CoreCmpPartialEqDcqcnController.eq, hb, branch, bind_tc_ok]
  refine ⟨_, rfl, ?_⟩
  simp [vb, DcqcnProof.state, UScalar.eq_equiv, and_assoc]

theorem pristine_refines (c : DcqcnControllerConfig) :
    ∃ d, DcqcnController.pristine c = ok d ∧ d.config = c ∧
      DcqcnProof.state d = Dcqcn.pristine (DcqcnProof.cfg c) := by
  simp only [DcqcnController.pristine, DcqcnProof.alpha_one_eq, bind_ok]
  exact ⟨_, rfl, rfl, rfl⟩

theorem fixed_refines (rate : U64) :
    ∃ d, DcqcnController.fixed_rate rate = ok d ∧
      DcqcnProof.cfg d.config = RoceSpec.inert rate.val ∧
      DcqcnProof.state d = Dcqcn.pristine (RoceSpec.inert rate.val) := by
  simp only [DcqcnController.fixed_rate, DcqcnController.pristine,
    DcqcnProof.alpha_one_eq, bind_ok]
  exact ⟨_, rfl, rfl, rfl⟩

theorem mode_refines (r : RoceGenerator) :
    qp.mode r = ok (.Ok ()) ↔
      (r.congestion_control = .None →
        DcqcnProof.state r.controller =
          Dcqcn.pristine (RoceSpec.inert r.controller.config.initial_rate_bps.val) ∧
        DcqcnProof.cfg r.controller.config = RoceSpec.inert r.controller.config.initial_rate_bps.val ∧
        r.variable_window = false) := by
  obtain ⟨d, hd, cfg, state⟩ := fixed_refines r.controller.config.initial_rate_bps
  obtain ⟨b, hb, vb⟩ := controller_diff r.controller d
  cases control : r.congestion_control <;>
    simp [qp.mode, control, RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq,
      RoceCongestionControl.read_discriminant, hd, hb, rejectL, vb, cfg, state, and_assoc]

def pristineStage (g : FlowGeneratorState) (r : RoceGenerator) : Prop :=
  g.packets_emitted.val = 0 ∧ g.bytes_emitted.val = 0 ∧ g.feedback.arrivals.val = 0 ∧
  r.next_psn.val = 0 ∧ r.snd_una.val = 0 ∧ r.rto_deadline_ns.val = 0 ∧
  r.pacer.credit_quanta.val = 0 ∧ r.pacer_armed = false ∧ r.window_parked = false ∧
  status g.next_emission.status = .blocked ∧ g.next_emission.departure_time_ns.val = 0 ∧
  r.pacer.first_pacing_time_ns.val = 0 ∧
  DcqcnProof.state r.controller = Dcqcn.pristine (DcqcnProof.cfg r.controller.config)

theorem unreleased_refines (g : FlowGeneratorState) (r : RoceGenerator) :
    qp.unreleased g r = ok (.Ok ()) ↔ pristineStage g r := by
  obtain ⟨d, hd, cfg, state⟩ := pristine_refines r.controller.config
  obtain ⟨b, hb, vb⟩ := controller_diff r.controller d
  simp only [qp.unreleased, hd, hb, not_blocked, bind_ok, rejectL]
  simp [vb, state, cfg, pristineStage, UScalar.eq_equiv]

end RoceProof
