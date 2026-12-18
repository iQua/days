import Proof.EcmpRoute.Funs
import LeanGuard.Days.EcmpEventLog
import Batteries.Tactic.OpenPrivate

namespace EcmpRouteProof
open Aeneas.Std Result RustEcmpRoute RustEcmpRoute.scenario.compile
open LeanGuard.Days.MechanismEventLog.EcmpLog
open private checkPriorities from LeanGuard.Days.EcmpEventLog

/-- Project the compiler fields to the public ECMP manifest. -/
def dcqcn (d : DcqcnTrafficKey) : DcqcnInputs :=
  ⟨d.initial_rate_bps.val, d.minimum_rate_bps.val, d.maximum_rate_bps.val,
    d.additive_rate_bps.val, d.hyper_rate_bps.val, d.g_q63.val,
    d.alpha_interval_ns.val, d.decrease_interval_ns.val, d.increase_interval_ns.val,
    d.fast_recovery_steps.val, d.clamp_target_rate.toNat, d.cnp_interval_ns.val,
    d.pacing_interval_ns.val, d.cnp_priority.val⟩

def roce (r : RoceTrafficKey) : TrafficKindInputs :=
  match r.control with
  | .Dcqcn d => .roceDcqcn (dcqcn d) r.retransmit_timeout_ns.val r.ack_every_packets.val
      r.nack_interval_ns.val r.duplicate_ack.toNat r.ack_size_bytes.val r.window_bytes.val
      r.variable_window.toNat
  | .LineRate p => .roceLineRate p.val r.retransmit_timeout_ns.val r.ack_every_packets.val
      r.nack_interval_ns.val r.duplicate_ack.toNat r.ack_size_bytes.val r.window_bytes.val
      r.variable_window.toNat

def trafficKind (rs : Slice RoceTrafficKey) : TrafficKind → Option TrafficKindInputs
  | .Constant => some .constant
  | .Dcqcn d => some (.dcqcn (dcqcn d))
  | .Roce i => rs.val[i.val]?.map roce
  | .Tcp .Reno => some .tcpReno
  | .Tcp .Cubic => some .tcpCubic

def declared (key : FlowKeyInputs) (fallback : Nat) : Nat :=
  match key with
  | .explicit p _ | .setMember _ p .. => p
  | _ => fallback

theorem priority_lookup (rs : Slice RoceTrafficKey) (i : U64) (r : RoceTrafficKey)
    (h : rs.val[i.val]? = some r) : roce_key rs i = ok r := by
  have hi : i.val < rs.val.length := (List.getElem?_eq_some_iff.mp h).choose
  have bound := hi.trans_le rs.length_ineq
  have cast := UScalar.cast_val_mod_pow_of_inBounds_eq .Usize i (by
    rw [Usize.max, Usize.numBits] at bound
    omega)
  simp only [roce_key, Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, lift, bind_ok,
    core.result.Result.expect, Slice.index_usize]
  simp [cast, h]

theorem priority_missing (t : TrafficKey) (p : U8) (rs : Slice RoceTrafficKey)
    (width : System.Platform.numBits = 64)
    (bad : trafficKind rs t.kind = none) :
    TrafficKey.feedback_priority t p rs = fail .arrayOutOfBounds := by
  rw [TrafficKey.feedback_priority]
  cases h : t.kind with
  | Constant | Dcqcn _ => simp [h, trafficKind] at bad
  | Tcp alg => cases alg <;> simp [h, trafficKind] at bad
  | Roce i =>
    have cast : (UScalar.cast .Usize i).val = i.val := by
      rw [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq, width, Nat.mod_eq_of_lt]
      have := U64.le_max i
      omega
    simp [h, trafficKind] at bad
    simp only [roce_key, Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, lift, bind_ok,
      core.result.Result.expect, Slice.index_usize]
    simp [cast, bad]

private def feedbackClass (p : Nat) : Option TrafficKindInputs → Nat
  | some (.dcqcn d) | some (.roceDcqcn d ..) => d.cnpPriority
  | some (.roceLineRate f ..) => f
  | _ => p

private theorem require_ok (line : Nat) (b : Bool) (msg : String) :
    LeanGuard.Shared.require line b msg = .ok () ↔ b = true := by
  cases b <;> simp [LeanGuard.Shared.require, throw, throwThe, Pure.pure, Except.pure]

private theorem feedback_value (t : TrafficKey) (p : U8) (rs : Slice RoceTrafficKey)
    (k : TrafficKindInputs) (selected : trafficKind rs t.kind = some k) :
    ∃ q, TrafficKey.feedback_priority t p rs = ok q ∧ q.val = feedbackClass p.val (some k) := by
  rw [TrafficKey.feedback_priority]
  cases h : t.kind with
  | Constant => simp [h, trafficKind] at selected; subst k; exact ⟨_, rfl, rfl⟩
  | Tcp alg =>
    cases alg <;> simp [h, trafficKind] at selected <;> subst k <;> exact ⟨_, rfl, rfl⟩
  | Dcqcn d => simp [h, trafficKind] at selected; subst k; exact ⟨_, rfl, rfl⟩
  | Roce i =>
    cases hit : rs.val[i.val]? with
    | none => simp [h, trafficKind, hit] at selected
    | some r =>
      simp [h, trafficKind, hit] at selected
      subst k
      simp only [priority_lookup rs i r hit, bind_ok, roce]
      cases r.control with
      | Dcqcn d => exact ⟨_, rfl, rfl⟩
      | LineRate f => exact ⟨_, rfl, rfl⟩

/-- A routed manifest need only agree on its traffic kind and declared
    data class. All remaining descriptor and row fields are arbitrary. -/
theorem priorities_iff (t : TrafficKey) (p : U8) (rs : Slice RoceTrafficKey)
    (decl : FlowDecl) (f : RunFlow) (k : TrafficKindInputs)
    (selected : trafficKind rs t.kind = some k)
    (kind : decl.traffic.map TrafficInputs.kind = some k)
    (data : declared decl.key f.priority = p.val) :
    ∃ q, TrafficKey.feedback_priority t p rs = ok q ∧
      (checkPriorities decl f = .ok () ↔ p.val < 8 ∧ f.priority = p.val ∧ f.feedback = q.val) := by
  obtain ⟨q, run, value⟩ := feedback_value t p rs k selected
  refine ⟨q, run, ?_⟩
  simp only [checkPriorities, require_ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  change ((declared decl.key f.priority < 8 ∧ f.priority = declared decl.key f.priority) ∧
    f.feedback = feedbackClass (declared decl.key f.priority) (decl.traffic.map TrafficInputs.kind)) ↔ _
  rw [kind, data, value, and_assoc]

end EcmpRouteProof
