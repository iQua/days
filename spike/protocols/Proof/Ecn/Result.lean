import Proof.Ecn.Scalar

namespace EcnProof

open Aeneas Aeneas.Std Result RustEcn LeanGuard.Days Semantics
open LeanGuard.Shared AqmEventLog

/-- Supply just the inputs from Rust. The proposed action, ECN output, event
    metadata and source line are all arbitrary fields of the certificate. -/
def inputs (r : Row) (p : model.EcnRampPolicy) (q : U64) (pkt : image.PacketDescriptor)
    (seed node queue payload : U64) : Row :=
  { r with
    nodeId := node.val
    queueId := queue.val
    payloadId := payload.val
    packetKind := kindName pkt.kind
    queuedBytesBefore := q.val
    packetSizeBytes := pkt.size_bytes.val
    ecnBefore := pkt.ecn_marked
    seed := seed.val
    capacityBytes := p.capacity_bytes.val
    kminBytes := p.kmin_bytes.val
    kmaxBytes := p.kmax_bytes.val
    pmaxNumerator := p.pmax_numerator.val
    pmaxDenominator := p.pmax_denominator.val }

theorem scalar_decision (r : Row) (p : model.EcnRampPolicy) (q : U64)
    (pkt : image.PacketDescriptor) (seed node queue payload : U64)
    (valid : (cfg p).wellFormed) :
    scalar.ecn_ramp_action p q pkt seed node queue payload =
      ok (admission (decision (inputs r p q pkt seed node queue payload))) := by
  obtain ⟨u, _, hu⟩ := callback_refines seed node queue payload
  exact scalar_refines p q pkt seed node queue payload (fun _ => by
    rw [← hu]
    exact draw_product_fits valid u)

theorem policy_iff (p : model.EcnRampPolicy) :
    ecn_ramp.ecn_ramp_policy_check p = ok (.Ok ()) ↔ (cfg p).wellFormed := by
  have check := policy_check_refines p
  split at check
  · rename_i h
    exact iff_of_true check h
  · rename_i h
    obtain ⟨e, he⟩ := check
    rw [he]
    exact iff_of_false (by simp) h

private theorem require_then (line : Nat) (c : Bool) (m : String)
    (k : Unit → Except String Unit) :
    (LeanGuard.Shared.require line c m >>= k) = .ok () ↔ c ∧ k () = .ok () := by
  cases c
  · exact iff_of_false (by intro h; cases h) (fun h => by cases h.1)
  · exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

private theorem require_ok (line : Nat) (c : Bool) (m : String) :
    LeanGuard.Shared.require line c m = .ok () ↔ c := by
  cases c
  · exact iff_of_false (by intro h; cases h) (by intro h; cases h)
  · exact iff_of_true rfl rfl

private theorem row_conditions (r : Row) :
    checkRow decision r = .ok () ↔
      r.eventPhase = 0 ∧ 0 < r.packetSizeBytes ∧
      (r.queuedBytesBefore ≤ Aqm.maxQueueBytes ∧ r.packetSizeBytes ≤ Aqm.maxQueueBytes) ∧
      (((r.seed ≤ Aqm.maxQueueBytes ∧ r.nodeId ≤ Aqm.maxQueueBytes) ∧
        r.queueId ≤ Aqm.maxQueueBytes) ∧ r.payloadId ≤ Aqm.maxQueueBytes) ∧
      r.config.wellFormed ∧ r.ecnAfter = expectedEcnAfter r.ecnBefore r.action ∧
      r.action = decision r := by
  simp only [checkRow, require_then, require_ok, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt]

private theorem word_bound (n : U64) : n.val ≤ Aqm.maxQueueBytes :=
  U64.le_max n

private theorem same_admission (a b : Aqm.Action) :
    ok (admission b) = ok (admission a) ↔ a = b := by
  cases a <;> cases b <;> simp [admission]

/-- Full equivalence for the shipped single-row check, on Rust inputs.
    This concerns checkRow itself, after parsing and before trace replay. -/
theorem row_iff (r : Row) (p : model.EcnRampPolicy) (q : U64) (pkt : image.PacketDescriptor)
    (seed node queue payload : U64) :
    checkRow decision (inputs r p q pkt seed node queue payload) = .ok () ↔
      r.eventPhase = 0 ∧ 0 < pkt.size_bytes.val ∧ ecn_ramp.ecn_ramp_policy_check p = ok (.Ok ()) ∧
      r.ecnAfter = expectedEcnAfter pkt.ecn_marked r.action ∧
      scalar.ecn_ramp_action p q pkt seed node queue payload = ok (admission r.action) := by
  rw [row_conditions, policy_iff]
  change (r.eventPhase = 0 ∧ 0 < pkt.size_bytes.val ∧
    (q.val ≤ Aqm.maxQueueBytes ∧ pkt.size_bytes.val ≤ Aqm.maxQueueBytes) ∧
    (((seed.val ≤ Aqm.maxQueueBytes ∧ node.val ≤ Aqm.maxQueueBytes) ∧
      queue.val ≤ Aqm.maxQueueBytes) ∧ payload.val ≤ Aqm.maxQueueBytes) ∧
    (cfg p).wellFormed ∧ r.ecnAfter = expectedEcnAfter pkt.ecn_marked r.action ∧
    r.action = decision (inputs r p q pkt seed node queue payload)) ↔ _
  by_cases valid : (cfg p).wellFormed
  · rw [scalar_decision r p q pkt seed node queue payload valid, same_admission]
    simp only [word_bound, and_self, true_and]
  · simp [valid]

def traceAction : Aqm.Action → scalar.AqmTransitionAction
  | .enqueue => .Enqueue
  | .mark => .Mark
  | .drop => .Drop

theorem action_round_trip (a : Aqm.Action) :
    ∃ s h, aqm_trace.action (traceAction a) = ok (toStr s h) ∧ parseAction s = .ok a := by
  cases a with
  | enqueue => exact ⟨"enqueue", by rw [U32.max_eq]; decide +kernel, rfl, rfl⟩
  | mark => exact ⟨"mark", by rw [U32.max_eq]; decide +kernel, rfl, rfl⟩
  | drop => exact ⟨"drop", by rw [U32.max_eq]; decide +kernel, rfl, rfl⟩

theorem bit_round_trip (b : Bool) :
    ∃ n, aqm_trace.bit b = ok n ∧ parseBit (toString n.val) = .ok b := by
  cases b
  · exact ⟨0#u8, rfl, by decide +kernel⟩
  · exact ⟨1#u8, rfl, by decide +kernel⟩

end EcnProof
