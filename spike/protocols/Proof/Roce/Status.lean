import Proof.Roce.Window

namespace RoceProof

open Aeneas Aeneas.Std Result RustRoce RustRoce.image RustRoce.roce LeanGuard.Days.Roce

def covered (r : RoceGenerator) : Bool :=
  let credit := r.pacer.credit_quanta.val + tickCredit (senderConfig r) r.controller.current_rate_bps.val
  credit ≤ maxU128 && packetCost (packetSize (senderConfig r) r.next_psn.val) ≤ credit

private theorem checked_cover (r : RoceGenerator) (tick : U128)
    (ht : tick.val = tickCredit (senderConfig r) r.controller.current_rate_bps.val)
    (hp : r.next_psn.val < r.pacer.total_bytes.val) :
    core.option.Option.is_some_and armed_status.closure.Insts.CoreOpsFunctionFnOnceTupleU128Bool
      (U128.checked_add r.pacer.credit_quanta tick) r = ok (covered r) := by
  have h := UScalar.tryMkOpt_eq .U128 (r.pacer.credit_quanta.val + tick.val)
  have he : U128.checked_add r.pacer.credit_quanta tick =
      UScalar.tryMkOpt .U128 (r.pacer.credit_quanta.val + tick.val) := checked_word _
  simp only [covered, ← ht, he]
  cases e : UScalar.tryMkOpt .U128 (r.pacer.credit_quanta.val + tick.val) with
  | none =>
    rw [e] at h
    simp only [UScalar.inBounds, UScalarTy.U128_numBits_eq] at h
    have ho : ¬ r.pacer.credit_quanta.val + tick.val ≤ maxU128 := by unfold maxU128; omega
    simp [core.option.Option.is_some_and, ho]
  | some credit =>
    rw [e] at h
    have hf : r.pacer.credit_quanta.val + tick.val ≤ maxU128 := by
      rw [← h.1]
      exact U128.le_max _
    obtain ⟨n, hn, vn⟩ := packet_size_refines r r.next_psn hp.le
    obtain ⟨cost, hc, vc⟩ := packet_cost_refines n
    simp [core.option.Option.is_some_and,
      armed_status.closure.Insts.CoreOpsFunctionFnOnceTupleU128Bool.call_once,
      hn, hc, hf, vc, vn, h.1]

def machineArmed (r : RoceGenerator) : GeneratorStatus :=
  if r.next_psn.val ≥ r.pacer.total_bytes.val || machineBound r then .Blocked
  else if covered r then .Scheduled else .Blocked

theorem armed_status_all (r : RoceGenerator) :
    armed_status r = ok (machineArmed r) := by
  obtain ⟨tick, he, hv⟩ := widen_product r.controller.current_rate_bps r.pacer.pacing_interval_ns
  simp only [armed_status, machineArmed, ge_iff_le, UScalar.le_equiv,
    window_bound_all, lift, bind_ok, he, Bool.or_eq_true, decide_eq_true_eq]
  by_cases done : r.pacer.total_bytes.val ≤ r.next_psn.val
  · simp [done]
  · have hp : r.next_psn.val < r.pacer.total_bytes.val := Nat.lt_of_not_ge done
    simp only [done, ite_false, false_or, checked_cover r tick hv hp, bind_ok]
    cases machineBound r <;> cases covered r <;> rfl

/-- Window disagreement matters only when the next packet could be sent. -/
def armedDomain (r : RoceGenerator) : Prop :=
  r.next_psn.val < r.pacer.total_bytes.val → covered r = true → boundDomain r

theorem armed_agrees_iff (g : FlowGeneratorState) (r : RoceGenerator) :
    status (machineArmed r) =
      armedStatus (senderConfig r) r.controller.current_rate_bps.val (senderState g r) ↔
    armedDomain r := by
  change status (machineArmed r) =
      (if r.next_psn.val ≥ r.pacer.total_bytes.val ||
          windowBound (senderConfig r) r.controller.current_rate_bps.val (senderState g r) then
        Status.blocked else if covered r then Status.scheduled else Status.blocked) ↔ _
  simp only [machineArmed, armedDomain, ← bound_agrees_iff g r]
  by_cases hp : r.next_psn.val < r.pacer.total_bytes.val
  · simp only [ge_iff_le, Nat.not_le_of_lt hp, decide_false, Bool.false_or, hp, true_implies]
    cases covered r <;> cases machineBound r <;>
      cases windowBound (senderConfig r) r.controller.current_rate_bps.val (senderState g r) <;>
      decide
  · simp [ge_iff_le, Nat.le_of_not_gt hp, hp, status]

theorem armed_status_refines (g : FlowGeneratorState) (r : RoceGenerator)
    (h : armedDomain r) :
    ∃ k, armed_status r = ok k ∧
      status k = armedStatus (senderConfig r) r.controller.current_rate_bps.val (senderState g r) := by
  exact ⟨_, armed_status_all r, (armed_agrees_iff g r).mpr h⟩

theorem armedDomain_valid (r : RoceGenerator) (h : validSenderConfig (senderConfig r)) :
    armedDomain r := by
  intro hp _
  apply boundDomain_pending r _ hp
  intro hv
  simp only [validSenderConfig, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have w := h.1.2
  simp [senderConfig, hv] at w
  exact w.2

def settleDomain (r : RoceGenerator) : Prop :=
  r.snd_una.val < r.pacer.total_bytes.val → r.pacer_armed = true → armedDomain r

theorem pacerFor_armed (armed : Bool) (k : Status) :
    pacerFor armed k = .armed ↔ armed = true := by
  cases armed <;> cases k <;> decide

theorem settled_status_refines (g : FlowGeneratorState) (r : RoceGenerator)
    (parked : GeneratorStatus) (h : settleDomain r) :
    ∃ k, settled_status r parked = ok k ∧
      status k =
        (settle (senderConfig r) r.controller.current_rate_bps.val (senderState g r)
          (status parked)).status := by
  simp only [settled_status, settle, ge_iff_le, UScalar.le_equiv,
    show (senderState g r).sndUna = r.snd_una.val by rfl,
    show (senderConfig r).totalBytes = r.pacer.total_bytes.val by rfl,
    show (senderState g r).pacer = pacerFor r.pacer_armed (status g.next_emission.status) by rfl,
    pacerFor_armed]
  by_cases done : r.pacer.total_bytes.val ≤ r.snd_una.val
  · simp [done, status]
  · by_cases armed : r.pacer_armed = true
    · simp only [done, armed, ite_false, ite_true]
      exact armed_status_refines g r (h (Nat.lt_of_not_ge done) armed)
    · simp [done, armed]

def updateStatus (g : FlowGeneratorState) (k : GeneratorStatus) : FlowGeneratorState :=
  {g with next_emission := {g.next_emission with status := k}}

/-- Keeping the old status when unarmed matches the actual before/after views,
    including clearing a stopped tick when the last byte is acknowledged. -/
theorem settle_refines (g : FlowGeneratorState) (r : RoceGenerator) (h : settleDomain r) :
    ∃ k before after, settled_status r g.next_emission.status = ok k ∧
      RoceSenderView.of g r = ok before ∧ RoceSenderView.of (updateStatus g k) r = ok after ∧
      senderView after = settle (senderConfig r) r.controller.current_rate_bps.val
        (senderView before) (status g.next_emission.status) := by
  obtain ⟨k, hk, hv⟩ := settled_status_refines g r g.next_emission.status h
  obtain ⟨before, hb, vb⟩ := sender_view_refines g r
  obtain ⟨after, ha, va⟩ := sender_view_refines (updateStatus g k) r
  refine ⟨k, before, after, hk, hb, ha, ?_⟩
  rw [vb, va]
  simp only [settle, senderState, updateStatus, pacerFor_armed] at hv ⊢
  cases ha : r.pacer_armed
  · by_cases done : r.snd_una.val ≥ (senderConfig r).totalBytes
    · simp [done] at hv
      simp [pacerFor, done, hv]
      rfl
    · simp [ha, done] at hv
      simp [pacerFor, done, hv]
      rfl
  · simp [ha, pacerFor] at hv
    simp [pacerFor, hv]
    rfl

end RoceProof
