import Proof.Roce.Status

namespace RoceProof

open PfcControl.Grid (senderConfig status pacer senderState sender_view_refines)

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce LeanGuard.Days.Roce

def machineSettled (r : RoceGenerator) (parked : GeneratorStatus) : GeneratorStatus :=
  if r.pacer.total_bytes.val ≤ r.snd_una.val then .Finished
  else if r.pacer_armed then machineArmed r else parked

theorem settled_status_all (r : RoceGenerator) (parked : GeneratorStatus) :
    settled_status r parked = ok (machineSettled r parked) := by
  simp only [settled_status, machineSettled, ge_iff_le, UScalar.le_equiv, armed_status_all]
  split_ifs <;> rfl

def mirror (g : FlowGeneratorState) (k : GeneratorStatus) (n : U64) : FlowGeneratorState :=
  { updateStatus g k with feedback :=
    {g.feedback with outstanding_bytes := n, unacknowledged_bytes := n} }

/-- The actual host helper updates just the status and the two outstanding-byte mirrors. -/
theorem settle_sender_all (g : FlowGeneratorState) (r : RoceGenerator)
    (parked : GeneratorStatus) (ho : r.snd_una.val ≤ g.bytes_emitted.val) :
    ∃ n, scalar.settle_roce_sender g r parked = ok (mirror g (machineSettled r parked) n) ∧
      n.val = g.bytes_emitted.val - r.snd_una.val := by
  obtain ⟨n, he, ve, _⟩ := success (U64.sub_spec (x := g.bytes_emitted) (y := r.snd_una) ho)
  refine ⟨n, ?_, ve⟩
  simp only [scalar.settle_roce_sender, settled_status_all, he, bind_ok, mirror, updateStatus]

theorem settle_sender_underflow (g : FlowGeneratorState) (r : RoceGenerator)
    (parked : GeneratorStatus) (ho : g.bytes_emitted.val < r.snd_una.val) :
    scalar.settle_roce_sender g r parked = fail .integerOverflow := by
  have hs : g.bytes_emitted - r.snd_una = fail .integerOverflow := by
    change UScalar.sub _ _ = _
    simp only [UScalar.sub, ho, ite_true]
  simp only [scalar.settle_roce_sender, settled_status_all, hs, bind_ok, bind_fail]

theorem settle_sender_refines (g : FlowGeneratorState) (r : RoceGenerator)
    (h : settleDomain r) (ho : r.snd_una.val ≤ g.bytes_emitted.val) :
    ∃ t, scalar.settle_roce_sender g r g.next_emission.status = ok t ∧
      senderState t r = settle (senderConfig r) r.controller.current_rate_bps.val
        (senderState g r) (status g.next_emission.status) ∧
      t.feedback.outstanding_bytes.val = g.bytes_emitted.val - r.snd_una.val ∧
      t.feedback.unacknowledged_bytes.val = g.bytes_emitted.val - r.snd_una.val := by
  obtain ⟨n, hn, vn⟩ := settle_sender_all g r g.next_emission.status ho
  refine ⟨_, hn, ?_, vn, vn⟩
  obtain ⟨k, before, after, hk, hb, ha, spec⟩ := settle_refines g r h
  obtain ⟨v, hv, vb⟩ := sender_view_refines g r
  obtain ⟨w, hw, va⟩ := sender_view_refines (updateStatus g k) r
  rw [hb] at hv
  rw [ha] at hw
  rw [settled_status_all] at hk
  simp at hv hw hk
  subst v w k
  rw [vb, va] at spec
  exact spec

end RoceProof
