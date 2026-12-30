import Proof.Selective.Admit
import Proof.Dispatch.Counters
import Proof.Dispatch.Sizes

/-! # What the validator says about the size of a RoCE data packet

A port that cuts a packet keeps only its place in the flow, and the receiver takes the size of the original from this place. `placed` gives the size of
each data packet of the image, and `cut` that of each cut packet. `narrow` gives the MTU of the sender. -/

namespace DispatchProof.Accept.AttemptRows

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Completion

/-- **The MTU of a RoCE sender** is positive and has 32 bits, and its flow is not empty. -/
theorem narrow {r : image.RoceGenerator} (run : validate.qp.pacing r = ok (.Ok ())) :
    0 < r.pacer.mtu_bytes.val ∧ r.pacer.mtu_bytes.val < 2 ^ 32 ∧ 0 < r.pacer.total_bytes.val := by
  unfold validate.qp.pacing at run
  split at run
  · simp at run
  · rename_i some'
    split at run
    · simp at run
    · rename_i bytes
      simp only [lift, bind_ok] at run
      split at run
      · simp at run
      · rename_i small
        refine ⟨Nat.pos_of_ne_zero fun z => some' (UScalar.eq_of_val_eq z), ?_, Nat.pos_of_ne_zero fun z => bytes (UScalar.eq_of_val_eq z)⟩
        have : (core.convert.num.FromU64U32.from core.num.U32.MAX).val = 2 ^ 32 - 1 := by decide +kernel
        simp only [gt_iff_lt, UScalar.lt_equiv, this] at small
        omega

/-- **A selective sender has such an MTU, and has sent at most all bytes of its flow.** -/
theorem recorded {g : image.FlowGeneratorState} {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState}
    (run : validate.selective.state g r s = ok (.Ok ())) :
    (0 < r.pacer.mtu_bytes.val ∧ r.pacer.mtu_bytes.val < 2 ^ 32 ∧ 0 < r.pacer.total_bytes.val) ∧ g.bytes_emitted.val ≤ r.pacer.total_bytes.val := by
  unfold validate.selective.state at run
  obtain ⟨o, paced, run⟩ := bound run
  cases o with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  have small := narrow paced
  refine ⟨small, ?_⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨_, run⟩ := DispatchProof.Start.passed run
  obtain ⟨_, run⟩ := DispatchProof.Start.passed run
  obtain ⟨_, run⟩ := DispatchProof.Start.passed run
  obtain ⟨_, run⟩ := DispatchProof.Start.passed run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, run⟩ := DispatchProof.Start.passed run
  obtain ⟨_, run⟩ := DispatchProof.Start.passed run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, run⟩ := DispatchProof.Start.passed run
  obtain ⟨_, run⟩ := DispatchProof.Start.passed run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, run⟩ := DispatchProof.Start.passed run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨high, frontier, run⟩ := bound run
  obtain ⟨_, run⟩ := DispatchProof.Start.passed run
  obtain ⟨_, run⟩ := DispatchProof.Start.passed run
  obtain ⟨sent, _⟩ := DispatchProof.Start.passed run
  obtain ⟨f, again, value⟩ := SelectiveProof.frontier_bytes_refines r.pacer.mtu_bytes r.pacer.total_bytes s.high_ord small.1
  cases same (frontier.symm.trans again)
  rw [show g.bytes_emitted.val = high.val by simpa using sent, value]
  exact Nat.min_le_right _ _

/-- **A Go-back-N sender has such an MTU.** -/
theorem stated {g : image.FlowGeneratorState} {r : image.RoceGenerator} (run : validate.qp.state g r = ok (.Ok ())) :
    0 < r.pacer.mtu_bytes.val ∧ r.pacer.mtu_bytes.val < 2 ^ 32 ∧ 0 < r.pacer.total_bytes.val := by
  unfold validate.qp.state at run
  obtain ⟨o, paced, _⟩ := bound run
  cases o with
  | Err e => simp [paced, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u => exact narrow paced

/-- A packet that starts at byte `psn` is one attempt of the sender: one MTU, or the rest of the flow. -/
def Whole (r : image.RoceGenerator) (psn size : ℕ) : Prop :=
  psn < r.pacer.total_bytes.val ∧ size = min r.pacer.mtu_bytes.val (r.pacer.total_bytes.val - psn)

/-- **A data packet of a selective pair is one attempt.** -/
theorem placed {q : image.PacketDescriptor} {g : image.FlowGeneratorState} {r : image.RoceGenerator} {s peer trim first ack} {h : image.RoceDataHeader}
    (kind : g.kind = .Roce r) (data : q.kind = .RoceData h) (positive : 0 < r.pacer.mtu_bytes.val)
    (run : validate.selective.packet q g s peer trim first ack = ok (.Ok ())) : Whole r h.psn.val q.size_bytes.val := by
  have valid := (SelectiveProof.validate_selective_packet_admits_data trim first ack kind data positive run).1
  simp only [LeanGuard.Days.RoceSelective.validDataPacket, LeanGuard.Days.RoceSelective.sizeOfOrd, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨_, inside⟩, multiple⟩, size⟩ := valid
  have size := of_decide_eq_true size
  rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero multiple)] at size
  exact ⟨inside, size⟩

/-- **So is one of a Go-back-N pair**, if it carries a byte of the flow. -/
theorem placed_go_back_n {T : Type} {f : core.ops.function.FnOnce T Unit (Option (U64 × U64))} {q : image.PacketDescriptor} {g : image.FlowGeneratorState}
    {arg : T} {r : image.RoceGenerator} {h : image.RoceDataHeader} (kind : g.kind = .Roce r) (data : q.kind = .RoceData h)
    (run : validate.qp.packet f q g arg = ok (.Ok ())) : h.psn.val < g.bytes_emitted.val ∧
      q.size_bytes.val = min r.pacer.mtu_bytes.val (r.pacer.total_bytes.val - h.psn.val) := by
  unfold validate.qp.packet at run
  rw [kind, data] at run
  simp only at run
  obtain ⟨b, _, run⟩ := bound run
  cases b with
  | false => simp at run
  | true =>
    simp only [↓reduceIte] at run
    split at run
    · simp at run
    · rename_i sent
      obtain ⟨n, bytes, run⟩ := bound run
      split at run
      · simp at run
      · rename_i same'
        have size := DispatchProof.Sizes.packet_size bytes
        refine ⟨by simpa [UScalar.le_equiv] using sent, ?_⟩
        rw [show q.size_bytes.val = n.val by simpa using same', size]

/-- **A cut packet names an attempt of the sender, and has the trim size or the rest of the flow.** -/
theorem cut {q : image.PacketDescriptor} {g : image.FlowGeneratorState} {r : image.RoceGenerator} {s peer trim first ack} {h : image.RoceTrimmedHeader}
    (kind : g.kind = .Roce r) (header : q.kind = .RoceTrimmed h) (positive : 0 < r.pacer.mtu_bytes.val)
    (run : validate.selective.packet q g s peer trim first ack = ok (.Ok ())) :
    ∃ c, trim = some c ∧ h.psn.val < r.pacer.total_bytes.val ∧ h.psn.val % r.pacer.mtu_bytes.val = 0 ∧ q.size_bytes.val ≤ c.size_bytes.val ∧
      q.size_bytes.val = min c.size_bytes.val (r.pacer.total_bytes.val - h.psn.val) := by
  obtain ⟨c, is, inside, multiple, _, size⟩ := SelectiveProof.validate_selective_packet_admits_header kind header positive run
  exact ⟨c, is, inside, multiple, size ▸ Nat.min_le_left _ _, size⟩

end DispatchProof.Accept.AttemptRows
