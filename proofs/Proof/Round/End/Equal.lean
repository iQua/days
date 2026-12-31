import Proof.Dispatch.Started

/-! # The equality of two packets

The derived `==` of `PacketDescriptor` compares all fields. `gather` and `distinct` use it to find two different packets with one id. -/

namespace EndCode

open Aeneas Aeneas.Std Result RustTime

private theorem same_reason {a b : image.RoceNackReason} (run : image.RoceNackReason.Insts.CoreCmpPartialEqRoceNackReason.eq a b = ok true) : a = b := by
  cases a <;> cases b <;> simp_all [image.RoceNackReason.Insts.CoreCmpPartialEqRoceNackReason.eq, image.RoceNackReason.read_discriminant]

set_option maxHeartbeats 500000 in
theorem same_kind {a b : image.PacketKind} (run : image.PacketKind.Insts.CoreCmpPartialEqPacketKind.eq a b = ok true) : a = b := by
  cases a <;> cases b <;> simp only [image.PacketKind.Insts.CoreCmpPartialEqPacketKind.eq, ok.injEq, Bool.false_eq_true] at run ⊢
  all_goals
    rename_i a b
    cases a; cases b
    simp only [image.TcpDataHeader.Insts.CoreCmpPartialEqTcpDataHeader.eq, image.TcpAckHeader.Insts.CoreCmpPartialEqTcpAckHeader.eq, image.PfcHeader.Insts.CoreCmpPartialEqPfcHeader.eq,
      image.RoceDataHeader.Insts.CoreCmpPartialEqRoceDataHeader.eq,
      image.RoceAckHeader.Insts.CoreCmpPartialEqRoceAckHeader.eq, image.CreditReturnHeader.Insts.CoreCmpPartialEqCreditReturnHeader.eq,
      roce_selective.RoceSelectiveAckHeader.Insts.CoreCmpPartialEqRoceSelectiveAckHeader.eq, image.SwiftDataHeader.Insts.CoreCmpPartialEqSwiftDataHeader.eq,
      image.SwiftAckHeader.Insts.CoreCmpPartialEqSwiftAckHeader.eq, hpcc.HpccDataHeader.Insts.CoreCmpPartialEqHpccDataHeader.eq,
      image.RoceSelectiveNackHeader.Insts.CoreCmpPartialEqRoceSelectiveNackHeader.eq, image.RoceTrimmedHeader.Insts.CoreCmpPartialEqRoceTrimmedHeader.eq,
      nscc.RoceNsccAckHeader.Insts.CoreCmpPartialEqRoceNsccAckHeader.eq, image.TcpSackAckHeader.Insts.CoreCmpPartialEqTcpSackAckHeader.eq,
      falcon.FalconDataHeader.Insts.CoreCmpPartialEqFalconDataHeader.eq,
      event.LinkId.Insts.CoreCmpPartialEqLinkId.eq, event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq] at run
    repeat' split at run
    all_goals first
      | (simp_all; done)
      | (have := same_reason run; simp_all)

theorem same_packet {a b : image.PacketDescriptor} (run : image.PacketDescriptor.Insts.CoreCmpPartialEqPacketDescriptor.eq a b = ok true) : a = b := by
  cases a; cases b
  unfold image.PacketDescriptor.Insts.CoreCmpPartialEqPacketDescriptor.eq at run
  simp only [event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, event.FlowId.Insts.CoreCmpPartialEqFlowId.eq, bind_ok] at run
  split at run
  swap
  · simp at run
  split at run
  swap
  · simp at run
  split at run
  swap
  · simp at run
  split at run
  swap
  · simp at run
  have := same_kind run
  simp_all

/-- `!=` is false only for equal packets. -/
theorem not_differ {a b : image.PacketDescriptor}
    (run : core.cmp.PartialEq.ne.trait_default image.PacketDescriptor.Insts.CoreCmpPartialEqPacketDescriptor a b = ok false) : a = b := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default] at run
  obtain ⟨c, eq, run⟩ := DispatchProof.Start.bound run
  cases c with
  | true => exact same_packet eq
  | false => simp at run

end EndCode
