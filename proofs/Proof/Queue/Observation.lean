import Proof.Time.Funs

/-! Reconcile copies of one packet, including a cut header received before
the upstream observation of the original data. -/

namespace QueueRecord

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image

open scoped Classical in
private theorem reason_eq (a b : RoceNackReason) :
    RoceNackReason.Insts.CoreCmpPartialEqRoceNackReason.eq a b =
      ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [RoceNackReason.Insts.CoreCmpPartialEqRoceNackReason.eq,
    RoceNackReason.read_discriminant]

open scoped Classical in
set_option maxHeartbeats 1600000 in
theorem kind_eq (a b : PacketKind) :
    PacketKind.Insts.CoreCmpPartialEqPacketKind.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp only [PacketKind.Insts.CoreCmpPartialEqPacketKind.eq,
    reduceCtorEq, decide_false, decide_true]
  all_goals
    rename_i a b
    cases a
    cases b
    simp only [TcpDataHeader.Insts.CoreCmpPartialEqTcpDataHeader.eq,
      TcpAckHeader.Insts.CoreCmpPartialEqTcpAckHeader.eq, PfcHeader.Insts.CoreCmpPartialEqPfcHeader.eq,
      RoceDataHeader.Insts.CoreCmpPartialEqRoceDataHeader.eq,
      RoceAckHeader.Insts.CoreCmpPartialEqRoceAckHeader.eq,
      CreditReturnHeader.Insts.CoreCmpPartialEqCreditReturnHeader.eq,
      roce_selective.RoceSelectiveAckHeader.Insts.CoreCmpPartialEqRoceSelectiveAckHeader.eq,
      SwiftDataHeader.Insts.CoreCmpPartialEqSwiftDataHeader.eq,
      SwiftAckHeader.Insts.CoreCmpPartialEqSwiftAckHeader.eq,
      hpcc.HpccDataHeader.Insts.CoreCmpPartialEqHpccDataHeader.eq,
      RoceSelectiveNackHeader.Insts.CoreCmpPartialEqRoceSelectiveNackHeader.eq,
      RoceTrimmedHeader.Insts.CoreCmpPartialEqRoceTrimmedHeader.eq,
      RoceNsccAckHeader.Insts.CoreCmpPartialEqRoceNsccAckHeader.eq,
      TcpSackAckHeader.Insts.CoreCmpPartialEqTcpSackAckHeader.eq,
      reason_eq, LinkId.Insts.CoreCmpPartialEqLinkId.eq]
    repeat' split
    all_goals simp_all

def cutHeader (d : RoceDataHeader) (last : Bool) : RoceTrimmedHeader :=
  { psn := d.psn, sent_time_ns := d.sent_time_ns, retransmission := d.retransmission, last_hop := last }

/-- The copies agree up to CE and the single legal change of representation.
The size need not change when the original packet fits in a header. -/
inductive Copies : PacketDescriptor → PacketDescriptor → Prop where
  | same (p : PacketDescriptor) (ce : Bool) : Copies p { p with ecn_marked := ce }
  | later (id : PayloadId) (flow : FlowId) (size cut : U64) (a b last : Bool)
      (d : RoceDataHeader) (short : cut ≤ size) :
      Copies { id, flow, size_bytes := size, ecn_marked := a, kind := .RoceData d }
        { id, flow, size_bytes := cut, ecn_marked := b, kind := .RoceTrimmed (cutHeader d last) }
  | earlier (id : PayloadId) (flow : FlowId) (size cut : U64) (a b last : Bool)
      (d : RoceDataHeader) (short : cut ≤ size) :
      Copies { id, flow, size_bytes := cut, ecn_marked := a, kind := .RoceTrimmed (cutHeader d last) }
        { id, flow, size_bytes := size, ecn_marked := b, kind := .RoceData d }

def original (o p : PacketDescriptor) : PacketDescriptor :=
  match o.kind, p.kind with
  | .RoceTrimmed _, .RoceData _ => { p with ecn_marked := o.ecn_marked }
  | _, _ => o

def join (o p : PacketDescriptor) : PacketDescriptor :=
  { original o p with ecn_marked := o.ecn_marked || p.ecn_marked }

private theorem same_original (p : PacketDescriptor) (ce : Bool) :
    original p { p with ecn_marked := ce } = p := by
  unfold original
  cases p.kind <;> rfl

theorem merge_observed {o p : PacketDescriptor} (copies : Copies o p) :
    result.merge_observed o p = ok (.Ok (), join o p) := by
  cases copies with
  | same o ce =>
    simp [result.merge_observed, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      PacketDescriptor.Insts.CoreCmpPartialEqPacketDescriptor.eq,
      PayloadId.Insts.CoreCmpPartialEqPayloadId.eq,
      FlowId.Insts.CoreCmpPartialEqFlowId.eq, kind_eq,
      join, same_original]
    cases o.ecn_marked <;> simp
  | later id flow size cut a b last d short | earlier id flow size cut a b last d short =>
    have small : ¬ cut > size := not_lt.mpr short
    cases a <;>
      simp [result.merge_observed, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        PacketDescriptor.Insts.CoreCmpPartialEqPacketDescriptor.eq,
        PayloadId.Insts.CoreCmpPartialEqPayloadId.eq,
        FlowId.Insts.CoreCmpPartialEqFlowId.eq,
        RoceTrimmedHeader.Insts.CoreCmpPartialEqRoceTrimmedHeader.eq,
        PacketKind.Insts.CoreCmpPartialEqPacketKind.eq, trim.trimmed_header, cutHeader, small,
        join, original]

/-- Both observation orders yield the same descriptor and mark. -/
theorem merge_both {o p : PacketDescriptor} (copies : Copies o p) :
    result.merge_observed p o = ok (.Ok (), join o p) := by
  have symm : Copies p o := by
    cases copies with
    | same o ce => exact Copies.same { o with ecn_marked := ce } o.ecn_marked
    | later _ _ _ _ _ _ _ _ short => exact .earlier _ _ _ _ _ _ _ _ short
    | earlier _ _ _ _ _ _ _ _ short => exact .later _ _ _ _ _ _ _ _ short
  rw [merge_observed symm]
  cases copies with
  | same o ce => cases h : o.kind <;> simp [join, original, h, Bool.or_comm]
  | later | earlier => simp [join, original, Bool.or_comm]

private theorem unequal_header (d : RoceDataHeader) (h : RoceTrimmedHeader)
    (diff : cutHeader d h.last_hop ≠ h) :
    RoceTrimmedHeader.Insts.CoreCmpPartialEqRoceTrimmedHeader.eq (cutHeader d h.last_hop) h =
      ok false := by
  cases h
  simp only [RoceTrimmedHeader.Insts.CoreCmpPartialEqRoceTrimmedHeader.eq, cutHeader]
  repeat' split <;> simp_all [cutHeader]

set_option maxHeartbeats 800000 in
/-- Every other pair is rejected without overwriting the retained copy.
This includes a longer header and a mismatch of PSN, send time or attempt. -/
theorem merge_conflict {o p : PacketDescriptor} (conflict : ¬ Copies o p) :
    result.merge_observed o p = ok (.Err (.DuplicatePayload p.id), o) := by
  obtain ⟨id, flow, size, a, k⟩ := o
  obtain ⟨id', flow', cut, b, j⟩ := p
  by_cases ids : id = id'
  swap
  · simp [result.merge_observed, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, ids]
  subst id'
  by_cases flows : flow = flow'
  swap
  · simp [result.merge_observed, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, FlowId.Insts.CoreCmpPartialEqFlowId.eq, flows]
  subst flow'
  have unequal : PacketDescriptor.Insts.CoreCmpPartialEqPacketDescriptor.eq
      ⟨id, flow, size, a, k⟩ ⟨id, flow, cut, a, j⟩ = ok false := by
    by_cases s : size = cut
    · have diff : k ≠ j := by
        rintro rfl
        subst cut
        exact conflict (.same _ b)
      simp [PacketDescriptor.Insts.CoreCmpPartialEqPacketDescriptor.eq, s,
        PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, FlowId.Insts.CoreCmpPartialEqFlowId.eq,
        kind_eq, diff]
    · simp [PacketDescriptor.Insts.CoreCmpPartialEqPacketDescriptor.eq, s]
  have ce : (if a then ok true else ok b) = ok (a || b) := by cases a <;> rfl
  simp [result.merge_observed, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, FlowId.Insts.CoreCmpPartialEqFlowId.eq, ce, unequal]
  cases k <;> try rfl
  all_goals cases j <;> try rfl
  · rename_i d h
    by_cases long : cut > size
    · simp [show size.val < cut.val from long]
    have diff : cutHeader d h.last_hop ≠ h := by
      intro eq
      apply conflict
      conv => rhs; arg 5; arg 1; rw [← eq]
      exact Copies.later _ _ _ _ _ _ _ _ (not_lt.mp long)
    simp [show trim.trimmed_header d h.last_hop = ok (cutHeader d h.last_hop) from rfl,
      unequal_header d h diff]
  · rename_i h d
    by_cases long : size > cut
    · simp [show cut.val < size.val from long]
    have diff : cutHeader d h.last_hop ≠ h := by
      intro eq
      apply conflict
      conv => lhs; arg 5; arg 1; rw [← eq]
      exact Copies.earlier _ _ _ _ _ _ _ _ (not_lt.mp long)
    simp [show trim.trimmed_header d h.last_hop = ok (cutHeader d h.last_hop) from rfl,
      unequal_header d h diff]

end QueueRecord
