import Proof.Nscc.Words
import Proof.Time.Funs

/-! Reconcile copies of one packet, including a cut header received before
the upstream observation of the original data, and of an ACK of NSCC that
gets its last time when it leaves its host. -/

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
      nscc.RoceNsccAckHeader.Insts.CoreCmpPartialEqRoceNsccAckHeader.eq,
      TcpSackAckHeader.Insts.CoreCmpPartialEqTcpSackAckHeader.eq,
      falcon.FalconDataHeader.Insts.CoreCmpPartialEqFalconDataHeader.eq,
      reason_eq, LinkId.Insts.CoreCmpPartialEqLinkId.eq]
    repeat' split
    all_goals simp_all

def cutHeader (d : RoceDataHeader) (last : Bool) : RoceTrimmedHeader :=
  { psn := d.psn, sent_time_ns := d.sent_time_ns, retransmission := d.retransmission, last_hop := last }

/-- Has this ACK left its host? Bit 41 of the stamp. -/
def left (h : nscc.RoceNsccAckHeader) : Bool := decide (h.stamp.val / 2199023255552 % 2 = 1)

theorem departed_refines (h : nscc.RoceNsccAckHeader) : nscc.RoceNsccAckHeader.departed h = ok (left h) := by
  have one : (1#u64).val = 1 := by simp
  have two : (2#u64).val = 2 := by simp
  obtain ⟨f, e, v⟩ : ∃ f, nscc.STAMP_DEPARTED = ok f ∧ f.val = 2199023255552 := by
    simp only [nscc.STAMP_DEPARTED]; exact ⟨_, rfl, by decide⟩
  obtain ⟨q, e1, v1⟩ := NsccProof.div64 h.stamp (y := f) (by omega)
  obtain ⟨r, e2, v2⟩ := NsccProof.rem64 q (y := 2#u64) (by omega)
  unfold nscc.RoceNsccAckHeader.departed left
  simp only [e, e1, e2, bind_ok, UScalar.eq_equiv, one, v2, two, v1, v]

/-- `b` is the ACK `a` after it has left its host: only the time and the bit of the departure are new. -/
structure Departs (a b : nscc.RoceNsccAckHeader) : Prop where
  bitmap : a.sack_bitmap = b.sack_bitmap
  expected : a.expected_ord = b.expected_ord
  units : a.rcvd_units = b.rcvd_units
  above : a.stamp.val / 4398046511104 = b.stamp.val / 4398046511104
  before : left a = false
  after : left b = true

/-- The copies agree up to CE and the two legal changes of representation: a cut, and the departure of an ACK of NSCC.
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
  | departs (id : PayloadId) (flow : FlowId) (size : U64) (a b : Bool)
      (h k : nscc.RoceNsccAckHeader) (then_ : Departs h k) :
      Copies { id, flow, size_bytes := size, ecn_marked := a, kind := .RoceNsccAck h }
        { id, flow, size_bytes := size, ecn_marked := b, kind := .RoceNsccAck k }
  | waits (id : PayloadId) (flow : FlowId) (size : U64) (a b : Bool)
      (h k : nscc.RoceNsccAckHeader) (then_ : Departs h k) :
      Copies { id, flow, size_bytes := size, ecn_marked := a, kind := .RoceNsccAck k }
        { id, flow, size_bytes := size, ecn_marked := b, kind := .RoceNsccAck h }

/-- The copy that is kept: the whole packet, and the ACK with its last time. -/
def original (o p : PacketDescriptor) : PacketDescriptor :=
  match o.kind, p.kind with
  | .RoceTrimmed _, .RoceData _ => { p with ecn_marked := o.ecn_marked }
  | .RoceNsccAck h, .RoceNsccAck k => if left k = true ∧ left h = false then { p with ecn_marked := o.ecn_marked } else o
  | _, _ => o

def join (o p : PacketDescriptor) : PacketDescriptor :=
  { original o p with ecn_marked := o.ecn_marked || p.ecn_marked }

private theorem same_original (p : PacketDescriptor) (ce : Bool) :
    original p { p with ecn_marked := ce } = p := by
  unfold original
  cases p.kind <;> simp

private theorem above (x : U64) : ∃ y, x >>> 42#i32 = ok y ∧ y.val = x.val / 4398046511104 := by
  obtain ⟨y, run, value⟩ := Protocols.success (U64.ShiftRight_IScalar_spec x 42#i32 (by simp) (by simp))
  exact ⟨y, run, by rw [value.1, Nat.shiftRight_eq_div_pow]; simp⟩

private theorem unequal {a b : PacketDescriptor} (diff : a.kind ≠ b.kind) :
    PacketDescriptor.Insts.CoreCmpPartialEqPacketDescriptor.eq a b = ok false := by
  simp only [PacketDescriptor.Insts.CoreCmpPartialEqPacketDescriptor.eq, PayloadId.Insts.CoreCmpPartialEqPayloadId.eq,
    FlowId.Insts.CoreCmpPartialEqFlowId.eq, kind_eq, diff, bind_ok, decide_false]
  repeat' split
  all_goals rfl

open scoped Classical in
/-- Two ACKs of NSCC with one id that are not equal. -/
private theorem merge_acks (id : PayloadId) (flow : FlowId) (size cut : U64) (a b : Bool) (h k : nscc.RoceNsccAckHeader)
    (diff : size = cut → h ≠ k) :
    result.merge_observed ⟨id, flow, size, a, .RoceNsccAck h⟩ ⟨id, flow, cut, b, .RoceNsccAck k⟩ =
      if size = cut ∧ (Departs h k ∨ Departs k h) then
        ok (.Ok (), ⟨id, flow, size, a || b, .RoceNsccAck (if left k = true then k else h)⟩)
      else ok (.Err (.DuplicatePayload id), ⟨id, flow, size, a, .RoceNsccAck h⟩) := by
  have ne : PacketDescriptor.Insts.CoreCmpPartialEqPacketDescriptor.eq
      ⟨id, flow, size, a, .RoceNsccAck h⟩ ⟨id, flow, cut, a, .RoceNsccAck k⟩ = ok false := by
    by_cases s : size = cut
    · exact unequal (by simp only [ne_eq, PacketKind.RoceNsccAck.injEq]; exact diff s)
    · simp [PacketDescriptor.Insts.CoreCmpPartialEqPacketDescriptor.eq, s]
  have ce : (if a then ok true else ok b) = ok (a || b) := by cases a <;> rfl
  obtain ⟨x, run, value⟩ := above h.stamp
  obtain ⟨y, run', value'⟩ := above k.stamp
  simp only [result.merge_observed, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, FlowId.Insts.CoreCmpPartialEqFlowId.eq, ce, ne, result.nscc_acks,
    departed_refines, uncurry_apply_pair, run, run', bind_ok, decide_true, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
  by_cases s : size = cut
  swap
  · simp [s]
  subst cut
  have split : Departs h k ∨ Departs k h ↔ left h ≠ left k ∧ h.sack_bitmap = k.sack_bitmap ∧ h.expected_ord = k.expected_ord ∧
      h.rcvd_units = k.rcvd_units ∧ x = y := by
    constructor
    · rintro (d | d)
      · exact ⟨by rw [d.before, d.after]; decide, d.bitmap, d.expected, d.units, UScalar.eq_of_val_eq (by rw [value, value', d.above])⟩
      · exact ⟨by rw [d.before, d.after]; decide, d.bitmap.symm, d.expected.symm, d.units.symm,
          UScalar.eq_of_val_eq (by rw [value, value', d.above])⟩
    · rintro ⟨l, e1, e2, e3, e4⟩
      have e4 := congrArg UScalar.val e4
      rw [value, value'] at e4
      cases lh : left h <;> cases lk : left k <;> simp only [lh, lk, ne_eq, not_true_eq_false] at l
      · exact .inl ⟨e1, e2, e3, e4, lh, lk⟩
      · exact .inr ⟨e1.symm, e2.symm, e3.symm, e4.symm, lk, lh⟩
  simp only [split, true_and]
  by_cases l : left h = left k
  · simp [l]
  by_cases e1 : h.sack_bitmap = k.sack_bitmap
  swap
  · simp [l, e1]
  by_cases e2 : h.expected_ord = k.expected_ord
  swap
  · simp [l, e1, e2]
  by_cases e3 : h.rcvd_units = k.rcvd_units
  swap
  · simp [l, e1, e2, e3]
  by_cases e4 : x = y
  swap
  · simp [l, e1, e2, e3, e4]
  cases lh : left h <;> cases lk : left k
  · exact absurd (lh.trans lk.symm) l
  · simp [e1, e2, e3, e4, lh, lk]
  · simp [e1, e2, e3, e4, lh, lk]
  · exact absurd (lh.trans lk.symm) l

private theorem Departs.differ {h k : nscc.RoceNsccAckHeader} (d : Departs h k) : h ≠ k := by
  rintro rfl
  exact absurd (d.before.symm.trans d.after) (by decide)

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
        result.nscc_acks, join, original]
  | departs id flow size a b h k d =>
    rw [merge_acks _ _ _ _ _ _ _ _ fun _ => d.differ, if_pos ⟨rfl, .inl d⟩]
    simp [join, original, d.before, d.after]
  | waits id flow size a b h k d =>
    rw [merge_acks _ _ _ _ _ _ _ _ fun _ => d.differ.symm, if_pos ⟨rfl, .inr d⟩]
    simp [join, original, d.before, d.after]

/-- Both observation orders yield the same descriptor and mark. -/
theorem merge_both {o p : PacketDescriptor} (copies : Copies o p) :
    result.merge_observed p o = ok (.Ok (), join o p) := by
  have symm : Copies p o := by
    cases copies with
    | same o ce => exact Copies.same { o with ecn_marked := ce } o.ecn_marked
    | later _ _ _ _ _ _ _ _ short => exact .earlier _ _ _ _ _ _ _ _ short
    | earlier _ _ _ _ _ _ _ _ short => exact .later _ _ _ _ _ _ _ _ short
    | departs _ _ _ _ _ _ _ d => exact .waits _ _ _ _ _ _ _ d
    | waits _ _ _ _ _ _ _ d => exact .departs _ _ _ _ _ _ _ d
  rw [merge_observed symm]
  cases copies with
  | same o ce => cases h : o.kind <;> simp [join, original, h, Bool.or_comm]
  | later | earlier => simp [join, original, Bool.or_comm]
  | departs _ _ _ _ _ _ _ d | waits _ _ _ _ _ _ _ d => simp [join, original, d.before, d.after, Bool.or_comm]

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
  by_cases acks : ∃ h k', k = .RoceNsccAck h ∧ j = .RoceNsccAck k'
  · obtain ⟨h, k', rfl, rfl⟩ := acks
    rw [merge_acks _ _ _ _ _ _ _ _ (by rintro rfl rfl; exact conflict (.same _ b)), if_neg]
    rintro ⟨rfl, d | d⟩
    · exact conflict (.departs _ _ _ _ _ _ _ d)
    · exact conflict (.waits _ _ _ _ _ _ _ d)
  have none_ : result.nscc_acks k j = ok none := by
    cases k <;> cases j <;> first | rfl | exact absurd ⟨_, _, rfl, rfl⟩ acks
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
    PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, FlowId.Insts.CoreCmpPartialEqFlowId.eq, ce, unequal, none_]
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
