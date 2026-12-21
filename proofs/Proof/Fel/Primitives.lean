import Proof.Fel.RadixBits
import Proof.Time.Batch

/-! # Live FEL arithmetic and comparisons from the Time extraction -/

namespace FelProof

open Aeneas Aeneas.Std Result RustTime EventProof

/-- Rust's max heap of Pending exposes the minimum full key. -/
theorem pending_order (a b : event.Event) :
    fel.Pending.Insts.CoreCmpOrd.cmp a b =
      ok (if key b.key < key a.key then .lt else if key b.key = key a.key then .eq else .gt) := by
  exact cmp_refines b.key a.key

theorem pending_partial (a b : event.Event) :
    fel.Pending.Insts.CoreCmpPartialOrdPending.partial_cmp a b =
      ok (some (compare (key b.key) (key a.key))) := by
  simp only [fel.Pending.Insts.CoreCmpPartialOrdPending.partial_cmp,
    fel.Pending.Insts.CoreCmpOrd.cmp, ord_refines, bind_ok]

theorem pending_equal (a b : event.Event) :
    fel.Pending.Insts.CoreCmpPartialEqPending.eq a b =
      ok (decide (key a.key = key b.key)) :=
  key_eq_refines a.key b.key

theorem threshold : fel.RADIX_PROMOTION_THRESHOLD.val = 512 := by
  simp [fel.RADIX_PROMOTION_THRESHOLD]

private theorem leading (t f : U64) (ht : f.val < t.val) :
    (core.num.U64.leading_zeros (t ^^^ f)).val = 63 - bucket f.val t.val := by
  have ne : (t ^^^ f).bv ≠ 0 := by
    intro hz
    have h : (t ^^^ f).val = 0 := by simp [UScalar.val, hz]
    rw [UScalar.val_xor] at h
    have : t.val = f.val := by
      calc
        t.val = (t.val ^^^ f.val) ^^^ f.val := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        _ = f.val := by rw [h, Nat.zero_xor]
    omega
  change (BitVec.ofNat 32 (BitVec.leadingZeros (t ^^^ f).bv)).toNat = _
  rw [BitVec.toNat_ofNat, BitVec.leadingZeros, ite_eq_right ne]
  change (64 - Nat.log 2 (t ^^^ f).val - 1) % 2^32 = _
  rw [UScalar.val_xor]
  unfold bucket
  omega

/-- The checked subtraction succeeds even at the extremes, the cast is
    lossless on both pointer widths, and the array index is in bounds. -/
theorem bucket_index (t f : U64) (ht : f.val < t.val) :
    ∃ b, fel.RadixFutureEvents.bucket_index t f = ok b ∧
      b.val = bucket f.val t.val ∧ b.val < 64 := by
  have ran := bucket_range ht (show t.val < 2^64 from t.bv.isLt)
  have lz := leading t f ht
  obtain ⟨i, sub, val, _⟩ := Protocols.success (U32.sub_spec (x := 63#u32)
    (y := core.num.U64.leading_zeros (t ^^^ f)) (by simp only [show (63#u32).val = 63 from rfl]; omega))
  have v : i.val = bucket f.val t.val := by rw [val, lz, show (63#u32).val = 63 from rfl]; omega
  have cast := UScalar.cast_val_mod_pow_of_inBounds_eq .Usize i (by scalar_tac)
  have check : massert (t > f) = ok () := (massert_ok _).mpr ((UScalar.lt_equiv ..).mpr ht)
  exact ⟨_, by simp only [fel.RadixFutureEvents.bucket_index, check, lift, bind_ok, sub],
    cast.trans v, (cast.trans v).symm ▸ ran⟩

/-- The extracted scalar range query and the extracted identity predicate
    are used together. The map range is inclusive at both ends. -/
def inRange (timer : scalar.SupersededTimer) (e : event.Event) : Result Bool := do
  let ends ← timer.key_bounds
  let left ← event.EventKey.Insts.CoreCmpOrd.cmp ends.1 e.key
  let right ← event.EventKey.Insts.CoreCmpOrd.cmp e.key ends.2
  if left = .gt ∨ right = .gt then ok false else timer.matches e

theorem timer_match (s : scalar.SupersededTimer) (e : event.Event) :
    s.matches e = ok (decide (kind e.kind = .retransmissionTimeout ∧
      e.target.val = s.target.val ∧ e.payload.val = s.payload.val)) := by
  have tag : event.EventKind.Insts.CoreCmpPartialEqEventKind.eq e.kind
      .RetransmissionTimeout = ok (decide (kind e.kind = .retransmissionTimeout)) := by
    cases e.kind <;> rfl
  simp only [scalar.SupersededTimer.matches, tag, bind_ok, decide_eq_true_eq,
    event.NodeId.Insts.CoreCmpPartialEqNodeId.eq,
    event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, UScalar.eq_equiv]
  split_ifs <;> simp_all

private theorem above (a b : event.EventKey) :
    ∃ o, event.EventKey.Insts.CoreCmpOrd.cmp a b = ok o ∧
      (o = .gt ↔ ¬key a ≤ key b) := by
  refine ⟨_, ord_refines a b, ?_⟩
  simpa only [ord_refines, ok.injEq] using le_refines a b

theorem timer_carrier (s : scalar.SupersededTimer) (e : event.Event)
    (mark : Bool) (timer : DaysExecutor.ArmedTimer)
    (payload : timer.token.payload = s.payload.val) (deadline : timer.deadlineNs = s.deadline_ns.val) :
    inRange s e = ok (decide (timer.carries s.target.val (wire e mark))) := by
  let lo : event.EventKey := ⟨s.deadline_ns, 1#u16, s.target, 0#u64⟩
  let hi : event.EventKey := ⟨s.deadline_ns, 1#u16, s.target, core.num.U64.MAX⟩
  have bounds : s.key_bounds = ok (lo, hi) := by
    simp only [scalar.SupersededTimer.key_bounds, event.event_phase, bind_ok, lo, hi]
  obtain ⟨l, lr, lgt⟩ := above lo e.key
  obtain ⟨r, rr, rgt⟩ := above e.key hi
  have le (a b : DaysExecutor.EventKey) : a ≤ b ↔ a.lexLE b := Iff.rfl
  have same : (key lo ≤ key e.key ∧ key e.key ≤ key hi) ↔
      e.key.time_ns.val = s.deadline_ns.val ∧ e.key.phase.val = 1 ∧
        e.key.origin_node.val = s.target.val := by
    simp only [le, DaysExecutor.EventKey.lexLE, key, lo, hi, show (1#u16).val = 1 from rfl,
      show (0#u64).val = 0 from rfl, show core.num.U64.MAX.val = 2 ^ 64 - 1 from rfl]
    have : e.key.origin_seq.val < 2^64 := e.key.origin_seq.bv.isLt
    omega
  simp only [inRange, bounds, bind_ok, lr, rr, lgt, rgt, timer_match]
  by_cases inside : key lo ≤ key e.key ∧ key e.key ≤ key hi
  · obtain ⟨time, phase, origin⟩ := same.mp inside
    rw [ite_eq_right (not_or_intro (not_not.mpr inside.1) (not_not.mpr inside.2))]
    apply congrArg ok
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨tag, target, packet⟩
      exact ⟨target, origin, tag, phase, packet.trans payload.symm, time.trans deadline.symm⟩
    · rintro ⟨target, _, tag, _, packet, _⟩
      exact ⟨tag, target, packet.trans payload⟩
  · have out : ¬ key lo ≤ key e.key ∨ ¬ key e.key ≤ key hi := by tauto
    have bad : ¬ timer.carries s.target.val (wire e mark) := by
      intro h
      exact inside (same.mpr ⟨h.2.2.2.2.2.trans deadline, h.2.2.2.1, h.2.1⟩)
    rw [ite_eq_left out, decide_eq_false bad]

end FelProof
