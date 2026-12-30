import Proof.Nscc.Config
import Proof.Selective.Bits

/-!
# The ACK in 24 bytes

`ack_carries` is about the whole way of an ACK: what the receiver puts in, and what the sender reads after the ACK has left its
host. The time is then the departure of the data packet plus the service time.
-/

namespace NsccProof

open Aeneas Aeneas.Std Result Protocols RustTime

/-! ## The sixteen bits of the offset -/

theorem to_i16 {x : I32} (low : -32768 ≤ x.val) (high : x.val < 32768) : (IScalar.cast .I16 x).val = x.val := by
  have := IScalar.cast_inBounds_spec .I16 x (by constructor <;> scalar_tac)
  simpa only [lift, WP.spec_ok] using this

theorem to_i32 (x : I16) : (IScalar.cast .I32 x).val = x.val := by
  have := IScalar.cast_inBounds_spec .I32 x (by constructor <;> scalar_tac)
  simpa only [lift, WP.spec_ok] using this

theorem to_i64 (x : I32) : (IScalar.cast .I64 x).val = x.val := by
  have := IScalar.cast_inBounds_spec .I64 x (by constructor <;> scalar_tac)
  simpa only [lift, WP.spec_ok] using this

/-- To sixteen unsigned bits and back. -/
theorem there_and_back (x : I16) : UScalar.hcast .I16 (IScalar.hcast .U16 x) = x := by
  apply IScalar.eq_of_val_eq
  simp only [UScalar.hcast, IScalar.hcast, IScalar.val]
  simp

theorem from_u16 (x : U16) : (UScalar.cast .U64 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq; scalar_tac

theorem to_u16 {x : U64} {y : U16} (h : x.val = y.val) : UScalar.cast .U16 x = y := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [h]; scalar_tac), h]

/-! ## The stamp -/

theorem departed_val : ∃ f, nscc.STAMP_DEPARTED = ok f ∧ f.val = 2199023255552 := by
  simp only [nscc.STAMP_DEPARTED]; exact ⟨_, rfl, by decide⟩
theorem ce_val : ∃ f, nscc.STAMP_CE = ok f ∧ f.val = 4398046511104 := by
  simp only [nscc.STAMP_CE]; exact ⟨_, rfl, by decide⟩
theorem retransmission_val : ∃ f, nscc.STAMP_RETRANSMISSION = ok f ∧ f.val = 8796093022208 := by
  simp only [nscc.STAMP_RETRANSMISSION]; exact ⟨_, rfl, by decide⟩
theorem unused_val : ∃ f, nscc.STAMP_UNUSED = ok f ∧ f.val = 17592186044416 := by
  simp only [nscc.STAMP_UNUSED]; exact ⟨_, rfl, by decide⟩
theorem trigger_val : ∃ f, nscc.STAMP_TRIGGER = ok f ∧ f.val = 281474976710656 := by
  simp only [nscc.STAMP_TRIGGER]; exact ⟨_, rfl, by decide⟩
theorem max_time_val : ∃ f, nscc.MAX_TIME_NS = ok f ∧ f.val = maxTimeNs := by
  have n1 : (1#u64).val = 1 := by simp
  obtain ⟨f, e, v⟩ := departed_val
  obtain ⟨t, e2, v2⟩ := sub64 (x := f) (y := 1#u64) (by omega)
  simp only [nscc.STAMP_DEPARTED] at e
  exact ⟨t, by simp only [nscc.MAX_TIME_NS, e, bind_ok, e2], by rw [v2, v, n1]; rfl⟩

/-- The parts of a stamp. -/
structure Stamp (stamp : U64) (offset : U16) (retx ce left : Bool) (time : Nat) : Prop where
  value : stamp.val = offset.val * 281474976710656 + retx.toNat * 8796093022208 + ce.toNat * 4398046511104 +
    left.toNat * 2199023255552 + time
  short : time ≤ maxTimeNs

section
variable {a : nscc.RoceNsccAckHeader} {offset : U16} {retx ce left : Bool} {time : Nat}

theorem time_ns_refines (s : Stamp a.stamp offset retx ce left time) :
    ∃ t, nscc.RoceNsccAckHeader.time_ns a = ok t ∧ t.val = time := by
  obtain ⟨f, e, v⟩ := departed_val
  have value := s.value
  have short := s.short
  unfold maxTimeNs at short
  obtain ⟨t, e2, v2⟩ := rem64 a.stamp (y := f) (by omega)
  rw [v] at v2
  exact ⟨t, by simp only [nscc.RoceNsccAckHeader.time_ns, e, bind_ok, e2], by omega⟩

/-- One bit of the stamp. -/
theorem flag {stamp f : U64} {bit : Bool} (pos : f.val ≠ 0) (is : stamp.val / f.val % 2 = bit.toNat) :
    (do let i ← stamp / f; let i1 ← i % 2#u64; ok (decide (i1 = 1#u64))) = ok bit := by
  have n1 : (1#u64).val = 1 := by simp
  have n2 : (2#u64).val = 2 := by simp
  obtain ⟨q, e1, v1⟩ := div64 stamp pos
  obtain ⟨r, e2, v2⟩ := rem64 q (y := 2#u64) (by rw [n2]; omega)
  rw [n2, v1, is] at v2
  simp only [e1, e2, bind_ok, UScalar.eq_equiv, v2, n1]
  cases bit <;> simp

theorem departed_refines (s : Stamp a.stamp offset retx ce left time) :
    nscc.RoceNsccAckHeader.departed a = ok left := by
  obtain ⟨f, e, v⟩ := departed_val
  have value := s.value
  have short := s.short
  unfold maxTimeNs at short
  unfold nscc.RoceNsccAckHeader.departed
  simp only [e, bind_ok]
  exact flag (by omega) (by rw [v]; cases retx <;> cases ce <;> cases left <;> simp at value ⊢ <;> omega)

theorem ce_echo_refines (s : Stamp a.stamp offset retx ce left time) : nscc.RoceNsccAckHeader.ce_echo a = ok ce := by
  obtain ⟨f, e, v⟩ := ce_val
  have value := s.value
  have short := s.short
  unfold maxTimeNs at short
  unfold nscc.RoceNsccAckHeader.ce_echo
  simp only [e, bind_ok]
  exact flag (by omega) (by rw [v]; cases retx <;> cases ce <;> cases left <;> simp at value ⊢ <;> omega)

theorem retransmission_refines (s : Stamp a.stamp offset retx ce left time) :
    nscc.RoceNsccAckHeader.retransmission a = ok retx := by
  obtain ⟨f, e, v⟩ := retransmission_val
  have value := s.value
  have short := s.short
  unfold maxTimeNs at short
  unfold nscc.RoceNsccAckHeader.retransmission
  simp only [e, bind_ok]
  exact flag (by omega) (by rw [v]; cases retx <;> cases ce <;> cases left <;> simp at value ⊢ <;> omega)

theorem valid_refines (s : Stamp a.stamp offset retx ce left time) : nscc.RoceNsccAckHeader.valid a = ok true := by
  obtain ⟨f, e, v⟩ := trigger_val
  obtain ⟨u, e', v'⟩ := unused_val
  have value := s.value
  have short := s.short
  unfold maxTimeNs at short
  obtain ⟨r, e2, v2⟩ := rem64 a.stamp (y := f) (by omega)
  rw [v] at v2
  unfold nscc.RoceNsccAckHeader.valid
  simp only [e, e', e2, bind_ok, UScalar.lt_equiv]
  refine congrArg ok (decide_eq_true ?_)
  cases retx <;> cases ce <;> cases left <;> simp at value <;> omega

theorem trigger_offset_refines (s : Stamp a.stamp offset retx ce left time) :
    nscc.RoceNsccAckHeader.trigger_offset a = ok (IScalar.cast .I32 (UScalar.hcast .I16 offset)) := by
  obtain ⟨f, e, v⟩ := trigger_val
  have value := s.value
  have short := s.short
  unfold maxTimeNs at short
  obtain ⟨q, e2, v2⟩ := div64 a.stamp (y := f) (by omega)
  rw [v] at v2
  have is : q.val = offset.val := by cases retx <;> cases ce <;> cases left <;> simp at value <;> omega
  unfold nscc.RoceNsccAckHeader.trigger_offset
  simp only [e, e2, bind_ok, lift, to_u16 is]

/-- **The packet that is answered.** -/
theorem trigger_ord_refines (off : I32)
    (is : nscc.RoceNsccAckHeader.trigger_offset a = ok off) (low : 0 ≤ (a.expected_ord.val : Int) + off.val) :
    ∃ o, nscc.RoceNsccAckHeader.trigger_ord a = ok o ∧ (o.val : Int) = a.expected_ord.val + off.val := by
  have i0 : (0#i32).val = 0 := by simp
  have exp := u32_lt a.expected_ord
  have offLow : -2147483648 ≤ off.val := by scalar_tac
  have offHigh : off.val < 2147483648 := by scalar_tac
  unfold nscc.RoceNsccAckHeader.trigger_ord
  simp only [is, bind_ok, lift]
  by_cases pos : off >= 0#i32
  · have pos' : 0 ≤ off.val := by have := (IScalar.le_equiv _ _).mp pos; rwa [i0] at this
    have cast : (IScalar.hcast .U64 off).val = off.val.toNat := by
      have := IScalar.hcast_inBounds_spec .U64 off (by constructor <;> scalar_tac)
      simp only [lift, WP.spec_ok] at this
      omega
    obtain ⟨o, e, v⟩ := add64 (x := UScalar.cast .U64 a.expected_ord) (y := IScalar.hcast .U64 off) (by rw [wide32, cast]; omega)
    rw [wide32, cast] at v
    exact ⟨o, by rw [ite_eq_left pos, e], by omega⟩
  · have neg : off.val < 0 := by
      have : ¬ (0#i32).val ≤ off.val := fun h => pos ((IScalar.le_equiv _ _).mpr h)
      rw [i0] at this; omega
    obtain ⟨(m : I64), e, v⟩ := success (HNeg.hNeg.step (ty := .I64) (IScalar.cast .I64 off) (by rw [to_i64]; scalar_tac))
    rw [to_i64] at v
    have v' : m.val = -off.val := v
    have cast : (IScalar.hcast .U64 m).val = (-off.val).toNat := by rw [unsigned (by omega), v']
    refine ⟨_, by rw [ite_eq_right pos]; simp only [e, bind_ok]; rfl, ?_⟩
    rw [sat64, wide32, cast]
    omega

/-- **An ACK leaves its host once.** -/
theorem depart_again (s : Stamp a.stamp offset retx ce true time) (now : U64) :
    nscc.RoceNsccAckHeader.depart a now = ok none := by
  obtain ⟨t, e, -⟩ := time_ns_refines s
  unfold nscc.RoceNsccAckHeader.depart
  simp only [e, departed_refines s, bind_ok, ite_true]

/-- The sums of `depart`. -/
theorem leave {stamp high r c t now : Nat} (value : stamp = high * 281474976710656 + r * 8796093022208 + c * 4398046511104 + t)
    (top : high < 65536) (hr : r ≤ 1) (hc : c ≤ 1) (fits : now - t ≤ 2199023255551) :
    t ≤ stamp ∧ stamp - t + (now - t) + 2199023255552 < 18446744073709551616 ∧
      stamp - t + (now - t) + 2199023255552 =
        high * 281474976710656 + r * 8796093022208 + c * 4398046511104 + 2199023255552 + (now - t) := by
  subst value
  rw [Nat.add_sub_cancel]
  generalize now - t = d at fits
  exact ⟨Nat.le_add_left _ _, by omega, by omega⟩

/-- **At its departure the time becomes `now` minus the time on the way.** -/
theorem depart_refines (s : Stamp a.stamp offset retx ce false time) (now : U64) (after : time ≤ now.val)
    (fits : now.val - time ≤ maxTimeNs) :
    ∃ b, nscc.RoceNsccAckHeader.depart a now = ok (some b) ∧ b.sack_bitmap = a.sack_bitmap ∧ b.expected_ord = a.expected_ord ∧
      b.rcvd_units = a.rcvd_units ∧ Stamp b.stamp offset retx ce true (now.val - time) := by
  obtain ⟨t, e, v⟩ := time_ns_refines s
  obtain ⟨m, e1, v1⟩ := max_time_val
  obtain ⟨f, e2, v2⟩ := departed_val
  have value := s.value
  rw [Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at value
  have one : ∀ b : Bool, b.toNat ≤ 1 := fun b => by cases b <;> decide
  obtain ⟨h1, h2, h3⟩ := leave value (u16_lt offset) (one retx) (one ce) fits
  obtain ⟨d, e3, v3⟩ := sub64 (x := now) (y := t) (by rw [v]; exact after)
  obtain ⟨x, e4, v4⟩ := sub64 (x := a.stamp) (y := t) (by rw [v]; exact h1)
  rw [v] at v3 v4
  obtain ⟨y, e5, v5⟩ := add64 (x := x) (y := d) (by rw [v3, v4]; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h2)
  rw [v3, v4] at v5
  obtain ⟨z, e6, v6⟩ := add64 (x := y) (y := f) (by rw [v5, v2]; exact h2)
  rw [v5, v2] at v6
  have c1 : ¬ now < t := fun h => Nat.not_lt.mpr after (v ▸ (UScalar.lt_equiv _ _).mp h)
  have c2 : ¬ d > m := fun h => Nat.not_lt.mpr fits (v3 ▸ v1 ▸ (UScalar.lt_equiv _ _).mp h)
  unfold nscc.RoceNsccAckHeader.depart
  refine ⟨{ a with stamp := z }, by
    simp only [e, departed_refines s, bind_ok, Bool.false_eq_true, ite_false, c1, e3, e1, c2, e4, e5, e2, e6],
    rfl, rfl, rfl, ⟨?_, fits⟩⟩
  rw [Bool.toNat_true, Nat.one_mul]
  exact v6.trans h3

end

/-- The sums of `new`. -/
theorem enter {high r c way : Nat} (top : high < 65536) (hr : r ≤ 1) (hc : c ≤ 1) (short : way ≤ 2199023255551) :
    high * 281474976710656 < 18446744073709551616 ∧ r * 8796093022208 < 18446744073709551616 ∧
      c * 4398046511104 < 18446744073709551616 ∧ high * 281474976710656 + r * 8796093022208 < 18446744073709551616 ∧
      high * 281474976710656 + r * 8796093022208 + c * 4398046511104 < 18446744073709551616 ∧
      high * 281474976710656 + r * 8796093022208 + c * 4398046511104 + way < 18446744073709551616 :=
  ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- The ACK that waits in its host. -/
theorem ack_new_refines (reply : roce_selective.RoceSelectiveAckHeader) (expected rcvd way : U64) (retx : Bool)
    (ordTop : expected.val < 4294967296) (unitTop : NsccSpec.rcvdUnits rcvd.val < 4294967296) (short : way.val ≤ maxTimeNs) :
    ∃ a, nscc.RoceNsccAckHeader.new reply expected rcvd way retx = ok a ∧ a.sack_bitmap = reply.sack_bitmap ∧
      a.expected_ord.val = expected.val ∧ a.rcvd_units.val = NsccSpec.rcvdUnits rcvd.val ∧
      Stamp a.stamp (IScalar.hcast .U16 (IScalar.cast .I16 reply.trigger_offset)) retx reply.ce_echo false way.val := by
  obtain ⟨f1, e1, v1⟩ := trigger_val
  obtain ⟨f2, e2, v2⟩ := retransmission_val
  obtain ⟨f3, e3, v3⟩ := ce_val
  obtain ⟨f4, e4, v4⟩ := departed_val
  obtain ⟨u, e5, v5⟩ := rcvd_units_refines rcvd
  generalize off : IScalar.hcast .U16 (IScalar.cast .I16 reply.trigger_offset) = o
  have bit : ∀ b : Bool, (UScalar.cast_fromBool .U64 b).val = b.toNat := fun b => UScalar.cast_fromBool_val_eq _ _
  have one : ∀ b : Bool, b.toNat ≤ 1 := fun b => by cases b <;> decide
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := enter (u16_lt o) (one retx) (one reply.ce_echo) short
  obtain ⟨p1, r1, w1⟩ := mul64 (x := UScalar.cast .U64 o) (y := f1) (by rw [from_u16, v1]; exact h1)
  obtain ⟨p2, r2, w2⟩ := mul64 (x := UScalar.cast_fromBool .U64 retx) (y := f2) (by rw [bit, v2]; exact h2)
  obtain ⟨p3, r3, w3⟩ := mul64 (x := UScalar.cast_fromBool .U64 reply.ce_echo) (y := f3) (by rw [bit, v3]; exact h3)
  rw [from_u16, v1] at w1
  rw [bit, v2] at w2
  rw [bit, v3] at w3
  obtain ⟨q1, r4, w4⟩ := add64 (x := p1) (y := p2) (by rw [w1, w2]; exact h4)
  rw [w1, w2] at w4
  obtain ⟨q2, r5, w5⟩ := add64 (x := q1) (y := p3) (by rw [w4, w3]; exact h5)
  rw [w4, w3] at w5
  obtain ⟨t, r6, w6⟩ := rem64 way (y := f4) (by rw [v4]; decide)
  rw [v4, Nat.mod_eq_of_lt (show way.val < 2199023255552 from Nat.lt_succ_of_le short)] at w6
  obtain ⟨q3, r7, w7⟩ := add64 (x := q2) (y := t) (by rw [w5, w6]; exact h6)
  rw [w5, w6] at w7
  unfold nscc.RoceNsccAckHeader.new
  refine ⟨⟨reply.sack_bitmap, UScalar.cast .U32 expected, UScalar.cast .U32 u, q3⟩, by
    simp only [lift, bind_ok, off, e1, e2, e3, e4, e5, r1, r2, r3, r4, r5, r6, r7], rfl, narrow32 ordTop,
    (narrow32 (by rw [v5]; exact unitTop)).trans v5, ⟨?_, short⟩⟩
  rw [Bool.toNat_false, Nat.zero_mul, Nat.add_zero]
  exact w7

/-- **What the receiver puts into the ACK, the sender reads out of it.** The data packet left at `sent` and arrived at `arrived`,
and the ACK leaves at `now`. The premises are those of `legalAckAnchor` for a window of at most 32640 packets, and the limits that
`admits` and the end of the run give. -/
theorem ack_carries (reply : roce_selective.RoceSelectiveAckHeader) (expected rcvd way now mtu total : U64) (retx : Bool)
    (sent arrived : Nat) (ordTop : expected.val < 4294967296) (unitTop : NsccSpec.rcvdUnits rcvd.val < 4294967296)
    (order : sent ≤ arrived) (later : arrived ≤ now.val) (early : now.val ≤ maxTimeNs) (is : way.val = arrived - sent)
    (near : -32640 ≤ reply.trigger_offset.val ∧ reply.trigger_offset.val < 32640)
    (known : 0 ≤ (expected.val : Int) + reply.trigger_offset.val) (mtuPos : 0 < mtu.val)
    (frontier : reply.acknowledgment.val = SelectiveSpec.frontierBytes mtu.val total.val expected.val)
    (anchor : expected.val + reply.sack_offset.val =
      SelectiveSpec.sackAnchor expected.val ((expected.val : Int) + reply.trigger_offset.val).toNat) :
    ∃ a b t o, nscc.RoceNsccAckHeader.new reply expected rcvd way retx = ok a ∧
      nscc.RoceNsccAckHeader.depart a now = ok (some b) ∧ nscc.RoceNsccAckHeader.valid b = ok true ∧
      nscc.RoceNsccAckHeader.departed b = ok true ∧
      nscc.RoceNsccAckHeader.time_ns b = ok t ∧ t.val = sent + (now.val - arrived) ∧
      b.rcvd_units.val = NsccSpec.rcvdUnits rcvd.val ∧ nscc.RoceNsccAckHeader.ce_echo b = ok reply.ce_echo ∧
      nscc.RoceNsccAckHeader.retransmission b = ok retx ∧
      nscc.RoceNsccAckHeader.trigger_ord b = ok o ∧ (o.val : Int) = expected.val + reply.trigger_offset.val ∧
      nscc.RoceNsccAckHeader.selective b mtu total = ok reply := by
  have time : way.val ≤ maxTimeNs := is ▸ (Nat.sub_le _ _).trans (later.trans early)
  obtain ⟨a, e1, bitmap, ord, units, stamp⟩ := ack_new_refines reply expected rcvd way retx ordTop unitTop time
  obtain ⟨b, e2, bitmap', ord', units', stamp'⟩ := depart_refines stamp now (is ▸ (Nat.sub_le _ _).trans later)
    ((Nat.sub_le _ _).trans early)
  obtain ⟨t, e3, v3⟩ := time_ns_refines stamp'
  clear early time
  have offset := trigger_offset_refines stamp'
  have back : IScalar.cast .I32 (UScalar.hcast .I16 (IScalar.hcast .U16 (IScalar.cast .I16 reply.trigger_offset))) =
      reply.trigger_offset := by
    rw [there_and_back]
    exact IScalar.eq_of_val_eq (by rw [to_i32, to_i16 (by omega) (by omega)])
  rw [back] at offset
  have ordB : b.expected_ord.val = expected.val := by rw [ord', ord]
  obtain ⟨o, e4, v4⟩ := trigger_ord_refines _ offset (by rw [ordB]; exact known)
  rw [ordB] at v4
  refine ⟨a, b, t, o, e1, e2, valid_refines stamp', departed_refines stamp', e3, by omega, by rw [units', units],
    ce_echo_refines stamp', retransmission_refines stamp', e4, v4, ?_⟩
  have wide : UScalar.cast .U64 b.expected_ord = expected := UScalar.eq_of_val_eq (by rw [wide32, ordB])
  obtain ⟨f, e5, v5⟩ := SelectiveProof.frontier_bytes_refines mtu total expected mtuPos
  obtain ⟨s, e6, v6⟩ := SelectiveProof.sack_anchor_refines expected o
  have trig : ((expected.val : Int) + reply.trigger_offset.val).toNat = o.val := by omega
  rw [trig, ← v6] at anchor
  obtain ⟨d, e7, v7⟩ := sub64 (x := s) (y := expected) (by omega)
  have fEq : f = reply.acknowledgment := UScalar.eq_of_val_eq (by rw [v5, frontier])
  have dEq : UScalar.cast .U16 d = reply.sack_offset := to_u16 (by omega)
  unfold nscc.RoceNsccAckHeader.selective
  simp only [lift, bind_ok, wide, e5, offset, e4, e6, e7, ce_echo_refines stamp', fEq, dEq, bitmap', bitmap]

end NsccProof
