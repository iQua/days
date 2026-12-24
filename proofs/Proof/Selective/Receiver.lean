import Proof.Selective.Ring

/-!
# Selective receiver refinement for R25

Proves `RoceSelectiveReceiverAction.sends_ack`, `receive_selective`, and
`RoceSelectiveReceiverView.of` in `RustTime.roce_selective` against `SelectiveSpec.onData`,
and transfers invariant preservation, legal ACK anchors, and zero duplicate frontier credit
to the shipped Rust code.
-/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.roce_selective SelectiveSpec
open LeanGuard.Days.Roce (DataArrival)

/-! ## Abstraction maps and receiver invariant -/

/-- Map extracted Rust receiver actions to the independent specification. -/
def receiverAction : RoceSelectiveReceiverAction → ReceiverAction
  | .Ack => .ack
  | .OutOfOrderAck => .outOfOrderAck
  | .DuplicateAck => .duplicateAck
  | .OutOfWindowDrop => .outOfWindowDrop
  | .OldDuplicateDrop => .oldDuplicateDrop

theorem sends_ack_refines (a : RoceSelectiveReceiverAction) :
    RoceSelectiveReceiverAction.sends_ack a = ok (receiverAction a).sendsAck := by
  cases a <;> rfl

/-- Abstract `SelectiveSpec.ReceiverState` projected from a Rust `RoceSelectiveReceiverState`. -/
def receiverState (r : RoceSelectiveReceiverState) : ReceiverState where
  expectedOrd := r.expected_ord.val
  highOrd := r.high_ord.val
  received := sliceSet r.received r.expected_ord.val r.high_ord.val

/-- Concrete invariant maintained by `validate::selective::receiver` and `receive_selective`. -/
def ReceiverInv (r : RoceSelectiveReceiverState) : Prop :=
  0 < r.mtu_bytes.val ∧
  0 < r.total_bytes.val ∧
  1 ≤ r.reorder_packets.val ∧
  r.reorder_packets.val ≤ maxReorderPackets ∧
  r.received.length = bitmapWords r.reorder_packets.val ∧
  r.expected_ord.val ≤ r.high_ord.val ∧
  r.high_ord.val ≤ min (r.expected_ord.val + r.reorder_packets.val)
    (totalPackets r.mtu_bytes.val r.total_bytes.val) ∧
  r.expected_psn.val = frontierBytes r.mtu_bytes.val r.total_bytes.val r.expected_ord.val ∧
  RingInv r.received
    (if r.expected_ord.val < r.high_ord.val then r.expected_ord.val + 1 else r.expected_ord.val)
    r.high_ord.val ∧
  (r.expected_ord.val = r.high_ord.val ∨
    mem (r.high_ord.val - 1) (sliceSet r.received r.expected_ord.val r.high_ord.val) = true)

/-- Wire-header correspondence between `RoceSelectiveAckHeader` and `SelectiveSpec.SelectiveAck`. -/
def ackMatches (cackOrd : Nat) (h : RoceSelectiveAckHeader) (a : SelectiveAck) : Prop :=
  a.cackOrd = cackOrd ∧
  h.acknowledgment.val = a.cackPsn ∧
  (a.triggerOrd : Int) = (cackOrd : Int) + h.trigger_offset.val ∧
  a.sackBaseOrd = cackOrd + h.sack_offset.val ∧
  h.sack_bitmap.val = a.sackBitmap ∧
  h.ce_echo = a.ceEcho

/-! ## Helper lemmas -/

theorem u64_lt (x : U64) : x.val < 2 ^ 64 := by
  simpa [UScalarTy.U64_numBits_eq] using x.hBounds

theorem u64_max_val : U64.max = 2 ^ 64 - 1 := U64.max_eq

theorem bitmapWords_bounds {w : Nat} (h1 : 1 ≤ w) (h2 : w ≤ maxReorderPackets) :
    0 < bitmapWords w ∧ bitmapWords w ≤ 510 ∧ w ≤ bitmapWords w * 64 := by
  unfold bitmapWords maxReorderPackets at *
  omega

theorem ReceiverInv.ringInv_full {r : RoceSelectiveReceiverState} (hr : ReceiverInv r) :
    RingInv r.received r.expected_ord.val r.high_ord.val := by
  obtain ⟨_, _, hw1, hw2, hlen, hle, hhi, _, hring, _⟩ := hr
  have hbw := bitmapWords_bounds hw1 hw2
  have hspan : r.high_ord.val - r.expected_ord.val ≤ r.received.length * 64 := by
    have := Nat.min_le_left (r.expected_ord.val + r.reorder_packets.val)
      (totalPackets r.mtu_bytes.val r.total_bytes.val)
    omega
  apply hring.weaken_lo _ hspan
  split <;> omega

theorem ReceiverInv.expected_not_mem {r : RoceSelectiveReceiverState} (hr : ReceiverInv r) :
    mem r.expected_ord.val (sliceSet r.received r.expected_ord.val r.high_ord.val) = false := by
  obtain ⟨_, _, hw1, hw2, hlen, hle, hhi, _, hring, _⟩ := hr
  have hbw := bitmapWords_bounds hw1 hw2
  have hspan : r.high_ord.val - r.expected_ord.val ≤ r.received.length * 64 := by
    have := Nat.min_le_left (r.expected_ord.val + r.reorder_packets.val)
      (totalPackets r.mtu_bytes.val r.total_bytes.val)
    omega
  rw [sliceSet_weaken_lo hring (by split <;> omega) hspan, mem_sliceSet _ _ _ _ hring.1]
  split
  · simp
  · simp; omega

theorem validReceiverState_of_ReceiverInv {c : Config} {r : RoceSelectiveReceiverState}
    (hmtu : c.sender.mtuBytes = r.mtu_bytes.val)
    (htot : c.sender.totalBytes = r.total_bytes.val)
    (hw : c.reorderPackets = r.reorder_packets.val)
    (hr : ReceiverInv r) :
    validReceiverState c (receiverState r) = true := by
  have hr_full := hr.ringInv_full
  have hnot := hr.expected_not_mem
  obtain ⟨_, _, _, _, _, hle, hhi, _, _, htop⟩ := hr
  simp only [validReceiverState, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨by dsimp only [receiverState]; exact hle,
    by dsimp only [receiverState]; rw [hmtu, htot, hw]; exact hhi⟩,
    sliceSet_sorted _ _ _⟩, ?_⟩, htop⟩
  rw [List.all_eq_true]
  intro x hx
  have hx' : x ∈ sliceSet r.received r.expected_ord.val r.high_ord.val := hx
  have hm := (mem_iff_in x _).mpr hx'
  rw [mem_sliceSet _ _ _ _ hr_full.1] at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hne : x ≠ r.expected_ord.val := by
    intro heq
    rw [heq] at hx'
    have hme := (mem_iff_in r.expected_ord.val _).mpr hx'
    rw [hnot] at hme; simp at hme
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  dsimp only [receiverState]
  omega

theorem totalPackets_le_total (mtu total : Nat) (hmtu : 0 < mtu) :
    totalPackets mtu total ≤ total := by
  unfold totalPackets
  cases total with
  | zero => simp [Nat.div_eq_of_lt (show mtu - 1 < mtu by omega)]
  | succ n =>
    have h1 : n + 1 + mtu - 1 = n + mtu := by omega
    rw [h1, Nat.add_div_right _ hmtu]
    have : n / mtu ≤ n := Nat.div_le_self n mtu
    omega

private theorem saturating_add_min_total (a b tp : U64) :
    (core.cmp.impls.OrdU64.min (core.num.U64.saturating_add a b) tp).val =
      min (a.val + b.val) tp.val := by
  have hmax : UScalar.max UScalarTy.U64 = 2 ^ 64 - 1 := by
    rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq]; decide
  have hsat : (core.num.U64.saturating_add a b).val = min (a.val + b.val) (2 ^ 64 - 1) := by
    simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val, hmax,
      UScalarTy.U64_numBits_eq, BitVec.toNat_ofNat]
    change min (2 ^ 64 - 1) (a.val + b.val) % 2 ^ 64 = min (a.val + b.val) (2 ^ 64 - 1)
    by_cases h : a.val + b.val ≤ 2 ^ 64 - 1
    · rw [Nat.min_eq_right h, Nat.min_eq_left h, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.min_eq_left (by omega), Nat.min_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
  have hmin : (core.cmp.impls.OrdU64.min (core.num.U64.saturating_add a b) tp).val =
      min (core.num.U64.saturating_add a b).val tp.val := by
    unfold core.cmp.impls.OrdU64.min
    split <;> rename_i h
    · rw [UScalar.lt_equiv] at h; exact (Nat.min_eq_right (Nat.le_of_lt h)).symm
    · rw [UScalar.lt_equiv] at h; exact (Nat.min_eq_left (by omega)).symm
  rw [hmin, hsat]
  have htp := u64_lt tp
  omega

private theorem build_ack_parts (words : Slice U64) (expOrd expPsn ord wU tpU : U64) (w : U32) (ce : Bool)
    {lo hi : Nat} (hinv : RingInv words lo hi)
    (hlo : lo = expOrd.val)
    (_hhi : hi ≤ min (expOrd.val + w.val) tpU.val)
    (hw1 : 1 ≤ w.val) (hw2 : w.val ≤ maxReorderPackets)
    (hlen : words.length = bitmapWords w.val)
    (hwU : wU.val = w.val)
    (h1 : expOrd.val ≤ ord.val + w.val) (h2 : ord.val < expOrd.val + w.val) :
    ∃ sbU bmU trigU diffU,
      sack_anchor expOrd ord = ok sbU ∧
      ring_extract_sack words sbU (core.cmp.impls.OrdU64.min (core.num.U64.saturating_add expOrd wU) tpU) = ok bmU ∧
      encode_trigger_offset expOrd ord = ok trigU ∧
      sbU - expOrd = ok diffU ∧
      ackMatches expOrd.val
        { acknowledgment := expPsn
          sack_bitmap := bmU
          trigger_offset := trigU
          sack_offset := UScalar.cast .U16 diffU
          ce_echo := ce }
        { cackOrd := expOrd.val
          cackPsn := expPsn.val
          triggerOrd := ord.val
          sackBaseOrd := sackAnchor expOrd.val ord.val
          sackBitmap := encodeSackBits (sliceSet words lo hi) (sackAnchor expOrd.val ord.val)
            (min (expOrd.val + w.val) tpU.val)
          ceEcho := ce } := by
  have hbw := bitmapWords_bounds hw1 hw2
  set winEndU := core.cmp.impls.OrdU64.min (core.num.U64.saturating_add expOrd wU) tpU
  have vwin : winEndU.val = min (expOrd.val + w.val) tpU.val := by
    rw [saturating_add_min_total, hwU]
  obtain ⟨sbU, hsb, vsb⟩ := sack_anchor_refines expOrd ord
  have hsb_ge : lo ≤ sbU.val := by rw [hlo, vsb]; unfold sackAnchor; exact Nat.le_max_left _ _
  have hwin_lim : winEndU.val ≤ lo + words.length * 64 := by
    rw [hlo, vwin, hlen]
    have := Nat.min_le_left (expOrd.val + w.val) tpU.val
    omega
  obtain ⟨bmU, hbm, vbm⟩ := ring_extract_sack_refines words sbU winEndU hinv hsb_ge hwin_lim
  obtain ⟨trigU, htrig, vtrig⟩ := encode_trigger_offset_refines expOrd ord w hw2 h1 h2
  have hsb_ge_exp : expOrd.val ≤ sbU.val := by rw [vsb]; unfold sackAnchor; exact Nat.le_max_left _ _
  have hsb_lt : sbU.val < expOrd.val + w.val := by
    rw [vsb]; unfold sackAnchor; omega
  obtain ⟨diffU, hdiff, vdiff, _⟩ := success (U64.sub_spec (x := sbU) (y := expOrd) hsb_ge_exp)
  have hcast16 : (UScalar.cast .U16 diffU).val = diffU.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U16_numBits_eq]
    unfold maxReorderPackets at hw2
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨sbU, bmU, trigU, diffU, hsb, hbm, htrig, hdiff, rfl, rfl, ?_, ?_, ?_, rfl⟩
  · dsimp only; omega
  · dsimp only; rw [hcast16, vdiff, vsb]; omega
  · dsimp only; rw [vbm, vsb, vwin]

/-! ## Main receiver refinement (`receive_selective` vs `SelectiveSpec.onData`) -/

theorem receive_selective_refines {c : Config} {r : RoceSelectiveReceiverState}
    (hmtu : c.sender.mtuBytes = r.mtu_bytes.val)
    (htot : c.sender.totalBytes = r.total_bytes.val)
    (hw : c.reorderPackets = r.reorder_packets.val)
    (hr : ReceiverInv r) (psn size : U64) (ce : Bool) :
    ∃ out r', receive_selective r psn size ce = ok (out, r') ∧
      match onData c.sender.mtuBytes c.sender.totalBytes c.reorderPackets (receiverState r) ⟨psn.val, size.val, ce⟩, out with
      | none, none => r' = r
      | some specRes, some implOut =>
          ReceiverInv r' ∧
          r'.reorder_packets = r.reorder_packets ∧
          receiverState r' = specRes.state ∧
          receiverAction implOut.action = specRes.action ∧
          implOut.frontier_advance.val = specRes.frontierAdvance ∧
          match implOut.reply, specRes.reply with
          | none, none => True
          | some h, some a => ackMatches specRes.state.expectedOrd h a
          | _, _ => False
      | _, _ => False := by
  have hr_full := hr.ringInv_full
  have hnot_exp := hr.expected_not_mem
  obtain ⟨hmtu_pos, htot_pos, hw1, hw2, hlen, hle_eh, hhi_le, hpsn_eq, hring, htop⟩ := hr
  have hbw := bitmapWords_bounds hw1 hw2
  unfold receive_selective onData
  rw [valid_data_packet_refines, hmtu, htot, hw]
  by_cases hval : validDataPacket r.mtu_bytes.val r.total_bytes.val psn.val size.val = true
  · simp only [hval, bind_ok, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    have hvd := hval
    simp only [validDataPacket, Bool.and_eq_true, decide_eq_true_eq] at hvd
    obtain ⟨ordU, hord, vord⟩ := success (U64.div_spec (x := psn) (y := r.mtu_bytes) (by omega))
    obtain ⟨tpU, htp, vtp⟩ := total_packets_refines r.mtu_bytes r.total_bytes hmtu_pos
    have hw64 : (core.convert.num.FromU64U32.from r.reorder_packets).val = r.reorder_packets.val := by
      simp only [core.convert.num.FromU64U32.from, UScalar.val, BitVec.toNat_setWidth,
        UScalarTy.U64_numBits_eq]
      change r.reorder_packets.val % 2 ^ 64 = r.reorder_packets.val
      exact Nat.mod_eq_of_lt (by unfold maxReorderPackets at hw2; omega)
    have hord_lt_tp : ordU.val < totalPackets r.mtu_bytes.val r.total_bytes.val := by
      rw [vord]; unfold totalPackets
      have hmul : (psn.val / r.mtu_bytes.val) * r.mtu_bytes.val = psn.val := by
        have := Nat.div_add_mod psn.val r.mtu_bytes.val
        rw [hvd.1.2, Nat.mul_comm] at this; omega
      have h1 : (psn.val / r.mtu_bytes.val + 1) * r.mtu_bytes.val ≤ r.total_bytes.val + r.mtu_bytes.val - 1 := by
        rw [Nat.add_mul, Nat.one_mul, hmul]; omega
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((Nat.le_div_iff_mul_le hmtu_pos).mpr h1)
    simp only [hord, lift, htp, bind_ok, ge_iff_le, UScalar.le_equiv, UScalar.lt_equiv]
    by_cases hge_exp : r.expected_ord.val ≤ ordU.val
    · -- ord ≥ expected_ord
      obtain ⟨d, hd, vd, _⟩ := success (U64.sub_spec (x := ordU) (y := r.expected_ord) hge_exp)
      simp only [hge_exp, ↓reduceIte, hd, bind_ok, vd, hw64]
      by_cases habove : r.reorder_packets.val ≤ ordU.val - r.expected_ord.val
      · -- OutOfWindowDrop
        have hab : r.expected_ord.val + r.reorder_packets.val ≤ psn.val / r.mtu_bytes.val := by omega
        simp only [habove, ↓reduceIte]
        refine ⟨_, r, rfl, ?_⟩
        dsimp only [receiverState]
        simp only [hab, ↓reduceIte]
        exact ⟨⟨hmtu_pos, htot_pos, hw1, hw2, hlen, hle_eh, hhi_le, hpsn_eq, hring, htop⟩,
          trivial, trivial, rfl, rfl, trivial⟩
      · -- In-window (ord ≥ expected_ord, ord < expected_ord + W)
        have hnotab : ¬ r.expected_ord.val + r.reorder_packets.val ≤ psn.val / r.mtu_bytes.val := by omega
        have hnotold : ¬ psn.val / r.mtu_bytes.val + r.reorder_packets.val < r.expected_ord.val := by omega
        have hnotlt : ¬ ordU.val < r.expected_ord.val := by omega
        have hnotlt' : ¬ psn.val / r.mtu_bytes.val < r.expected_ord.val := by omega
        simp only [habove, ↓reduceIte, hnotlt,
          ring_test_refines r.received ordU hr_full.1 hr_full.2.1, bind_ok]
        -- Connect `sliceBit r.received (ord)` with `mem ord (sliceSet r.received expected high)`:
        have hbit_eq_mem :
            sliceBit r.received ((ordU.val / 64) % r.received.length) (ordU.val % 64) =
              mem (psn.val / r.mtu_bytes.val) (sliceSet r.received r.expected_ord.val r.high_ord.val) := by
          rw [← vord, mem_sliceSet r.received r.expected_ord.val r.high_ord.val ordU.val hr_full.1]
          by_cases hlt_hi : ordU.val < r.high_ord.val
          · simp [hge_exp, hlt_hi]
          · cases hs : sliceBit r.received ((ordU.val / 64) % r.received.length) (ordU.val % 64)
            · simp [hlt_hi]
            · exfalso
              obtain ⟨x, hx1, hx2, hxw, hxb⟩ :=
                hr_full.2.2.2.2 _ (Nat.mod_lt _ hr_full.1) _ (Nat.mod_lt _ (by decide)) hs
              have hspan_ext : max r.high_ord.val (ordU.val + 1) - r.expected_ord.val ≤ r.received.length * 64 := by
                have := Nat.min_le_left (r.expected_ord.val + r.reorder_packets.val)
                  (totalPackets r.mtu_bytes.val r.total_bytes.val)
                omega
              have heq := no_alias_after_wrap hr_full.1 hspan_ext
                hx1 (by omega) hge_exp (by omega) hxw hxb
              omega
        rw [hbit_eq_mem]
        by_cases hdup : mem (psn.val / r.mtu_bytes.val) (sliceSet r.received r.expected_ord.val r.high_ord.val) = true
        · -- Duplicate OOO packet already buffered
          simp only [hdup, ↓reduceIte]
          obtain ⟨sbU, bmU, trigU, diffU, hsb, hbm, htrig, hdiff, hmatch⟩ :=
            build_ack_parts r.received r.expected_ord r.expected_psn ordU
              (core.convert.num.FromU64U32.from r.reorder_packets) tpU r.reorder_packets ce hr_full rfl
              (by rw [vtp]; exact hhi_le) hw1 hw2 hlen hw64 (by omega) (by omega)
          simp only [hsb, hbm, htrig, hdiff, bind_ok]
          refine ⟨_, r, rfl, ?_⟩
          dsimp only [receiverState]
          simp only [hnotab, hnotold, hnotlt', hdup, ↓reduceIte]
          refine ⟨⟨hmtu_pos, htot_pos, hw1, hw2, hlen, hle_eh, hhi_le, hpsn_eq, hring, htop⟩,
            trivial, trivial, rfl, rfl, ?_⟩
          simpa [hpsn_eq, vord, vtp] using hmatch
        · -- Fresh in-window packet (either in-order `ord = expected_ord` or OOO `ord > expected_ord`)
          have hdupf : mem (psn.val / r.mtu_bytes.val) (sliceSet r.received r.expected_ord.val r.high_ord.val) = false :=
            Bool.eq_false_iff.mpr hdup
          simp only [hdupf, Bool.false_eq_true, ↓reduceIte]
          -- Weaken RingInv from `[expected, high)` to `[expected, high')` so `ring_set` applies directly!
          set high' := max r.high_ord.val (ordU.val + 1)
          have hhigh'_le_win : high' ≤ min (r.expected_ord.val + r.reorder_packets.val)
              (totalPackets r.mtu_bytes.val r.total_bytes.val) := by
            have := Nat.min_le_left (r.expected_ord.val + r.reorder_packets.val)
              (totalPackets r.mtu_bytes.val r.total_bytes.val)
            exact Nat.le_min.mpr ⟨by omega, by omega⟩
          have hring_ext : RingInv r.received r.expected_ord.val high' :=
            ⟨hr_full.1, hr_full.2.1, by omega, by
              have := Nat.min_le_left (r.expected_ord.val + r.reorder_packets.val)
                (totalPackets r.mtu_bytes.val r.total_bytes.val)
              omega,
              fun wi hwi bi hbi hset =>
                let ⟨x, h1, h2, h3, h4⟩ := hr_full.2.2.2.2 wi hwi bi hbi hset
                ⟨x, h1, by omega, h3, h4⟩⟩
          have hset_ext : sliceSet r.received r.expected_ord.val high' =
              sliceSet r.received r.expected_ord.val r.high_ord.val := by
            apply sortedNodup_ext (sliceSet_sorted _ _ _) (sliceSet_sorted _ _ _)
            intro x
            rw [mem_sliceSet _ _ _ _ hr_full.1, mem_sliceSet _ _ _ _ hr_full.1]
            by_cases hxr : r.expected_ord.val ≤ x ∧ x < r.high_ord.val
            · simp [hxr, show x < high' by omega]
            · by_cases hxr' : r.expected_ord.val ≤ x ∧ x < high'
              · cases hs : sliceBit r.received ((x / 64) % r.received.length) (x % 64)
                · simp [hxr']
                · exfalso
                  obtain ⟨y, hy1, hy2, hyw, hyb⟩ := hr_full.2.2.2.2 _ (Nat.mod_lt _ hr_full.1) _ (Nat.mod_lt _ (by decide)) hs
                  have heq := no_alias_after_wrap hr_full.1 hring_ext.2.2.2.1 hxr'.1 hxr'.2 hy1 (by omega) hyw.symm hyb.symm
                  omega
              · simp [hxr, hxr']
          obtain ⟨wc, sSet, hsetRun, _, hringSet, hsetEq⟩ :=
            ring_set_refines r.received ordU hring_ext hge_exp (by omega)
          rw [hset_ext] at hsetEq
          obtain ⟨nextOrdU, hnextOrd, vnextOrd⟩ := success (U64.add_spec (x := ordU) (y := 1#u64) (by
            rw [show (1#u64).val = 1 from rfl, u64_max_val]
            have := totalPackets_le_total r.mtu_bytes.val r.total_bytes.val hmtu_pos
            have := u64_lt r.total_bytes; omega))
          rw [show (1#u64).val = 1 from rfl] at vnextOrd
          set highU := if r.high_ord.val < nextOrdU.val then nextOrdU else r.high_ord
          have hhigh_ite : (if r.high_ord.val < nextOrdU.val then ok nextOrdU else ok r.high_ord) = ok highU := by
            dsimp only [highU]; split <;> rfl
          have vhigh : highU.val = high' := by
            dsimp only [highU, high']; split <;> omega
          have htop_ins : mem (high' - 1) (insertOrd ordU.val (sliceSet r.received r.expected_ord.val r.high_ord.val)) = true := by
            rw [mem_insertOrd]
            by_cases hc : ordU.val + 1 ≥ r.high_ord.val
            · have : high' - 1 = ordU.val := by omega
              simp [this]
            · have : high' = r.high_ord.val := by omega
              rw [this]
              rcases htop with heq | hm
              · omega
              · simp [hm]
          simp only [hsetRun, bind_ok, uncurry_apply_pair, hnextOrd, hhigh_ite]
          by_cases hord_eq : ordU = r.expected_ord
          · -- In-order arrival: close contiguous prefix!
            have hord_val : ordU.val = r.expected_ord.val := by rw [hord_eq]
            have hord_val' : psn.val / r.mtu_bytes.val = r.expected_ord.val := by omega
            simp only [hord_eq, ↓reduceIte]
            obtain ⟨newExpU, sClosed, hcloseRun, hlenClosed, hcpEq, hringClosed⟩ :=
              ring_close_prefix_refines sSet r.expected_ord highU (by rw [vhigh]; exact hringSet)
            rw [vhigh, hsetEq] at hcpEq
            set cp := closePrefix r.expected_ord.val high'
              (insertOrd ordU.val (sliceSet r.received r.expected_ord.val r.high_ord.val))
            have hnewExp_val : newExpU.val = cp.1 := congrArg Prod.fst hcpEq
            have hsClosed_set : sliceSet sClosed newExpU.val high' = cp.2 := congrArg Prod.snd hcpEq
            have hcp_spec := closePrefix_spec r.expected_ord.val high'
              (insertOrd ordU.val (sliceSet r.received r.expected_ord.val r.high_ord.val))
              (insertOrd_sorted _ (sliceSet_sorted _ _ _)) (by omega)
            have hcp1 : r.expected_ord.val ≤ cp.1 := hcp_spec.1
            have hcp2 : cp.1 ≤ high' := hcp_spec.2.1
            have hcp4 : cp.1 < high' →
                mem cp.1 (insertOrd ordU.val (sliceSet r.received r.expected_ord.val r.high_ord.val)) = false :=
              hcp_spec.2.2.2.1
            have hcp6 : ∀ x, mem x cp.2 =
                (decide (cp.1 ≤ x) &&
                  mem x (insertOrd ordU.val (sliceSet r.received r.expected_ord.val r.high_ord.val))) :=
              hcp_spec.2.2.2.2.2
            obtain ⟨newPsnU, hnewPsn, vnewPsn⟩ := frontier_bytes_refines r.mtu_bytes r.total_bytes newExpU hmtu_pos
            have hpsn_le : r.expected_psn.val ≤ newPsnU.val := by
              rw [hpsn_eq, vnewPsn]; unfold frontierBytes
              have : r.expected_ord.val * r.mtu_bytes.val ≤ newExpU.val * r.mtu_bytes.val :=
                Nat.mul_le_mul_right _ (by omega)
              omega
            obtain ⟨advU, hadv, vadv, _⟩ := success (U64.sub_spec (x := newPsnU) (y := r.expected_psn) hpsn_le)
            -- ReceiverInv for post-close state:
            have hring_strict : RingInv sClosed
                (if newExpU.val < highU.val then newExpU.val + 1 else newExpU.val) highU.val := by
              rw [vhigh] at hringClosed ⊢
              refine ⟨hringClosed.1, hringClosed.2.1, by split <;> omega, by
                have := hringClosed.2.2.2.1; split <;> omega, fun wi hwi bi hbi hset => ?_⟩
              obtain ⟨x, hx1, hx2, hxw, hxb⟩ := hringClosed.2.2.2.2 wi hwi bi hbi hset
              split
              · rename_i hlt_nh
                have hne : x ≠ newExpU.val := by
                  intro heq; subst heq
                  have hm : mem newExpU.val (sliceSet sClosed newExpU.val high') = true := by
                    rw [mem_sliceSet _ _ _ _ hringClosed.1, hxw, hxb]; simp [hlt_nh, hset]
                  rw [hsClosed_set, hcp6] at hm
                  have hfalse := hcp4 (by omega)
                  rw [← hnewExp_val] at hfalse; simp [hfalse] at hm
                exact ⟨x, by omega, hx2, hxw, hxb⟩
              · exact ⟨x, hx1, hx2, hxw, hxb⟩
            have htop_closed : newExpU.val = highU.val ∨
                mem (highU.val - 1) (sliceSet sClosed newExpU.val highU.val) = true := by
              rw [vhigh]
              by_cases heq : newExpU.val = high'
              · exact Or.inl heq
              · refine Or.inr ?_
                rw [hsClosed_set, hcp6]
                have hle1 : cp.1 ≤ high' - 1 := by omega
                simp [hle1, htop_ins]
            have hlenSet : sSet.length = r.received.length := by
              obtain ⟨_, w1, h1, h1l, _⟩ := ring_set_spec r.received ordU hr_full.1 hr_full.2.1
              rw [hsetRun, Result.ok.injEq] at h1
              cases h1
              exact h1l
            let rClosed : RoceSelectiveReceiverState :=
              { r with
                expected_ord := newExpU
                expected_psn := newPsnU
                high_ord := highU
                received := sClosed }
            have hinv' : ReceiverInv rClosed :=
              ⟨hmtu_pos, htot_pos, hw1, hw2, by dsimp only [rClosed]; rw [hlenClosed, hlenSet, hlen],
                by dsimp only [rClosed]; rw [vhigh]; omega,
                by
                  dsimp only [rClosed]; rw [vhigh]
                  have hml := Nat.min_le_left (r.expected_ord.val + r.reorder_packets.val)
                    (totalPackets r.mtu_bytes.val r.total_bytes.val)
                  exact Nat.le_min.mpr ⟨by omega, Nat.le_trans hhigh'_le_win (Nat.min_le_right _ _)⟩,
                vnewPsn, hring_strict, htop_closed⟩
            have hlen_sClosed : sClosed.length = bitmapWords r.reorder_packets.val := hinv'.2.2.2.2.1
            have hhi_closed : high' ≤ min (newExpU.val + r.reorder_packets.val) tpU.val := by
              have h1 := hinv'.2.2.2.2.2.2.1
              dsimp only [rClosed] at h1
              rw [vhigh] at h1
              rw [vtp]; exact h1
            obtain ⟨sbU, bmU, trigU, diffU, hsb, hbm, htrig, hdiff, hmatch⟩ :=
              build_ack_parts sClosed newExpU newPsnU ordU
                (core.convert.num.FromU64U32.from r.reorder_packets) tpU r.reorder_packets ce
                (by rw [vhigh] at hringClosed; exact hringClosed) rfl
                hhi_closed hw1 hw2 hlen_sClosed hw64
                (by
                  have := Nat.min_le_left (r.expected_ord.val + r.reorder_packets.val)
                    (totalPackets r.mtu_bytes.val r.total_bytes.val)
                  omega)
                (by omega)
            rw [hord_eq] at hsb htrig hmatch
            simp only [hcloseRun, hnewPsn, bind_ok, uncurry_apply_pair, hadv, hsb, hbm, htrig, hdiff]
            refine ⟨_, rClosed, rfl, ?_⟩
            dsimp only [receiverState]
            simp only [hnotab, hnotold, hnotlt', hdupf, Bool.false_eq_true, ↓reduceIte]
            simp only [hord_val', ↓reduceIte]
            refine ⟨hinv', rfl, ?_, rfl, ?_, ?_⟩
            · dsimp only [receiverState, rClosed]
              rw [vhigh, hsClosed_set, hnewExp_val]
              simp only [cp, high', vord, hord_val']
            · rw [vadv, vnewPsn, hpsn_eq, hnewExp_val]
              simp only [cp, high', vord, hord_val']
            · rw [hsClosed_set] at hmatch
              simpa [vhigh, hnewExp_val, vnewPsn, vtp, vord, hord_val', cp, high'] using hmatch
          · -- Out-of-order fresh arrival (`ord > expected_ord`): place in ring, frontier unchanged!
            have hord_ne : ordU.val ≠ r.expected_ord.val := mt (UScalar.eq_equiv ordU r.expected_ord).mpr hord_eq
            have hord_ne' : psn.val / r.mtu_bytes.val ≠ r.expected_ord.val := by omega
            simp only [hord_eq, ↓reduceIte, bind_ok, uncurry_apply_pair]
            obtain ⟨advU, hadv, vadv, _⟩ := success (U64.sub_spec (x := r.expected_psn) (y := r.expected_psn) (Nat.le_refl _))
            have hlenSet : sSet.length = r.received.length := by
              obtain ⟨_, w1, h1, h1l, _⟩ := ring_set_spec r.received ordU hr_full.1 hr_full.2.1
              rw [hsetRun, Result.ok.injEq] at h1
              cases h1
              exact h1l
            have hring_strict : RingInv sSet
                (if r.expected_ord.val < highU.val then r.expected_ord.val + 1 else r.expected_ord.val) highU.val := by
              rw [vhigh]
              refine ⟨hringSet.1, hringSet.2.1, by split <;> omega, by
                have := hringSet.2.2.2.1; split <;> omega, fun wi hwi bi hbi hset => ?_⟩
              obtain ⟨x, hx1, hx2, hxw, hxb⟩ := hringSet.2.2.2.2 wi hwi bi hbi hset
              split
              · have hne : x ≠ r.expected_ord.val := by
                  intro heq; subst heq
                  have hm : mem r.expected_ord.val (sliceSet sSet r.expected_ord.val high') = true := by
                    rw [mem_sliceSet _ _ _ _ hringSet.1, hxw, hxb]; simp [hx2, hset]
                  rw [hsetEq, mem_insertOrd] at hm
                  simp [Ne.symm hord_ne, hnot_exp] at hm
                exact ⟨x, by omega, hx2, hxw, hxb⟩
              · exact ⟨x, hx1, hx2, hxw, hxb⟩
            let rOoo : RoceSelectiveReceiverState :=
              { r with
                expected_ord := r.expected_ord
                expected_psn := r.expected_psn
                high_ord := highU
                received := sSet }
            have hinv' : ReceiverInv rOoo :=
              ⟨hmtu_pos, htot_pos, hw1, hw2, by dsimp only [rOoo]; rw [hlenSet, hlen],
                by dsimp only [rOoo]; rw [vhigh]; omega,
                by dsimp only [rOoo]; rw [vhigh]; exact hhigh'_le_win, hpsn_eq, hring_strict,
                Or.inr (by dsimp only [rOoo]; rw [vhigh, hsetEq]; exact htop_ins)⟩
            obtain ⟨sbU, bmU, trigU, diffU, hsb, hbm, htrig, hdiff, hmatch⟩ :=
              build_ack_parts sSet r.expected_ord r.expected_psn ordU
                (core.convert.num.FromU64U32.from r.reorder_packets) tpU r.reorder_packets ce hringSet rfl
                (by rw [vtp]; exact hhigh'_le_win) hw1 hw2 (by rw [hlenSet, hlen]) hw64 (by omega) (by omega)
            simp only [hadv, hsb, hbm, htrig, hdiff, bind_ok]
            refine ⟨_, rOoo, rfl, ?_⟩
            dsimp only [receiverState]
            simp only [hnotab, hnotold, hnotlt', hdupf, Bool.false_eq_true, hord_ne', ↓reduceIte]
            refine ⟨hinv', rfl, ?_, rfl, ?_, ?_⟩
            · dsimp only [receiverState, rOoo]
              rw [vhigh, hsetEq]; simp only [high', vord]
            · rw [vadv]; omega
            · simpa [hsetEq, hpsn_eq, vtp, vord] using hmatch
    · -- ord < expected_ord
      have hlt_exp : ordU.val < r.expected_ord.val := by omega
      have hlt_exp' : psn.val / r.mtu_bytes.val < r.expected_ord.val := by omega
      have hnotab : ¬ r.expected_ord.val + r.reorder_packets.val ≤ psn.val / r.mtu_bytes.val := by omega
      obtain ⟨d, hd, vd, _⟩ := success (U64.sub_spec (x := r.expected_ord) (y := ordU) (by omega))
      simp only [hge_exp, hlt_exp, ↓reduceIte, hd, bind_ok, vd, hw64]
      by_cases hold : r.reorder_packets.val < r.expected_ord.val - ordU.val
      · -- OldDuplicateDrop
        have hold' : psn.val / r.mtu_bytes.val + r.reorder_packets.val < r.expected_ord.val := by omega
        simp only [hold, ↓reduceIte]
        refine ⟨_, r, rfl, ?_⟩
        dsimp only [receiverState]
        simp only [hnotab, hold', ↓reduceIte]
        exact ⟨⟨hmtu_pos, htot_pos, hw1, hw2, hlen, hle_eh, hhi_le, hpsn_eq, hring, htop⟩,
          trivial, trivial, rfl, rfl, trivial⟩
      · -- DuplicateAck for in-window duplicate below expected_ord
        have hnotold : ¬ psn.val / r.mtu_bytes.val + r.reorder_packets.val < r.expected_ord.val := by omega
        simp only [hold, ↓reduceIte]
        obtain ⟨sbU, bmU, trigU, diffU, hsb, hbm, htrig, hdiff, hmatch⟩ :=
          build_ack_parts r.received r.expected_ord r.expected_psn ordU
            (core.convert.num.FromU64U32.from r.reorder_packets) tpU r.reorder_packets ce hr_full rfl
            (by rw [vtp]; exact hhi_le) hw1 hw2 hlen hw64 (by omega) (by omega)
        simp only [hsb, hbm, htrig, hdiff, bind_ok]
        refine ⟨_, r, rfl, ?_⟩
        dsimp only [receiverState]
        simp only [hnotab, hnotold, hlt_exp', ↓reduceIte]
        refine ⟨⟨hmtu_pos, htot_pos, hw1, hw2, hlen, hle_eh, hhi_le, hpsn_eq, hring, htop⟩,
          trivial, trivial, rfl, rfl, ?_⟩
        simpa [hpsn_eq, vord, vtp] using hmatch
  · -- Invalid data packet -> returns `ok (none, r)`
    have hvalf : validDataPacket r.mtu_bytes.val r.total_bytes.val psn.val size.val = false :=
      Bool.eq_false_iff.mpr hval
    simp only [hvalf, bind_ok, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    exact ⟨none, r, rfl, rfl⟩

/-! ## Receiver view and transferred specification laws -/

theorem receiver_view_refines {r : RoceSelectiveReceiverState} (hr : ReceiverInv r) :
    ∃ v, RoceSelectiveReceiverView.of r = ok v ∧
      v.expected_ord.val = (receiverState r).expectedOrd ∧
      v.expected_psn.val = frontierBytes r.mtu_bytes.val r.total_bytes.val (receiverState r).expectedOrd ∧
      v.high_ord.val = (receiverState r).highOrd ∧
      v.buffered_packets.val = (receiverState r).received.length := by
  have hr_full := hr.ringInv_full
  obtain ⟨n, hn, vn⟩ := bitmap_popcount_refines r.received hr_full
  exact ⟨{ expected_ord := r.expected_ord
           expected_psn := r.expected_psn
           high_ord := r.high_ord
           buffered_packets := n },
    by simp only [RoceSelectiveReceiverView.of, hn, bind_ok],
    rfl, hr.2.2.2.2.2.2.2.1, rfl, vn⟩

/-- Every ACK emitted by shipped `receive_selective` decodes back cleanly and satisfies
`legal_ack_anchor` at the post-receive receiver high watermark. -/
theorem receive_selective_emits_legal_ack {c : Config} {r : RoceSelectiveReceiverState}
    (hc : validConfig c = true)
    (hmtu : c.sender.mtuBytes = r.mtu_bytes.val)
    (htot : c.sender.totalBytes = r.total_bytes.val)
    (hw : c.reorderPackets = r.reorder_packets.val)
    (hr : ReceiverInv r) (psn size : U64) (ce : Bool)
    {out : SelectiveReceiveOutcome} {r' : RoceSelectiveReceiverState} {hdr : RoceSelectiveAckHeader}
    (hrun : receive_selective r psn size ce = ok (some out, r'))
    (hrep : out.reply = some hdr) :
    ∃ trigU sackBaseU,
      decode_trigger_ord r'.expected_ord hdr.trigger_offset r'.reorder_packets = ok (some trigU) ∧
      U64.checked_add r'.expected_ord (core.convert.num.FromU64U16.from hdr.sack_offset) = some sackBaseU ∧
      legal_ack_anchor r'.expected_ord trigU sackBaseU r'.high_ord r'.reorder_packets = ok true := by
  obtain ⟨out0, r0, hrun0, hrel⟩ := receive_selective_refines hmtu htot hw hr psn size ce
  rw [hrun, Result.ok.injEq] at hrun0
  cases hrun0
  cases hspec : onData c.sender.mtuBytes c.sender.totalBytes c.reorderPackets (receiverState r) ⟨psn.val, size.val, ce⟩ with
  | none => rw [hspec] at hrel; exact False.elim hrel
  | some specRes =>
    rw [hspec] at hrel
    obtain ⟨hr', hrw, hst', _, _, hrep_rel⟩ := hrel
    rw [hrep] at hrep_rel
    cases hsrep : specRes.reply with
    | none => rw [hsrep] at hrep_rel; exact False.elim hrep_rel
    | some ack =>
      rw [hsrep] at hrep_rel
      have hleg := legalAckAnchor_of_onData hc (validReceiverState_of_ReceiverInv hmtu htot hw hr) hspec hsrep
      have hexp : r'.expected_ord.val = specRes.state.expectedOrd := by rw [← hst']; rfl
      have hhigh : r'.high_ord.val = specRes.state.highOrd := by rw [← hst']; rfl
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hrep_rel
      have hleg' : legalAckAnchor r'.expected_ord.val ack.triggerOrd ack.sackBaseOrd r'.high_ord.val r'.reorder_packets.val = true := by
        rw [hexp, ← h1, hhigh, hrw, ← hw]; exact hleg
      simp only [legalAckAnchor, Bool.and_eq_true, decide_eq_true_eq] at hleg'
      obtain ⟨dec, hdec, hdec_spec⟩ := decode_trigger_ord_refines r'.expected_ord hdr.trigger_offset r'.reorder_packets hr'.2.2.2.1
      have htr_lt : ack.triggerOrd < 2 ^ 64 := Nat.lt_trans hleg'.1.1.1.1.2 (u64_lt r'.high_ord)
      have htr_le_max : ack.triggerOrd ≤ U64.max := by rw [u64_max_val]; omega
      cases dec with
      | none =>
        exfalso
        rcases hdec_spec with hc1 | hc2 | hc3 | hc4 <;> omega
      | some trigU =>
        have vtrig : trigU.val = ack.triggerOrd := by omega
        have hso : (core.convert.num.FromU64U16.from hdr.sack_offset).val = hdr.sack_offset.val := by
          simp only [core.convert.num.FromU64U16.from, UScalar.val, BitVec.toNat_setWidth,
            UScalarTy.U64_numBits_eq]
          change hdr.sack_offset.val % 2 ^ 64 = hdr.sack_offset.val
          have := U16.le_max hdr.sack_offset; exact Nat.mod_eq_of_lt (by omega)
        have hsb_fit : r'.expected_ord.val + hdr.sack_offset.val < 2 ^ 64 := by
          have hs_le : ack.sackBaseOrd ≤ r'.high_ord.val := by
            simp only [onData] at hspec
            split at hspec
            · simp at hspec
            · split at hspec
              · cases hspec; simp at hsrep
              · split at hspec
                · cases hspec; simp at hsrep
                · split at hspec
                  · cases hspec; simp only [Option.some.injEq] at hsrep; subst hsrep
                    simp only [sackAnchor] at *; omega
                  · split at hspec
                    · cases hspec; simp only [Option.some.injEq] at hsrep; subst hsrep
                      simp only [sackAnchor] at *; omega
                    · cases hspec; simp only [Option.some.injEq] at hsrep; subst hsrep
                      simp only [sackAnchor] at *; omega
          have hhi_lt := u64_lt r'.high_ord
          omega
        have hadd : ∃ sbU, U64.checked_add r'.expected_ord (core.convert.num.FromU64U16.from hdr.sack_offset) = some sbU ∧
            sbU.val = ack.sackBaseOrd := by
          have hadd_ok : r'.expected_ord.val + (core.convert.num.FromU64U16.from hdr.sack_offset).val ≤ U64.max := by
            rw [hso, u64_max_val]; omega
          obtain ⟨sbU, hsbU, vsbU⟩ := success (U64.add_spec (x := r'.expected_ord)
            (y := core.convert.num.FromU64U16.from hdr.sack_offset) hadd_ok)
          refine ⟨sbU, ?_, by rw [vsbU, hso]; omega⟩
          simp only [U64.checked_add, core.num.checked_add_UScalar, hsbU, Option.ofResult, Result.match.ok]
        obtain ⟨sbU, hsbU, vsbU⟩ := hadd
        refine ⟨trigU, sbU, hdec, hsbU, ?_⟩
        rw [legal_ack_anchor_refines, vtrig, vsbU]
        congr 1
        simp only [legalAckAnchor, Bool.and_eq_true, decide_eq_true_eq]
        exact hleg'

/-- Any `DuplicateAck`, `OutOfWindowDrop`, or `OldDuplicateDrop` from shipped
`receive_selective` credits zero frontier bytes (`frontier_advance = 0`). -/
theorem receive_selective_duplicate_zero_frontier {c : Config} {r : RoceSelectiveReceiverState}
    (hmtu : c.sender.mtuBytes = r.mtu_bytes.val)
    (htot : c.sender.totalBytes = r.total_bytes.val)
    (hw : c.reorderPackets = r.reorder_packets.val)
    (hr : ReceiverInv r) (psn size : U64) (ce : Bool)
    {out : SelectiveReceiveOutcome} {r' : RoceSelectiveReceiverState}
    (hrun : receive_selective r psn size ce = ok (some out, r'))
    (hact : out.action ≠ .Ack) :
    out.frontier_advance = 0#u64 := by
  obtain ⟨out0, r0, hrun0, hrel⟩ := receive_selective_refines hmtu htot hw hr psn size ce
  rw [hrun, Result.ok.injEq] at hrun0
  cases hrun0
  cases hspec : onData c.sender.mtuBytes c.sender.totalBytes c.reorderPackets (receiverState r) ⟨psn.val, size.val, ce⟩ with
  | none => rw [hspec] at hrel; exact False.elim hrel
  | some specRes =>
    rw [hspec] at hrel
    obtain ⟨_, _, _, hact_eq, hadv_eq, _⟩ := hrel
    have hnot_ack : specRes.action ≠ .ack := by
      intro h; rw [h] at hact_eq; cases h0 : out.action <;> simp [receiverAction, h0] at hact_eq hact
    have hz : specRes.frontierAdvance = 0 := by
      simp only [onData] at hspec
      split at hspec
      · simp at hspec
      · split at hspec
        · cases hspec; rfl
        · split at hspec
          · cases hspec; rfl
          · split at hspec
            · cases hspec; rfl
            · split at hspec
              · cases hspec; rfl
              · cases hspec; dsimp only at hnot_ack ⊢
                split at hnot_ack
                · exact absurd rfl hnot_ack
                · rename_i hne; simp [hne]
    exact (UScalar.eq_equiv out.frontier_advance 0#u64).mpr (by rw [hadv_eq, hz]; rfl)

end SelectiveProof
