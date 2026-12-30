import Proof.Selective.Settle

/-!
# The receiver and the packets of a selective flow in the first state of a run

`validate::selective::receiver` refuses a receiver that does not fit its sender, and `validate::selective::packet` a packet that no
step of the two could have sent.
-/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce
  RustTime.roce_selective RustTime.validate RustTime.validate.selective SelectiveSpec
open RoceProof (senderConfig)

/-! ## Helpers -/

private theorem ok_err_ne_ok {α β : Type _} {e : β} {x : α}
    (h : ok (core.result.Result.Err e) = ok (core.result.Result.Ok x)) : False := by
  rw [Result.ok.injEq] at h; cases h

private theorem ok_false_ne_true (h : ok false = ok true) : False := by
  rw [Result.ok.injEq] at h; cases h

private theorem fromU64U32_val (x : U32) : (core.convert.num.FromU64U32.from x).val = x.val := by
  simp only [core.convert.num.FromU64U32.from, UScalar.val, BitVec.toNat_setWidth,
    UScalarTy.U64_numBits_eq]
  change x.val % 2 ^ 64 = x.val
  have hx := x.hBounds; simp only [UScalarTy.U32_numBits_eq] at hx
  exact Nat.mod_eq_of_lt (by omega)

private theorem u64_add_ok_le {x y z : U64} (h : x + y = ok z) : x.val + y.val ≤ U64.max := by
  by_contra hbig
  have hfail : x + y = fail .integerOverflow := by
    simp only [HAdd.hAdd, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt]
    have hge : ¬ x.val + y.val < 18446744073709551616 := by
      rw [U64.max_eq] at hbig; omega
    simp [Add.add, hge]
  rw [hfail] at h
  have hm := congrArg Result.match h
  simp [Result.match.fail, Result.match.ok] at hm

private theorem min_selective_ack_size_val : MIN_SELECTIVE_ACK_SIZE_BYTES.val = minAckSizeBytes := by
  unfold MIN_SELECTIVE_ACK_SIZE_BYTES minAckSizeBytes; rfl

theorem max_reorder_packets_val : MAX_REORDER_PACKETS.val = maxReorderPackets := by
  unfold MAX_REORDER_PACKETS maxReorderPackets; rfl

/-! ## Unconditional soundness of `ring_zero_outside` when returning `ok true` -/

theorem ring_zero_outside_sound (words : Slice U64) (lo hi : U64)
    (hlen : words.length ≤ 510)
    (h : ring_zero_outside words lo hi = ok true) :
    RingInv words lo.val hi.val := by
  unfold ring_zero_outside at h
  by_cases hempty : words.length = 0
  · have hb : core.slice.Slice.is_empty words = ok true := by
      simp [core.slice.Slice.is_empty, hempty]
    simp only [hb, bind_ok, ↓reduceIte] at h
    exact False.elim (ok_false_ne_true h)
  · have hpos : 0 < words.length := by omega
    have hb : core.slice.Slice.is_empty words = ok false := by
      simp [core.slice.Slice.is_empty, hempty]
    have hcnt : (UScalar.cast .U64 (Slice.len words)).val = words.length := by
      rw [UScalar.cast_val_eq, Slice.len_val, UScalarTy.U64_numBits_eq]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨tbits, htbits, vtbits⟩ := success (U64.mul_spec
      (x := UScalar.cast .U64 (Slice.len words)) (y := 64#u64)
      (by rw [hcnt, show (64#u64).val = 64 from rfl, U64.max_eq]; omega))
    rw [hcnt, show (64#u64).val = 64 from rfl] at vtbits
    simp only [hb, bind_ok, Bool.false_eq_true, ↓reduceIte, lift, htbits, UScalar.lt_equiv] at h
    by_cases hlt : hi.val < lo.val
    · simp only [hlt, ↓reduceIte] at h; exact False.elim (ok_false_ne_true h)
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨span, hspan, vspan, _⟩ := success (U64.sub_spec (x := hi) (y := lo) (by omega))
      simp only [hspan, bind_ok, vtbits, vspan] at h
      by_cases hgt : words.length * 64 < hi.val - lo.val
      · simp only [hgt, ↓reduceIte] at h; exact False.elim (ok_false_ne_true h)
      · simp only [hgt, ↓reduceIte] at h
        obtain ⟨outb, houtb, voutb, _⟩ := success (U64.sub_spec (x := tbits) (y := span) (by omega))
        rw [vtbits, vspan] at voutb
        simp only [houtb, bind_ok, UScalar.eq_equiv, voutb, show (0#u64).val = 0 from rfl] at h
        by_cases hout0 : words.length * 64 - (hi.val - lo.val) = 0
        · have hfit : lo.val + words.length * 64 ≤ U64.max := by
            have := u64_lt hi; rw [u64_max_val]; omega
          obtain ⟨b, hb_run, hb_iff⟩ := ring_zero_outside_refines words lo hi hlen hfit
          unfold ring_zero_outside at hb_run
          simp only [hb, bind_ok, Bool.false_eq_true, ↓reduceIte, lift, htbits, UScalar.lt_equiv,
            hlt, hspan, vtbits, vspan, hgt, houtb, UScalar.eq_equiv, voutb,
            show (0#u64).val = 0 from rfl, hout0] at hb_run
          rw [Result.ok.injEq] at hb_run
          exact hb_iff.mp hb_run.symm
        · simp only [hout0, ↓reduceIte] at h
          obtain ⟨endU, hadd, hloop⟩ := CardProof.ran h
          have hadd_le := u64_add_ok_le hadd
          have hfit : lo.val + words.length * 64 ≤ U64.max := by omega
          obtain ⟨b, hb_run, hb_iff⟩ := ring_zero_outside_refines words lo hi hlen hfit
          unfold ring_zero_outside at hb_run
          simp only [hb, bind_ok, Bool.false_eq_true, ↓reduceIte, lift, htbits, UScalar.lt_equiv,
            hlt, hspan, vtbits, vspan, hgt, houtb, UScalar.eq_equiv, voutb,
            show (0#u64).val = 0 from rfl, hout0, hadd, hloop] at hb_run
          rw [Result.ok.injEq] at hb_run
          exact hb_iff.mp hb_run.symm

theorem bitmaps_disjoint_sound (a b : Slice U64)
    (h : bitmaps_disjoint a b = ok true) : SliceDisjoint a b := by
  obtain ⟨ok_, hok, hiff⟩ := bitmaps_disjoint_refines a b
  rw [h, Result.ok.injEq] at hok
  exact hiff.mp hok.symm

/-! ## `validate.selective.receiver` -/

theorem validate_selective_receiver_admits {r : RoceGenerator} {s : RoceSelectiveSenderState}
    {peer : RoceSelectiveReceiverState}
    (hmtu : 0 < r.pacer.mtu_bytes.val) (htot : 0 < r.pacer.total_bytes.val)
    (hw1 : 1 ≤ s.reorder_packets.val) (hw2 : s.reorder_packets.val ≤ maxReorderPackets)
    (hval : validate.selective.receiver r s peer = ok (.Ok ())) :
    ReceiverInv peer ∧
    validReceiverState (selectiveConfig r s peer.ack_size_bytes.val) (receiverState peer) = true ∧
    peer.total_bytes = r.pacer.total_bytes ∧
    peer.mtu_bytes = r.pacer.mtu_bytes ∧
    peer.reorder_packets = s.reorder_packets ∧
    peer.ack_size_bytes.val ≥ minAckSizeBytes ∧
    s.una_ord.val ≤ peer.expected_ord.val ∧
    peer.high_ord.val ≤ s.high_ord.val := by
  unfold validate.selective.receiver at hval
  obtain ⟨tp, htp, vtp⟩ := total_packets_refines r.pacer.mtu_bytes r.pacer.total_bytes hmtu
  simp only [htp, bind_ok] at hval
  have htot_eq : peer.total_bytes = r.pacer.total_bytes := by
    by_contra hne
    have hne' : (peer.total_bytes != r.pacer.total_bytes) = true := by simp [hne]
    simp only [hne', ↓reduceIte] at hval; exact ok_err_ne_ok hval
  have hmtu_eq : peer.mtu_bytes = r.pacer.mtu_bytes := by
    by_contra hne
    have hne' : (peer.mtu_bytes != r.pacer.mtu_bytes) = true := by simp [hne]
    simp only [htot_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hne'] at hval
    exact ok_err_ne_ok hval
  have hw_eq : peer.reorder_packets = s.reorder_packets := by
    by_contra hne
    have hne' : (peer.reorder_packets != s.reorder_packets) = true := by simp [hne]
    simp only [htot_eq, hmtu_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hne'] at hval
    exact ok_err_ne_ok hval
  simp only [htot_eq, hmtu_eq, hw_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    UScalar.lt_equiv, min_selective_ack_size_val] at hval
  have hack_sz : peer.ack_size_bytes.val ≥ minAckSizeBytes := by
    by_contra hlt
    have hlt' : peer.ack_size_bytes.val < minAckSizeBytes := by omega
    simp only [hlt', ↓reduceIte] at hval; exact ok_err_ne_ok hval
  have hnot_sz : ¬ peer.ack_size_bytes.val < minAckSizeBytes := by omega
  obtain ⟨bw, hbw_run, vbw⟩ := bitmap_words_refines s.reorder_packets hw2
  simp only [hnot_sz, ↓reduceIte, hbw_run, bind_ok] at hval
  have hlen : peer.received.length = bitmapWords s.reorder_packets.val := by
    by_contra hne
    have hne' : (Slice.len peer.received != bw) = true := by simp [bne_iff_ne, vbw, hne]
    simp only [hne', ↓reduceIte] at hval; exact ok_err_ne_ok hval
  have hlen_f : (Slice.len peer.received != bw) = false := by simp [UScalar.eq_equiv, vbw, hlen]
  simp only [hlen_f, Bool.false_eq_true, ↓reduceIte, vtp] at hval
  have hle_eh : peer.expected_ord.val ≤ peer.high_ord.val := by
    by_contra hgt
    have hlt : peer.high_ord.val < peer.expected_ord.val := by omega
    simp only [hlt, ↓reduceIte] at hval; exact ok_err_ne_ok hval
  have hle_tp : peer.high_ord.val ≤ totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val := by
    by_contra hgt
    have h1 : ¬ peer.high_ord.val < peer.expected_ord.val := by omega
    have h2 : totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val < peer.high_ord.val := by omega
    simp only [h1, h2, ↓reduceIte] at hval; exact ok_err_ne_ok hval
  obtain ⟨diff, hdiff, vdiff, _⟩ := success (U64.sub_spec (x := peer.high_ord) (y := peer.expected_ord) hle_eh)
  have hw64 := fromU64U32_val s.reorder_packets
  simp only [show ¬ peer.high_ord.val < peer.expected_ord.val by omega,
    show ¬ totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val < peer.high_ord.val by omega,
    ↓reduceIte, hdiff, lift, bind_ok, vdiff, hw64] at hval
  have hspan : peer.high_ord.val - peer.expected_ord.val ≤ s.reorder_packets.val := by
    by_contra hgt
    have h2 : s.reorder_packets.val < peer.high_ord.val - peer.expected_ord.val := by omega
    simp only [h2, ↓reduceIte] at hval; exact ok_err_ne_ok hval
  obtain ⟨expPsn, hexpPsn, vexpPsn⟩ := frontier_bytes_refines r.pacer.mtu_bytes r.pacer.total_bytes peer.expected_ord hmtu
  simp only [show ¬ s.reorder_packets.val < peer.high_ord.val - peer.expected_ord.val by omega,
    ↓reduceIte, hexpPsn, bind_ok] at hval
  have hpsn_eq : peer.expected_psn.val = frontierBytes r.pacer.mtu_bytes.val r.pacer.total_bytes.val peer.expected_ord.val := by
    by_contra hne
    have hne' : (peer.expected_psn != expPsn) = true := by simp [bne_iff_ne, vexpPsn, hne]
    simp only [hne', ↓reduceIte] at hval; exact ok_err_ne_ok hval
  have hpsn_f : (peer.expected_psn != expPsn) = false := by simp [UScalar.eq_equiv, vexpPsn, hpsn_eq]
  simp only [hpsn_f, Bool.false_eq_true, ↓reduceIte] at hval
  have huna_le : s.una_ord.val ≤ peer.expected_ord.val := by
    by_contra hlt
    simp only [show peer.expected_ord.val < s.una_ord.val by omega, ↓reduceIte] at hval
    exact ok_err_ne_ok hval
  have hhi_le_s : peer.high_ord.val ≤ s.high_ord.val := by
    by_contra hgt
    simp only [show ¬ peer.expected_ord.val < s.una_ord.val by omega,
      show s.high_ord.val < peer.high_ord.val by omega, ↓reduceIte] at hval
    exact ok_err_ne_ok hval
  simp only [show ¬ peer.expected_ord.val < s.una_ord.val by omega,
    show ¬ s.high_ord.val < peer.high_ord.val by omega, ↓reduceIte] at hval
  have hbw_b := bitmapWords_bounds hw1 hw2
  have hring_and_top :
      RingInv peer.received
        (if peer.expected_ord.val < peer.high_ord.val then peer.expected_ord.val + 1 else peer.expected_ord.val)
        peer.high_ord.val ∧
      (peer.expected_ord.val = peer.high_ord.val ∨
        mem (peer.high_ord.val - 1) (sliceSet peer.received peer.expected_ord.val peer.high_ord.val) = true) := by
    by_cases hlt : peer.expected_ord.val < peer.high_ord.val
    · obtain ⟨loU, hloU, vloU⟩ := success (U64.add_spec (x := peer.expected_ord) (y := 1#u64) (by
        have := u64_lt peer.high_ord; rw [u64_max_val, show (1#u64).val = 1 from rfl]; omega))
      rw [show (1#u64).val = 1 from rfl] at vloU
      simp only [hlt, ↓reduceIte, hloU, bind_ok] at hval
      obtain ⟨b, hrz, hval⟩ := CardProof.ran hval
      cases b with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at hval; exact False.elim (ok_err_ne_ok hval)
      | true =>
        have hring := ring_zero_outside_sound peer.received loU peer.high_ord (by omega) hrz
        rw [vloU] at hring
        obtain ⟨topU, htopU, vtopU, _⟩ := success (U64.sub_spec (x := peer.high_ord) (y := 1#u64) (by
          rw [show (1#u64).val = 1 from rfl]; omega))
        rw [show (1#u64).val = 1 from rfl] at vtopU
        simp only [↓reduceIte, htopU, bind_ok,
          ring_test_refines peer.received topU hring.1 hring.2.1] at hval
        have hbit : sliceBit peer.received ((topU.val / 64) % peer.received.length) (topU.val % 64) = true := by
          cases hb : sliceBit peer.received ((topU.val / 64) % peer.received.length) (topU.val % 64)
          · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hval; exact False.elim (ok_err_ne_ok hval)
          · rfl
        refine ⟨by simp only [hlt, ↓reduceIte]; exact hring, Or.inr ?_⟩
        rw [mem_sliceSet _ _ _ _ hring.1, ← vtopU, hbit]
        simp [show peer.expected_ord.val ≤ topU.val by omega, show topU.val < peer.high_ord.val by omega]
    · simp only [hlt, ↓reduceIte, bind_ok] at hval
      obtain ⟨b, hrz, hval⟩ := CardProof.ran hval
      cases b with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at hval; exact False.elim (ok_err_ne_ok hval)
      | true =>
        exact ⟨by simp only [hlt, ↓reduceIte]; exact ring_zero_outside_sound peer.received peer.expected_ord peer.high_ord (by omega) hrz,
          Or.inl (by omega)⟩
  have hinv : ReceiverInv peer :=
    ⟨by rw [hmtu_eq]; exact hmtu, by rw [htot_eq]; exact htot,
     by rw [hw_eq]; exact hw1, by rw [hw_eq]; exact hw2, by rw [hw_eq]; exact hlen,
     hle_eh, by rw [hmtu_eq, htot_eq, hw_eq]; exact Nat.le_min.mpr ⟨by omega, hle_tp⟩,
     by rw [hmtu_eq, htot_eq]; exact hpsn_eq, hring_and_top.1, hring_and_top.2⟩
  refine ⟨hinv, validReceiverState_of_ReceiverInv (by simp [selectiveConfig, senderConfig, hmtu_eq])
    (by simp [selectiveConfig, senderConfig, htot_eq]) (by simp [selectiveConfig, hw_eq]) hinv,
    htot_eq, hmtu_eq, hw_eq, hack_sz, huna_le, hhi_le_s⟩

/-! ## `validate.selective.packet`

`first_` is the first time of the image and `ack` belongs to the ACK of a pair with NSCC. For such a pair (`controlled`) the validator
also refuses the plain ACK and each packet that has left after `first_`. The theorems hold for every pair. -/

private def withNscc : RoceCongestionControl → Bool
  | .Nscc => true
  | _ => false

private theorem controlled (x : RoceCongestionControl) :
    RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq x .Nscc = ok (withNscc x) := by
  cases x <;> simp [RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq, RoceCongestionControl.read_discriminant,
    withNscc]

section
variable {c d a : Prop} [Decidable c] [Decidable d] [Decidable a] {e e' : validate.qp.PacketRefusal}
  {x : Result (core.result.Result Unit validate.qp.PacketRefusal)}

/-- The test of the time comes before the tests of every pair. -/
private theorem in_time (h : (if c then (if a then ok (.Err e) else x) else x) = ok (.Ok ())) : x = ok (.Ok ()) := by
  split at h
  · split at h
    · exact False.elim (ok_err_ne_ok h)
    · exact h
  · exact h

private theorem in_time_cut (h : (if c then (if d then (if a then ok (.Err e) else x) else ok (.Err e')) else x) = ok (.Ok ())) :
    x = ok (.Ok ()) := by
  split at h
  · split at h
    · split at h
      · exact False.elim (ok_err_ne_ok h)
      · exact h
    · exact False.elim (ok_err_ne_ok h)
  · exact h

private theorem plain (h : (if c then ok (.Err e) else x) = ok (.Ok ())) : x = ok (.Ok ()) := by
  split at h
  · exact False.elim (ok_err_ne_ok h)
  · exact h

end

theorem validate_selective_packet_rejects_legacy_feedback
    (pkt : PacketDescriptor) (g : FlowGeneratorState) (r : RoceGenerator)
    (s : RoceSelectiveSenderState) (peer : RoceSelectiveReceiverState)
    (cfg : Option trim.TrimConfig) (first_ : U64) (ack : Option (U64 × Bool)) (hkind : g.kind = .Roce r)
    (hlegacy : (∃ h, pkt.kind = .RoceAck h) ∨ (∃ h, pkt.kind = .RoceNack h)) :
    validate.selective.packet pkt g s peer cfg first_ ack = ok (.Err validate.qp.PacketRefusal.Inconsistent) := by
  unfold validate.selective.packet
  rw [hkind]
  rcases hlegacy with ⟨h, hp⟩ | ⟨h, hp⟩ <;> simp [hp, controlled]

theorem validate_selective_packet_admits_data
    {pkt : PacketDescriptor} {g : FlowGeneratorState} {r : RoceGenerator}
    {s : RoceSelectiveSenderState} {peer : RoceSelectiveReceiverState} {hdr : RoceDataHeader}
    (cfg : Option trim.TrimConfig) (first_ : U64) (ack : Option (U64 × Bool))
    (hkind : g.kind = .Roce r) (hpk : pkt.kind = .RoceData hdr)
    (hmtu : 0 < r.pacer.mtu_bytes.val)
    (hval : validate.selective.packet pkt g s peer cfg first_ ack = ok (.Ok ())) :
    validDataPacket r.pacer.mtu_bytes.val r.pacer.total_bytes.val hdr.psn.val pkt.size_bytes.val = true ∧
    hdr.psn.val / r.pacer.mtu_bytes.val < s.high_ord.val := by
  unfold validate.selective.packet at hval
  simp only [hkind, hpk, controlled, valid_data_packet_refines, bind_ok] at hval
  replace hval := in_time hval
  by_cases hvd : validDataPacket r.pacer.mtu_bytes.val r.pacer.total_bytes.val hdr.psn.val pkt.size_bytes.val = true
  · obtain ⟨q, hq, vq⟩ := success (U64.div_spec (x := hdr.psn) (y := r.pacer.mtu_bytes) (by omega))
    simp only [hvd, ↓reduceIte, hq, bind_ok, ge_iff_le, UScalar.le_equiv, vq] at hval
    have hlt : hdr.psn.val / r.pacer.mtu_bytes.val < s.high_ord.val := by
      by_contra hge
      simp only [show s.high_ord.val ≤ hdr.psn.val / r.pacer.mtu_bytes.val by omega, ↓reduceIte] at hval
      exact ok_err_ne_ok hval
    exact ⟨hvd, hlt⟩
  · simp only [hvd] at hval; exact False.elim (ok_err_ne_ok hval)

theorem validate_selective_packet_admits_ack
    {pkt : PacketDescriptor} {g : FlowGeneratorState} {r : RoceGenerator}
    {s : RoceSelectiveSenderState} {peer : RoceSelectiveReceiverState} {hdr : RoceSelectiveAckHeader}
    (cfg : Option trim.TrimConfig) (first_ : U64) (ack : Option (U64 × Bool))
    (hkind : g.kind = .Roce r) (hpk : pkt.kind = .RoceSelectiveAck hdr)
    (hmtu : 0 < r.pacer.mtu_bytes.val) (hw2 : s.reorder_packets.val ≤ maxReorderPackets)
    (hval : validate.selective.packet pkt g s peer cfg first_ ack = ok (.Ok ())) :
    pkt.size_bytes = peer.ack_size_bytes ∧
    hdr.acknowledgment.val ≤ peer.expected_psn.val ∧
    ∃ cackU trigU sackBaseU,
      cackU.val = ordOfFrontier r.pacer.mtu_bytes.val r.pacer.total_bytes.val hdr.acknowledgment.val ∧
      decode_trigger_ord cackU hdr.trigger_offset s.reorder_packets = ok (some trigU) ∧
      U64.checked_add cackU (core.convert.num.FromU64U16.from hdr.sack_offset) = some sackBaseU ∧
      legalAckAnchor cackU.val trigU.val sackBaseU.val s.high_ord.val s.reorder_packets.val = true := by
  unfold validate.selective.packet at hval
  simp only [hkind, hpk, controlled, bind_ok] at hval
  replace hval := plain hval
  have hsz : pkt.size_bytes = peer.ack_size_bytes := by
    by_contra hne
    have hne' : (pkt.size_bytes != peer.ack_size_bytes) = true := by simp [hne]
    simp only [hne', ↓reduceIte] at hval; exact ok_err_ne_ok hval
  simp only [hsz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hval
  obtain ⟨b, _, hval⟩ := CardProof.ran hval
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at hval; exact False.elim (ok_err_ne_ok hval)
  | true =>
    simp only [↓reduceIte, gt_iff_lt, UScalar.lt_equiv] at hval
    have hle : hdr.acknowledgment.val ≤ peer.expected_psn.val := by
      by_contra hgt
      simp only [show peer.expected_psn.val < hdr.acknowledgment.val by omega, ↓reduceIte] at hval
      exact ok_err_ne_ok hval
    obtain ⟨cackU, hcack, vcack⟩ := ord_of_frontier_refines r.pacer.mtu_bytes r.pacer.total_bytes hdr.acknowledgment hmtu
    obtain ⟨dec, hdec, _⟩ := decode_trigger_ord_refines cackU hdr.trigger_offset s.reorder_packets hw2
    simp only [show ¬ peer.expected_psn.val < hdr.acknowledgment.val by omega,
      ↓reduceIte, hcack, hdec, bind_ok] at hval
    cases dec with
    | none => exact False.elim (ok_err_ne_ok hval)
    | some trigU =>
      simp only [lift, bind_ok] at hval
      cases hadd : U64.checked_add cackU (core.convert.num.FromU64U16.from hdr.sack_offset) with
      | none => rw [hadd] at hval; exact False.elim (ok_err_ne_ok hval)
      | some sackBaseU =>
        rw [hadd] at hval
        simp only [legal_ack_anchor_refines, bind_ok] at hval
        have hleg : legalAckAnchor cackU.val trigU.val sackBaseU.val s.high_ord.val s.reorder_packets.val = true := by
          cases hl : legalAckAnchor cackU.val trigU.val sackBaseU.val s.high_ord.val s.reorder_packets.val
          · simp only [hl, Bool.false_eq_true, ↓reduceIte] at hval; exact False.elim (ok_err_ne_ok hval)
          · rfl
        exact ⟨hsz, hle, cackU, trigU, sackBaseU, vcack, hdec, hadd, hleg⟩

/-- A header must name a sent packet. For a short last packet the
descriptor cannot claim bytes that were never sent. -/
theorem validate_selective_packet_admits_header
    {pkt : PacketDescriptor} {g : FlowGeneratorState} {r : RoceGenerator}
    {s : RoceSelectiveSenderState} {peer : RoceSelectiveReceiverState} {hdr : RoceTrimmedHeader}
    {cfg : Option trim.TrimConfig} {first_ : U64} {ack : Option (U64 × Bool)}
    (hkind : g.kind = .Roce r) (hpk : pkt.kind = .RoceTrimmed hdr)
    (hmtu : 0 < r.pacer.mtu_bytes.val)
    (hval : validate.selective.packet pkt g s peer cfg first_ ack = ok (.Ok ())) :
    ∃ c, cfg = some c ∧ hdr.psn.val < r.pacer.total_bytes.val ∧
      hdr.psn.val % r.pacer.mtu_bytes.val = 0 ∧
      hdr.psn.val / r.pacer.mtu_bytes.val < s.high_ord.val ∧
      pkt.size_bytes.val = min c.size_bytes.val (r.pacer.total_bytes.val - hdr.psn.val) := by
  unfold validate.selective.packet at hval
  cases cfg with
  | none => simp [hkind, hpk, controlled] at hval
  | some c =>
    simp only [hkind, hpk, controlled, bind_ok] at hval
    replace hval := in_time hval
    simp only [ge_iff_le, UScalar.le_equiv] at hval
    have lt : hdr.psn.val < r.pacer.total_bytes.val := by
      by_contra h
      simp [show r.pacer.total_bytes.val ≤ hdr.psn.val by omega] at hval
    obtain ⟨rem, hr, vr⟩ := success (U64.rem_spec (x := hdr.psn) (y := r.pacer.mtu_bytes) (by omega))
    obtain ⟨div, hd, vd⟩ := success (U64.div_spec (x := hdr.psn) (y := r.pacer.mtu_bytes) (by omega))
    obtain ⟨left, hs, vs, _⟩ := success (U64.sub_spec (x := r.pacer.total_bytes) (y := hdr.psn) (by omega))
    refine ⟨c, rfl, lt, ?_⟩
    simp [Nat.not_le.mpr lt, hr, hd, hs, lift, ite_eq_iff, bne_iff_ne,
      UScalar.eq_equiv, vr, vd, vs] at hval
    exact hval

private def fromTrim : RoceNackReason → Bool
  | .Missing => false
  | _ => true

private theorem fromTrim_spec (r : RoceNackReason) :
    core.cmp.PartialEq.ne.trait_default RoceNackReason.Insts.CoreCmpPartialEqRoceNackReason
      r .Missing = ok (fromTrim r) := by
  cases r <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    RoceNackReason.Insts.CoreCmpPartialEqRoceNackReason.eq, fromTrim] <;> decide

theorem validate_selective_packet_admits_nack
    {pkt : PacketDescriptor} {g : FlowGeneratorState} {r : RoceGenerator}
    {s : RoceSelectiveSenderState} {peer : RoceSelectiveReceiverState} {hdr : RoceSelectiveNackHeader}
    (cfg : Option trim.TrimConfig) (first_ : U64) (ack : Option (U64 × Bool))
    (hkind : g.kind = .Roce r) (hpk : pkt.kind = .RoceSelectiveNack hdr)
    (hmtu : 0 < r.pacer.mtu_bytes.val)
    (hval : validate.selective.packet pkt g s peer cfg first_ ack = ok (.Ok ())) :
    pkt.size_bytes = peer.ack_size_bytes ∧
    hdr.acknowledgment.val < r.pacer.total_bytes.val ∧
    hdr.acknowledgment.val % r.pacer.mtu_bytes.val = 0 ∧
    hdr.acknowledgment.val / r.pacer.mtu_bytes.val < s.high_ord.val ∧
    (match hdr.reason with
     | .Missing => hdr.retransmission = false
     | _ => cfg.isSome ∧ hdr.acknowledged_bytes.val =
         min r.pacer.mtu_bytes.val (r.pacer.total_bytes.val - hdr.acknowledgment.val)) := by
  unfold validate.selective.packet at hval
  simp only [hkind, hpk, controlled, bind_ok] at hval
  have hsz : pkt.size_bytes = peer.ack_size_bytes := by
    by_contra hne
    have hne' : (pkt.size_bytes != peer.ack_size_bytes) = true := by simp [hne]
    simp only [hne', ↓reduceIte] at hval; exact ok_err_ne_ok hval
  simp only [hsz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, fromTrim_spec, bind_ok] at hval
  replace hval := in_time_cut hval
  simp only [ge_iff_le, UScalar.le_equiv] at hval
  have hlt : hdr.acknowledgment.val < r.pacer.total_bytes.val := by
    by_contra hge
    simp only [show r.pacer.total_bytes.val ≤ hdr.acknowledgment.val by omega, ↓reduceIte] at hval
    exact ok_err_ne_ok hval
  obtain ⟨rem, hr, vr⟩ := success (U64.rem_spec (x := hdr.acknowledgment) (y := r.pacer.mtu_bytes) (by omega))
  obtain ⟨div, hd, vd⟩ := success (U64.div_spec (x := hdr.acknowledgment) (y := r.pacer.mtu_bytes) (by omega))
  obtain ⟨left, hs, vs, _⟩ := success (U64.sub_spec (x := r.pacer.total_bytes) (y := hdr.acknowledgment) (by omega))
  refine ⟨hsz, hlt, ?_⟩
  cases reason : hdr.reason <;> cases retrans : hdr.retransmission <;>
    simp [reason, retrans, fromTrim, Option.isSome_iff_ne_none, Nat.not_le.mpr hlt, core.option.Option.is_none, hr, hd, hs, lift,
      ite_eq_iff, bne_iff_ne, UScalar.eq_equiv, vr, vd, vs] at hval ⊢ <;>
    grind

end SelectiveProof
