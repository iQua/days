import Proof.Selective.Sender

/-!
# Checkpoint admission and cut preservation for R25 selective recovery

Proves `validate.selective.{state, timeout, receiver, unreleased, packet}` in `RustTime`
enforce `SenderInv`, `ReceiverInv`, `validReceiverState`, exact single-timer ownership,
unreleased gated-stage initial state, and in-flight selective packet validity across cuts.
-/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce
  RustTime.roce_selective RustTime.validate RustTime.validate.selective SelectiveSpec
open PfcControl.Grid (senderConfig status)

/-! ## Local monadic and scalar admission helpers -/

private theorem bind_eq_ok {α β : Type u} {m : Result α} {f : α → Result β} {b : β}
    (h : (do let a ← m; f a) = ok b) : ∃ a, m = ok a ∧ f a = ok b := by
  cases hm : m.match with
  | ok a =>
    have hok : m = ok a := Result.match.isOk.mp hm
    rw [hok, bind_ok] at h
    exact ⟨a, hok, h⟩
  | vis e k =>
    have hvis : m = Result.vis e k := Result.match.isVis.mp hm
    rw [hvis, bind_vis] at h
    have hm' := congrArg Result.match h
    simp [Result.match.vis, Result.match.ok] at hm'
  | div =>
    have hdiv : m = Result.div := Result.match.isDiv.mp hm
    rw [hdiv, bind_div] at h
    have hm' := congrArg Result.match h
    simp [Result.match.div, Result.match.ok] at hm'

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

private theorem u32_max_const_val : core.num.U32.MAX.val = U32.max := by
  unfold core.num.U32.MAX; rw [U32.max_eq]; rfl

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

private theorem max_reorder_packets_val : MAX_REORDER_PACKETS.val = maxReorderPackets := by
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
          obtain ⟨endU, hadd, hloop⟩ := bind_eq_ok h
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
      obtain ⟨b, hrz, hval⟩ := bind_eq_ok hval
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
      obtain ⟨b, hrz, hval⟩ := bind_eq_ok hval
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

/-! ## `validate.selective.state` and `validate.selective.timeout` -/

theorem validate_selective_timeout_admits {T0 : Type _}
    {inst : core.ops.function.FnOnce T0 Unit Std.U64}
    {r : RoceGenerator} {s : RoceSelectiveSenderState} {count : U64} {at_dl : T0}
    (ht : validate.selective.timeout inst r s count at_dl = ok (.Ok ())) :
    (s.active_timer_generation.val ≠ 0 ↔ s.exhausted = false ∧ s.una_ord.val < s.high_ord.val) ∧
    (s.active_timer_generation.val ≠ 0 → s.active_timer_generation.val = s.timer_generation.val) ∧
    (s.exhausted = false ∧ s.una_ord.val < s.high_ord.val → count = 1#u64) ∧
    (s.exhausted = true ∨ s.high_ord.val ≤ s.una_ord.val →
      count = 0#u64 ∧ r.rto_deadline_ns = 0#u64 ∧ s.active_timer_generation = 0#u64) := by
  unfold validate.selective.timeout at ht
  have hzero_branch :
      (if count != 0#u64 then ok (core.result.Result.Err (validate.qp.SenderRefusal.Invalid (toStr "selective sender owns a retransmission timer while none is armed")))
       else if r.rto_deadline_ns != 0#u64 then ok (core.result.Result.Err (validate.qp.SenderRefusal.Invalid (toStr "selective sender owns a retransmission timer while none is armed")))
       else if s.active_timer_generation != 0#u64 then ok (core.result.Result.Err (validate.qp.SenderRefusal.Invalid (toStr "selective sender owns a retransmission timer while none is armed")))
       else ok (core.result.Result.Ok ())) = ok (.Ok ()) →
      count = 0#u64 ∧ r.rto_deadline_ns = 0#u64 ∧ s.active_timer_generation = 0#u64 := by
    intro hz
    have hcnt0 : count = 0#u64 := by
      by_contra hne
      have hne' : (count != 0#u64) = true := by simp [hne]
      simp only [hne', ↓reduceIte] at hz; exact ok_err_ne_ok hz
    have hdl0 : r.rto_deadline_ns = 0#u64 := by
      by_contra hne
      have hne' : (r.rto_deadline_ns != 0#u64) = true := by simp [hne]
      simp only [hcnt0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hne'] at hz
      exact ok_err_ne_ok hz
    have hact0 : s.active_timer_generation = 0#u64 := by
      by_contra hne
      have hne' : (s.active_timer_generation != 0#u64) = true := by simp [hne]
      simp only [hcnt0, hdl0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hne'] at hz
      exact ok_err_ne_ok hz
    exact ⟨hcnt0, hdl0, hact0⟩
  cases hexh : s.exhausted
  · simp only [hexh, Bool.false_eq_true, ↓reduceIte] at ht
    by_cases hge : s.high_ord.val ≤ s.una_ord.val
    · have hge' : s.una_ord ≥ s.high_ord := by rw [ge_iff_le, UScalar.le_equiv]; exact hge
      simp only [hge', ↓reduceIte] at ht
      obtain ⟨hcnt0, hdl0, hact0⟩ := hzero_branch ht
      refine ⟨by rw [hact0, show (0#u64).val = 0 from rfl]; constructor <;> intro h <;> omega,
        fun h => absurd (by rw [hact0]; rfl) h,
        fun h => by omega,
        fun _ => ⟨hcnt0, hdl0, hact0⟩⟩
    · have hlt : s.una_ord.val < s.high_ord.val := by omega
      have hnot : ¬ s.una_ord ≥ s.high_ord := by rw [ge_iff_le, UScalar.le_equiv]; omega
      simp only [hnot, ↓reduceIte] at ht
      have hact_ne : s.active_timer_generation ≠ 0#u64 := by
        intro h0; simp only [h0, ↓reduceIte] at ht; exact ok_err_ne_ok ht
      have hact_nz : s.active_timer_generation.val ≠ 0 := by
        intro h0; exact hact_ne ((UScalar.eq_equiv _ _).mpr h0)
      simp only [hact_ne, ↓reduceIte] at ht
      have hgen_eq : s.active_timer_generation = s.timer_generation := by
        by_contra hne
        have hne' : (s.active_timer_generation != s.timer_generation) = true := by simp [hne]
        simp only [hne', ↓reduceIte] at ht; exact ok_err_ne_ok ht
      have hcnt1 : count = 1#u64 := by
        by_contra hne
        have hne' : (count != 1#u64) = true := by simp [hne]
        simp only [hgen_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hne'] at ht
        exact ok_err_ne_ok ht
      refine ⟨by simp [hact_nz, hlt], fun _ => by rw [hgen_eq], fun _ => hcnt1, fun hbad => by
        rcases hbad with h1 | h2
        · cases h1
        · omega⟩
  · simp only [hexh, ↓reduceIte] at ht
    obtain ⟨hcnt0, hdl0, hact0⟩ := hzero_branch ht
    refine ⟨by rw [hact0, show (0#u64).val = 0 from rfl]; simp,
      fun h => absurd (by rw [hact0]; rfl) h,
      fun h => (by cases h.1),
      fun _ => ⟨hcnt0, hdl0, hact0⟩⟩

private theorem state_status_admits {g : FlowGeneratorState} {r : RoceGenerator}
    {s : RoceSelectiveSenderState} {tp : U64}
    (vtp : tp.val = totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val)
    (hst : validate.selective.state_status g r s tp = ok (.Ok ())) :
    (status g.next_emission.status = .finished ↔
      s.una_ord.val = totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val) ∧
    (s.exhausted = true →
      s.pending_repair_count.val = 0 ∧ s.active_timer_generation.val = 0 ∧
      r.rto_deadline_ns.val = 0 ∧
      s.una_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val) := by
  unfold validate.selective.state_status at hst
  have hfin_eq : image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq
      g.next_emission.status .Finished = ok (decide (status g.next_emission.status = .finished)) := by
    cases g.next_emission.status <;> rfl
  simp only [hfin_eq, bind_ok] at hst
  have hfin : status g.next_emission.status = .finished ↔
      s.una_ord.val = totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val := by
    by_contra hne
    have hbad : (decide (status g.next_emission.status = .finished) != decide (s.una_ord = tp)) = true := by
      simp [bne_iff_ne, UScalar.eq_equiv, vtp]; exact fun h => hne (by simp [h])
    simp only [hbad, ↓reduceIte] at hst; exact ok_err_ne_ok hst
  have hfin_f : (decide (status g.next_emission.status = .finished) != decide (s.una_ord = tp)) = false := by
    simp [UScalar.eq_equiv, vtp, hfin]
  simp only [hfin_f, Bool.false_eq_true, ↓reduceIte] at hst
  refine ⟨hfin, fun hexh => ?_⟩
  simp only [hexh, ↓reduceIte] at hst
  have hrc0 : s.pending_repair_count = 0#u32 := by
    by_contra hne
    have hne' : (s.pending_repair_count != 0#u32) = true := by simp [hne]
    simp only [hne', ↓reduceIte] at hst; exact ok_err_ne_ok hst
  have hact0 : s.active_timer_generation = 0#u64 := by
    by_contra hne
    have hne' : (s.active_timer_generation != 0#u64) = true := by simp [hne]
    simp only [hrc0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hne'] at hst
    exact ok_err_ne_ok hst
  have hdl0 : r.rto_deadline_ns = 0#u64 := by
    by_contra hne
    have hne' : (r.rto_deadline_ns != 0#u64) = true := by simp [hne]
    simp only [hrc0, hact0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hne'] at hst
    exact ok_err_ne_ok hst
  have hwp0 : r.window_parked = false := by
    cases hw : r.window_parked
    · rfl
    · simp only [hrc0, hact0, hdl0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hw] at hst
      exact False.elim (ok_err_ne_ok hst)
  have hnotcomp : s.una_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val := by
    by_contra hge
    have hge' : s.una_ord ≥ tp := by rw [ge_iff_le, UScalar.le_equiv, vtp]; omega
    simp only [hrc0, hact0, hdl0, hwp0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hge'] at hst
    exact ok_err_ne_ok hst
  exact ⟨by rw [hrc0]; rfl, by rw [hact0]; rfl, by rw [hdl0]; rfl, hnotcomp⟩

theorem validate_selective_state_timeout_admits {T0 : Type _}
    {inst : core.ops.function.FnOnce T0 Unit Std.U64}
    {g : FlowGeneratorState} {r : RoceGenerator} {s : RoceSelectiveSenderState}
    {count : U64} {at_dl : T0}
    (hmax : r.variable_window = true → 0 < r.controller.config.maximum_rate_bps.val)
    (hst : validate.selective.state g r s = ok (.Ok ()))
    (htim : validate.selective.timeout inst r s count at_dl = ok (.Ok ())) :
    SenderInv g r s ∧
    0 < r.pacer.pacing_interval_ns.val ∧
    r.pacer.mtu_bytes.val ≤ U32.max ∧
    (status g.next_emission.status = .finished ↔
      s.una_ord.val = totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val) ∧
    g.feedback.outstanding_bytes.val = g.bytes_emitted.val - r.snd_una.val ∧
    g.feedback.unacknowledged_bytes.val = g.bytes_emitted.val - r.snd_una.val := by
  obtain ⟨htim_iff, htim_eq, _, _⟩ := validate_selective_timeout_admits htim
  unfold validate.selective.state at hst
  have hpace : 0 < r.pacer.pacing_interval_ns.val := by
    by_contra h0
    have heq : r.pacer.pacing_interval_ns = 0#u64 :=
      (UScalar.eq_equiv _ _).mpr (by rw [show (0#u64).val = 0 from rfl]; omega)
    simp only [heq, ↓reduceIte] at hst; exact ok_err_ne_ok hst
  have hpace_ne : r.pacer.pacing_interval_ns ≠ 0#u64 := fun h => by rw [h] at hpace; simp at hpace
  have hmtu : 0 < r.pacer.mtu_bytes.val := by
    by_contra h0
    have heq : r.pacer.mtu_bytes = 0#u64 :=
      (UScalar.eq_equiv _ _).mpr (by rw [show (0#u64).val = 0 from rfl]; omega)
    simp only [hpace_ne, heq, ↓reduceIte] at hst; exact ok_err_ne_ok hst
  have hmtu_ne : r.pacer.mtu_bytes ≠ 0#u64 := fun h => by rw [h] at hmtu; simp at hmtu
  have htot : 0 < r.pacer.total_bytes.val := by
    by_contra h0
    have heq : r.pacer.total_bytes = 0#u64 :=
      (UScalar.eq_equiv _ _).mpr (by rw [show (0#u64).val = 0 from rfl]; omega)
    simp only [hpace_ne, hmtu_ne, heq, ↓reduceIte] at hst; exact ok_err_ne_ok hst
  have htot_ne : r.pacer.total_bytes ≠ 0#u64 := fun h => by rw [h] at htot; simp at htot
  simp only [hpace_ne, hmtu_ne, htot_ne, lift, bind_ok, ↓reduceIte] at hst
  have hm32v : (core.convert.num.FromU64U32.from core.num.U32.MAX).val = U32.max := by
    rw [fromU64U32_val, u32_max_const_val]
  have hmtu32 : r.pacer.mtu_bytes.val ≤ U32.max := by
    by_contra hgt
    have hgt' : r.pacer.mtu_bytes > core.convert.num.FromU64U32.from core.num.U32.MAX := by
      rw [gt_iff_lt, UScalar.lt_equiv, hm32v]; omega
    simp only [hgt', ↓reduceIte] at hst; exact ok_err_ne_ok hst
  have hnot_mtu32 : ¬ r.pacer.mtu_bytes > core.convert.num.FromU64U32.from core.num.U32.MAX := by
    rw [gt_iff_lt, UScalar.lt_equiv, hm32v]; omega
  simp only [hnot_mtu32, ↓reduceIte] at hst
  have hrto : 0 < r.rto_ns.val := by
    by_contra h0
    have heq : r.rto_ns = 0#u64 :=
      (UScalar.eq_equiv _ _).mpr (by rw [show (0#u64).val = 0 from rfl]; omega)
    simp only [heq, ↓reduceIte] at hst; exact ok_err_ne_ok hst
  have hrto_ne : r.rto_ns ≠ 0#u64 := fun h => by rw [h] at hrto; simp at hrto
  have hw1 : 1 ≤ s.reorder_packets.val := by
    by_contra h0
    have heq : s.reorder_packets = 0#u32 :=
      (UScalar.eq_equiv _ _).mpr (by rw [show (0#u32).val = 0 from rfl]; omega)
    simp only [hrto_ne, heq, ↓reduceIte] at hst; exact ok_err_ne_ok hst
  have hw1_ne : s.reorder_packets ≠ 0#u32 := fun h => by rw [h] at hw1; simp at hw1
  have hw2 : s.reorder_packets.val ≤ maxReorderPackets := by
    by_contra hgt
    have hgt' : s.reorder_packets > MAX_REORDER_PACKETS := by
      rw [gt_iff_lt, UScalar.lt_equiv, max_reorder_packets_val]; omega
    simp only [hrto_ne, hw1_ne, hgt', ↓reduceIte] at hst; exact ok_err_ne_ok hst
  have hnot_hw2 : ¬ s.reorder_packets > MAX_REORDER_PACKETS := by
    rw [gt_iff_lt, UScalar.lt_equiv, max_reorder_packets_val]; omega
  have hrl1 : 1 ≤ s.retry_limit.val := by
    by_contra h0
    have heq : s.retry_limit = 0#u32 :=
      (UScalar.eq_equiv _ _).mpr (by rw [show (0#u32).val = 0 from rfl]; omega)
    simp only [hrto_ne, hw1_ne, hnot_hw2, heq, ↓reduceIte] at hst; exact ok_err_ne_ok hst
  have hrl1_ne : s.retry_limit ≠ 0#u32 := fun h => by rw [h] at hrl1; simp at hrl1
  obtain ⟨bw, hbw_run, vbw⟩ := bitmap_words_refines s.reorder_packets hw2
  simp only [hrto_ne, hw1_ne, hnot_hw2, hrl1_ne, ↓reduceIte, hbw_run, bind_ok] at hst
  have hlena : s.acked.length = bitmapWords s.reorder_packets.val := by
    by_contra hne
    have hne' : (Slice.len s.acked != bw) = true := by simp [bne_iff_ne, vbw, hne]
    simp only [hne', ↓reduceIte] at hst; exact ok_err_ne_ok hst
  have hlena_f : (Slice.len s.acked != bw) = false := by simp [UScalar.eq_equiv, vbw, hlena]
  have hlenr : s.pending_repairs.length = bitmapWords s.reorder_packets.val := by
    by_contra hne
    have hne' : (Slice.len s.pending_repairs != bw) = true := by simp [bne_iff_ne, vbw, hne]
    simp only [hlena_f, Bool.false_eq_true, ↓reduceIte, hne'] at hst; exact ok_err_ne_ok hst
  have hlenr_f : (Slice.len s.pending_repairs != bw) = false := by simp [UScalar.eq_equiv, vbw, hlenr]
  obtain ⟨tp, htp, vtp⟩ := total_packets_refines r.pacer.mtu_bytes r.pacer.total_bytes hmtu
  simp only [hlena_f, hlenr_f, Bool.false_eq_true, ↓reduceIte, htp, bind_ok] at hst
  have hle_uh : s.una_ord.val ≤ s.high_ord.val := by
    by_contra hgt
    have hgt' : s.una_ord > s.high_ord := by rw [gt_iff_lt, UScalar.lt_equiv]; omega
    simp only [hgt', ↓reduceIte] at hst; exact ok_err_ne_ok hst
  have hnot_uh : ¬ s.una_ord > s.high_ord := by rw [gt_iff_lt, UScalar.lt_equiv]; omega
  have hle_ht : s.high_ord.val ≤ totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val := by
    by_contra hgt
    have hgt' : s.high_ord > tp := by rw [gt_iff_lt, UScalar.lt_equiv, vtp]; omega
    simp only [hnot_uh, hgt', ↓reduceIte] at hst; exact ok_err_ne_ok hst
  have hnot_ht : ¬ s.high_ord > tp := by rw [gt_iff_lt, UScalar.lt_equiv, vtp]; omega
  obtain ⟨diff, hdiff, vdiff, _⟩ := success (U64.sub_spec (x := s.high_ord) (y := s.una_ord) hle_uh)
  have hw64 := fromU64U32_val s.reorder_packets
  simp only [hnot_uh, hnot_ht, ↓reduceIte, hdiff, bind_ok] at hst
  have hspan : s.high_ord.val - s.una_ord.val ≤ s.reorder_packets.val := by
    by_contra hgt
    have hgt' : diff > core.convert.num.FromU64U32.from s.reorder_packets := by
      rw [gt_iff_lt, UScalar.lt_equiv, vdiff, hw64]; omega
    simp only [hgt', ↓reduceIte] at hst; exact ok_err_ne_ok hst
  have hnot_span : ¬ diff > core.convert.num.FromU64U32.from s.reorder_packets := by
    rw [gt_iff_lt, UScalar.lt_equiv, vdiff, hw64]; omega
  obtain ⟨eUna, heUna, veUna⟩ := frontier_bytes_refines r.pacer.mtu_bytes r.pacer.total_bytes s.una_ord hmtu
  obtain ⟨eHi, heHi, veHi⟩ := frontier_bytes_refines r.pacer.mtu_bytes r.pacer.total_bytes s.high_ord hmtu
  simp only [hnot_span, ↓reduceIte, heUna, heHi, bind_ok] at hst
  have hsnd_una : r.snd_una.val = frontierBytes r.pacer.mtu_bytes.val r.pacer.total_bytes.val s.una_ord.val := by
    by_contra hne
    have hne' : (r.snd_una != eUna) = true := by simp [bne_iff_ne, veUna, hne]
    simp only [hne', ↓reduceIte] at hst; exact ok_err_ne_ok hst
  have hsnd_f : (r.snd_una != eUna) = false := by simp [UScalar.eq_equiv, veUna, hsnd_una]
  have hnext_psn : r.next_psn.val = frontierBytes r.pacer.mtu_bytes.val r.pacer.total_bytes.val s.high_ord.val := by
    by_contra hne
    have hne' : (r.next_psn != eHi) = true := by simp [bne_iff_ne, veHi, hne]
    simp only [hsnd_f, Bool.false_eq_true, ↓reduceIte, hne'] at hst; exact ok_err_ne_ok hst
  have hnext_f : (r.next_psn != eHi) = false := by simp [UScalar.eq_equiv, veHi, hnext_psn]
  have hbytes : g.bytes_emitted.val = r.next_psn.val := by
    by_contra hne
    have hne' : (g.bytes_emitted != eHi) = true := by
      simp [bne_iff_ne, veHi, ← hnext_psn, hne]
    simp only [hsnd_f, hnext_f, Bool.false_eq_true, ↓reduceIte, hne'] at hst; exact ok_err_ne_ok hst
  have hbytes_f : (g.bytes_emitted != eHi) = false := by
    simp [UScalar.eq_equiv, veHi, hbytes, hnext_psn]
  have hpkts : g.packets_emitted.val = s.high_ord.val := by
    by_contra hne
    have hne' : (g.packets_emitted != s.high_ord) = true := by simp [bne_iff_ne, hne]
    simp only [hsnd_f, hnext_f, hbytes_f, Bool.false_eq_true, ↓reduceIte, hne'] at hst
    exact ok_err_ne_ok hst
  have hpkts_f : (g.packets_emitted != s.high_ord) = false := by simp [UScalar.eq_equiv, hpkts]
  simp only [hsnd_f, hnext_f, hbytes_f, hpkts_f, Bool.false_eq_true, ↓reduceIte] at hst
  have hfirst_eq : s.first_send_time_ns.isSome = decide (0 < s.high_ord.val) := by
    have his : core.option.Option.is_some s.first_send_time_ns = s.first_send_time_ns.isSome := by
      cases s.first_send_time_ns <;> rfl
    have hdec : decide (s.high_ord > 0#u64) = decide (0 < s.high_ord.val) := by
      simp only [gt_iff_lt, UScalar.lt_equiv, show (0#u64).val = 0 from rfl]
    by_contra hne
    have hbad : (core.option.Option.is_some s.first_send_time_ns != decide (s.high_ord > 0#u64)) = true := by
      rw [his, hdec]; simp [hne]
    simp only [hbad, ↓reduceIte] at hst; exact ok_err_ne_ok hst
  have hfirst : s.first_send_time_ns.isSome = true ↔ 0 < s.high_ord.val := by
    rw [hfirst_eq]; simp
  have hfirst_f : (core.option.Option.is_some s.first_send_time_ns != decide (s.high_ord > 0#u64)) = false := by
    have his : core.option.Option.is_some s.first_send_time_ns = s.first_send_time_ns.isSome := by
      cases s.first_send_time_ns <;> rfl
    have hdec : decide (s.high_ord > 0#u64) = decide (0 < s.high_ord.val) := by
      simp only [gt_iff_lt, UScalar.lt_equiv, show (0#u64).val = 0 from rfl]
    rw [his, hdec, hfirst_eq, bne_self_eq_false]
  have hle_fr : eUna.val ≤ eHi.val := by
    rw [veUna, veHi]; simp only [frontierBytes]
    have hmul := Nat.mul_le_mul_right r.pacer.mtu_bytes.val hle_uh
    omega
  obtain ⟨outU, houtU, voutU, _⟩ := success (U64.sub_spec (x := eHi) (y := eUna) hle_fr)
  simp only [hfirst_f, Bool.false_eq_true, ↓reduceIte, houtU, bind_ok] at hst
  have hout_eq : g.feedback.outstanding_bytes.val = g.bytes_emitted.val - r.snd_una.val := by
    by_contra hne
    have hne' : (g.feedback.outstanding_bytes != outU) = true := by
      simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, voutU, veHi, veUna, ← hnext_psn, ← hbytes, ← hsnd_una]
      exact hne
    simp only [hne', ↓reduceIte] at hst; exact ok_err_ne_ok hst
  have hout_f : (g.feedback.outstanding_bytes != outU) = false := by
    simp only [bne_eq_false_iff_eq, UScalar.eq_equiv, voutU, veHi, veUna, ← hnext_psn, ← hbytes, ← hsnd_una]
    exact hout_eq
  have hunack_eq : g.feedback.unacknowledged_bytes.val = g.bytes_emitted.val - r.snd_una.val := by
    by_contra hne
    have hne' : (g.feedback.unacknowledged_bytes != outU) = true := by
      simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, voutU, veHi, veUna, ← hnext_psn, ← hbytes, ← hsnd_una]
      exact hne
    simp only [hout_f, Bool.false_eq_true, ↓reduceIte, hne'] at hst; exact ok_err_ne_ok hst
  have hunack_f : (g.feedback.unacknowledged_bytes != outU) = false := by
    simp only [bne_eq_false_iff_eq, UScalar.eq_equiv, voutU, veHi, veUna, ← hnext_psn, ← hbytes, ← hsnd_una]
    exact hunack_eq
  simp only [hout_f, hunack_f, Bool.false_eq_true, ↓reduceIte] at hst
  have hbw_b := bitmapWords_bounds hw1 hw2
  have hack_lo_res : ∃ alo : U64,
      (if s.una_ord < s.high_ord then s.una_ord + 1#u64 else ok s.una_ord) = ok alo ∧
      alo.val = if s.una_ord.val < s.high_ord.val then s.una_ord.val + 1 else s.una_ord.val := by
    by_cases hlt : s.una_ord.val < s.high_ord.val
    · have hlt' : s.una_ord < s.high_ord := by rw [UScalar.lt_equiv]; exact hlt
      obtain ⟨alo, halo, valo⟩ := success (U64.add_spec (x := s.una_ord) (y := 1#u64) (by
        have := u64_lt s.high_ord; rw [u64_max_val, show (1#u64).val = 1 from rfl]; omega))
      rw [show (1#u64).val = 1 from rfl] at valo
      exact ⟨alo, by simp [hlt', halo], by simp [hlt, valo]⟩
    · have hnot : ¬ s.una_ord < s.high_ord := by rw [UScalar.lt_equiv]; omega
      exact ⟨s.una_ord, by simp [hnot], by simp [hlt]⟩
  obtain ⟨alo, halo_run, valo⟩ := hack_lo_res
  simp only [halo_run, bind_ok] at hst
  obtain ⟨b1, hrza, hst⟩ := bind_eq_ok hst
  have hb1 : b1 = true := by
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hst; exact False.elim (ok_err_ne_ok hst)
    · rfl
  subst hb1
  have hring_a : RingInv s.acked
      (if s.una_ord.val < s.high_ord.val then s.una_ord.val + 1 else s.una_ord.val) s.high_ord.val := by
    rw [← valo]; exact ring_zero_outside_sound s.acked alo s.high_ord (by omega) hrza
  simp only [↓reduceIte] at hst
  obtain ⟨b2, hrzr, hst⟩ := bind_eq_ok hst
  have hb2 : b2 = true := by
    cases b2
    · simp only [Bool.false_eq_true, ↓reduceIte] at hst; exact False.elim (ok_err_ne_ok hst)
    · rfl
  subst hb2
  have hring_r : RingInv s.pending_repairs s.una_ord.val s.high_ord.val :=
    ring_zero_outside_sound s.pending_repairs s.una_ord s.high_ord (by omega) hrzr
  simp only [↓reduceIte] at hst
  obtain ⟨b3, hdj, hst⟩ := bind_eq_ok hst
  have hb3 : b3 = true := by
    cases b3
    · simp only [Bool.false_eq_true, ↓reduceIte] at hst; exact False.elim (ok_err_ne_ok hst)
    · rfl
  subst hb3
  have hdisj : SliceDisjoint s.acked s.pending_repairs :=
    bitmaps_disjoint_sound s.acked s.pending_repairs hdj
  obtain ⟨pc, hpc, vpc⟩ := bitmap_popcount_refines s.pending_repairs hring_r
  simp only [↓reduceIte, hpc, bind_ok] at hst
  have hrc : s.pending_repair_count.val = (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val).length := by
    by_contra hne
    have hne' : (pc != s.pending_repair_count) = true := by
      simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, vpc]; exact Ne.symm hne
    simp only [hne', ↓reduceIte] at hst; exact ok_err_ne_ok hst
  have hrc_f : (pc != s.pending_repair_count) = false := by
    simp only [bne_eq_false_iff_eq, UScalar.eq_equiv, vpc]; exact hrc.symm
  simp only [hrc_f, Bool.false_eq_true, ↓reduceIte] at hst
  have hcur_lo : s.una_ord.val ≤ s.repair_cursor.val := by
    by_contra hlt
    have hlt' : s.repair_cursor < s.una_ord := by rw [UScalar.lt_equiv]; omega
    simp only [hlt', ↓reduceIte] at hst; exact ok_err_ne_ok hst
  have hnot_cur_lo : ¬ s.repair_cursor < s.una_ord := by rw [UScalar.lt_equiv]; omega
  have hcur_hi : s.repair_cursor.val ≤ s.high_ord.val := by
    by_contra hgt
    have hgt' : s.repair_cursor > s.high_ord := by rw [gt_iff_lt, UScalar.lt_equiv]; omega
    simp only [hnot_cur_lo, hgt', ↓reduceIte] at hst; exact ok_err_ne_ok hst
  have hnot_cur_hi : ¬ s.repair_cursor > s.high_ord := by rw [gt_iff_lt, UScalar.lt_equiv]; omega
  simp only [hnot_cur_lo, hnot_cur_hi, ↓reduceIte] at hst
  have htail_inv :
      (s.pending_repair_count.val = 0 → s.repair_cursor.val = s.una_ord.val) ∧
      s.retry_count.val ≤ s.retry_limit.val ∧
      validate.selective.state_status g r s tp = ok (.Ok ()) := by
    by_cases hrc0 : s.pending_repair_count = 0#u32
    · simp only [hrc0, ↓reduceIte] at hst
      have hcur0 : s.repair_cursor = s.una_ord := by
        by_contra hne
        have hne' : (s.repair_cursor != s.una_ord) = true := by simp [hne]
        simp only [hne', ↓reduceIte] at hst; exact ok_err_ne_ok hst
      simp only [hcur0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hst
      have hret : s.retry_count.val ≤ s.retry_limit.val := by
        by_contra hgt
        have hgt' : s.retry_count > s.retry_limit := by rw [gt_iff_lt, UScalar.lt_equiv]; omega
        simp only [hgt', ↓reduceIte] at hst; exact ok_err_ne_ok hst
      have hnot_ret : ¬ s.retry_count > s.retry_limit := by rw [gt_iff_lt, UScalar.lt_equiv]; omega
      simp only [hnot_ret, ↓reduceIte] at hst
      exact ⟨fun _ => by rw [hcur0], hret, hst⟩
    · have hrc_nz : s.pending_repair_count.val ≠ 0 :=
        fun h0 => hrc0 ((UScalar.eq_equiv _ _).mpr h0)
      simp only [hrc0, ↓reduceIte] at hst
      have hret : s.retry_count.val ≤ s.retry_limit.val := by
        by_contra hgt
        have hgt' : s.retry_count > s.retry_limit := by rw [gt_iff_lt, UScalar.lt_equiv]; omega
        simp only [hgt', ↓reduceIte] at hst; exact ok_err_ne_ok hst
      have hnot_ret : ¬ s.retry_count > s.retry_limit := by rw [gt_iff_lt, UScalar.lt_equiv]; omega
      simp only [hnot_ret, ↓reduceIte] at hst
      exact ⟨fun h0 => absurd h0 hrc_nz, hret, hst⟩
  obtain ⟨hcur0, hret, hstatus_ok⟩ := htail_inv
  obtain ⟨hfin, hexh_inv⟩ := state_status_admits vtp hstatus_ok
  refine ⟨⟨hmtu, htot, hrto, hw1, hw2, hrl1, hlena, hlenr, hle_uh, hle_ht, hspan,
    hsnd_una, hnext_psn, hbytes, hpkts, hring_a, hring_r, hdisj, hrc,
    hcur_lo, hcur_hi, hcur0, hret, hexh_inv, htim_iff, htim_eq, hfirst, hmax⟩,
    hpace, hmtu32, hfin, hout_eq, hunack_eq⟩

/-! ## `validate.selective.unreleased` -/

theorem validate_selective_unreleased_admits {g : FlowGeneratorState} {r : RoceGenerator}
    {s : RoceSelectiveSenderState} {ackSize : Nat}
    (hinv : SenderInv g r s)
    (hun : validate.selective.unreleased g r s = ok (.Ok ())) :
    CursorLeMin s ∧
    selectiveSenderState g r s = initialSender (selectiveConfig r s ackSize) 0 true := by
  unfold validate.selective.unreleased at hun
  have h1 : g.packets_emitted = 0#u64 := by
    by_contra hne
    have hne' : (g.packets_emitted != 0#u64) = true := by simp [hne]
    simp only [hne', ↓reduceIte] at hun; exact ok_err_ne_ok hun
  have h2 : g.bytes_emitted = 0#u64 := by
    by_contra hne
    have hne' : (g.bytes_emitted != 0#u64) = true := by simp [hne]
    simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hne'] at hun
    exact ok_err_ne_ok hun
  have h3 : g.feedback.arrivals = 0#u64 := by
    by_contra hne
    have hne' : (g.feedback.arrivals != 0#u64) = true := by simp [hne]
    simp only [h1, h2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hne'] at hun
    exact ok_err_ne_ok hun
  have h4 : r.next_psn = 0#u64 := by
    by_contra hne
    have hne' : (r.next_psn != 0#u64) = true := by simp [hne]
    simp only [h1, h2, h3, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hne'] at hun
    exact ok_err_ne_ok hun
  have h5 : r.snd_una = 0#u64 := by
    by_contra hne
    have hne' : (r.snd_una != 0#u64) = true := by simp [hne]
    simp only [h1, h2, h3, h4, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hne'] at hun
    exact ok_err_ne_ok hun
  have h6 : r.rto_deadline_ns = 0#u64 := by
    by_contra hne
    have hne' : (r.rto_deadline_ns != 0#u64) = true := by simp [hne]
    simp only [h1, h2, h3, h4, h5, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hne'] at hun
    exact ok_err_ne_ok hun
  have h7 : r.pacer.credit_quanta = 0#u128 := by
    by_contra hne
    have hne' : (r.pacer.credit_quanta != 0#u128) = true := by simp [hne]
    simp only [h1, h2, h3, h4, h5, h6, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hne'] at hun
    exact ok_err_ne_ok hun
  have h8 : r.pacer_armed = false := by
    cases ha : r.pacer_armed
    · rfl
    · simp only [h1, h2, h3, h4, h5, h6, h7, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ha] at hun
      exact False.elim (ok_err_ne_ok hun)
  have h9 : r.window_parked = false := by
    cases hw : r.window_parked
    · rfl
    · simp only [h1, h2, h3, h4, h5, h6, h7, h8, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hw] at hun
      exact False.elim (ok_err_ne_ok hun)
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hun
  obtain ⟨b0, hb0, hun⟩ := bind_eq_ok hun
  have hb0_f : b0 = false := by
    cases b0
    · rfl
    · simp only [↓reduceIte] at hun; exact False.elim (ok_err_ne_ok hun)
  subst hb0_f
  have h10 : g.next_emission.status = .Blocked := by
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at hb0
    cases hs : g.next_emission.status <;>
      simp [hs, image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq,
        image.GeneratorStatus.read_discriminant] at hb0
    rfl
  simp only [Bool.false_eq_true, ↓reduceIte] at hun
  have h11 : g.next_emission.departure_time_ns = 0#u64 := by
    by_contra hne
    have hne' : (g.next_emission.departure_time_ns != 0#u64) = true := by simp [hne]
    simp only [hne', ↓reduceIte] at hun; exact ok_err_ne_ok hun
  have h12 : r.pacer.first_pacing_time_ns = 0#u64 := by
    by_contra hne
    have hne' : (r.pacer.first_pacing_time_ns != 0#u64) = true := by simp [hne]
    simp only [h11, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hne'] at hun
    exact ok_err_ne_ok hun
  simp only [h11, h12, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hun
  obtain ⟨dc, _, hun⟩ := bind_eq_ok hun
  obtain ⟨bdc, _, hun⟩ := bind_eq_ok hun
  have hbdc_f : bdc = false := by
    cases bdc
    · rfl
    · simp only [↓reduceIte] at hun; exact False.elim (ok_err_ne_ok hun)
  subst hbdc_f
  simp only [Bool.false_eq_true, ↓reduceIte] at hun
  have hu : s.una_ord = 0#u64 := by
    by_contra hne
    have hne' : (s.una_ord != 0#u64) = true := by simp [hne]
    simp only [hne', ↓reduceIte] at hun; exact ok_err_ne_ok hun
  have hh : s.high_ord = 0#u64 := by
    by_contra hne
    have hne' : (s.high_ord != 0#u64) = true := by simp [hne]
    simp only [hu, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hne'] at hun
    exact ok_err_ne_ok hun
  have hrc : s.pending_repair_count = 0#u32 := by
    by_contra hne
    have hne' : (s.pending_repair_count != 0#u32) = true := by simp [hne]
    simp only [hu, hh, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hne'] at hun
    exact ok_err_ne_ok hun
  have hcur : s.repair_cursor = 0#u64 := by
    by_contra hne
    have hne' : (s.repair_cursor != 0#u64) = true := by simp [hne]
    simp only [hu, hh, hrc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hne'] at hun
    exact ok_err_ne_ok hun
  have hgen : s.timer_generation = 0#u64 := by
    by_contra hne
    have hne' : (s.timer_generation != 0#u64) = true := by simp [hne]
    simp only [hu, hh, hrc, hcur, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hne'] at hun
    exact ok_err_ne_ok hun
  have hact : s.active_timer_generation = 0#u64 := by
    by_contra hne
    have hne' : (s.active_timer_generation != 0#u64) = true := by simp [hne]
    simp only [hu, hh, hrc, hcur, hgen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hne'] at hun
    exact ok_err_ne_ok hun
  have hret : s.retry_count = 0#u32 := by
    by_contra hne
    have hne' : (s.retry_count != 0#u32) = true := by simp [hne]
    simp only [hu, hh, hrc, hcur, hgen, hact, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hne'] at hun
    exact ok_err_ne_ok hun
  have hexh : s.exhausted = false := by
    cases he : s.exhausted
    · rfl
    · simp only [hu, hh, hrc, hcur, hgen, hact, hret, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, he] at hun
      exact False.elim (ok_err_ne_ok hun)
  have hfs : s.first_send_time_ns = none := by
    cases hf : s.first_send_time_ns
    · rfl
    · simp only [hu, hh, hrc, hcur, hgen, hact, hret, hexh, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, hf, core.option.Option.is_some, Option.isSome_some] at hun
      exact False.elim (ok_err_ne_ok hun)
  have ha_emp : sliceSet s.acked 0 0 = [] := by
    apply sortedNodup_ext (sliceSet_sorted _ _ _) rfl
    intro x; rw [mem_sliceSet _ _ _ _ hinv.acked_ring_full.1]; simp [mem]
  have hr_emp : sliceSet s.pending_repairs 0 0 = [] := by
    apply sortedNodup_ext (sliceSet_sorted _ _ _) rfl
    intro x; rw [mem_sliceSet _ _ _ _ hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1]; simp [mem]
  refine ⟨fun x hx => by
    rw [hu, hh] at hx; rw [show (0#u64).val = 0 from rfl, hr_emp] at hx; simp [mem] at hx, ?_⟩
  simp only [selectiveSenderState, initialSender, selectivePacer, status,
    hu, hh, hgen, hact, hret, hexh, h7, h8, h10, h12, hfs,
    show (0#u64).val = 0 from rfl, show (0#u32).val = 0 from rfl, show (0#u128).val = 0 from rfl,
    ha_emp, hr_emp, Option.map_none, Bool.false_eq_true, ne_eq, not_true_eq_false, reduceCtorEq, ↓reduceIte]

/-! ## `validate.selective.packet` and cut preservation -/

theorem validate_selective_packet_rejects_legacy_feedback
    (pkt : PacketDescriptor) (g : FlowGeneratorState) (r : RoceGenerator)
    (s : RoceSelectiveSenderState) (peer : RoceSelectiveReceiverState)
    (hkind : g.kind = .Roce r)
    (hlegacy : (∃ h, pkt.kind = .RoceAck h) ∨ (∃ h, pkt.kind = .RoceNack h)) :
    validate.selective.packet pkt g s peer = ok (.Err validate.qp.PacketRefusal.Inconsistent) := by
  unfold validate.selective.packet
  rw [hkind]
  rcases hlegacy with ⟨h, hp⟩ | ⟨h, hp⟩ <;> simp [hp]

theorem validate_selective_packet_admits_data
    {pkt : PacketDescriptor} {g : FlowGeneratorState} {r : RoceGenerator}
    {s : RoceSelectiveSenderState} {peer : RoceSelectiveReceiverState} {hdr : RoceDataHeader}
    (hkind : g.kind = .Roce r) (hpk : pkt.kind = .RoceData hdr)
    (hmtu : 0 < r.pacer.mtu_bytes.val)
    (hval : validate.selective.packet pkt g s peer = ok (.Ok ())) :
    validDataPacket r.pacer.mtu_bytes.val r.pacer.total_bytes.val hdr.psn.val pkt.size_bytes.val = true ∧
    hdr.psn.val / r.pacer.mtu_bytes.val < s.high_ord.val := by
  unfold validate.selective.packet at hval
  simp only [hkind, hpk, valid_data_packet_refines, bind_ok] at hval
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
    (hkind : g.kind = .Roce r) (hpk : pkt.kind = .RoceSelectiveAck hdr)
    (hmtu : 0 < r.pacer.mtu_bytes.val) (hw2 : s.reorder_packets.val ≤ maxReorderPackets)
    (hval : validate.selective.packet pkt g s peer = ok (.Ok ())) :
    pkt.size_bytes = peer.ack_size_bytes ∧
    hdr.acknowledgment.val ≤ peer.expected_psn.val ∧
    ∃ cackU trigU sackBaseU,
      cackU.val = ordOfFrontier r.pacer.mtu_bytes.val r.pacer.total_bytes.val hdr.acknowledgment.val ∧
      decode_trigger_ord cackU hdr.trigger_offset s.reorder_packets = ok (some trigU) ∧
      U64.checked_add cackU (core.convert.num.FromU64U16.from hdr.sack_offset) = some sackBaseU ∧
      legalAckAnchor cackU.val trigU.val sackBaseU.val s.high_ord.val s.reorder_packets.val = true := by
  unfold validate.selective.packet at hval
  simp only [hkind, hpk] at hval
  have hsz : pkt.size_bytes = peer.ack_size_bytes := by
    by_contra hne
    have hne' : (pkt.size_bytes != peer.ack_size_bytes) = true := by simp [hne]
    simp only [hne', ↓reduceIte] at hval; exact ok_err_ne_ok hval
  simp only [hsz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hval
  obtain ⟨b, _, hval⟩ := bind_eq_ok hval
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

theorem validate_selective_packet_admits_nack
    {pkt : PacketDescriptor} {g : FlowGeneratorState} {r : RoceGenerator}
    {s : RoceSelectiveSenderState} {peer : RoceSelectiveReceiverState} {hdr : RoceAckHeader}
    (hkind : g.kind = .Roce r) (hpk : pkt.kind = .RoceSelectiveNack hdr)
    (hmtu : 0 < r.pacer.mtu_bytes.val)
    (hval : validate.selective.packet pkt g s peer = ok (.Ok ())) :
    pkt.size_bytes = peer.ack_size_bytes ∧
    hdr.acknowledgment.val < r.pacer.total_bytes.val ∧
    hdr.acknowledgment.val % r.pacer.mtu_bytes.val = 0 ∧
    hdr.acknowledgment.val / r.pacer.mtu_bytes.val < s.high_ord.val := by
  unfold validate.selective.packet at hval
  simp only [hkind, hpk] at hval
  have hsz : pkt.size_bytes = peer.ack_size_bytes := by
    by_contra hne
    have hne' : (pkt.size_bytes != peer.ack_size_bytes) = true := by simp [hne]
    simp only [hne', ↓reduceIte] at hval; exact ok_err_ne_ok hval
  simp only [hsz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ge_iff_le, UScalar.le_equiv] at hval
  have hlt : hdr.acknowledgment.val < r.pacer.total_bytes.val := by
    by_contra hge
    simp only [show r.pacer.total_bytes.val ≤ hdr.acknowledgment.val by omega, ↓reduceIte] at hval
    exact ok_err_ne_ok hval
  obtain ⟨rem, hrem, vrem⟩ := success (U64.rem_spec (x := hdr.acknowledgment) (y := r.pacer.mtu_bytes) (by omega))
  simp only [show ¬ r.pacer.total_bytes.val ≤ hdr.acknowledgment.val by omega,
    ↓reduceIte, hrem, bind_ok] at hval
  have hmod0 : hdr.acknowledgment.val % r.pacer.mtu_bytes.val = 0 := by
    by_contra hnz
    have hne' : (rem != 0#u64) = true := by
      simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, vrem, show (0#u64).val = 0 from rfl]; exact hnz
    simp only [hne', ↓reduceIte] at hval; exact ok_err_ne_ok hval
  have hrem_f : (rem != 0#u64) = false := by
    simp only [bne_eq_false_iff_eq, UScalar.eq_equiv, vrem, show (0#u64).val = 0 from rfl]; exact hmod0
  obtain ⟨q, hq, vq⟩ := success (U64.div_spec (x := hdr.acknowledgment) (y := r.pacer.mtu_bytes) (by omega))
  simp only [hrem_f, Bool.false_eq_true, ↓reduceIte, hq, bind_ok, vq] at hval
  have hqlt : hdr.acknowledgment.val / r.pacer.mtu_bytes.val < s.high_ord.val := by
    by_contra hge
    simp only [show s.high_ord.val ≤ hdr.acknowledgment.val / r.pacer.mtu_bytes.val by omega, ↓reduceIte] at hval
    exact ok_err_ne_ok hval
  exact ⟨hsz, hlt, hmod0, hqlt⟩

end SelectiveProof
