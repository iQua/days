import Proof.Swift.Timestamp

/-!
# Receiver resource pools, FIFO ring projection, quantization, and receipt (Falcon §10.2)

Proves:
- `rx_service_ns`, `quantize_pool_u128`, and `rx_buffer_level` refine `SwiftSpec`.
- Circular index ring projection `ringEntries` maps `(ring_head, ring_len, ring)` to the
  abstract FIFO list `List SwiftSpec.RxReservation`.
- `reserve_rx_pool`, `apply_gbn_receive`, `build_receiver_feedback`, `on_data`, and
  `on_drain` refine `SwiftSpec.onData` and `SwiftSpec.onDrain`, including:
  - pool exhaustion (`SwiftResourceNack`) leaving `expected_psn` and both pools unchanged;
  - FIFO reservation append and head release with inactive slots zeroed;
  - earliest drain timer arming and re-arming;
  - unstamped, non-monotone, inconsistent, and invalid-state refusals.
-/

namespace SwiftProof

open Aeneas Aeneas.Std Result Protocols RustSwift SwiftSpec

private theorem bind_ok_pair {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  rw [bind_ok]; rfl

set_option maxHeartbeats 1600000

def rxResOf (r : image.SwiftRxReservation) : SwiftSpec.RxReservation :=
  ⟨r.finish_ns.val, r.bytes.val⟩

def nackMarkOf (m : image.RoceNackMark) : SwiftSpec.NackMark :=
  ⟨m.expected_psn.val, m.time_ns.val⟩

def receiverActionOf : swift.SwiftReceiverAction → SwiftSpec.ReceiverAction
  | .Ack => .ack
  | .DuplicateAck => .duplicateAck
  | .Nack => .nack
  | .ResourceNack => .resourceNack
  | .NackSuppressed => .nackSuppressed
  | .Silent => .silent

def receiverConfigOf (r : image.SwiftReceiverState) : SwiftSpec.ReceiverConfig :=
  { totalBytes := r.total_bytes.val
    mtuBytes := r.mtu_bytes.val
    ackEveryPackets := r.ack_every_packets.val
    nackIntervalNs := r.nack_interval_ns.val
    duplicateAck := r.duplicate_ack
    ackSizeBytes := r.ack_size_bytes.val
    rxPackets := r.rx_packets.val
    rxBytes := r.rx_bytes.val
    rxServiceBps := r.rx_service_bps.val
    emaQ16 := r.ema_q16.val }

/-- Projects the circular index ring `(ring_head, ring_len, ring)` to the abstract FIFO list
    of active reservations `[ring[(head + i) % cap] | i < len]`. -/
def ringEntries (r : image.SwiftReceiverState) : List SwiftSpec.RxReservation :=
  let cap := r.ring.val.length
  if cap = 0 then []
  else (List.range r.ring_len.val).map fun i =>
    rxResOf (r.ring.val[(r.ring_head.val + i) % cap]?.getD ⟨0#u64, 0#u64⟩)

def receiverStateOf (r : image.SwiftReceiverState) : SwiftSpec.ReceiverState :=
  { expectedPsn := r.expected_psn.val
    packetsSinceAck := r.packets_since_ack.val
    lastNack := r.last_nack.map nackMarkOf
    usedPackets := r.used_packets.val
    usedBytes := r.used_bytes.val
    emaPacketsQ16 := r.ema_packets_q16.val
    emaBytesQ16 := r.ema_bytes_q16.val
    lastFinishNs := r.last_finish_ns.val
    drainArmed := r.drain_armed
    reservations := ringEntries r }

/-- Representation invariant of the receiver's circular index ring and pool counters. -/
structure RingInv (r : image.SwiftReceiverState) : Prop where
  cap_eq : r.ring.val.length = r.rx_packets.val
  cap_pos : 0 < r.ring.val.length
  cap_bound : r.rx_packets.val ≤ SwiftSpec.maxRxPacketsBound
  head_lt : r.ring_head.val < r.ring.val.length
  len_le : r.ring_len.val ≤ r.ring.val.length
  len_eq_used : r.ring_len.val = r.used_packets.val
  used_bytes_le : r.used_bytes.val ≤ r.rx_bytes.val
  ema_le : r.ema_q16.val ≤ SwiftSpec.Q16
  ema_pkts_le : r.ema_packets_q16.val ≤ r.rx_packets.val * SwiftSpec.Q16
  ema_bytes_le : r.ema_bytes_q16.val ≤ r.rx_bytes.val * SwiftSpec.Q16
  ack_every_pos : 0 < r.ack_every_packets.val
  packets_since_ack_lt : r.packets_since_ack.val < r.ack_every_packets.val
  rx_service_pos : 0 < r.rx_service_bps.val

/-- Convex-combination upper bound for `emaUpdate`. -/
theorem emaUpdate_le_of_le {old sample alpha bound : Nat}
    (ha : alpha ≤ SwiftSpec.Q16) (ho : old ≤ bound) (hs : sample ≤ bound) :
    SwiftSpec.emaUpdate old sample alpha ≤ bound := by
  unfold SwiftSpec.emaUpdate
  have h1 : (SwiftSpec.Q16 - alpha) * old ≤ (SwiftSpec.Q16 - alpha) * bound :=
    Nat.mul_le_mul_left _ ho
  have h2 : alpha * sample ≤ alpha * bound := Nat.mul_le_mul_left _ hs
  have hsum : (SwiftSpec.Q16 - alpha) * old + alpha * sample ≤ SwiftSpec.Q16 * bound := by
    calc _ ≤ (SwiftSpec.Q16 - alpha) * bound + alpha * bound := Nat.add_le_add h1 h2
      _ = ((SwiftSpec.Q16 - alpha) + alpha) * bound := by rw [Nat.add_mul]
      _ = SwiftSpec.Q16 * bound := by rw [Nat.sub_add_cancel ha]
  have hq : 0 < SwiftSpec.Q16 := by decide
  exact (Nat.div_le_iff_le_mul_add_pred hq).mpr (by omega)

theorem vec_index_ok {α : Type} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    ∃ x, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x ∧
      x = v.val[i.val]'hi := by
  obtain ⟨x, hx, hxv⟩ := success (alloc.vec.Vec.index_usize_spec v i hi)
  exact ⟨x, by rw [alloc.vec.Vec.index_slice_index]; exact hx, hxv⟩

theorem vec_index_mut_ok {α : Type} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    ∃ x back, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x, back) ∧
      x = v.val[i.val]'hi ∧ ∀ y, (back y).val = v.val.set i.val y := by
  obtain ⟨⟨x, back⟩, hx, hxv, hbv⟩ := success (alloc.vec.Vec.index_mut_usize_spec v i hi)
  refine ⟨x, back, by rw [alloc.vec.Vec.index_mut_slice_index]; exact hx, hxv, ?_⟩
  intro y; rw [hbv]; simp [alloc.vec.Vec.set]

theorem rx_service_ns_refines (size_bytes rx_service_bps : U64) :
    ∃ res, swift.rx_service_ns size_bytes rx_service_bps = ok res ∧
      match res with
      | some d => 0 < rx_service_bps.val ∧
          d.val = SwiftSpec.rxServiceNs size_bytes.val rx_service_bps.val
      | none => rx_service_bps.val = 0 ∨
          SwiftSpec.maxU64 < SwiftSpec.rxServiceNs size_bytes.val rx_service_bps.val := by
  unfold swift.rx_service_ns SwiftSpec.rxServiceNs
  by_cases h0 : rx_service_bps = 0#u64
  · have h0' : rx_service_bps.val = 0 := by rw [h0]; rfl
    exact ⟨none, by simp [h0], Or.inl h0'⟩
  · have hpos : 0 < rx_service_bps.val := by
      rcases Nat.eq_zero_or_pos rx_service_bps.val with e | e
      · exact absurd (UScalar.eq_of_val_eq (by rw [e]; rfl)) h0
      · exact e
    have hs_le : size_bytes.val ≤ SwiftSpec.maxU64 := U64.le_max size_bytes
    have hb1 : SwiftSpec.maxU64 * 8 ≤ U128.max := by rw [u128_max_val]; decide
    have hb2 : (SwiftSpec.maxU64 * 8) * SwiftSpec.nsPerSecond ≤ U128.max := by rw [u128_max_val]; decide
    obtain ⟨p1, hp1, hp1v⟩ := success (U128.mul_spec (x := UScalar.cast .U128 size_bytes) (y := 8#u128) (by
      rw [cast_u64_u128, show (8#u128).val = 8 from rfl]
      exact (Nat.mul_le_mul_right 8 hs_le).trans hb1))
    obtain ⟨bits, hbits, hbitsv⟩ := success (U128.mul_spec (x := p1) (y := swift.SWIFT_NS_PER_SECOND) (by
      rw [hp1v, cast_u64_u128, ns_per_sec_val, show (8#u128).val = 8 from rfl]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 8 hs_le)).trans hb2))
    obtain ⟨dur, hdur, hdurv⟩ := div_ceil_u128_refines bits (UScalar.cast .U128 rx_service_bps)
    have hdur_eq : dur.val = SwiftSpec.divCeil (8 * size_bytes.val * SwiftSpec.nsPerSecond) rx_service_bps.val := by
      rw [hdurv, hbitsv, hp1v, cast_u64_u128, cast_u64_u128, ns_per_sec_val, show (8#u128).val = 8 from rfl,
        Nat.mul_comm size_bytes.val 8]
    simp only [h0, ↓reduceIte, lift, bind_ok, hp1, hbits, hdur]
    have hmax_u64 : (UScalar.cast .U128 core.num.U64.MAX).val = U64.max := by
      rw [u64_max_val]; decide
    by_cases hgt : dur > UScalar.cast .U128 core.num.U64.MAX
    · have hgt' : SwiftSpec.maxU64 < dur.val := by
        have : (UScalar.cast .U128 core.num.U64.MAX).val < dur.val := hgt
        rw [hmax_u64, u64_max_val] at this
        exact this
      exact ⟨none, by simp only [hgt, ↓reduceIte], Or.inr (by rw [← hdur_eq]; exact hgt')⟩
    · have hle' : dur.val ≤ U64.max := by
        have := Nat.not_lt.mp hgt
        rwa [hmax_u64] at this
      exact ⟨some (UScalar.cast .U64 dur), by simp only [hgt, ↓reduceIte],
        ⟨hpos, by rw [cast_u128_u64 hle', hdur_eq]⟩⟩

theorem quantize_pool_u128_refines (ema : U128) (cap : U64) :
    ∃ r, swift.quantize_pool_u128 ema cap = ok r ∧
      r.val = SwiftSpec.quantizePool ema.val cap.val ∧ r.val ≤ SwiftSpec.maxRxLevel := by
  unfold swift.quantize_pool_u128 SwiftSpec.quantizePool
  by_cases h0 : cap = 0#u64
  · have h0' : cap.val = 0 := by rw [h0]; rfl
    exact ⟨0#u8, by simp [h0], by simp [h0'], by decide⟩
  · have hpos : 0 < cap.val := by
      rcases Nat.eq_zero_or_pos cap.val with e | e
      · exact absurd (UScalar.eq_of_val_eq (by rw [e]; rfl)) h0
      · exact e
    have hc_le : cap.val ≤ SwiftSpec.maxU64 := U64.le_max cap
    have hb : SwiftSpec.maxU64 * 2048 ≤ U128.max := by rw [u128_max_val]; decide
    obtain ⟨den, hden, hdenv⟩ := success (U128.mul_spec (x := UScalar.cast .U128 cap) (y := 2048#u128) (by
      rw [cast_u64_u128, show (2048#u128).val = 2048 from rfl]
      exact (Nat.mul_le_mul_right 2048 hc_le).trans hb))
    have hden_eq : den.val = cap.val * 2048 := by
      rw [hdenv, cast_u64_u128]; rfl
    obtain ⟨b, hb_ok, hbv⟩ := success (U128.div_spec ema (y := den) (by rw [hden_eq]; omega))
    have hb_eq : b.val = ema.val / (cap.val * 2048) := by rw [hbv, hden_eq]
    simp only [h0, ↓reduceIte, lift, bind_ok, hden, hb_ok, show cap.val ≠ 0 by omega]
    by_cases hge : b ≥ UScalar.cast .U128 swift.SWIFT_MAX_RX_LEVEL
    · have hge' : SwiftSpec.maxRxLevel ≤ b.val := by
        simpa [cast_u8_u128, max_rx_level_val] using hge
      refine ⟨swift.SWIFT_MAX_RX_LEVEL, by simp only [hge, ↓reduceIte], ?_, by simp⟩
      rw [max_rx_level_val, ← hb_eq, min_eq_left hge']
    · have hlt' : b.val < SwiftSpec.maxRxLevel := by
        have := Nat.lt_of_not_ge hge
        simpa [cast_u8_u128, max_rx_level_val] using this
      have hb_u8 : b.val ≤ U8.max := by rw [U8.max_eq]; simp only [SwiftSpec.maxRxLevel] at hlt'; omega
      refine ⟨UScalar.cast .U8 b, by simp only [hge, ↓reduceIte], ?_, ?_⟩
      · rw [cast_u128_u8 hb_u8, ← hb_eq, min_eq_right (Nat.le_of_lt hlt')]
      · rw [cast_u128_u8 hb_u8]; omega

theorem rx_buffer_level_refines (r : image.SwiftReceiverState) :
    ∃ lvl, swift.rx_buffer_level r = ok lvl ∧
      lvl.val = SwiftSpec.rxBufferLevel (receiverConfigOf r) (receiverStateOf r) ∧
      lvl.val ≤ SwiftSpec.maxRxLevel := by
  unfold swift.rx_buffer_level SwiftSpec.rxBufferLevel
  obtain ⟨pkts, hpkts, hpktsv, hpkts_le⟩ :=
    quantize_pool_u128_refines (UScalar.cast .U128 r.ema_packets_q16) r.rx_packets
  obtain ⟨bytes, hbytes, hbytesv, hbytes_le⟩ :=
    quantize_pool_u128_refines r.ema_bytes_q16 r.rx_bytes
  simp only [lift, bind_ok, hpkts, hbytes, cast_u64_u128] at hpktsv ⊢
  by_cases hge : pkts ≥ bytes
  · have hge' : bytes.val ≤ pkts.val := hge
    refine ⟨pkts, by simp [hge], ?_, hpkts_le⟩
    simp only [receiverConfigOf, receiverStateOf, ← hpktsv, ← hbytesv]
    omega
  · have hlt' : pkts.val < bytes.val := Nat.lt_of_not_ge hge
    refine ⟨bytes, by simp [hge], ?_, hbytes_le⟩
    simp only [receiverConfigOf, receiverStateOf, ← hpktsv, ← hbytesv]
    omega

theorem sends_feedback_refines (a : swift.SwiftReceiverAction) :
    swift.SwiftReceiverAction.sends_feedback a = ok (receiverActionOf a).sendsFeedback := by
  cases a <;> rfl

/-- Updating the circular ring at tail `(head + len) % cap` appends one reservation to the
    projected FIFO list without disturbing any active prefix entry. -/
private theorem ringEntries_append (r : image.SwiftReceiverState) (entry : image.SwiftRxReservation)
    (hcap_pos : 0 < r.ring.val.length) (hhead : r.ring_head.val < r.ring.val.length)
    (hlen : r.ring_len.val < r.ring.val.length)
    (r' : image.SwiftReceiverState)
    (hring : r'.ring.val = r.ring.val.set ((r.ring_head.val + r.ring_len.val) % r.ring.val.length) entry)
    (hhead' : r'.ring_head = r.ring_head)
    (hlen' : r'.ring_len.val = r.ring_len.val + 1) :
    ringEntries r' = ringEntries r ++ [rxResOf entry] := by
  unfold ringEntries
  have hlen_eq : r'.ring.val.length = r.ring.val.length := by rw [hring, List.length_set]
  have hne0 : r.ring.val.length ≠ 0 := by omega
  simp only [hlen_eq, hne0, ↓reduceIte, hlen', hhead', List.range_succ, List.map_append,
    List.map_cons, List.map_nil]
  congr 1
  · apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    have hne : (r.ring_head.val + i) % r.ring.val.length ≠
        (r.ring_head.val + r.ring_len.val) % r.ring.val.length := by
      intro heq
      by_cases ha : r.ring_head.val + i < r.ring.val.length <;>
        by_cases hb : r.ring_head.val + r.ring_len.val < r.ring.val.length
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq; omega
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
      · omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
    rw [hring, List.getElem?_set_ne hne.symm]
  · have hlt : (r.ring_head.val + r.ring_len.val) % r.ring.val.length < r.ring.val.length :=
      Nat.mod_lt _ hcap_pos
    simp [hring, List.getElem?_set_self hlt]

/-- Clearing the circular ring head and advancing `ring_head = (head + 1) % cap` pops the head
    of the projected FIFO list. -/
private theorem ringEntries_pop (r : image.SwiftReceiverState)
    (hcap_pos : 0 < r.ring.val.length) (hhead : r.ring_head.val < r.ring.val.length)
    (hlen_pos : 0 < r.ring_len.val) (hlen_le : r.ring_len.val ≤ r.ring.val.length)
    (r' : image.SwiftReceiverState)
    (hring : r'.ring.val = r.ring.val.set r.ring_head.val ⟨0#u64, 0#u64⟩)
    (hhead' : r'.ring_head.val = (r.ring_head.val + 1) % r.ring.val.length)
    (hlen' : r'.ring_len.val = r.ring_len.val - 1) :
    ringEntries r = rxResOf (r.ring.val[r.ring_head.val]?.getD ⟨0#u64, 0#u64⟩) :: ringEntries r' := by
  unfold ringEntries
  have hlen_eq : r'.ring.val.length = r.ring.val.length := by rw [hring, List.length_set]
  have hne0 : r.ring.val.length ≠ 0 := by omega
  simp only [hlen_eq, hne0, ↓reduceIte]
  have hrange : List.range r.ring_len.val = 0 :: (List.range (r.ring_len.val - 1)).map (· + 1) := by
    cases hk : r.ring_len.val with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel]
      exact List.range_succ_eq_map
  rw [hrange, List.map_cons, List.map_map]
  congr 1
  · simp [Nat.mod_eq_of_lt hhead]
  · rw [hlen']
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp_apply]
    have hidx : (r'.ring_head.val + i) % r.ring.val.length =
        (r.ring_head.val + (i + 1)) % r.ring.val.length := by
      rw [hhead', Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 i]
    have hne : (r.ring_head.val + (i + 1)) % r.ring.val.length ≠ r.ring_head.val := by
      intro heq
      by_cases ha : r.ring_head.val + (i + 1) < r.ring.val.length
      · rw [Nat.mod_eq_of_lt ha] at heq; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
    rw [hidx, hring, List.getElem?_set_ne hne.symm]

theorem ringEntries_head? (r : image.SwiftReceiverState)
    (hcap_pos : 0 < r.ring.val.length) (hhead : r.ring_head.val < r.ring.val.length) :
    (ringEntries r).head? =
      if r.ring_len.val = 0 then none
      else some (rxResOf (r.ring.val[r.ring_head.val]?.getD ⟨0#u64, 0#u64⟩)) := by
  unfold ringEntries
  simp only [show r.ring.val.length ≠ 0 by omega, ↓reduceIte]
  cases hk : r.ring_len.val with
  | zero => simp
  | succ k =>
    rw [List.range_succ_eq_map, List.map_cons]
    simp [Nat.mod_eq_of_lt hhead]

theorem build_receiver_feedback_refines (r : image.SwiftReceiverState)
    (a : swift.SwiftReceiverAction) (t1 now : U64) (hnow : now.val ≤ SwiftSpec.maxSwiftTimeNs) :
    ∃ fb, swift.build_receiver_feedback r a t1 now = ok fb ∧
      (match fb, (receiverActionOf a).feedbackKind? with
       | none, none => True
       | some p, some sk =>
           ackMetaValidNat p.header.meta.val = true ∧
           feedbackHeaderOf p.kind p.header =
             { kind := sk
               acknowledgment := r.expected_psn.val
               t1Ns := t1.val
               turnaroundOrT2Ns := now.val
               rxBufferLevel := SwiftSpec.rxBufferLevel (receiverConfigOf r) (receiverStateOf r)
               departed := false }
       | _, _ => False) := by
  unfold swift.build_receiver_feedback
  rw [sends_feedback_refines]
  simp only [bind_ok]
  cases a
  case NackSuppressed => exact ⟨none, by simp [receiverActionOf, ReceiverAction.sendsFeedback], trivial⟩
  case Silent => exact ⟨none, by simp [receiverActionOf, ReceiverAction.sendsFeedback], trivial⟩
  all_goals
    obtain ⟨lvl, hlvl, hlvlv, hlvl_le⟩ := rx_buffer_level_refines r
    obtain ⟨m, hm, hmv, hmt, hml, hmd⟩ := pack_ack_meta_refines now lvl false hnow hlvl_le
    simp only [receiverActionOf, ReceiverAction.sendsFeedback, ↓reduceIte, hlvl, hm, bind_ok]
    refine ⟨some _, rfl, ?_⟩
    simp [ReceiverAction.feedbackKind?, feedbackHeaderOf, feedbackKindOf,
      hmv, hmt, hml, hmd, hlvlv]

/-- `on_drain` refines `SwiftSpec.onDrain`, popping the circular FIFO head, zeroing its slot,
    updating both occupancy EMAs, arming/disarming the next earliest drain timer, and preserving
    `RingInv`. -/
theorem on_drain_refines (r : image.SwiftReceiverState) (stop now : U64)
    (hinv : RingInv r) :
    ∃ res r', swift.on_drain r stop now = ok (res, r') ∧
      match res, SwiftSpec.onDrain (receiverConfigOf r) (receiverStateOf r) stop.val now.val with
      | .Ok timer, .ok sr =>
          receiverStateOf r' = sr.state ∧
          timer.map (·.val) = sr.nextDrainTimerNs ∧
          RingInv r'
      | .Err e, .error se =>
          refusalOf e = se ∧ r' = r
      | _, _ => False := by
  unfold swift.on_drain SwiftSpec.onDrain
  cases harm : r.drain_armed
  · exact ⟨.Err .InvalidState, r, by simp [harm], by simp [receiverStateOf, harm, refusalOf]⟩
  · simp only [receiverStateOf, harm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hcap_pos : 0 < r.ring.val.length := hinv.cap_pos
    have hcap_ne0 : alloc.vec.Vec.len r.ring ≠ 0#usize := by
      intro h
      have h0 : (alloc.vec.Vec.len r.ring).val = (0#usize).val := congrArg UScalar.val h
      change r.ring.val.length = 0 at h0
      omega
    by_cases hlen0 : r.ring_len = 0#u32
    · have hlen0' : r.ring_len.val = 0 := by rw [hlen0]; rfl
      have hempty : ringEntries r = [] := by simp [ringEntries, hlen0']
      exact ⟨.Err .InvalidState, r, by simp [hlen0], by simp [hempty, refusalOf]⟩
    · have hlen_pos : 0 < r.ring_len.val := by
        rcases Nat.eq_zero_or_pos r.ring_len.val with e | e
        · exact absurd (UScalar.eq_of_val_eq (by rw [e]; rfl)) hlen0
        · exact e
      have hhead_lt : (UScalar.cast .Usize r.ring_head) < alloc.vec.Vec.len r.ring := by
        show (UScalar.cast .Usize r.ring_head).val < r.ring.val.length
        rw [cast_u32_usize]; exact hinv.head_lt
      have hhead_not_ge : ¬ (UScalar.cast .Usize r.ring_head ≥ alloc.vec.Vec.len r.ring) :=
        not_le.mpr hhead_lt
      obtain ⟨entry, hentry, hentryv⟩ := vec_index_ok r.ring
        (UScalar.cast .Usize r.ring_head) (by rw [cast_u32_usize]; exact hinv.head_lt)
      have hentry_get : r.ring.val[r.ring_head.val]?.getD ⟨0#u64, 0#u64⟩ = entry := by
        rw [List.getElem?_eq_getElem hinv.head_lt, Option.getD_some, hentryv]
        simp [cast_u32_usize]
      have hhead_entries : ∃ tail, ringEntries r = rxResOf entry :: tail := by
        have hrange : List.range r.ring_len.val = 0 :: (List.range (r.ring_len.val - 1)).map (· + 1) := by
          cases hk : r.ring_len.val with
          | zero => omega
          | succ k => simp only [Nat.add_sub_cancel]; exact List.range_succ_eq_map
        refine ⟨(List.range (r.ring_len.val - 1)).map (fun i =>
          rxResOf (r.ring.val[(r.ring_head.val + (i + 1)) % r.ring.val.length]?.getD ⟨0#u64, 0#u64⟩)), ?_⟩
        unfold ringEntries
        simp only [show r.ring.val.length ≠ 0 by omega, ↓reduceIte, hrange, List.map_cons,
          List.map_map, Nat.add_zero, Nat.mod_eq_of_lt hinv.head_lt, hentry_get]
        rfl
      obtain ⟨tail, hring_eq⟩ := hhead_entries
      simp only [hlen0, hcap_ne0, hhead_not_ge, ↓reduceIte, lift, bind_ok, hentry, hring_eq]
      by_cases hfin : entry.finish_ns != now
      · have hfin' : (rxResOf entry).finishNs ≠ now.val := by
          simp only [bne_iff_ne, ne_eq] at hfin
          intro e; exact hfin (UScalar.eq_of_val_eq e)
        exact ⟨.Err .InvalidState, r, by simp [hfin], by simp [hfin', refusalOf]⟩
      · have hfin_eq : entry.finish_ns.val = now.val := by
          simp only [bne_iff_ne, ne_eq, not_not] at hfin; rw [hfin]
        have hused_ne0 : r.used_packets ≠ 0#u64 := by
          intro h; have : r.used_packets.val = 0 := by rw [h]; rfl
          have := hinv.len_eq_used; omega
        by_cases hbytes_lt : r.used_bytes < entry.bytes
        · have hbytes_lt' : r.used_bytes.val < (rxResOf entry).bytes := hbytes_lt
          exact ⟨.Err .InvalidState, r, by simp [hfin, hused_ne0, hbytes_lt],
            by simp [hbytes_lt', refusalOf]⟩
        · have hbytes_ge : entry.bytes.val ≤ r.used_bytes.val := Nat.not_lt.mp hbytes_lt
          obtain ⟨_, back, hmut, _, hmutv⟩ := vec_index_mut_ok r.ring
            (UScalar.cast .Usize r.ring_head) (by rw [cast_u32_usize]; exact hinv.head_lt)
          have hhead_u : r.ring_head.val < SwiftSpec.maxRxPacketsBound := by
            have := hinv.head_lt; have := hinv.cap_eq; have := hinv.cap_bound; omega
          obtain ⟨h1, hh1, hh1v⟩ := success (Usize.add_spec (x := UScalar.cast .Usize r.ring_head) (y := 1#usize)
            (by
              rw [cast_u32_usize]
              have hmu := usize_max_ge_u32
              simp only [SwiftSpec.maxRxPacketsBound] at hhead_u
              change r.ring_head.val + 1 ≤ Usize.max; omega))
          obtain ⟨h2, hh2, hh2v⟩ := success (Usize.rem_spec h1 (y := alloc.vec.Vec.len r.ring)
            (by change r.ring.val.length ≠ 0; omega))
          have hh2_eq : h2.val = (r.ring_head.val + 1) % r.ring.val.length := by
            rw [hh2v, hh1v, cast_u32_usize]; rfl
          have hh2_lt : h2.val < r.ring.val.length := by rw [hh2_eq]; exact Nat.mod_lt _ hcap_pos
          have hh2_u32 : h2.val ≤ U32.max := by
            have := hinv.cap_eq; have := hinv.cap_bound
            rw [u32_max_val, SwiftSpec.maxU32]; simp only [SwiftSpec.maxRxPacketsBound] at this; omega
          obtain ⟨len1, hlen1, hlen1v, _⟩ := success (U32.sub_spec (x := r.ring_len) (y := 1#u32) (by simp; omega))
          obtain ⟨up1, hup1, hup1v, _⟩ := success (U64.sub_spec (x := r.used_packets) (y := 1#u64) (by
            have := hinv.len_eq_used; simp; omega))
          obtain ⟨ub1, hub1, hub1v, _⟩ := success (U64.sub_spec (x := r.used_bytes) (y := entry.bytes) hbytes_ge)
          have hup1_le : up1.val ≤ r.rx_packets.val := by
            have := hinv.len_le; have := hinv.cap_eq; have := hinv.len_eq_used; simp at hup1v; omega
          have hub1_le_rb : ub1.val ≤ r.rx_bytes.val := by
            have := hinv.used_bytes_le; omega
          have hbp64 : SwiftSpec.maxRxPacketsBound * SwiftSpec.Q16 ≤ U64.max := by rw [u64_max_val]; decide
          obtain ⟨psamp, hpsamp, hpsampv⟩ := success (U64.mul_spec (x := up1) (y := swift.SWIFT_Q16) (by
            rw [q16_val]; exact (Nat.mul_le_mul_right _ (hup1_le.trans hinv.cap_bound)).trans hbp64))
          have hbb128 : SwiftSpec.maxU64 * SwiftSpec.Q16 ≤ U128.max := by rw [u128_max_val]; decide
          obtain ⟨bsamp, hbsamp, hbsampv⟩ := success (U128.mul_spec (x := UScalar.cast .U128 ub1)
            (y := UScalar.cast .U128 swift.SWIFT_Q16) (by
              rw [cast_u64_u128, cast_u64_u128, q16_val]
              exact (Nat.mul_le_mul_right _ (U64.le_max ub1)).trans hbb128))
          obtain ⟨ep1, hep1, hep1v⟩ := ema_update_u64_refines r.ema_packets_q16 psamp r.ema_q16 hinv.ema_le
          have hrb_le : r.rx_bytes.val ≤ SwiftSpec.maxU64 := U64.le_max r.rx_bytes
          have hub1_le : ub1.val ≤ SwiftSpec.maxU64 := U64.le_max ub1
          obtain ⟨eb1, heb1, heb1v⟩ := ema_update_u128_refines r.ema_bytes_q16 bsamp r.ema_q16
            hinv.ema_le
            (hinv.ema_bytes_le.trans (Nat.mul_le_mul_right _ hrb_le))
            (by rw [hbsampv, cast_u64_u128, cast_u64_u128, q16_val]; exact Nat.mul_le_mul_right _ hub1_le)
          have hring_back : (back ⟨0#u64, 0#u64⟩).val = r.ring.val.set r.ring_head.val ⟨0#u64, 0#u64⟩ := by
            simpa [cast_u32_usize] using hmutv ⟨0#u64, 0#u64⟩
          have hv_len : (back ⟨0#u64, 0#u64⟩).val.length = r.ring.val.length := by
            rw [hring_back, List.length_set]
          have hpop_tail : ∀ rnew : image.SwiftReceiverState,
              rnew.ring = back ⟨0#u64, 0#u64⟩ →
              rnew.ring_head = UScalar.cast .U32 h2 →
              rnew.ring_len = len1 →
              ringEntries rnew = tail := by
            intro rnew hrn hhn hln
            have hp := ringEntries_pop r hcap_pos hinv.head_lt hlen_pos hinv.len_le rnew
              (by rw [hrn, hring_back]) (by rw [hhn, cast_usize_u32 hh2_u32, hh2_eq])
              (by rw [hln, hlen1v]; rfl)
            rw [hring_eq, hentry_get] at hp
            exact (List.cons.inj hp).2.symm
          have hema_bound_p : ep1.val ≤ r.rx_packets.val * SwiftSpec.Q16 := by
            rw [hep1v, hpsampv, q16_val]
            exact emaUpdate_le_of_le hinv.ema_le hinv.ema_pkts_le (Nat.mul_le_mul_right _ hup1_le)
          have hema_bound_b : eb1.val ≤ r.rx_bytes.val * SwiftSpec.Q16 := by
            rw [heb1v, hbsampv, cast_u64_u128, cast_u64_u128, q16_val]
            exact emaUpdate_le_of_le hinv.ema_le hinv.ema_bytes_le (Nat.mul_le_mul_right _ hub1_le_rb)
          have hnoerr : ¬ ((rxResOf entry).finishNs ≠ now.val ∨ r.used_packets.val = 0 ∨
              r.used_bytes.val < (rxResOf entry).bytes) := by
            simp only [rxResOf]; have := hinv.len_eq_used; omega
          have hbind_pair : ∀ {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ),
              (do let (x, y) ← ok (a, b); f x y) = f a b := fun _ _ _ => by rw [bind_ok]; rfl
          simp only [hfin, hused_ne0, hbytes_lt, ↓reduceIte, hmut, hbind_pair, hh1, hh2, hlen1,
            hup1, hub1, hpsamp, hbsamp, hep1, heb1, hnoerr, bind_ok]
          have hnew_inv : ∀ armed : Bool,
              RingInv { r with
                used_packets := up1
                used_bytes := ub1
                ema_packets_q16 := ep1
                ema_bytes_q16 := eb1
                drain_armed := armed
                ring_head := UScalar.cast .U32 h2
                ring_len := len1
                ring := back ⟨0#u64, 0#u64⟩ } := by
            intro armed
            exact
              { cap_eq := by simp [hv_len, hinv.cap_eq]
                cap_pos := by simp [hv_len, hinv.cap_pos]
                cap_bound := hinv.cap_bound
                head_lt := by simp [hv_len, cast_usize_u32 hh2_u32, hh2_lt]
                len_le := by simp [hv_len, hlen1v]; have := hinv.len_le; omega
                len_eq_used := by simp [hlen1v, hup1v]; have := hinv.len_eq_used; omega
                used_bytes_le := hub1_le_rb
                ema_le := hinv.ema_le
                ema_pkts_le := hema_bound_p
                ema_bytes_le := hema_bound_b
                ack_every_pos := hinv.ack_every_pos
                packets_since_ack_lt := hinv.packets_since_ack_lt
                rx_service_pos := hinv.rx_service_pos }
          by_cases hlen1_pos : len1 > 0#u32
          · have hlen1_pos' : 0 < len1.val := hlen1_pos
            have hh2_cast_lt : (UScalar.cast .Usize (UScalar.cast .U32 h2)).val < (back ⟨0#u64, 0#u64⟩).val.length := by
              rw [cast_u32_usize, cast_usize_u32 hh2_u32, hv_len]; exact hh2_lt
            obtain ⟨nxt, hnxt, hnxtv⟩ := vec_index_ok (back ⟨0#u64, 0#u64⟩)
              (UScalar.cast .Usize (UScalar.cast .U32 h2)) hh2_cast_lt
            let rbase : image.SwiftReceiverState :=
              { r with
                used_packets := up1, used_bytes := ub1, ema_packets_q16 := ep1, ema_bytes_q16 := eb1,
                ring_head := UScalar.cast .U32 h2, ring_len := len1, ring := back ⟨0#u64, 0#u64⟩ }
            have htail_eq : ringEntries rbase = tail := hpop_tail rbase rfl rfl rfl
            have htail_head : tail.head? = some (rxResOf nxt) := by
              rw [← htail_eq, ringEntries_head? rbase (by simp [rbase, hv_len, hcap_pos])
                (by simp [rbase, hv_len, cast_usize_u32 hh2_u32, hh2_lt])]
              simp only [rbase, show len1.val ≠ 0 by omega, ↓reduceIte]
              congr 1; congr 1
              rw [List.getElem?_eq_getElem (by rw [hv_len, cast_usize_u32 hh2_u32]; exact hh2_lt),
                Option.getD_some, hnxtv]
              simp [cast_u32_usize]
            simp only [hlen1_pos, ↓reduceIte, hnxt, bind_ok, htail_head]
            by_cases hle_stop : nxt.finish_ns ≤ stop
            · have hle_stop' : nxt.finish_ns.val ≤ stop.val := hle_stop
              refine ⟨.Ok (some nxt.finish_ns), rbase,
                by simp only [rbase, hle_stop, Bool.false_eq_true, ↓reduceIte, harm], ?_, ?_,
                hnew_inv r.drain_armed⟩
              · simp only [rbase, receiverStateOf, receiverConfigOf, rxResOf, hle_stop', ↓reduceIte,
                  Option.isSome_some, harm, hup1v, hub1v, hep1v, heb1v, hpsampv, hbsampv,
                  cast_u64_u128, q16_val, show (1#u64).val = 1 from rfl]
                exact congrArg (fun rs =>
                  ({ expectedPsn := r.expected_psn.val, packetsSinceAck := r.packets_since_ack.val,
                     lastNack := r.last_nack.map nackMarkOf, usedPackets := r.used_packets.val - 1,
                     usedBytes := r.used_bytes.val - entry.bytes.val,
                     emaPacketsQ16 := emaUpdate r.ema_packets_q16.val ((r.used_packets.val - 1) * Q16) r.ema_q16.val,
                     emaBytesQ16 := emaUpdate r.ema_bytes_q16.val ((r.used_bytes.val - entry.bytes.val) * Q16) r.ema_q16.val,
                     lastFinishNs := r.last_finish_ns.val, drainArmed := true, reservations := rs } : ReceiverState))
                  (by simpa [rbase, harm] using hpop_tail rbase rfl rfl rfl)
              · simp [hle_stop', rxResOf]
            · have hgt_stop' : ¬ nxt.finish_ns.val ≤ stop.val := hle_stop
              let rdis : image.SwiftReceiverState := { rbase with drain_armed := false }
              refine ⟨.Ok none, rdis,
                by simp only [rdis, rbase, hle_stop, Bool.false_eq_true, ↓reduceIte], ?_, ?_, hnew_inv false⟩
              · simp only [rdis, rbase, receiverStateOf, receiverConfigOf, rxResOf, hgt_stop', ↓reduceIte,
                  Option.isSome_none, hup1v, hub1v, hep1v, heb1v, hpsampv, hbsampv,
                  cast_u64_u128, q16_val, show (1#u64).val = 1 from rfl]
                exact congrArg (fun rs =>
                  ({ expectedPsn := r.expected_psn.val, packetsSinceAck := r.packets_since_ack.val,
                     lastNack := r.last_nack.map nackMarkOf, usedPackets := r.used_packets.val - 1,
                     usedBytes := r.used_bytes.val - entry.bytes.val,
                     emaPacketsQ16 := emaUpdate r.ema_packets_q16.val ((r.used_packets.val - 1) * Q16) r.ema_q16.val,
                     emaBytesQ16 := emaUpdate r.ema_bytes_q16.val ((r.used_bytes.val - entry.bytes.val) * Q16) r.ema_q16.val,
                     lastFinishNs := r.last_finish_ns.val, drainArmed := false, reservations := rs } : ReceiverState))
                  (by simpa [rdis, rbase] using hpop_tail rdis rfl rfl rfl)
              · simp [hgt_stop', rxResOf]
          · have hlen1_0 : len1.val = 0 := by
              have := Nat.not_lt.mp hlen1_pos; simp at this; omega
            let rbase : image.SwiftReceiverState :=
              { r with
                used_packets := up1, used_bytes := ub1, ema_packets_q16 := ep1, ema_bytes_q16 := eb1,
                drain_armed := false, ring_head := UScalar.cast .U32 h2, ring_len := len1,
                ring := back ⟨0#u64, 0#u64⟩ }
            have htail_eq : ringEntries rbase = tail := hpop_tail rbase rfl rfl rfl
            have htail_head : tail.head? = none := by
              rw [← htail_eq, ringEntries_head? rbase (by simp [rbase, hv_len, hcap_pos])
                (by simp [rbase, hv_len, cast_usize_u32 hh2_u32, hh2_lt])]
              simp [rbase, hlen1_0]
            simp only [hlen1_pos, ↓reduceIte, htail_head, Option.isSome_none]
            refine ⟨.Ok none, rbase, rfl, ?_, rfl, hnew_inv false⟩
            simp only [rbase, receiverStateOf, hup1v, hub1v, hep1v, heb1v, hpsampv,
              hbsampv, cast_u64_u128, q16_val, rxResOf]
            exact congrArg (fun rs =>
              ({ expectedPsn := r.expected_psn.val, packetsSinceAck := r.packets_since_ack.val,
                 lastNack := r.last_nack.map nackMarkOf, usedPackets := r.used_packets.val - 1,
                 usedBytes := r.used_bytes.val - entry.bytes.val,
                 emaPacketsQ16 := emaUpdate r.ema_packets_q16.val ((r.used_packets.val - 1) * Q16) r.ema_q16.val,
                 emaBytesQ16 := emaUpdate r.ema_bytes_q16.val ((r.used_bytes.val - entry.bytes.val) * Q16) r.ema_q16.val,
                 lastFinishNs := r.last_finish_ns.val, drainArmed := false, reservations := rs } : ReceiverState))
              (hpop_tail rbase rfl rfl rfl)

/-- Helper refinement for `reserve_rx_pool` when both packet and byte pools have room. -/
theorem reserve_rx_pool_refines (r : image.SwiftReceiverState) (stop now size : U64)
    (hinv : RingInv r)
    (hpkts : r.used_packets.val + 1 ≤ r.rx_packets.val)
    (hbytes : r.used_bytes.val + size.val ≤ r.rx_bytes.val) :
    let serviceNs := SwiftSpec.rxServiceNs size.val r.rx_service_bps.val
    let finishNs := max now.val r.last_finish_ns.val + serviceNs
    if finishNs > SwiftSpec.maxU64 then
      swift.reserve_rx_pool r stop now size = ok (.Err .TimeOverflow, r)
    else
      ∃ timer r',
        swift.reserve_rx_pool r stop now size = ok (.Ok timer, r') ∧
        receiverConfigOf r' = receiverConfigOf r ∧
        RingInv r' ∧
        receiverStateOf r' =
          { receiverStateOf r with
            usedPackets := r.used_packets.val + 1
            usedBytes := r.used_bytes.val + size.val
            emaPacketsQ16 := SwiftSpec.emaUpdate r.ema_packets_q16.val ((r.used_packets.val + 1) * SwiftSpec.Q16) r.ema_q16.val
            emaBytesQ16 := SwiftSpec.emaUpdate r.ema_bytes_q16.val ((r.used_bytes.val + size.val) * SwiftSpec.Q16) r.ema_q16.val
            lastFinishNs := finishNs
            drainArmed := r.drain_armed || (!r.drain_armed && decide (finishNs ≤ stop.val))
            reservations := ringEntries r ++ [⟨finishNs, size.val⟩] } ∧
        timer.map (·.val) = (if !r.drain_armed && decide (finishNs ≤ stop.val) then some finishNs else none) := by
  intro serviceNs finishNs
  obtain ⟨opt, hsrv, hrx⟩ := rx_service_ns_refines size r.rx_service_bps
  unfold swift.reserve_rx_pool
  rw [hsrv, bind_ok]
  cases opt with
  | none =>
    have hgt : SwiftSpec.maxU64 < serviceNs := by
      rcases hrx with h0 | hlt
      · have := hinv.rx_service_pos; omega
      · exact hlt
    have hfin_gt : finishNs > SwiftSpec.maxU64 := by dsimp only [finishNs]; omega
    simp [hfin_gt, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | some dur =>
    obtain ⟨_, hdurv⟩ := hrx
    have hstart_eq : (if now ≥ r.last_finish_ns then now else r.last_finish_ns).val =
        max now.val r.last_finish_ns.val := by
      by_cases hge : now ≥ r.last_finish_ns
      · have hge' : r.last_finish_ns.val ≤ now.val := hge; simp [hge, hge']
      · have hlt' : now.val < r.last_finish_ns.val := Nat.lt_of_not_ge hge
        simp [hge, Nat.le_of_lt hlt']
    let start_ns := if now ≥ r.last_finish_ns then now else r.last_finish_ns
    have hif_ok : (if now ≥ r.last_finish_ns then ok now else ok r.last_finish_ns) = ok start_ns := by
      dsimp only [start_ns]; split <;> rfl
    simp only [bind_ok, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, hif_ok, lift]
    have hsum_eq : start_ns.val + dur.val = finishNs := by
      dsimp only [finishNs, serviceNs]; rw [hstart_eq, hdurv]
    cases hchk : U64.checked_add start_ns dur with
    | none =>
      have hgt := U64.checked_add_bv_spec start_ns dur
      rw [hchk] at hgt
      have hfin_gt : finishNs > SwiftSpec.maxU64 := by rw [← hsum_eq, ← u64_max_val]; exact hgt
      simp [hfin_gt, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | some fin =>
      have hfin_spec := U64.checked_add_bv_spec start_ns dur
      rw [hchk] at hfin_spec
      have hfin_val : fin.val = finishNs := by rw [← hsum_eq]; exact hfin_spec.2.1
      have hfin_le : ¬ finishNs > SwiftSpec.maxU64 := by
        rw [← hfin_val]; exact Nat.not_lt.mpr (U64.le_max fin)
      have hcap_pos : 0 < r.ring.val.length := hinv.cap_pos
      have hcap_ne0 : alloc.vec.Vec.len r.ring ≠ 0#usize := by
        intro h
        have h0 : (alloc.vec.Vec.len r.ring).val = (0#usize).val := congrArg UScalar.val h
        change r.ring.val.length = 0 at h0
        omega
      have hlen_lt_cap : r.ring_len.val < r.ring.val.length := by
        have := hinv.len_eq_used; have := hinv.cap_eq; omega
      have hlen_not_ge : ¬ (UScalar.cast .Usize r.ring_len ≥ alloc.vec.Vec.len r.ring) := by
        intro h; have : r.ring.val.length ≤ r.ring_len.val := by simpa [cast_u32_usize] using h
        omega
      have hhead_not_ge : ¬ (UScalar.cast .Usize r.ring_head ≥ alloc.vec.Vec.len r.ring) := by
        intro h; have : r.ring.val.length ≤ r.ring_head.val := by simpa [cast_u32_usize] using h
        have := hinv.head_lt; omega
      obtain ⟨hlh, hhlh, hhlhv⟩ := success (Usize.add_spec (x := UScalar.cast .Usize r.ring_head)
        (y := UScalar.cast .Usize r.ring_len) (by
          rw [cast_u32_usize, cast_u32_usize]
          have h1 := hinv.head_lt; have h2 := hinv.cap_eq; have h3 := hinv.cap_bound
          have hmu := usize_max_ge_u32
          simp only [SwiftSpec.maxRxPacketsBound] at h3; omega))
      obtain ⟨tail, htail, htailv⟩ := success (Usize.rem_spec hlh (y := alloc.vec.Vec.len r.ring)
        (by change r.ring.val.length ≠ 0; omega))
      have htail_eq : tail.val = (r.ring_head.val + r.ring_len.val) % r.ring.val.length := by
        rw [htailv, hhlhv, cast_u32_usize, cast_u32_usize]; rfl
      have htail_lt : tail.val < r.ring.val.length := by rw [htail_eq]; exact Nat.mod_lt _ hcap_pos
      obtain ⟨_, back, hmut, _, hmutv⟩ := vec_index_mut_ok r.ring tail htail_lt
      obtain ⟨len1, hlen1, hlen1v⟩ := success (U32.add_spec (x := r.ring_len) (y := 1#u32) (by
        have := hinv.cap_eq; have := hinv.cap_bound; rw [u32_max_val, SwiftSpec.maxU32]
        simp only [SwiftSpec.maxRxPacketsBound] at this; simp; omega))
      obtain ⟨up1, hup1, hup1v⟩ := success (U64.add_spec (x := r.used_packets) (y := 1#u64) (by
        have := hinv.cap_bound; rw [u64_max_val, SwiftSpec.maxU64]
        simp only [SwiftSpec.maxRxPacketsBound] at this; simp; omega))
      obtain ⟨ub1, hub1, hub1v⟩ := success (U64.add_spec (x := r.used_bytes) (y := size) (by
        rw [u64_max_val]; exact hbytes.trans (U64.le_max r.rx_bytes)))
      have hbp64 : SwiftSpec.maxRxPacketsBound * SwiftSpec.Q16 ≤ U64.max := by rw [u64_max_val]; decide
      obtain ⟨psamp, hpsamp, hpsampv⟩ := success (U64.mul_spec (x := up1) (y := swift.SWIFT_Q16) (by
        rw [q16_val, hup1v, show (1#u64).val = 1 from rfl]
        exact (Nat.mul_le_mul_right _ (hpkts.trans hinv.cap_bound)).trans hbp64))
      have hbb128 : SwiftSpec.maxU64 * SwiftSpec.Q16 ≤ U128.max := by rw [u128_max_val]; decide
      obtain ⟨bsamp, hbsamp, hbsampv⟩ := success (U128.mul_spec (x := UScalar.cast .U128 ub1)
        (y := UScalar.cast .U128 swift.SWIFT_Q16) (by
          rw [cast_u64_u128, cast_u64_u128, q16_val]
          exact (Nat.mul_le_mul_right _ (U64.le_max ub1)).trans hbb128))
      obtain ⟨ep1, hep1, hep1v⟩ := ema_update_u64_refines r.ema_packets_q16 psamp r.ema_q16 hinv.ema_le
      have hrb_le : r.rx_bytes.val ≤ SwiftSpec.maxU64 := U64.le_max r.rx_bytes
      have hub1_le : ub1.val ≤ SwiftSpec.maxU64 := U64.le_max ub1
      obtain ⟨eb1, heb1, heb1v⟩ := ema_update_u128_refines r.ema_bytes_q16 bsamp r.ema_q16
        hinv.ema_le
        (hinv.ema_bytes_le.trans (Nat.mul_le_mul_right _ hrb_le))
        (by rw [hbsampv, cast_u64_u128, cast_u64_u128, q16_val]; exact Nat.mul_le_mul_right _ hub1_le)
      have hring_back : (back ⟨fin, size⟩).val =
          r.ring.val.set ((r.ring_head.val + r.ring_len.val) % r.ring.val.length) ⟨fin, size⟩ := by
        rw [← htail_eq]; exact hmutv ⟨fin, size⟩
      have hv_len : (back ⟨fin, size⟩).val.length = r.ring.val.length := by
        rw [hring_back, List.length_set]
      have hema_bound_p : ep1.val ≤ r.rx_packets.val * SwiftSpec.Q16 := by
        rw [hep1v, hpsampv, hup1v, q16_val]; simp only [show (1#u64).val = 1 from rfl]
        exact emaUpdate_le_of_le hinv.ema_le hinv.ema_pkts_le (Nat.mul_le_mul_right _ hpkts)
      have hema_bound_b : eb1.val ≤ r.rx_bytes.val * SwiftSpec.Q16 := by
        rw [heb1v, hbsampv, cast_u64_u128, cast_u64_u128, hub1v, q16_val]
        exact emaUpdate_le_of_le hinv.ema_le hinv.ema_bytes_le (Nat.mul_le_mul_right _ hbytes)
      let rnew : Bool → image.SwiftReceiverState := fun armed =>
        { r with
          used_packets := up1, used_bytes := ub1, ema_packets_q16 := ep1, ema_bytes_q16 := eb1,
          last_finish_ns := fin, drain_armed := armed, ring_len := len1, ring := back ⟨fin, size⟩ }
      have hmk_inv : ∀ armed : Bool, RingInv (rnew armed) := by
        intro armed
        exact
          { cap_eq := by simp [rnew, hv_len, hinv.cap_eq]
            cap_pos := by simp [rnew, hv_len, hinv.cap_pos]
            cap_bound := hinv.cap_bound
            head_lt := by simp [rnew, hv_len, hinv.head_lt]
            len_le := by simp [rnew, hv_len, hlen1v]; omega
            len_eq_used := by simp [rnew, hlen1v, hup1v, hinv.len_eq_used]
            used_bytes_le := by simp [rnew, hub1v]; exact hbytes
            ema_le := hinv.ema_le
            ema_pkts_le := hema_bound_p
            ema_bytes_le := hema_bound_b
            ack_every_pos := hinv.ack_every_pos
            packets_since_ack_lt := hinv.packets_since_ack_lt
            rx_service_pos := hinv.rx_service_pos }
      have happ : ∀ armed : Bool,
          ringEntries (rnew armed) = ringEntries r ++ [⟨finishNs, size.val⟩] := by
        intro armed
        have h := ringEntries_append r ⟨fin, size⟩ hcap_pos hinv.head_lt hlen_lt_cap
          (rnew armed) hring_back rfl (by simp [rnew, hlen1v])
        simpa [rxResOf, hfin_val] using h
      have hbind_pair : ∀ {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ),
          (do let (x, y) ← ok (a, b); f x y) = f a b := fun _ _ _ => by rw [bind_ok]; rfl
      simp only [hfin_le, ↓reduceIte, hcap_ne0, hlen_not_ge, hhead_not_ge,
        hhlh, htail, hmut, hbind_pair, hlen1, hup1, hub1, hpsamp, hbsamp, hep1, heb1, bind_ok]
      cases harm : r.drain_armed
      · by_cases hle_stop : fin ≤ stop
        · have hle_stop' : finishNs ≤ stop.val := by rw [← hfin_val]; exact hle_stop
          refine ⟨some fin, rnew true, by simp only [rnew, hle_stop, Bool.false_eq_true, ↓reduceIte], rfl, hmk_inv true, ?_, by simp [hle_stop', hfin_val]⟩
          simp only [rnew, receiverStateOf, hup1v, hub1v, hep1v, heb1v, hpsampv, hbsampv, hfin_val,
            cast_u64_u128, q16_val, hle_stop', decide_true, Bool.not_false, Bool.and_self,
            Bool.false_or, show (1#u64).val = 1 from rfl]
          exact congrArg (fun rs =>
            ({ expectedPsn := r.expected_psn.val, packetsSinceAck := r.packets_since_ack.val,
               lastNack := r.last_nack.map nackMarkOf, usedPackets := r.used_packets.val + 1,
               usedBytes := r.used_bytes.val + size.val,
               emaPacketsQ16 := emaUpdate r.ema_packets_q16.val ((r.used_packets.val + 1) * Q16) r.ema_q16.val,
               emaBytesQ16 := emaUpdate r.ema_bytes_q16.val ((r.used_bytes.val + size.val) * Q16) r.ema_q16.val,
               lastFinishNs := finishNs, drainArmed := true, reservations := rs } : ReceiverState))
            (happ true)
        · have hgt_stop' : ¬ finishNs ≤ stop.val := by rw [← hfin_val]; exact hle_stop
          refine ⟨none, rnew false, by simp only [rnew, hle_stop, Bool.false_eq_true, ↓reduceIte], rfl, hmk_inv false, ?_, by simp [hgt_stop']⟩
          simp only [rnew, receiverStateOf, hup1v, hub1v, hep1v, heb1v, hpsampv, hbsampv, hfin_val,
            cast_u64_u128, q16_val, hgt_stop', decide_false, Bool.not_false, Bool.and_false,
            Bool.false_or, show (1#u64).val = 1 from rfl]
          exact congrArg (fun rs =>
            ({ expectedPsn := r.expected_psn.val, packetsSinceAck := r.packets_since_ack.val,
               lastNack := r.last_nack.map nackMarkOf, usedPackets := r.used_packets.val + 1,
               usedBytes := r.used_bytes.val + size.val,
               emaPacketsQ16 := emaUpdate r.ema_packets_q16.val ((r.used_packets.val + 1) * Q16) r.ema_q16.val,
               emaBytesQ16 := emaUpdate r.ema_bytes_q16.val ((r.used_bytes.val + size.val) * Q16) r.ema_q16.val,
               lastFinishNs := finishNs, drainArmed := false, reservations := rs } : ReceiverState))
            (happ false)
      · refine ⟨none, rnew true, by simp only [rnew, ↓reduceIte], rfl, hmk_inv true, ?_, by simp⟩
        simp only [rnew, receiverStateOf, hup1v, hub1v, hep1v, heb1v, hpsampv, hbsampv, hfin_val,
          cast_u64_u128, q16_val, Bool.not_true, Bool.false_and, Bool.true_or,
          show (1#u64).val = 1 from rfl]
        exact congrArg (fun rs =>
          ({ expectedPsn := r.expected_psn.val, packetsSinceAck := r.packets_since_ack.val,
             lastNack := r.last_nack.map nackMarkOf, usedPackets := r.used_packets.val + 1,
             usedBytes := r.used_bytes.val + size.val,
             emaPacketsQ16 := emaUpdate r.ema_packets_q16.val ((r.used_packets.val + 1) * Q16) r.ema_q16.val,
             emaBytesQ16 := emaUpdate r.ema_bytes_q16.val ((r.used_bytes.val + size.val) * Q16) r.ema_q16.val,
             lastFinishNs := finishNs, drainArmed := true, reservations := rs } : ReceiverState))
          (happ true)

/-- `on_data` refines `SwiftSpec.onData` across all refusal paths, pool-exhaustion
    `ResourceNack` (preserving `expected_psn` and pool counters), and Go-Back-N receipt
    (in-order, duplicate, out-of-order NACK / suppressed NACK), while preserving `RingInv`. -/
theorem on_data_refines (r : image.SwiftReceiverState) (stop now size : U64)
    (h : image.SwiftDataHeader) (hinv : RingInv r) :
    ∃ res r', swift.on_data r stop now size h = ok (res, r') ∧
      match res, SwiftSpec.onData (receiverConfigOf r) (receiverStateOf r) stop.val now.val size.val (dataHeaderOf h) with
      | .Ok out, .ok sr =>
          receiverStateOf r' = sr.state ∧
          receiverActionOf out.action = sr.action ∧
          out.advance_bytes.val = sr.advanceBytes ∧
          out.drain_timer_ns.map (·.val) = sr.drainTimerNs ∧
          (match out.feedback, sr.feedback with
           | none, none => True
           | some p, some sfb =>
               ackMetaValidNat p.header.meta.val = true ∧
               feedbackHeaderOf p.kind p.header = sfb
           | _, _ => False) ∧
          RingInv r'
      | .Err e, .error se =>
          refusalOf e = se ∧ r' = r
      | _, _ => False := by
  unfold swift.on_data SwiftSpec.onData
  cases hdep : h.departed
  · exact ⟨.Err .UnstampedPacket, r, by simp, by simp [dataHeaderOf, hdep, refusalOf]⟩
  · simp only [dataHeaderOf, hdep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases ht1 : h.t1_ns > now
    · have ht1' : h.t1_ns.val > now.val := ht1
      exact ⟨.Err .NonMonotoneTimestamp, r, by simp [ht1], by simp [ht1', refusalOf]⟩
    · have ht1' : ¬ h.t1_ns.val > now.val := ht1
      rw [swift_max_time_ns_ok]
      simp only [ht1, ↓reduceIte, bind_ok]
      by_cases hnow_gt : now > U64.ofNat SwiftSpec.maxSwiftTimeNs (by decide)
      · have hnow_gt' : now.val > SwiftSpec.maxSwiftTimeNs := hnow_gt
        exact ⟨.Err .NonMonotoneTimestamp, r, by simp [hnow_gt], by simp [ht1', hnow_gt', refusalOf]⟩
      · have hnow_le : now.val ≤ SwiftSpec.maxSwiftTimeNs := Nat.not_lt.mp hnow_gt
        have hnot_nonmono : ¬ (h.t1_ns.val > now.val ∨ now.val > SwiftSpec.maxSwiftTimeNs) := by omega
        simp only [hnow_gt, ↓reduceIte, hnot_nonmono, lift, bind_ok]
        cases hend : U64.checked_add h.psn size with
        | none =>
          have hgt := U64.checked_add_bv_spec h.psn size; rw [hend] at hgt
          have htot_le : r.total_bytes.val ≤ U64.max := by rw [u64_max_val]; exact U64.le_max r.total_bytes
          have hincon : size.val = 0 ∨ h.psn.val + size.val > r.total_bytes.val := Or.inr (by omega)
          exact ⟨.Err .InconsistentPacket, r, rfl, by simp [receiverConfigOf, hincon, refusalOf]⟩
        | some endPos =>
          have hend_spec := U64.checked_add_bv_spec h.psn size
          rw [hend] at hend_spec
          have hend_val : endPos.val = h.psn.val + size.val := hend_spec.2.1
          by_cases hsz0 : size = 0#u64
          · have hsz0' : size.val = 0 := by rw [hsz0]; rfl
            exact ⟨.Err .InconsistentPacket, r, by simp [hsz0], by simp [hsz0', refusalOf]⟩
          · have hsz_pos : 0 < size.val := by
              rcases Nat.eq_zero_or_pos size.val with e | e
              · exact absurd (UScalar.eq_of_val_eq (by rw [e]; rfl)) hsz0
              · exact e
            by_cases hgt_tot : endPos > r.total_bytes
            · have hgt_tot' : h.psn.val + size.val > r.total_bytes.val := by rw [← hend_val]; exact hgt_tot
              exact ⟨.Err .InconsistentPacket, r, by simp [hsz0, hgt_tot],
                by simp [receiverConfigOf, hgt_tot', refusalOf]⟩
            · have hle_tot : h.psn.val + size.val ≤ r.total_bytes.val := by
                rw [← hend_val]; exact Nat.not_lt.mp hgt_tot
              have hnot_incon : ¬ (size.val = 0 ∨ h.psn.val + size.val > (receiverConfigOf r).totalBytes) := by
                simp only [receiverConfigOf]; omega
              simp only [hsz0, hgt_tot, ↓reduceIte, hnot_incon]
              have hr_zero_inv : RingInv { r with packets_since_ack := 0#u64 } :=
                { hinv with packets_since_ack_lt := by simp [hinv.ack_every_pos] }
              let s_rn : SwiftSpec.ReceiverState :=
                { expectedPsn := r.expected_psn.val
                  packetsSinceAck := 0
                  lastNack := r.last_nack.map nackMarkOf
                  usedPackets := r.used_packets.val
                  usedBytes := r.used_bytes.val
                  emaPacketsQ16 := r.ema_packets_q16.val
                  emaBytesQ16 := r.ema_bytes_q16.val
                  lastFinishNs := r.last_finish_ns.val
                  drainArmed := r.drain_armed
                  reservations := ringEntries r }
              let fb_rn : SwiftSpec.FeedbackHeader :=
                { kind := .resourceNack
                  acknowledgment := s_rn.expectedPsn
                  t1Ns := h.t1_ns.val
                  turnaroundOrT2Ns := now.val
                  rxBufferLevel := SwiftSpec.rxBufferLevel (receiverConfigOf r) s_rn
                  departed := false }
              let sr_rn : SwiftSpec.ReceiverStepResult :=
                { state := s_rn
                  action := .resourceNack
                  advanceBytes := 0
                  feedback := some fb_rn
                  drainTimerNs := none }
              have hres_nack : ∀ (sr_else : Except SwiftSpec.Refusal SwiftSpec.ReceiverStepResult)
                  (hfull : (receiverStateOf r).usedPackets + 1 > (receiverConfigOf r).rxPackets ∨
                  (receiverStateOf r).usedBytes + size.val > (receiverConfigOf r).rxBytes),
                  ∃ res r',
                    (do
                      let feedback ← swift.build_receiver_feedback { r with packets_since_ack := 0#u64 }
                        swift.SwiftReceiverAction.ResourceNack h.t1_ns now
                      ok (core.result.Result.Ok
                          ({ action := swift.SwiftReceiverAction.ResourceNack
                             advance_bytes := 0#u64
                             feedback := feedback
                             drain_timer_ns := none } : swift.SwiftReceiveResult),
                        { r with packets_since_ack := 0#u64 })) = ok (res, r') ∧
                    match res,
                      (if (receiverStateOf r).usedPackets + 1 > (receiverConfigOf r).rxPackets ∨
                          (receiverStateOf r).usedBytes + size.val > (receiverConfigOf r).rxBytes then
                        Except.ok sr_rn
                      else sr_else) with
                    | .Ok out, .ok sr =>
                        receiverStateOf r' = sr.state ∧
                        receiverActionOf out.action = sr.action ∧
                        out.advance_bytes.val = sr.advanceBytes ∧
                        out.drain_timer_ns.map (·.val) = sr.drainTimerNs ∧
                        (match out.feedback, sr.feedback with
                         | none, none => True
                         | some p, some sfb =>
                             ackMetaValidNat p.header.meta.val = true ∧
                             feedbackHeaderOf p.kind p.header = sfb
                         | _, _ => False) ∧
                        RingInv r'
                    | .Err e, .error se => refusalOf e = se ∧ r' = r
                    | _, _ => False := by
                intro sr_else hfull
                obtain ⟨fb, hfb, hfb_spec⟩ := build_receiver_feedback_refines
                  { r with packets_since_ack := 0#u64 } .ResourceNack h.t1_ns now hnow_le
                simp only [hfb, bind_ok, hfull, ↓reduceIte]
                refine ⟨.Ok ⟨.ResourceNack, 0#u64, fb, none⟩, { r with packets_since_ack := 0#u64 }, rfl, ?_⟩
                cases fb with
                | none => simp [receiverActionOf, ReceiverAction.feedbackKind?] at hfb_spec
                | some p =>
                  simp only [receiverActionOf, ReceiverAction.feedbackKind?] at hfb_spec
                  refine ⟨rfl, rfl, rfl, rfl, ?_, hr_zero_inv⟩
                  simpa [sr_rn, fb_rn, s_rn, receiverConfigOf, receiverStateOf, ringEntries] using hfb_spec
              have hp_some : ∃ up_chk, U64.checked_add r.used_packets 1#u64 = some up_chk ∧
                  up_chk.val = r.used_packets.val + 1 := by
                cases hcp : U64.checked_add r.used_packets 1#u64 with
                | none =>
                  have hgt := U64.checked_add_bv_spec r.used_packets 1#u64; rw [hcp] at hgt
                  have h1 := hinv.len_eq_used; have h2 := hinv.len_le; have h3 := hinv.cap_eq; have h4 := hinv.cap_bound
                  rw [u64_max_val] at hgt
                  simp only [SwiftSpec.maxU64, SwiftSpec.maxRxPacketsBound, show (1#u64).val = 1 from rfl] at hgt h4
                  omega
                | some nxt =>
                  have hs := U64.checked_add_bv_spec r.used_packets 1#u64; rw [hcp] at hs
                  exact ⟨nxt, rfl, by simpa using hs.2.1⟩
              obtain ⟨up_chk, hup_chk, hup_chkv⟩ := hp_some
              simp only [hup_chk, bind_ok]
              cases hcb : U64.checked_add r.used_bytes size with
              | none =>
                have hgt := U64.checked_add_bv_spec r.used_bytes size; rw [hcb] at hgt
                have hle : r.rx_bytes.val ≤ U64.max := by rw [u64_max_val]; exact U64.le_max r.rx_bytes
                have hfull : (receiverStateOf r).usedPackets + 1 > (receiverConfigOf r).rxPackets ∨
                    (receiverStateOf r).usedBytes + size.val > (receiverConfigOf r).rxBytes :=
                  Or.inr (by simp only [receiverStateOf, receiverConfigOf]; omega)
                simp only [bind_ok]
                by_cases hpf : up_chk > r.rx_packets
                · simp only [hpf, decide_true, ↓reduceIte]; exact hres_nack _ hfull
                · simp only [hpf, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hres_nack _ hfull
              | some ub_chk =>
                have hub_spec := U64.checked_add_bv_spec r.used_bytes size; rw [hcb] at hub_spec
                have hub_chkv : ub_chk.val = r.used_bytes.val + size.val := hub_spec.2.1
                simp only [bind_ok]
                by_cases hpf : up_chk > r.rx_packets
                · have hpf' : r.used_packets.val + 1 > r.rx_packets.val := by rw [← hup_chkv]; exact hpf
                  simp only [hpf, decide_true, ↓reduceIte]
                  exact hres_nack _ (Or.inl hpf')
                · by_cases hbf : ub_chk > r.rx_bytes
                  · have hbf' : r.used_bytes.val + size.val > r.rx_bytes.val := by rw [← hub_chkv]; exact hbf
                    simp only [hpf, hbf, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
                    exact hres_nack _ (Or.inr hbf')
                  have hpkts_le : r.used_packets.val + 1 ≤ r.rx_packets.val := by
                    rw [← hup_chkv]; exact Nat.not_lt.mp hpf
                  have hbytes_le : r.used_bytes.val + size.val ≤ r.rx_bytes.val := by
                    rw [← hub_chkv]; exact Nat.not_lt.mp hbf
                  have hnot_full : ¬ ((receiverStateOf r).usedPackets + 1 > (receiverConfigOf r).rxPackets ∨
                      (receiverStateOf r).usedBytes + size.val > (receiverConfigOf r).rxBytes) := by
                    simp only [receiverStateOf, receiverConfigOf]; omega
                  simp only [hpf, hbf, decide_false, Bool.false_eq_true, ↓reduceIte, hnot_full]
                  have hres := reserve_rx_pool_refines r stop now size hinv hpkts_le hbytes_le
                  dsimp only at hres
                  by_cases hfin_gt : max now.val r.last_finish_ns.val +
                      SwiftSpec.rxServiceNs size.val r.rx_service_bps.val > SwiftSpec.maxU64
                  · have hfin_gt' : max now.val (receiverStateOf r).lastFinishNs +
                        SwiftSpec.rxServiceNs size.val (receiverConfigOf r).rxServiceBps > SwiftSpec.maxU64 := hfin_gt
                    rw [ite_eq_left hfin_gt] at hres
                    exact ⟨.Err .TimeOverflow, r, by rw [hres, bind_ok_pair]; simp [core.result.Result.Insts.CoreOpsTry.branch,
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],
                      by rw [ite_eq_left hfin_gt']; simp [refusalOf]⟩
                  · have hfin_le' : ¬ max now.val (receiverStateOf r).lastFinishNs +
                        SwiftSpec.rxServiceNs size.val (receiverConfigOf r).rxServiceBps > SwiftSpec.maxU64 := hfin_gt
                    rw [ite_eq_right hfin_gt] at hres
                    obtain ⟨timer, r1, hr1, hcfg1, hinv1, hst1, htimer1⟩ := hres
                    rw [ite_eq_right hfin_le', hr1, bind_ok_pair]
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                    have hr1_exp : r1.expected_psn = r.expected_psn := by
                      have := congrArg ReceiverState.expectedPsn hst1
                      exact UScalar.eq_of_val_eq (by simpa [receiverStateOf] using this)
                    have hr1_psa : r1.packets_since_ack = r.packets_since_ack := by
                      have := congrArg ReceiverState.packetsSinceAck hst1
                      exact UScalar.eq_of_val_eq (by simpa [receiverStateOf] using this)
                    have hr1_ln : r1.last_nack = r.last_nack := by
                      have := congrArg ReceiverState.lastNack hst1
                      simp only [receiverStateOf] at this
                      cases h1 : r1.last_nack <;> cases h2 : r.last_nack <;> simp_all [nackMarkOf]
                      · rename_i a b; cases a; cases b; simp_all
                        exact ⟨UScalar.eq_of_val_eq this.1, UScalar.eq_of_val_eq this.2⟩
                    have hr1_aep : r1.ack_every_packets = r.ack_every_packets := by
                      have := congrArg ReceiverConfig.ackEveryPackets hcfg1
                      exact UScalar.eq_of_val_eq (by simpa [receiverConfigOf] using this)
                    have hr1_tot : r1.total_bytes = r.total_bytes := by
                      have := congrArg ReceiverConfig.totalBytes hcfg1
                      exact UScalar.eq_of_val_eq (by simpa [receiverConfigOf] using this)
                    have hr1_dup : r1.duplicate_ack = r.duplicate_ack := by
                      have := congrArg ReceiverConfig.duplicateAck hcfg1
                      simpa [receiverConfigOf] using this
                    have hr1_nack_int : r1.nack_interval_ns = r.nack_interval_ns := by
                      have := congrArg ReceiverConfig.nackIntervalNs hcfg1
                      exact UScalar.eq_of_val_eq (by simpa [receiverConfigOf] using this)
                    unfold swift.apply_gbn_receive
                    by_cases hpsn_eq : h.psn = r1.expected_psn
                    · have hpsn_eq' : h.psn.val = (receiverStateOf r).expectedPsn := by rw [hpsn_eq, hr1_exp]; rfl
                      obtain ⟨exp1, hexp1, hexp1v⟩ := success (U64.add_spec (x := r1.expected_psn) (y := size) (by
                        rw [hr1_exp]; change (receiverStateOf r).expectedPsn + size.val ≤ U64.max
                        rw [← hpsn_eq', u64_max_val]; exact hle_tot.trans (U64.le_max r.total_bytes)))
                      obtain ⟨cnt1, hcnt1, hcnt1v⟩ := success (U64.add_spec (x := r1.packets_since_ack) (y := 1#u64) (by
                        have := hinv1.packets_since_ack_lt
                        have := U64.le_max r1.ack_every_packets
                        rw [u64_max_val]; simp [SwiftSpec.maxU64] at *; omega))
                      rw [ite_eq_left hpsn_eq', ite_eq_left hpsn_eq]
                      simp only [hexp1, hcnt1, bind_ok]
                      by_cases hcnt_ge : cnt1 ≥ r1.ack_every_packets
                      · have hcnt_ge' : (receiverStateOf r).packetsSinceAck + 1 ≥ (receiverConfigOf r).ackEveryPackets := by
                          have : r1.ack_every_packets.val ≤ cnt1.val := hcnt_ge
                          rw [hcnt1v, hr1_psa, hr1_aep] at this; simp [receiverStateOf, receiverConfigOf] at this ⊢; omega
                        let r3 : image.SwiftReceiverState :=
                          { r1 with expected_psn := exp1, packets_since_ack := 0#u64 }
                        obtain ⟨fb, hfb, hfb_spec⟩ := build_receiver_feedback_refines r3 .Ack h.t1_ns now hnow_le
                        have hinv3 : RingInv r3 :=
                          { hinv1 with packets_since_ack_lt := by simp [r3, hinv1.ack_every_pos] }
                        simp only [hcnt_ge, hcnt_ge', true_or, ↓reduceIte]
                        rw [bind_ok_pair]
                        simp only [sends_feedback_refines, receiverActionOf, ReceiverAction.sendsFeedback,
                          ↓reduceIte, bind_ok]
                        dsimp only [r3] at hfb
                        rw [hfb, bind_ok]
                        refine ⟨.Ok ⟨.Ack, size, fb, timer⟩, r3, rfl, ?_⟩
                        cases fb with
                        | none => simp [receiverActionOf, ReceiverAction.feedbackKind?] at hfb_spec
                        | some p =>
                          simp only [receiverActionOf, ReceiverAction.feedbackKind?] at hfb_spec
                          have hr3_st : receiverStateOf r3 =
                              { receiverStateOf r1 with expectedPsn := r.expected_psn.val + size.val, packetsSinceAck := 0 } := by
                            simp only [receiverStateOf, r3, ringEntries, hexp1v, hr1_exp]; rfl
                          have hr3_cfg : receiverConfigOf r3 = receiverConfigOf r := hcfg1
                          refine ⟨?_, rfl, rfl, htimer1, ?_, hinv3⟩
                          · rw [hr3_st, hst1]; rfl
                          · dsimp only [ReceiverAction.feedbackKind?, Option.map_some]
                            refine ⟨hfb_spec.1, hfb_spec.2.trans ?_⟩
                            rw [hr3_cfg, hr3_st, hst1]
                            congr 1
                            simp only [r3, hexp1v, hr1_exp, receiverStateOf]
                      · have hcnt_lt' : r.packets_since_ack.val + 1 < r.ack_every_packets.val := by
                          have : cnt1.val < r1.ack_every_packets.val := Nat.lt_of_not_ge hcnt_ge
                          rw [hcnt1v, hr1_psa, hr1_aep] at this; simp at this; omega
                        by_cases hexp_tot : exp1 = r1.total_bytes
                        · have hexp_tot' : (receiverStateOf r).expectedPsn + size.val = (receiverConfigOf r).totalBytes := by
                            have : exp1.val = r1.total_bytes.val := by rw [hexp_tot]
                            rw [hexp1v, hr1_exp, hr1_tot] at this; exact this
                          let r3 : image.SwiftReceiverState :=
                            { r1 with expected_psn := exp1, packets_since_ack := 0#u64 }
                          obtain ⟨fb, hfb, hfb_spec⟩ := build_receiver_feedback_refines r3 .Ack h.t1_ns now hnow_le
                          have hinv3 : RingInv r3 :=
                            { hinv1 with packets_since_ack_lt := by simp [r3, hinv1.ack_every_pos] }
                          rw [ite_eq_right hcnt_ge, ite_eq_left hexp_tot, ite_eq_left (Or.inr hexp_tot')]
                          rw [bind_ok_pair]
                          simp only [sends_feedback_refines, receiverActionOf, ReceiverAction.sendsFeedback,
                            ↓reduceIte, bind_ok]
                          dsimp only [r3] at hfb
                          rw [hfb, bind_ok]
                          refine ⟨.Ok ⟨.Ack, size, fb, timer⟩, r3, rfl, ?_⟩
                          cases fb with
                          | none => simp [receiverActionOf, ReceiverAction.feedbackKind?] at hfb_spec
                          | some p =>
                            simp only [receiverActionOf, ReceiverAction.feedbackKind?] at hfb_spec
                            have hr3_st : receiverStateOf r3 =
                                { receiverStateOf r1 with expectedPsn := r.expected_psn.val + size.val, packetsSinceAck := 0 } := by
                              simp only [receiverStateOf, r3, ringEntries, hexp1v, hr1_exp]; rfl
                            have hr3_cfg : receiverConfigOf r3 = receiverConfigOf r := hcfg1
                            refine ⟨?_, rfl, rfl, htimer1, ?_, hinv3⟩
                            · rw [hr3_st, hst1]; rfl
                            · dsimp only [ReceiverAction.feedbackKind?, Option.map_some]
                              refine ⟨hfb_spec.1, hfb_spec.2.trans ?_⟩
                              rw [hr3_cfg, hr3_st, hst1]
                              congr 1
                              simp only [r3, hexp1v, hr1_exp, receiverStateOf]
                        · have hexp_ne' : r.expected_psn.val + size.val ≠ r.total_bytes.val := by
                            intro e; apply hexp_tot; apply UScalar.eq_of_val_eq
                            rw [hexp1v, hr1_exp, hr1_tot]; exact e
                          have hnot_ack : ¬ ((receiverStateOf r).packetsSinceAck + 1 ≥ (receiverConfigOf r).ackEveryPackets ∨
                              (receiverStateOf r).expectedPsn + size.val = (receiverConfigOf r).totalBytes) := by
                            simp only [receiverStateOf, receiverConfigOf]; omega
                          let r3 : image.SwiftReceiverState :=
                            { r1 with expected_psn := exp1, packets_since_ack := cnt1 }
                          obtain ⟨fb, hfb, hfb_spec⟩ := build_receiver_feedback_refines r3 .Silent h.t1_ns now hnow_le
                          have hinv3 : RingInv r3 :=
                            { hinv1 with packets_since_ack_lt := (by
                                simp only [r3, hcnt1v, hr1_psa, hr1_aep, show (1#u64).val = 1 from rfl]; exact hcnt_lt') }
                          simp only [hcnt_ge, hexp_tot, hnot_ack, ↓reduceIte]
                          rw [bind_ok_pair]
                          simp only [sends_feedback_refines, receiverActionOf, ReceiverAction.sendsFeedback,
                            Bool.false_eq_true, ↓reduceIte, bind_ok]
                          dsimp only [r3] at hfb
                          rw [hfb, bind_ok]
                          refine ⟨.Ok ⟨.Silent, size, fb, timer⟩, r3, rfl, ?_⟩
                          cases fb with
                          | some p => simp [receiverActionOf, ReceiverAction.feedbackKind?] at hfb_spec
                          | none =>
                            have hr3_st : receiverStateOf r3 =
                                { receiverStateOf r1 with
                                  expectedPsn := r.expected_psn.val + size.val
                                  packetsSinceAck := r.packets_since_ack.val + 1 } := by
                              simp only [receiverStateOf, r3, ringEntries, hexp1v, hcnt1v, hr1_exp, hr1_psa,
                                show (1#u64).val = 1 from rfl]
                            refine ⟨?_, rfl, rfl, htimer1, trivial, hinv3⟩
                            rw [hr3_st, hst1]; rfl
                    · have hpsn_ne' : h.psn.val ≠ (receiverStateOf r).expectedPsn := by
                        intro e; apply hpsn_eq; apply UScalar.eq_of_val_eq; rw [hr1_exp]; exact e
                      rw [ite_eq_right hpsn_ne', ite_eq_right hpsn_eq]
                      by_cases hpsn_lt : h.psn < r1.expected_psn
                      · have hpsn_lt' : h.psn.val < (receiverStateOf r).expectedPsn := by
                          simpa [receiverStateOf, ← hr1_exp] using hpsn_lt
                        rw [ite_eq_left hpsn_lt', ite_eq_left hpsn_lt]
                        cases hdup : r1.duplicate_ack
                        · have hdup' : (receiverConfigOf r).duplicateAck = false := by
                            simpa [receiverConfigOf, ← hr1_dup] using hdup
                          obtain ⟨fb, hfb, hfb_spec⟩ := build_receiver_feedback_refines r1 .Silent h.t1_ns now hnow_le
                          simp only [hdup', Bool.false_eq_true, ↓reduceIte]
                          rw [bind_ok_pair]
                          simp only [sends_feedback_refines, receiverActionOf, ReceiverAction.sendsFeedback,
                            Bool.false_eq_true, ↓reduceIte, bind_ok]
                          rw [hfb, bind_ok]
                          refine ⟨.Ok ⟨.Silent, 0#u64, fb, timer⟩, r1, rfl, ?_⟩
                          cases fb with
                          | some p => simp [receiverActionOf, ReceiverAction.feedbackKind?] at hfb_spec
                          | none => exact ⟨hst1, rfl, rfl, htimer1, trivial, hinv1⟩
                        · have hdup' : (receiverConfigOf r).duplicateAck = true := by
                            simpa [receiverConfigOf, ← hr1_dup] using hdup
                          let r3 : image.SwiftReceiverState := { r1 with packets_since_ack := 0#u64 }
                          obtain ⟨fb, hfb, hfb_spec⟩ := build_receiver_feedback_refines r3 .DuplicateAck h.t1_ns now hnow_le
                          have hinv3 : RingInv r3 :=
                            { hinv1 with packets_since_ack_lt := by simp [r3, hinv1.ack_every_pos] }
                          simp only [hdup', ↓reduceIte]
                          rw [bind_ok_pair]
                          simp only [sends_feedback_refines, receiverActionOf, ReceiverAction.sendsFeedback,
                            ↓reduceIte, bind_ok]
                          dsimp only [r3] at hfb
                          rw [hfb, bind_ok]
                          refine ⟨.Ok ⟨.DuplicateAck, 0#u64, fb, timer⟩, r3, rfl, ?_⟩
                          cases fb with
                          | none => simp [receiverActionOf, ReceiverAction.feedbackKind?] at hfb_spec
                          | some p =>
                            simp only [receiverActionOf, ReceiverAction.feedbackKind?] at hfb_spec
                            have hr3_st : receiverStateOf r3 = { receiverStateOf r1 with packetsSinceAck := 0 } := by
                              simp only [receiverStateOf, r3, ringEntries]; rfl
                            have hr3_cfg : receiverConfigOf r3 = receiverConfigOf r := hcfg1
                            refine ⟨?_, rfl, rfl, htimer1, ?_, hinv3⟩
                            · rw [hr3_st, hst1]; rfl
                            · dsimp only [ReceiverAction.feedbackKind?, Option.map_some]
                              refine ⟨hfb_spec.1, hfb_spec.2.trans ?_⟩
                              rw [hr3_cfg, hr3_st, hst1]
                              congr 1
                              simp only [r3, hr1_exp, receiverStateOf]
                      · have hpsn_not_lt' : ¬ h.psn.val < (receiverStateOf r).expectedPsn := by
                          simpa [receiverStateOf, ← hr1_exp] using hpsn_lt
                        rw [ite_eq_right hpsn_not_lt', ite_eq_right hpsn_lt]
                        have hfinish : ∀ (o_ln : Option image.RoceNackMark) (adm : Bool),
                            o_ln = r1.last_nack →
                            adm = SwiftSpec.nackAdmitted (receiverConfigOf r) (receiverStateOf r) now.val →
                            ∃ res r',
                              (do
                                let (gbn, receiver2) ←
                                  if adm = true then
                                    ok (({ action := swift.SwiftReceiverAction.Nack, advance_bytes := 0#u64 } : swift.SwiftGbnOutcome),
                                      { r1 with last_nack := some { expected_psn := r1.expected_psn, time_ns := now } })
                                  else
                                    ok (({ action := swift.SwiftReceiverAction.NackSuppressed, advance_bytes := 0#u64 } : swift.SwiftGbnOutcome),
                                      { r1 with last_nack := o_ln })
                                let b ← swift.SwiftReceiverAction.sends_feedback gbn.action
                                let receiver3 ← if b = true then ok { receiver2 with packets_since_ack := 0#u64 } else ok receiver2
                                let feedback ← swift.build_receiver_feedback receiver3 gbn.action h.t1_ns now
                                ok (core.result.Result.Ok
                                    ({ action := gbn.action, advance_bytes := gbn.advance_bytes,
                                       feedback := feedback, drain_timer_ns := timer } : swift.SwiftReceiveResult),
                                  receiver3)) = ok (res, r') ∧
                              match res,
                                (let (s', act, adv) :=
                                  if SwiftSpec.nackAdmitted (receiverConfigOf r) (receiverStateOf r) now.val = true then
                                    ({ { receiverStateOf r with
                                         usedPackets := (receiverStateOf r).usedPackets + 1
                                         usedBytes := (receiverStateOf r).usedBytes + size.val
                                         emaPacketsQ16 := SwiftSpec.emaUpdate (receiverStateOf r).emaPacketsQ16
                                           (((receiverStateOf r).usedPackets + 1) * SwiftSpec.Q16) (receiverConfigOf r).emaQ16
                                         emaBytesQ16 := SwiftSpec.emaUpdate (receiverStateOf r).emaBytesQ16
                                           (((receiverStateOf r).usedBytes + size.val) * SwiftSpec.Q16) (receiverConfigOf r).emaQ16
                                         lastFinishNs := max now.val (receiverStateOf r).lastFinishNs +
                                           SwiftSpec.rxServiceNs size.val (receiverConfigOf r).rxServiceBps
                                         drainArmed := (receiverStateOf r).drainArmed ||
                                           (!(receiverStateOf r).drainArmed &&
                                             decide (max now.val (receiverStateOf r).lastFinishNs +
                                               SwiftSpec.rxServiceNs size.val (receiverConfigOf r).rxServiceBps ≤ stop.val))
                                         reservations := (receiverStateOf r).reservations ++
                                           [SwiftSpec.RxReservation.mk (max now.val (receiverStateOf r).lastFinishNs +
                                               SwiftSpec.rxServiceNs size.val (receiverConfigOf r).rxServiceBps)
                                             size.val] } with
                                       lastNack := some (SwiftSpec.NackMark.mk (receiverStateOf r).expectedPsn now.val) },
                                     ReceiverAction.nack, 0)
                                  else
                                    ({ receiverStateOf r with
                                       usedPackets := (receiverStateOf r).usedPackets + 1
                                       usedBytes := (receiverStateOf r).usedBytes + size.val
                                       emaPacketsQ16 := SwiftSpec.emaUpdate (receiverStateOf r).emaPacketsQ16
                                         (((receiverStateOf r).usedPackets + 1) * SwiftSpec.Q16) (receiverConfigOf r).emaQ16
                                       emaBytesQ16 := SwiftSpec.emaUpdate (receiverStateOf r).emaBytesQ16
                                         (((receiverStateOf r).usedBytes + size.val) * SwiftSpec.Q16) (receiverConfigOf r).emaQ16
                                       lastFinishNs := max now.val (receiverStateOf r).lastFinishNs +
                                         SwiftSpec.rxServiceNs size.val (receiverConfigOf r).rxServiceBps
                                       drainArmed := (receiverStateOf r).drainArmed ||
                                         (!(receiverStateOf r).drainArmed &&
                                           decide (max now.val (receiverStateOf r).lastFinishNs +
                                             SwiftSpec.rxServiceNs size.val (receiverConfigOf r).rxServiceBps ≤ stop.val))
                                       reservations := (receiverStateOf r).reservations ++
                                         [SwiftSpec.RxReservation.mk (max now.val (receiverStateOf r).lastFinishNs +
                                             SwiftSpec.rxServiceNs size.val (receiverConfigOf r).rxServiceBps)
                                           size.val] },
                                     ReceiverAction.nackSuppressed, 0)
                                let sFinal := if act.sendsFeedback then { s' with packetsSinceAck := 0 } else s'
                                let fb := act.feedbackKind?.map fun k =>
                                  { kind := k
                                    acknowledgment := sFinal.expectedPsn
                                    t1Ns := h.t1_ns.val
                                    turnaroundOrT2Ns := now.val
                                    rxBufferLevel := SwiftSpec.rxBufferLevel (receiverConfigOf r) sFinal
                                    departed := false : FeedbackHeader }
                                Except.ok
                                  { state := sFinal
                                    action := act
                                    advanceBytes := adv
                                    feedback := fb
                                    drainTimerNs :=
                                      if !(receiverStateOf r).drainArmed &&
                                          decide (max now.val (receiverStateOf r).lastFinishNs +
                                            SwiftSpec.rxServiceNs size.val (receiverConfigOf r).rxServiceBps ≤ stop.val) then
                                        some (max now.val (receiverStateOf r).lastFinishNs +
                                          SwiftSpec.rxServiceNs size.val (receiverConfigOf r).rxServiceBps)
                                      else none : ReceiverStepResult }) with
                              | core.result.Result.Ok out, .ok sr =>
                                  receiverStateOf r' = sr.state ∧
                                  receiverActionOf out.action = sr.action ∧
                                  out.advance_bytes.val = sr.advanceBytes ∧
                                  out.drain_timer_ns.map (fun x : U64 => x.val) = sr.drainTimerNs ∧
                                  (match out.feedback, sr.feedback with
                                   | none, none => True
                                   | some p, some sfb =>
                                       ackMetaValidNat p.header.meta.val = true ∧
                                       feedbackHeaderOf p.kind p.header = sfb
                                   | _, _ => False) ∧
                                  RingInv r'
                              | core.result.Result.Err e, .error se => refusalOf e = se ∧ r' = r
                              | _, _ => False := by
                          intro o_ln adm ho_ln hadm
                          rw [hadm]
                          cases hspec_adm : SwiftSpec.nackAdmitted (receiverConfigOf r) (receiverStateOf r) now.val
                          · simp only [Bool.false_eq_true, ↓reduceIte]
                            rw [bind_ok_pair]
                            obtain ⟨fb, hfb, hfb_spec⟩ := build_receiver_feedback_refines
                              { r1 with last_nack := o_ln } .NackSuppressed h.t1_ns now hnow_le
                            simp only [sends_feedback_refines, receiverActionOf, ReceiverAction.sendsFeedback,
                              Bool.false_eq_true, ↓reduceIte, bind_ok]
                            rw [hfb, bind_ok]
                            refine ⟨.Ok ⟨.NackSuppressed, 0#u64, fb, timer⟩, { r1 with last_nack := o_ln }, rfl, ?_⟩
                            have hr1_eq : { r1 with last_nack := o_ln } = r1 := by cases r1; simp_all
                            rw [hr1_eq] at hfb_spec ⊢
                            cases fb with
                            | some p => simp [receiverActionOf, ReceiverAction.feedbackKind?] at hfb_spec
                            | none => exact ⟨hst1, rfl, rfl, htimer1, trivial, hinv1⟩
                          · simp only [↓reduceIte]
                            rw [bind_ok_pair]
                            let r3 : image.SwiftReceiverState :=
                              { r1 with
                                last_nack := some ⟨r1.expected_psn, now⟩
                                packets_since_ack := 0#u64 }
                            obtain ⟨fb, hfb, hfb_spec⟩ := build_receiver_feedback_refines r3 .Nack h.t1_ns now hnow_le
                            have hinv3 : RingInv r3 :=
                              { hinv1 with packets_since_ack_lt := by simp [r3, hinv1.ack_every_pos] }
                            simp only [sends_feedback_refines, receiverActionOf, ReceiverAction.sendsFeedback,
                              ↓reduceIte, bind_ok]
                            dsimp only [r3] at hfb
                            rw [hfb, bind_ok]
                            refine ⟨.Ok ⟨.Nack, 0#u64, fb, timer⟩, r3, rfl, ?_⟩
                            cases fb with
                            | none => simp [receiverActionOf, ReceiverAction.feedbackKind?] at hfb_spec
                            | some p =>
                              simp only [receiverActionOf, ReceiverAction.feedbackKind?] at hfb_spec
                              have hr3_st : receiverStateOf r3 =
                                  { receiverStateOf r1 with
                                    lastNack := some ⟨r.expected_psn.val, now.val⟩
                                    packetsSinceAck := 0 } := by
                                simp only [receiverStateOf, r3, ringEntries, hr1_exp, Option.map_some, nackMarkOf]; rfl
                              have hr3_cfg : receiverConfigOf r3 = receiverConfigOf r := hcfg1
                              refine ⟨?_, rfl, rfl, htimer1, ?_, hinv3⟩
                              · rw [hr3_st, hst1]; rfl
                              · dsimp only [ReceiverAction.feedbackKind?, Option.map_some]
                                refine ⟨hfb_spec.1, hfb_spec.2.trans ?_⟩
                                rw [hr3_cfg, hr3_st, hst1]
                                congr 1
                                simp only [r3, hr1_exp, receiverStateOf]
                        cases hln : r1.last_nack with
                        | none =>
                          dsimp only; rw [bind_ok_pair]
                          have hln_r : r.last_nack = none := by rw [← hr1_ln, hln]
                          exact hfinish none true hln.symm (by simp [SwiftSpec.nackAdmitted, receiverStateOf, hln_r])
                        | some mark =>
                          dsimp only
                          have hln_r : r.last_nack = some mark := by rw [← hr1_ln, hln]
                          by_cases hmeq : mark.expected_psn != r1.expected_psn
                          · have hmeq' : (mark.expected_psn.val != r.expected_psn.val) = true := by
                              rw [hr1_exp] at hmeq
                              simp only [bne_iff_ne, ne_eq] at hmeq ⊢
                              intro e; exact hmeq (UScalar.eq_of_val_eq e)
                            rw [ite_eq_left hmeq, bind_ok, bind_ok_pair]
                            exact hfinish (some mark) true hln.symm
                              (by simp [SwiftSpec.nackAdmitted, receiverStateOf, hln_r, nackMarkOf, hmeq'])
                          · have hmeq' : (mark.expected_psn.val != r.expected_psn.val) = false := by
                              rw [hr1_exp] at hmeq
                              simp only [bne_iff_ne, ne_eq, not_not] at hmeq; simp [hmeq]
                            rw [ite_eq_right hmeq]
                            simp only [lift, bind_ok]
                            cases hca : U64.checked_add mark.time_ns r1.nack_interval_ns with
                            | none =>
                              dsimp only; rw [bind_ok, bind_ok_pair]
                              have hgt := U64.checked_add_bv_spec mark.time_ns r1.nack_interval_ns
                              rw [hca, hr1_nack_int] at hgt
                              have hnow_max : now.val ≤ U64.max := by rw [u64_max_val]; exact U64.le_max now
                              rw [u64_max_val] at hgt hnow_max
                              exact hfinish (some mark) false hln.symm (by
                                simp only [SwiftSpec.nackAdmitted, receiverStateOf, receiverConfigOf, hln_r,
                                  Option.map_some, nackMarkOf, hmeq', Bool.false_or]
                                symm
                                exact decide_eq_false (by simp only [SwiftSpec.maxU64] at hgt hnow_max; omega))
                            | some ear =>
                              dsimp only; rw [bind_ok, bind_ok_pair]
                              have hca_spec := U64.checked_add_bv_spec mark.time_ns r1.nack_interval_ns
                              rw [hca, hr1_nack_int] at hca_spec
                              exact hfinish (some mark) (decide (now ≥ ear)) hln.symm (by
                                simp only [SwiftSpec.nackAdmitted, receiverStateOf, receiverConfigOf, hln_r,
                                  Option.map_some, nackMarkOf, hmeq', Bool.false_or]
                                apply decide_eq_decide.mpr
                                show ear.val ≤ now.val ↔ _; rw [hca_spec.2.1])

end SwiftProof
