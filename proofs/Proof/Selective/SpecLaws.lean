import Proof.Selective.SetAlgebra

/-!
# Independent specification properties of `SelectiveSpec` (UE 1.0.2 RUD)

Establishes invariant preservation, legal ACK anchors, OR-only positive evidence,
repair cancellation, targeted single-ordinal NACK, stale-timer suppression,
increasing-order retry enumeration, and retry exhaustion directly on `SelectiveSpec`.
Refinement theorems in `Receiver.lean` and `Sender.lean` transfer all of these to the
shipped Rust implementation.
-/

namespace SelectiveProof

open SelectiveSpec
open LeanGuard.Days.Roce (DataArrival)

/-! ## Receiver specification invariants and legal ACK anchors -/

theorem legalAckAnchor_of_onData {c : Config} {r : ReceiverState} {pkt : DataArrival}
    {res : ReceiverResult} {ack : SelectiveAck}
    (hc : validConfig c = true)
    (hr : validReceiverState c r = true)
    (hstep : onData c.sender.mtuBytes c.sender.totalBytes c.reorderPackets r pkt = some res)
    (hreply : res.reply = some ack) :
    legalAckAnchor ack.cackOrd ack.triggerOrd ack.sackBaseOrd res.state.highOrd c.reorderPackets = true := by
  simp only [validConfig, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hreord := hc.1.1.1.2
  simp only [validReceiverState, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨hexp_hi, hhi_min⟩, hrS⟩, hrAll⟩, _⟩ := hr
  have hhi_win : r.highOrd ≤ r.expectedOrd + c.reorderPackets :=
    Nat.le_trans hhi_min (Nat.min_le_left _ _)
  unfold onData at hstep
  dsimp only at hstep
  by_cases hval : validDataPacket c.sender.mtuBytes c.sender.totalBytes pkt.psn pkt.bytes = true
  · simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
    have hvd := hval
    simp only [validDataPacket, Bool.and_eq_true, decide_eq_true_eq] at hvd
    generalize hord_def : pkt.psn / c.sender.mtuBytes = ord at hstep hvd
    by_cases h1 : ord ≥ r.expectedOrd + c.reorderPackets
    · simp only [h1, ↓reduceIte, Option.some.injEq] at hstep; subst hstep; simp at hreply
    · simp only [h1, ↓reduceIte] at hstep
      by_cases h2 : ord + c.reorderPackets < r.expectedOrd
      · simp only [h2, ↓reduceIte, Option.some.injEq] at hstep; subst hstep; simp at hreply
      · simp only [h2, ↓reduceIte] at hstep
        by_cases h3 : ord < r.expectedOrd
        · simp only [h3, ↓reduceIte, Option.some.injEq] at hstep
          subst hstep; simp only [Option.some.injEq] at hreply; subst hreply
          dsimp only [legalAckAnchor, sackAnchor]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
        · simp only [h3, ↓reduceIte] at hstep
          by_cases h4 : mem ord r.received = true
          · simp only [h4, ↓reduceIte, Option.some.injEq] at hstep
            subst hstep; simp only [Option.some.injEq] at hreply; subst hreply
            have hall := List.all_eq_true.mp hrAll ord ((mem_iff_in ord r.received).mp h4)
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
            have hord_lt_hi : ord < r.highOrd := hall.2
            dsimp only [legalAckAnchor, sackAnchor]
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
          · have h4f : mem ord r.received = false := Bool.eq_false_iff.mpr h4
            simp only [h4f, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
            subst hstep; simp only [Option.some.injEq] at hreply; subst hreply
            dsimp only
            split
            · rename_i hord
              have hinsS := insertOrd_sorted ord hrS
              have hle : r.expectedOrd ≤ max r.highOrd (ord + 1) := by omega
              obtain ⟨hcp1, hcp2, _, _, _, _⟩ := closePrefix_spec r.expectedOrd (max r.highOrd (ord + 1))
                (insertOrd ord r.received) hinsS hle
              dsimp only [legalAckAnchor, sackAnchor]
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
            · dsimp only [legalAckAnchor, sackAnchor]
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
  · have hvalf : validDataPacket c.sender.mtuBytes c.sender.totalBytes pkt.psn pkt.bytes = false :=
      Bool.eq_false_iff.mpr hval
    simp [hvalf] at hstep

theorem onData_preserves_valid {c : Config} {r : ReceiverState} {pkt : DataArrival}
    {res : ReceiverResult}
    (_hc : validConfig c = true)
    (hr : validReceiverState c r = true)
    (hstep : onData c.sender.mtuBytes c.sender.totalBytes c.reorderPackets r pkt = some res) :
    validReceiverState c res.state = true := by
  have hr_raw := hr
  simp only [validReceiverState, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hr
  unfold onData at hstep
  dsimp only at hstep
  by_cases hval : validDataPacket c.sender.mtuBytes c.sender.totalBytes pkt.psn pkt.bytes = true
  · simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
    have hvd := hval
    simp only [validDataPacket, Bool.and_eq_true, decide_eq_true_eq] at hvd
    have hord_lt : pkt.psn / c.sender.mtuBytes < totalPackets c.sender.mtuBytes c.sender.totalBytes := by
      unfold totalPackets
      have hmul : (pkt.psn / c.sender.mtuBytes) * c.sender.mtuBytes = pkt.psn := by
        have hdm := Nat.div_add_mod pkt.psn c.sender.mtuBytes
        rw [hvd.1.2, Nat.add_zero, Nat.mul_comm] at hdm
        exact hdm
      have h1 : (pkt.psn / c.sender.mtuBytes + 1) * c.sender.mtuBytes ≤ c.sender.totalBytes + c.sender.mtuBytes - 1 := by
        rw [Nat.add_mul, Nat.one_mul, hmul]; omega
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (Nat.le_div_iff_mul_le hvd.1.1.1 |>.mpr h1)
    generalize hord_def : pkt.psn / c.sender.mtuBytes = ord at hstep hord_lt hvd
    by_cases h1 : ord ≥ r.expectedOrd + c.reorderPackets
    · simp only [h1, ↓reduceIte, Option.some.injEq] at hstep; subst hstep; exact hr_raw
    · simp only [h1, ↓reduceIte] at hstep
      by_cases h2 : ord + c.reorderPackets < r.expectedOrd
      · simp only [h2, ↓reduceIte, Option.some.injEq] at hstep; subst hstep; exact hr_raw
      · simp only [h2, ↓reduceIte] at hstep
        by_cases h3 : ord < r.expectedOrd
        · simp only [h3, ↓reduceIte, Option.some.injEq] at hstep; subst hstep; exact hr_raw
        · simp only [h3, ↓reduceIte] at hstep
          by_cases h4 : mem ord r.received = true
          · simp only [h4, ↓reduceIte, Option.some.injEq] at hstep; subst hstep; exact hr_raw
          · have h4f : mem ord r.received = false := Bool.eq_false_iff.mpr h4
            simp only [h4f, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
            subst hstep
            dsimp only
            have hinsS := insertOrd_sorted ord hr.1.1.2
            have hle_high : r.expectedOrd ≤ max r.highOrd (ord + 1) := by omega
            have hhigh_le_tot : max r.highOrd (ord + 1) ≤ totalPackets c.sender.mtuBytes c.sender.totalBytes := by
              have := Nat.min_le_right (r.expectedOrd + c.reorderPackets) (totalPackets c.sender.mtuBytes c.sender.totalBytes)
              omega
            have hhigh_le_win : max r.highOrd (ord + 1) ≤ r.expectedOrd + c.reorderPackets := by
              have := Nat.min_le_left (r.expectedOrd + c.reorderPackets) (totalPackets c.sender.mtuBytes c.sender.totalBytes)
              omega
            have htop_mem : mem (max r.highOrd (ord + 1) - 1) (insertOrd ord r.received) = true := by
              rw [mem_insertOrd]
              by_cases hcmp : ord + 1 ≥ r.highOrd
              · have heq : max r.highOrd (ord + 1) - 1 = ord := by omega
                simp [heq]
              · have heq : max r.highOrd (ord + 1) = r.highOrd := by omega
                rw [heq]
                rcases hr.2 with heq_eh | htop
                · omega
                · simp [htop]
            by_cases hord_eq : ord = r.expectedOrd
            · simp only [hord_eq, ↓reduceIte]
              have hcp := closePrefix_spec r.expectedOrd (max r.highOrd (r.expectedOrd + 1))
                (insertOrd r.expectedOrd r.received) (hord_eq ▸ hinsS) (by omega)
              generalize hcp_def : closePrefix r.expectedOrd (max r.highOrd (r.expectedOrd + 1)) (insertOrd r.expectedOrd r.received) = cp at hcp ⊢
              simp only [validReceiverState, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
              refine ⟨⟨⟨⟨hcp.2.1, Nat.le_min.mpr ⟨by omega, by omega⟩⟩, hcp.2.2.2.2.1⟩, ?_⟩, ?_⟩
              · rw [List.all_eq_true]
                intro x hx
                have hxm := (mem_iff_in x cp.2).mpr hx
                rw [hcp.2.2.2.2.2 x] at hxm
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hxm
                rw [mem_insertOrd] at hxm
                simp only [Bool.or_eq_true, decide_eq_true_eq] at hxm
                have hx_lt_high : x < max r.highOrd (r.expectedOrd + 1) := by
                  rcases hxm.2 with rfl | hxr
                  · omega
                  · have hall := List.all_eq_true.mp hr.1.2 x ((mem_iff_in x r.received).mp hxr)
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
                    omega
                have hx_ne : x ≠ cp.1 := by
                  intro heq; subst heq
                  have hno := hcp.2.2.2.1 hx_lt_high
                  rw [mem_insertOrd] at hno
                  rcases hxm.2 with h1 | h2
                  · simp [h1] at hno
                  · simp [h2] at hno
                simp only [Bool.and_eq_true, decide_eq_true_eq]
                omega
              · by_cases heq : cp.1 = max r.highOrd (r.expectedOrd + 1)
                · exact Or.inl heq
                · refine Or.inr ?_
                  rw [hcp.2.2.2.2.2]
                  have hgt : cp.1 < max r.highOrd (r.expectedOrd + 1) := by omega
                  have hle1 : cp.1 ≤ max r.highOrd (r.expectedOrd + 1) - 1 := by omega
                  rw [hord_eq] at htop_mem
                  simp [hle1, htop_mem]
            · simp only [hord_eq, ↓reduceIte]
              simp only [validReceiverState, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
              refine ⟨⟨⟨⟨hle_high, Nat.le_min.mpr ⟨hhigh_le_win, hhigh_le_tot⟩⟩, hinsS⟩, ?_⟩, ?_⟩
              · rw [List.all_eq_true]
                intro x hx
                have hxm := (mem_iff_in x _).mpr hx
                rw [mem_insertOrd] at hxm
                simp only [Bool.or_eq_true, decide_eq_true_eq] at hxm
                simp only [Bool.and_eq_true, decide_eq_true_eq]
                rcases hxm with rfl | hxr
                · omega
                · have hall := List.all_eq_true.mp hr.1.2 x ((mem_iff_in x r.received).mp hxr)
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
                  omega
              · exact Or.inr htop_mem
  · have hvalf : validDataPacket c.sender.mtuBytes c.sender.totalBytes pkt.psn pkt.bytes = false :=
      Bool.eq_false_iff.mpr hval
    simp [hvalf] at hstep

/-! ## Sender reliability laws (OR-only, repair cancellation, targeted NACK, timeout) -/

/-- The parts of `validSenderState` that the laws below use. -/
theorem valid_parts {c : Config} {s : SelectiveSenderState} (h : validSenderState c s = true) :
    s.unaOrd ≤ s.highOrd ∧ isSortedNodup s.acked = true ∧ isSortedNodup s.pendingRepairs = true ∧
      ∀ x, mem x s.pendingRepairs = true → s.unaOrd ≤ x ∧ x < s.highOrd ∧ mem x s.acked = false := by
  simp only [validSenderState, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2, fun x hx => ?_⟩
  have all := List.all_eq_true.mp h.1.1.1.1.1.1.1.2 x ((mem_iff_in x s.pendingRepairs).mp hx)
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at all
  exact ⟨all.1.1, all.1.2, all.2⟩

/-- The next packet is the smallest repair, if there is one. -/
theorem nextOrdinal_min_repair {c : Config} {s : SelectiveSenderState} {r : Nat} (valid : validSenderState c s = true)
    (next : nextOrdinal c s = some r) (repairs : s.pendingRepairs ≠ []) :
    mem r s.pendingRepairs = true ∧ ∀ x, mem x s.pendingRepairs = true → r ≤ x := by
  have sorted := (valid_parts valid).2.2.1
  unfold nextOrdinal at next
  split at next
  · simp at next
  · cases list : s.pendingRepairs with
    | nil => exact absurd list repairs
    | cons a rest =>
      simp only [list, Option.some.injEq] at next
      subst next
      rw [list] at sorted
      refine ⟨by simp [mem], fun x hx => ?_⟩
      rcases List.mem_cons.mp ((mem_iff_in x (a :: rest)).mp hx) with rfl | later
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (sortedNodup_lt_all sorted x later)

/-- A timeout with an old generation or another deadline changes nothing. -/
theorem onTimeout_stale (c : Config) (rateBps nowNs stopNs gen : Nat) (s : SelectiveSenderState)
    (stale : liveTimeout s nowNs gen = false) : onTimeout c rateBps nowNs stopNs gen s = (s, ⟨none, none⟩) := by
  simp [onTimeout, stale]

/-- A timeout at the limit of the retries ends the sender: no repairs, no timeout. -/
theorem applyTimeout_exhausts (c : Config) (nowNs : Nat) (s : SelectiveSenderState) (limit : c.retryLimit ≤ s.retryCount) :
    let t := (applyTimeout c nowNs s).1
    t.exhausted = true ∧ t.pendingRepairs = [] ∧ t.activeTimer = none := by
  simp [applyTimeout, limit, exhaust]

/-- Below the limit, a timeout queues exactly the packets on their way that nobody has acknowledged. -/
theorem applyTimeout_repairs (c : Config) (nowNs : Nat) (s : SelectiveSenderState) (valid : validSenderState c s = true)
    (below : s.retryCount < c.retryLimit) :
    let t := (applyTimeout c nowNs s).1
    isSortedNodup t.pendingRepairs = true ∧ t.retryCount = s.retryCount + 1 ∧ t.exhausted = s.exhausted ∧
      ∀ x, mem x t.pendingRepairs = (decide (s.unaOrd ≤ x ∧ x < s.highOrd) && !mem x s.acked) := by
  have acked := (valid_parts valid).2.1
  rw [applyTimeout, ite_eq_right (Nat.not_le.mpr below)]
  exact ⟨diffOrd_sorted (rangeOrd_sorted _ _) acked, rfl, rfl, fun x => by
    rw [mem_diffOrd x (rangeOrd_sorted _ _) acked, mem_rangeOrd]⟩

/-- **An ACK only adds knowledge.** It never forgets an acknowledged packet and never infers a loss from a clear bit: every
repair that is left was a repair before. The timeout and the retries change only if the cumulative acknowledgment moves. -/
theorem applyAck_adds {c : Config} {nowNs : Nat} {ack : SelectiveAck} {s t : SelectiveSenderState} {timers : TimerChange}
    (valid : validSenderState c s = true) (step : applyAck c nowNs ack s = some (t, timers)) :
    s.unaOrd ≤ t.unaOrd ∧ t.highOrd = s.highOrd ∧
      (∀ x, (x < s.unaOrd ∨ mem x s.acked = true) → x < t.unaOrd ∨ mem x t.acked = true) ∧
      (∀ x, mem x t.pendingRepairs = true → mem x s.pendingRepairs = true ∧ t.unaOrd ≤ x ∧ mem x t.acked = false) ∧
      (t.unaOrd = s.unaOrd → t.retryCount = s.retryCount ∧ t.activeTimer = s.activeTimer ∧ timers = ⟨none, none⟩) := by
  obtain ⟨order, ackS, repS, repairs⟩ := valid_parts valid
  unfold applyAck at step
  dsimp only at step
  split at step
  · simp at step
  rename_i good
  split at step
  · simp only [Option.some.injEq, Prod.mk.injEq] at step
    obtain ⟨rfl, rfl⟩ := step
    exact ⟨Nat.le_refl _, rfl, fun x hx => hx, fun x hx => ⟨hx, (repairs x hx).1, (repairs x hx).2.2⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false', legalAckAnchor, Bool.and_eq_true,
      decide_eq_true_eq] at good
    have base : max s.unaOrd ack.cackOrd ≤ s.highOrd := Nat.max_le.mpr ⟨order, good.2.1.1.1.1.1⟩
    have flightS : isSortedNodup ((insertOrd ack.triggerOrd (decodeSackBits ack.sackBaseOrd ack.sackBitmap)).filter
        (fun x => decide (max s.unaOrd ack.cackOrd ≤ x ∧ x < s.highOrd))) = true := by
      rw [isSortedNodup_iff_pairwise]
      exact ((isSortedNodup_iff_pairwise _).mp (insertOrd_sorted _ (decodeSackBits_sorted _ _))).filter _
    have mergedS := unionOrd_sorted (filterGe_sorted (max s.unaOrd ack.cackOrd) ackS) flightS
    obtain ⟨up, _, _, _, closedS, closedM⟩ := closePrefix_spec _ s.highOrd _ mergedS base
    have low := Nat.le_max_left s.unaOrd ack.cackOrd
    generalize closed : closePrefix (max s.unaOrd ack.cackOrd) s.highOrd _ = p at step up closedS closedM
    obtain ⟨una, acked⟩ := p
    simp only at step up closedS closedM
    simp only [Option.some.injEq, Prod.mk.injEq] at step
    obtain ⟨rfl, rfl⟩ := step
    refine ⟨Nat.le_trans low up, rfl, fun x hx => ?_, fun x hx => ?_, fun same => ?_⟩
    · by_cases below : x < una
      · exact Or.inl below
      · refine Or.inr ?_
        rcases hx with less | known
        · omega
        · simp only
          rw [closedM x, mem_unionOrd, mem_filterGe]
          have := Nat.not_lt.mp below
          simp [this, Nat.le_trans up this, known]
    · simp only at hx ⊢
      rw [mem_diffOrd x (filterGe_sorted _ repS) closedS, mem_filterGe] at hx
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hx
      exact ⟨hx.1.2, hx.1.1, hx.2⟩
    · simp only at same
      simp [same]

/-- **A NACK asks for one packet.** It queues only the packet that it names, and only if that is not acknowledged. -/
theorem applyNack_one {c : Config} {nowNs : Nat} {nack : SelectiveNack} {s t : SelectiveSenderState} {timers : TimerChange}
    (step : applyNack c nowNs nack s = some (t, timers)) :
    t.unaOrd = s.unaOrd ∧ t.highOrd = s.highOrd ∧ t.acked = s.acked ∧
      (nack.targetOrd < s.unaOrd ∨ mem nack.targetOrd s.acked = true →
        t.pendingRepairs = s.pendingRepairs ∧ t.exhausted = s.exhausted) ∧
      (∀ x, mem x t.pendingRepairs = true → x = nack.targetOrd ∨ mem x s.pendingRepairs = true) := by
  unfold applyNack at step
  dsimp only at step
  split at step
  · simp at step
  split at step
  · simp only [Option.some.injEq, Prod.mk.injEq] at step
    obtain ⟨rfl, rfl⟩ := step
    exact ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun x hx => Or.inr hx⟩
  · rename_i new
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at new
    simp only [Option.some.injEq, Prod.mk.injEq] at step
    obtain ⟨rfl, rfl⟩ := step
    refine ⟨rfl, rfl, rfl, fun old => absurd old (by simp [new]), fun x hx => ?_⟩
    simp only [mem_insertOrd, Bool.or_eq_true, decide_eq_true_eq] at hx
    exact hx

/-- The retry limit concerns expired timers only. Even at that limit a NACK
for the first gap leaves the retry count and the exhaustion flag alone. -/
theorem applyNack_no_retry {c : Config} {nowNs : Nat} {nack : SelectiveNack}
    {s t : SelectiveSenderState} {timers : TimerChange}
    (step : applyNack c nowNs nack s = some (t, timers)) :
    t.retryCount = s.retryCount ∧ t.exhausted = s.exhausted ∧
      (∀ d, timers.armedDeadlineNs = some d → d = nowNs + timeoutNs c s.retryCount) := by
  unfold applyNack at step
  dsimp only at step
  split at step
  · simp at step
  split at step <;> simp only [Option.some.injEq, Prod.mk.injEq] at step <;>
    obtain ⟨rfl, rfl⟩ := step <;> simp

/-- Only an expiry advances the exponent. -/
theorem applyTimeout_doubles {c : Config} {nowNs : Nat} {s : SelectiveSenderState}
    (below : s.retryCount < c.retryLimit) :
    (applyTimeout c nowNs s).2.armedDeadlineNs =
      some (nowNs + timeoutNs c s.retryCount * 2) := by
  simp [applyTimeout, Nat.not_le.mpr below, timeoutNs, Nat.pow_succ, Nat.mul_assoc]

end SelectiveProof
