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
    (hstep : onData c r pkt = some res)
    (hreply : res.reply = some ack) :
    legalAckAnchor ack.cackOrd ack.triggerOrd ack.sackBaseOrd res.state.highOrd c.reorderPackets = true := by
  simp only [validConfig, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hreord⟩, _⟩, _⟩, _⟩ := hc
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
    (hstep : onData c r pkt = some res) :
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

/-- `nextOrdinal` always selects the minimum pending repair when any repair is queued
(strictly increasing retry order). -/
theorem nextOrdinal_min_repair {c : Config} {s : SelectiveSenderState} {r : Nat}
    (hs : validSenderState c s = true)
    (hnext : nextOrdinal c s = some r)
    (hrep : !s.pendingRepairs.isEmpty = true) :
    mem r s.pendingRepairs = true ∧ ∀ x, mem x s.pendingRepairs = true → r ≤ x := by
  simp only [validSenderState, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hrepS⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hs
  unfold nextOrdinal at hnext
  split at hnext
  · simp at hnext
  · cases hp : s.pendingRepairs with
    | nil => simp [hp] at hrep
    | cons a rest =>
      simp only [hp, Option.some.injEq] at hnext
      subst hnext
      rw [hp] at hrepS
      have halt := sortedNodup_lt_all hrepS
      refine ⟨by simp [mem], fun x hx => ?_⟩
      have hxin := (mem_iff_in x (a :: rest)).mp hx
      rcases List.mem_cons.mp hxin with rfl | hxr
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (halt x hxr)

/-- Stale timeout generation or mismatched deadline is suppressed with zero state change. -/
theorem onTimeout_stale_suppressed (c : Config) (rateBps nowNs gen : Nat) (withinStop : Bool)
    (s : SelectiveSenderState) (hstale : liveTimeout s nowNs gen = false) :
    onTimeout c rateBps nowNs gen withinStop s =
      { state := s, emission := none, timerChange := ⟨none, none⟩, stopQuery := none } := by
  simp [onTimeout, hstale]

/-- Exceeding `retryLimit` on a live timeout transitions cleanly to terminal exhaustion:
empty pending repairs, no active timer, `exhausted = true`. -/
theorem onTimeout_exhausts_at_limit (c : Config) (rateBps nowNs gen : Nat) (withinStop : Bool)
    (s : SelectiveSenderState)
    (hlive : liveTimeout s nowNs gen = true)
    (hlim : s.retryCount ≥ c.retryLimit) :
    let res := onTimeout c rateBps nowNs gen withinStop s
    res.state.exhausted = true ∧
      res.state.pendingRepairs = [] ∧
      res.state.activeTimer = none := by
  simp [onTimeout, hlive, hlim, exhaustSender, settleSelective]

/-- A live non-exhausting timeout schedules exactly `[unaOrd, highOrd) \ acked` in strictly
increasing order and increments `retryCount`. -/
theorem onTimeout_schedules_unacked_increasing (c : Config) (rateBps nowNs gen : Nat)
    (withinStop : Bool) (s : SelectiveSenderState)
    (hs : validSenderState c s = true)
    (hlive : liveTimeout s nowNs gen = true)
    (hunder : s.retryCount < c.retryLimit) :
    let res := onTimeout c rateBps nowNs gen withinStop s
    isSortedNodup res.state.pendingRepairs = true ∧
      res.state.retryCount = s.retryCount + 1 ∧
      res.state.exhausted = false ∧
      ∀ x, mem x res.state.pendingRepairs =
        (decide (s.unaOrd ≤ x ∧ x < s.highOrd) && !mem x s.acked) := by
  simp only [validSenderState, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hackS⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hs
  have hnotlim : ¬ s.retryCount ≥ c.retryLimit := by omega
  have hexh : s.exhausted = false := by
    simp only [liveTimeout, Bool.and_eq_true, Bool.not_eq_true'] at hlive
    exact hlive.1.1.1
  unfold onTimeout
  simp only [hlive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnotlim]
  have hrep_eq :
      (settleSelective c rateBps
        (restartSelective c nowNs withinStop false
          { s with
            pendingRepairs := diffOrd (rangeOrd s.unaOrd s.highOrd) s.acked
            timerGeneration := s.timerGeneration + 1
            activeTimer := some { deadlineNs := nowNs + c.sender.rtoNs, generation := s.timerGeneration + 1 }
            retryCount := s.retryCount + 1 }).1
        (restartSelective c nowNs withinStop false
          { s with
            pendingRepairs := diffOrd (rangeOrd s.unaOrd s.highOrd) s.acked
            timerGeneration := s.timerGeneration + 1
            activeTimer := some { deadlineNs := nowNs + c.sender.rtoNs, generation := s.timerGeneration + 1 }
            retryCount := s.retryCount + 1 }).1.status).pendingRepairs =
        diffOrd (rangeOrd s.unaOrd s.highOrd) s.acked := by
    unfold settleSelective restartSelective
    split
    · rfl
    · dsimp only; split <;> rfl
  have hretry_eq :
      (settleSelective c rateBps
        (restartSelective c nowNs withinStop false
          { s with
            pendingRepairs := diffOrd (rangeOrd s.unaOrd s.highOrd) s.acked
            timerGeneration := s.timerGeneration + 1
            activeTimer := some { deadlineNs := nowNs + c.sender.rtoNs, generation := s.timerGeneration + 1 }
            retryCount := s.retryCount + 1 }).1
        (restartSelective c nowNs withinStop false
          { s with
            pendingRepairs := diffOrd (rangeOrd s.unaOrd s.highOrd) s.acked
            timerGeneration := s.timerGeneration + 1
            activeTimer := some { deadlineNs := nowNs + c.sender.rtoNs, generation := s.timerGeneration + 1 }
            retryCount := s.retryCount + 1 }).1.status).retryCount = s.retryCount + 1 := by
    unfold settleSelective restartSelective
    split
    · rfl
    · dsimp only; split <;> rfl
  have hexh_eq :
      (settleSelective c rateBps
        (restartSelective c nowNs withinStop false
          { s with
            pendingRepairs := diffOrd (rangeOrd s.unaOrd s.highOrd) s.acked
            timerGeneration := s.timerGeneration + 1
            activeTimer := some { deadlineNs := nowNs + c.sender.rtoNs, generation := s.timerGeneration + 1 }
            retryCount := s.retryCount + 1 }).1
        (restartSelective c nowNs withinStop false
          { s with
            pendingRepairs := diffOrd (rangeOrd s.unaOrd s.highOrd) s.acked
            timerGeneration := s.timerGeneration + 1
            activeTimer := some { deadlineNs := nowNs + c.sender.rtoNs, generation := s.timerGeneration + 1 }
            retryCount := s.retryCount + 1 }).1.status).exhausted = false := by
    unfold settleSelective restartSelective
    split
    · exact hexh
    · dsimp only; split <;> exact hexh
  refine ⟨?_, hretry_eq, hexh_eq, fun x => ?_⟩
  · rw [hrep_eq]
    exact diffOrd_sorted (rangeOrd_sorted _ _) hackS
  · rw [hrep_eq, mem_diffOrd x (rangeOrd_sorted _ _) hackS, mem_rangeOrd]

/-- Positive ACK evidence is strictly monotone (`OR`-only): `onAck` never forgets any
previously acknowledged ordinal (whether cumulative or selective), never infers loss
from clear SACK bits (it never adds any new repair), cancels any repair covered by the
new ACK, and resets the timer / `retryCount` iff `unaOrd` strictly advances. -/
theorem onAck_positive_or_only {c : Config} {rateBps nowNs dueNs : Nat}
    {ack : SelectiveAck} {withinStop : Bool} {floor : Option Nat}
    {s : SelectiveSenderState} {res : SelectiveSenderResult}
    (hs : validSenderState c s = true)
    (hstep : onAck c rateBps nowNs dueNs ack withinStop floor s = some res) :
    s.unaOrd ≤ res.state.unaOrd ∧
      res.state.highOrd = s.highOrd ∧
      (∀ x, (x < s.unaOrd ∨ mem x s.acked = true) →
        x < res.state.unaOrd ∨ mem x res.state.acked = true) ∧
      (∀ x, mem x res.state.pendingRepairs = true →
        mem x s.pendingRepairs = true ∧ res.state.unaOrd ≤ x ∧ mem x res.state.acked = false) ∧
      (res.state.unaOrd = s.unaOrd →
        res.state.retryCount = s.retryCount ∧
        res.state.activeTimer = s.activeTimer ∧
        res.timerChange = ⟨none, none⟩) := by
  simp only [validSenderState, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨huna_hi, _⟩, _⟩, hackS⟩, _⟩, hrepS⟩, hrepAll⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hs
  unfold onAck at hstep
  dsimp only at hstep
  by_cases hbad : (ack.cackPsn != frontierBytes c.sender.mtuBytes c.sender.totalBytes ack.cackOrd ||
      !legalAckAnchor ack.cackOrd ack.triggerOrd ack.sackBaseOrd s.highOrd c.reorderPackets) = true
  · simp [hbad] at hstep
  · have hbadf : (ack.cackPsn != frontierBytes c.sender.mtuBytes c.sender.totalBytes ack.cackOrd ||
        !legalAckAnchor ack.cackOrd ack.triggerOrd ack.sackBaseOrd s.highOrd c.reorderPackets) = false :=
      Bool.eq_false_iff.mpr hbad
    simp only [hbadf, Bool.false_eq_true, ↓reduceIte] at hstep
    by_cases hexh : s.exhausted = true
    · simp only [hexh, ↓reduceIte, Option.some.injEq] at hstep
      subst hstep
      unfold settleSelective
      refine ⟨Nat.le_refl _, rfl, fun x hx => hx, fun x hx => ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
      have hall := List.all_eq_true.mp hrepAll x ((mem_iff_in x s.pendingRepairs).mp hx)
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hall
      exact ⟨hx, hall.1.1, hall.2⟩
    · have hexhf : s.exhausted = false := Bool.eq_false_iff.mpr hexh
      simp only [hexhf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
      subst hstep
      let baseUna := max s.unaOrd ack.cackOrd
      let rawEv := insertOrd ack.triggerOrd (decodeSackBits ack.sackBaseOrd ack.sackBitmap)
      let inFlight := rawEv.filter (fun x => decide (baseUna ≤ x ∧ x < s.highOrd))
      let merged := unionOrd (filterGe baseUna s.acked) inFlight
      let cp := closePrefix baseUna s.highOrd merged
      have hrawS := insertOrd_sorted ack.triggerOrd (decodeSackBits_sorted ack.sackBaseOrd ack.sackBitmap)
      have hinfS : isSortedNodup inFlight = true := by
        rw [isSortedNodup_iff_pairwise]
        exact ((isSortedNodup_iff_pairwise _).mp hrawS).filter _
      have hmergS := unionOrd_sorted (filterGe_sorted baseUna hackS) hinfS
      have hleg : legalAckAnchor ack.cackOrd ack.triggerOrd ack.sackBaseOrd s.highOrd c.reorderPackets = true := by
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hbadf
        exact hbadf.2
      simp only [legalAckAnchor, Bool.and_eq_true, decide_eq_true_eq] at hleg
      have hbase_le : baseUna ≤ s.highOrd := Nat.max_le.mpr ⟨huna_hi, hleg.1.1.1.1.1⟩
      obtain ⟨hcp1, _, _, _, hcpS, hcpM⟩ := closePrefix_spec baseUna s.highOrd merged hmergS hbase_le
      have huna_le_base : s.unaOrd ≤ baseUna := Nat.le_max_left _ _
      have huna_le_cp : s.unaOrd ≤ cp.1 := Nat.le_trans huna_le_base hcp1
      -- Field preservation through `settleSelective` / `restartSelective`
      have hfields : ∀ (u : SelectiveSenderState) (q : SelectiveSenderState × Option Nat),
          (q.1.unaOrd = u.unaOrd ∧ q.1.highOrd = u.highOrd ∧ q.1.acked = u.acked ∧
            q.1.pendingRepairs = u.pendingRepairs ∧ q.1.retryCount = u.retryCount ∧
            q.1.activeTimer = u.activeTimer) →
          let f := settleSelective c rateBps q.1 q.1.status
          f.unaOrd = u.unaOrd ∧ f.highOrd = u.highOrd ∧ f.acked = u.acked ∧
            f.pendingRepairs = u.pendingRepairs ∧ f.retryCount = u.retryCount ∧
            f.activeTimer = u.activeTimer := by
        intro u q hq
        simpa [settleSelective] using hq
      have hrest_pres : ∀ (u : SelectiveSenderState) (b : Bool),
          let q := restartSelective c nowNs withinStop b u
          q.1.unaOrd = u.unaOrd ∧ q.1.highOrd = u.highOrd ∧ q.1.acked = u.acked ∧
            q.1.pendingRepairs = u.pendingRepairs ∧ q.1.retryCount = u.retryCount ∧
            q.1.activeTimer = u.activeTimer := by
        intro u b
        unfold restartSelective
        split
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      dsimp only
      have hcpR : closePrefix (max s.unaOrd ack.cackOrd) s.highOrd
          (unionOrd (filterGe (max s.unaOrd ack.cackOrd) s.acked)
            (List.filter (fun x => decide (max s.unaOrd ack.cackOrd ≤ x ∧ x < s.highOrd))
              (insertOrd ack.triggerOrd (decodeSackBits ack.sackBaseOrd ack.sackBitmap)))) = cp := rfl
      rw [hcpR]
      have hfin : ∀ (u : SelectiveSenderState) (p : SelectiveSenderState × Option Nat) (tc : TimerChange),
          (u.unaOrd = cp.1 ∧ u.highOrd = s.highOrd ∧ u.acked = cp.2 ∧
            u.pendingRepairs = diffOrd (filterGe cp.1 s.pendingRepairs) cp.2 ∧
            (cp.1 = s.unaOrd → u.retryCount = s.retryCount ∧ u.activeTimer = s.activeTimer ∧ tc = ⟨none, none⟩)) →
          (p.1.unaOrd = u.unaOrd ∧ p.1.highOrd = u.highOrd ∧ p.1.acked = u.acked ∧
            p.1.pendingRepairs = u.pendingRepairs ∧ p.1.retryCount = u.retryCount ∧
            p.1.activeTimer = u.activeTimer) →
          let st := settleSelective c rateBps p.1 p.1.status
          s.unaOrd ≤ st.unaOrd ∧ st.highOrd = s.highOrd ∧
            (∀ x, (x < s.unaOrd ∨ mem x s.acked = true) → x < st.unaOrd ∨ mem x st.acked = true) ∧
            (∀ x, mem x st.pendingRepairs = true →
              mem x s.pendingRepairs = true ∧ st.unaOrd ≤ x ∧ mem x st.acked = false) ∧
            (st.unaOrd = s.unaOrd → st.retryCount = s.retryCount ∧ st.activeTimer = s.activeTimer ∧ tc = ⟨none, none⟩) := by
        intro u p tc ⟨hu1, hu2, hu3, hu4, hu5⟩ hp
        obtain ⟨huna, hhi, hack, hrep, hret, htim⟩ := hfields u p hp
        dsimp only
        rw [huna, hhi, hack, hrep, hret, htim, hu1, hu2, hu3, hu4]
        refine ⟨huna_le_cp, rfl, ?_, ?_, fun heq => hu5 heq⟩
        · intro x hx
          by_cases hlt : x < cp.1
          · exact Or.inl hlt
          · refine Or.inr ?_
            rcases hx with hxlt | hxm
            · omega
            · rw [hcpM x, mem_unionOrd, mem_filterGe]
              have hxge1 : (closePrefix baseUna s.highOrd merged).1 ≤ x := Nat.not_lt.mp hlt
              have hxge2 : baseUna ≤ x := Nat.le_trans hcp1 hxge1
              simp [hxge1, hxge2, hxm]
        · intro x hx
          rw [mem_diffOrd x (filterGe_sorted cp.1 hrepS) hcpS, mem_filterGe] at hx
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hx
          exact ⟨hx.1.2, hx.1.1, hx.2⟩
      have hadvBranch : ∀ (u : SelectiveSenderState) (tc : TimerChange),
          (u.unaOrd = cp.1 ∧ u.highOrd = s.highOrd ∧ u.acked = cp.2 ∧
            u.pendingRepairs = diffOrd (filterGe cp.1 s.pendingRepairs) cp.2 ∧
            (cp.1 = s.unaOrd → u.retryCount = s.retryCount ∧ u.activeTimer = s.activeTimer ∧ tc = ⟨none, none⟩)) →
          let p :=
            if (decide (u.pacer = .armed) || !hasSendWork c u) = true then (u, none)
            else
              match floor with
              | some fl =>
                  if nowNs ≤ fl then
                    if (selectiveWindowBound c rateBps u && !(c.sender.variableWindow && decide (dueNs ≤ fl))) = true then
                      (u, none)
                    else if withinStop = true then ({ u with pacer := .armed, nextTickNs := some fl }, some fl)
                    else ({ u with pacer := .stopped, nextTickNs := some fl, status := .stopped }, some fl)
                  else restartSelective c nowNs withinStop true u
              | none => restartSelective c nowNs withinStop false u
          let st := settleSelective c rateBps p.1 p.1.status
          s.unaOrd ≤ st.unaOrd ∧ st.highOrd = s.highOrd ∧
            (∀ x, (x < s.unaOrd ∨ mem x s.acked = true) → x < st.unaOrd ∨ mem x st.acked = true) ∧
            (∀ x, mem x st.pendingRepairs = true →
              mem x s.pendingRepairs = true ∧ st.unaOrd ≤ x ∧ mem x st.acked = false) ∧
            (st.unaOrd = s.unaOrd → st.retryCount = s.retryCount ∧ st.activeTimer = s.activeTimer ∧ tc = ⟨none, none⟩) := by
        intro u tc hu
        apply hfin u _ tc hu
        by_cases hskip : (decide (u.pacer = .armed) || !hasSendWork c u) = true
        · simp [hskip]
        · have hskipf : (decide (u.pacer = .armed) || !hasSendWork c u) = false := Bool.eq_false_iff.mpr hskip
          simp only [hskipf, Bool.false_eq_true, ↓reduceIte]
          cases floor with
          | none => exact hrest_pres u false
          | some fl =>
            dsimp only
            by_cases hle : nowNs ≤ fl
            · simp only [hle, ↓reduceIte]
              by_cases hwb : (selectiveWindowBound c rateBps u && !(c.sender.variableWindow && decide (dueNs ≤ fl))) = true
              · simp only [hwb, ↓reduceIte]; simp
              · have hwbf : (selectiveWindowBound c rateBps u && !(c.sender.variableWindow && decide (dueNs ≤ fl))) = false := Bool.eq_false_iff.mpr hwb
                simp only [hwbf, Bool.false_eq_true, ↓reduceIte]
                cases withinStop <;> simp
            · simp only [hle, ↓reduceIte]; exact hrest_pres u true
      have hnoAdvBranch : ∀ (u : SelectiveSenderState),
          (u.unaOrd = cp.1 ∧ u.highOrd = s.highOrd ∧ u.acked = cp.2 ∧
            u.pendingRepairs = diffOrd (filterGe cp.1 s.pendingRepairs) cp.2 ∧
            u.retryCount = s.retryCount ∧ u.activeTimer = s.activeTimer) →
          let p :=
            match floor with
            | some fl =>
                if ((ack.ceEcho && decide (c.sender.congestionControl = LeanGuard.Days.Roce.CongestionControl.dcqcn)) &&
                    !isComplete c u && c.sender.variableWindow && decide (nowNs ≤ fl) && decide (dueNs ≤ fl)) = true then
                  if withinStop = true then ({ u with pacer := .armed, nextTickNs := some fl }, some fl)
                  else ({ u with pacer := .stopped, nextTickNs := some fl, status := .stopped }, some fl)
                else (u, none)
            | none => (u, none)
          let st := settleSelective c rateBps p.1 p.1.status
          s.unaOrd ≤ st.unaOrd ∧ st.highOrd = s.highOrd ∧
            (∀ x, (x < s.unaOrd ∨ mem x s.acked = true) → x < st.unaOrd ∨ mem x st.acked = true) ∧
            (∀ x, mem x st.pendingRepairs = true →
              mem x s.pendingRepairs = true ∧ st.unaOrd ≤ x ∧ mem x st.acked = false) ∧
            (st.unaOrd = s.unaOrd → st.retryCount = s.retryCount ∧ st.activeTimer = s.activeTimer) := by
        intro u ⟨hu1, hu2, hu3, hu4, hu5, hu6⟩
        cases floor with
        | none =>
          dsimp only
          have h := hfin u (u, none) ⟨none, none⟩ ⟨hu1, hu2, hu3, hu4, fun _ => ⟨hu5, hu6, rfl⟩⟩
            ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun heq => ⟨(h.2.2.2.2 heq).1, (h.2.2.2.2 heq).2.1⟩⟩
        | some fl =>
          dsimp only
          by_cases hre : ((ack.ceEcho && decide (c.sender.congestionControl = LeanGuard.Days.Roce.CongestionControl.dcqcn)) &&
              !isComplete c u && c.sender.variableWindow && decide (nowNs ≤ fl) && decide (dueNs ≤ fl)) = true
          · simp only [hre, ↓reduceIte]
            cases withinStop
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have h := hfin u ({ u with pacer := .stopped, nextTickNs := some fl, status := .stopped }, some fl)
                ⟨none, none⟩ ⟨hu1, hu2, hu3, hu4, fun _ => ⟨hu5, hu6, rfl⟩⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
              exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun heq => ⟨(h.2.2.2.2 heq).1, (h.2.2.2.2 heq).2.1⟩⟩
            · simp only [↓reduceIte]
              have h := hfin u ({ u with pacer := .armed, nextTickNs := some fl }, some fl)
                ⟨none, none⟩ ⟨hu1, hu2, hu3, hu4, fun _ => ⟨hu5, hu6, rfl⟩⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
              exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun heq => ⟨(h.2.2.2.2 heq).1, (h.2.2.2.2 heq).2.1⟩⟩
          · have href : ((ack.ceEcho && decide (c.sender.congestionControl = LeanGuard.Days.Roce.CongestionControl.dcqcn)) &&
                !isComplete c u && c.sender.variableWindow && decide (nowNs ≤ fl) && decide (dueNs ≤ fl)) = false :=
              Bool.eq_false_iff.mpr hre
            simp only [href, Bool.false_eq_true, ↓reduceIte]
            have h := hfin u (u, none) ⟨none, none⟩ ⟨hu1, hu2, hu3, hu4, fun _ => ⟨hu5, hu6, rfl⟩⟩
              ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun heq => ⟨(h.2.2.2.2 heq).1, (h.2.2.2.2 heq).2.1⟩⟩
      by_cases hadv : cp.1 > s.unaOrd
      · simp only [hadv, ↓reduceIte]
        by_cases hlt : cp.1 < s.highOrd
        · simp only [hlt, ↓reduceIte]
          exact hadvBranch
            { s with
              unaOrd := cp.1, acked := cp.2
              pendingRepairs := diffOrd (filterGe cp.1 s.pendingRepairs) cp.2
              timerGeneration := s.timerGeneration + 1
              activeTimer := some { deadlineNs := nowNs + c.sender.rtoNs, generation := s.timerGeneration + 1 }
              retryCount := 0
              exhausted := false }
            ⟨Option.map (fun x => x.deadlineNs) s.activeTimer, some (nowNs + c.sender.rtoNs)⟩
            ⟨rfl, rfl, rfl, rfl, fun heq => by omega⟩
        · simp only [hlt, ↓reduceIte]
          exact hadvBranch
            { s with
              unaOrd := cp.1, acked := cp.2
              pendingRepairs := diffOrd (filterGe cp.1 s.pendingRepairs) cp.2
              timerGeneration := s.timerGeneration + 1
              activeTimer := none
              retryCount := 0
              exhausted := false }
            ⟨Option.map (fun x => x.deadlineNs) s.activeTimer, none⟩
            ⟨rfl, rfl, rfl, rfl, fun heq => by omega⟩
      · simp only [hadv, ↓reduceIte]
        have h := hnoAdvBranch
          { s with
            unaOrd := cp.1, acked := cp.2
            pendingRepairs := diffOrd (filterGe cp.1 s.pendingRepairs) cp.2
            exhausted := false }
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun heq => ⟨(h.2.2.2.2 heq).1, (h.2.2.2.2 heq).2, trivial⟩⟩

/-- A targeted selective NACK schedules ONLY its named unacknowledged ordinal, never
rewinds `highOrd`, ignores already-acknowledged ordinals, and never clears any bit of `acked`. -/
theorem onNack_targeted_only {c : Config} {rateBps nowNs dueNs : Nat}
    {nack : SelectiveNack} {withinStop : Bool} {floor : Option Nat}
    {s : SelectiveSenderState} {res : SelectiveSenderResult}
    (_hs : validSenderState c s = true)
    (hstep : onNack c rateBps nowNs dueNs nack withinStop floor s = some res) :
    res.state.unaOrd = s.unaOrd ∧
      res.state.highOrd = s.highOrd ∧
      res.state.acked = s.acked ∧
      (nack.targetOrd < s.unaOrd ∨ mem nack.targetOrd s.acked = true →
        res.state.pendingRepairs = s.pendingRepairs ∧
        res.state.exhausted = s.exhausted) ∧
      (∀ x, mem x res.state.pendingRepairs = true →
        x = nack.targetOrd ∨ mem x s.pendingRepairs = true) := by
  have hrest_pres : ∀ (u : SelectiveSenderState) (b : Bool),
      let q := restartSelective c nowNs withinStop b u
      q.1.unaOrd = u.unaOrd ∧ q.1.highOrd = u.highOrd ∧ q.1.acked = u.acked ∧
        q.1.pendingRepairs = u.pendingRepairs ∧ q.1.exhausted = u.exhausted := by
    intro u b
    unfold restartSelective
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  unfold onNack at hstep
  dsimp only at hstep
  by_cases hbad : (decide (nack.targetOrd ≥ s.highOrd) || nack.targetPsn != psnOfOrd c.sender.mtuBytes nack.targetOrd) = true
  · simp [hbad] at hstep
  · have hbadf : (decide (nack.targetOrd ≥ s.highOrd) || nack.targetPsn != psnOfOrd c.sender.mtuBytes nack.targetOrd) = false :=
      Bool.eq_false_iff.mpr hbad
    simp only [hbadf, Bool.false_eq_true, ↓reduceIte] at hstep
    by_cases hdone : (s.exhausted || isComplete c s) = true
    · simp only [hdone, ↓reduceIte, Option.some.injEq] at hstep
      subst hstep
      simp [settleSelective]
      exact fun x hx => Or.inr hx
    · have hdonef : (s.exhausted || isComplete c s) = false := Bool.eq_false_iff.mpr hdone
      simp only [hdonef, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hstale : (decide (nack.targetOrd < s.unaOrd) || mem nack.targetOrd s.acked ||
          mem nack.targetOrd s.pendingRepairs) = true
      · simp only [hstale, ↓reduceIte, Option.some.injEq] at hstep
        subst hstep
        cases floor with
        | none =>
          simp [settleSelective]
          exact fun x hx => Or.inr hx
        | some fl =>
          dsimp only
          split
          · split <;> (simp [settleSelective]; exact fun x hx => Or.inr hx)
          · simp [settleSelective]; exact fun x hx => Or.inr hx
      · have hstalef : (decide (nack.targetOrd < s.unaOrd) || mem nack.targetOrd s.acked ||
            mem nack.targetOrd s.pendingRepairs) = false := Bool.eq_false_iff.mpr hstale
        simp only [hstalef, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hlim : (decide (nack.targetOrd = s.unaOrd) && decide (s.retryCount ≥ c.retryLimit)) = true
        · simp only [hlim, ↓reduceIte, Option.some.injEq] at hstep
          subst hstep
          have hmemnil : ∀ x, mem x [] = false := fun _ => rfl
          simp only [exhaustSender, settleSelective, hmemnil, Bool.false_eq_true,
            false_implies, implies_true, and_true, true_and]
          intro hbad'
          rcases hbad' with h1 | h2
          · simp [h1] at hstalef
          · simp [h2] at hstalef
        · have hlimf : (decide (nack.targetOrd = s.unaOrd) && decide (s.retryCount ≥ c.retryLimit)) = false :=
            Bool.eq_false_iff.mpr hlim
          simp only [hlimf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
          subst hstep
          let updated : SelectiveSenderState :=
            { s with
              pendingRepairs := insertOrd nack.targetOrd s.pendingRepairs
              timerGeneration := s.timerGeneration + 1
              activeTimer := some { deadlineNs := nowNs + c.sender.rtoNs, generation := s.timerGeneration + 1 }
              retryCount := if nack.targetOrd = s.unaOrd then s.retryCount + 1 else s.retryCount }
          have hgoal : ∀ (p : SelectiveSenderState × Option Nat),
              (p.1.unaOrd = updated.unaOrd ∧ p.1.highOrd = updated.highOrd ∧ p.1.acked = updated.acked ∧
                p.1.pendingRepairs = updated.pendingRepairs ∧ p.1.exhausted = updated.exhausted) →
              let st := settleSelective c rateBps p.1 p.1.status
              st.unaOrd = s.unaOrd ∧ st.highOrd = s.highOrd ∧ st.acked = s.acked ∧
                (nack.targetOrd < s.unaOrd ∨ mem nack.targetOrd s.acked = true →
                  st.pendingRepairs = s.pendingRepairs ∧ st.exhausted = s.exhausted) ∧
                (∀ x, mem x st.pendingRepairs = true → x = nack.targetOrd ∨ mem x s.pendingRepairs = true) := by
            intro p ⟨h1, h2, h3, h4, h5⟩
            dsimp only [settleSelective]
            rw [h1, h2, h3, h4, h5]
            refine ⟨rfl, rfl, rfl, ?_, fun x hx => ?_⟩
            · intro hbad'
              rcases hbad' with hlt | hm
              · simp [hlt] at hstalef
              · simp [hm] at hstalef
            · rw [mem_insertOrd] at hx
              simpa [Bool.or_eq_true, decide_eq_true_eq] using hx
          apply hgoal
          by_cases harm : s.pacer = .armed
          · simp only [harm, ↓reduceIte]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [harm, ↓reduceIte]
            cases floor with
            | none => exact hrest_pres updated false
            | some fl =>
              by_cases hle : nowNs ≤ fl
              · simp only [hle, ↓reduceIte]
                cases withinStop <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
              · simp only [hle, ↓reduceIte]
                exact hrest_pres updated true

end SelectiveProof
