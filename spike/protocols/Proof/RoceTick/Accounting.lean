import Proof.RoceTick.Tick

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof

structure Accounting (c : SenderConfig) (s : SenderState) : Prop where
  front : s.sndUna ≤ s.nextPsn
  high : s.nextPsn ≤ s.bytesEmitted
  total : s.bytesEmitted ≤ c.totalBytes
  acknowledged : boundary c s.sndUna
  cursor : boundary c s.nextPsn
  emitted : boundary c s.bytesEmitted
  count : s.packetsEmitted = (s.bytesEmitted + c.mtuBytes - 1) / c.mtuBytes

theorem accounting_valid (c : SenderConfig) (s : SenderState) (h : validSenderState c s) :
    Accounting c s := by
  simp only [validSenderState, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨a, b, d, e, f, g, k, _⟩ := h
  exact ⟨a, b, d, e, f, g, k⟩

private theorem count_step (m x n : Nat) (aligned : x % m = 0) (hn : 0 < n) (hm : n ≤ m) :
    (x + n + m - 1) / m = (x + m - 1) / m + 1 := by
  obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero aligned
  have pos : 0 < m := hn.trans_le hm
  have one : (n + m - 1) / m = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [Nat.add_assoc, Nat.add_sub_assoc (by omega), Nat.mul_add_div pos, one,
    Nat.add_sub_assoc pos, Nat.mul_add_div pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]

/-- A final partial packet still increments the packet count once.
    A retransmission can never overshoot an aligned high-water mark. -/
theorem packet_accounting (c : SenderConfig) (s : SenderState)
    (hm : 0 < c.mtuBytes) (h : Accounting c s) (hp : s.nextPsn < c.totalBytes) :
    let n := s.nextPsn + packetSize c s.nextPsn
    s.nextPsn < n ∧ n ≤ c.totalBytes ∧ boundary c n ∧
      (s.nextPsn < s.bytesEmitted → n ≤ s.bytesEmitted) ∧
      (n + c.mtuBytes - 1) / c.mtuBytes =
        (s.nextPsn + c.mtuBytes - 1) / c.mtuBytes + 1 := by
  have a := h.cursor
  have b := h.emitted
  simp only [boundary, Bool.or_eq_true, decide_eq_true_eq] at a b
  have aligned := a.resolve_right (Nat.ne_of_lt hp)
  simp only [boundary, Bool.or_eq_true, decide_eq_true_eq]
  unfold packetSize
  refine ⟨by omega, by omega, ?_, ?_, count_step _ _ _ aligned (by omega) (by omega)⟩
  · by_cases full : c.mtuBytes ≤ c.totalBytes - s.nextPsn
    · exact .inl (by rw [min_eq_left full, Nat.add_mod_right, aligned])
    · exact .inr (by omega)
  · intro retransmit
    rcases b with b | b
    · have step := Nat.le_of_dvd (Nat.sub_pos_of_lt retransmit)
        (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero b) (Nat.dvd_of_mod_eq_zero aligned))
      omega
    · omega

theorem debit_accounting (c : SenderConfig) (rate now : Nat) (s : SenderState)
    (hm : 0 < c.mtuBytes) (h : Accounting c s) :
    Accounting c (debit c rate now s).1 ∧
      (debit c rate now s).1.gridAnchorNs = s.gridAnchorNs := by
  simp only [debit]
  split
  · rename_i hp
    split
    · obtain ⟨inc, fit, aligned, retransmit, count⟩ := packet_accounting c s hm h hp
      refine ⟨⟨h.front.trans inc.le, ?_, ?_, h.acknowledged, aligned, ?_, ?_⟩, rfl⟩
      · simp only [withDeadline]
        split
        · exact retransmit ‹_›
        · exact Nat.le_refl _
      · simp only [withDeadline]
        split
        · exact h.total
        · exact fit
      · simp only [withDeadline]
        split
        · exact h.emitted
        · exact aligned
      · simp only [withDeadline]
        split
        · exact h.count
        · rename_i fresh
          have high := Nat.le_antisymm h.high (Nat.le_of_not_gt fresh)
          rw [count, h.count, high]
    · exact ⟨⟨h.front, h.high, h.total, h.acknowledged, h.cursor, h.emitted, h.count⟩, rfl⟩
  · exact ⟨h, rfl⟩

end RoceTickProof
