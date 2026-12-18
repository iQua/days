import Proof.RoceGrid.Funs
import Proof.Words
import LeanGuard.Days.Roce.Semantics

namespace RoceGridProof

open Aeneas Aeneas.Std Result Protocols RustRoceGrid.validate RustRoceGrid.image
open LeanGuard.Days.Roce

def senderConfig (r : RoceGenerator) : SenderConfig where
  mtuBytes := r.pacer.mtu_bytes.val
  totalBytes := r.pacer.total_bytes.val
  pacingIntervalNs := r.pacer.pacing_interval_ns.val
  rtoNs := r.rto_ns.val
  windowBytes := r.window_bytes.val
  variableWindow := r.variable_window
  maximumRateBps := r.controller.config.maximum_rate_bps.val
  initialRateBps := r.controller.config.initial_rate_bps.val
  congestionControl := match r.congestion_control with
    | .Dcqcn => .dcqcn
    | .None => .none

/-- The image validator also enforces the total-byte bound, which
    LeanGuard checks separately from divisibility. -/
theorem boundary_refines (r : RoceGenerator) (psn : U64) :
    roce_boundary psn r.pacer.mtu_bytes r.pacer.total_bytes =
      ok (boundary (senderConfig r) psn.val && psn.val ≤ r.pacer.total_bytes.val) := by
  simp only [roce_boundary, UScalar.eq_equiv, core.num.U64.is_multiple_of,
    UScalar.is_multiple_of, bind_ok, boundary, senderConfig, UScalar.lt_equiv]
  by_cases h : psn.val = r.pacer.total_bytes.val
  · simp [h]
  by_cases hm : psn.val % r.pacer.mtu_bytes.val = 0
  · simp [h, hm]
    omega
  · simp [h, hm]

theorem valid_sender_boundaries (r : RoceGenerator) (s : SenderState) (psn : U64)
    (hs : validSenderState (senderConfig r) s = true)
    (hp : psn.val = s.sndUna ∨ psn.val = s.nextPsn ∨ psn.val = s.bytesEmitted) :
    roce_boundary psn r.pacer.mtu_bytes r.pacer.total_bytes = ok true := by
  simp only [validSenderState, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hs
  obtain ⟨ha, hb, hc, ba, bb, bc, _⟩ := hs
  rw [boundary_refines]
  have le : psn.val ≤ (senderConfig r).totalBytes := by omega
  have b : boundary (senderConfig r) psn.val = true := by
    rcases hp with h | h | h <;> rw [h] <;> assumption
  simp [b, show psn.val ≤ r.pacer.total_bytes.val from le]

def terminalBytes (c : SenderConfig) : Nat :=
  if c.mtuBytes = 0 then 0
  else if c.totalBytes % c.mtuBytes = 0 then c.mtuBytes else c.totalBytes % c.mtuBytes

/-- The sender can retransmit from any remaining packet boundary. -/
def remaining (r : RoceGenerator) (psn : Nat) : Prop :=
  r.snd_una.val ≤ psn ∧ psn < r.pacer.total_bytes.val ∧ boundary (senderConfig r) psn = true

theorem saturating_sub (x y : U64) :
    (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  have := U64.le_max x
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq, Nat.zero_max]
  exact Nat.mod_eq_of_lt (by omega)

private theorem terminal (r : RoceGenerator) :
    ∃ lo, roce_future_data_min_bytes r = ok lo ∧ lo.val = terminalBytes (senderConfig r) := by
  let divisor := core.cmp.impls.OrdU64.max r.pacer.mtu_bytes 1#u64
  have vd : divisor.val = max r.pacer.mtu_bytes.val 1 := by
    simp [divisor, core.cmp.impls.OrdU64.max_val]
  obtain ⟨tail, ht, vt⟩ := success (U64.rem_spec r.pacer.total_bytes (y := divisor) (by omega))
  unfold divisor at ht
  simp only [roce_future_data_min_bytes, lift, bind_ok, ht, UScalar.eq_equiv, vt,
    show (0#u64).val = 0 by rfl, terminalBytes, senderConfig]
  by_cases hm : r.pacer.mtu_bytes.val = 0
  · simp [vd, hm, Nat.mod_one]
  rw [vd, max_eq_left (show 1 ≤ r.pacer.mtu_bytes.val by omega)] at vt
  simp only [vd, max_eq_left (show 1 ≤ r.pacer.mtu_bytes.val by omega), hm, ite_false]
  by_cases tail_zero : r.pacer.total_bytes.val % r.pacer.mtu_bytes.val = 0
  · simp [tail_zero]
  · simp [tail_zero, vt]

private theorem tail_le (c : SenderConfig) (psn : Nat)
    (hp : psn < c.totalBytes) (hb : boundary c psn = true) :
    terminalBytes c ≤ packetSize c psn := by
  simp [boundary, Nat.ne_of_lt hp] at hb
  have same : c.totalBytes % c.mtuBytes = (c.totalBytes - psn) % c.mtuBytes := by
    calc
      _ = (psn + (c.totalBytes - psn)) % c.mtuBytes := by rw [Nat.add_sub_of_le hp.le]
      _ = _ := by rw [Nat.add_mod, hb, Nat.zero_add, Nat.mod_mod]
  unfold terminalBytes packetSize
  by_cases hm : c.mtuBytes = 0
  · simp [hm]
  rw [ite_eq_right hm, same]
  split
  · rename_i full
    have : c.mtuBytes ≤ c.totalBytes - psn := by
      by_contra! small
      rw [Nat.mod_eq_of_lt small] at full
      omega
    rw [min_eq_left this]
  · exact le_min (Nat.mod_lt _ (Nat.pos_of_ne_zero hm)).le (Nat.mod_le _ _)

theorem packet_bounds_refine (r : RoceGenerator) :
    ∃ lo hi, roce_future_data_min_bytes r = ok lo ∧ roce_future_data_max_bytes r = ok hi ∧
      lo.val = terminalBytes (senderConfig r) ∧
      hi.val = packetSize (senderConfig r) r.snd_una.val ∧
      ∀ psn, remaining r psn →
        lo.val ≤ packetSize (senderConfig r) psn ∧ packetSize (senderConfig r) psn ≤ hi.val := by
  obtain ⟨lo, hlo, vl⟩ := terminal r
  let hi := core.cmp.impls.OrdU64.min r.pacer.mtu_bytes
    (core.num.U64.saturating_sub r.pacer.total_bytes r.snd_una)
  have vh : hi.val = packetSize (senderConfig r) r.snd_una.val := by
    simp [hi, core.cmp.impls.OrdU64.min_val, saturating_sub, packetSize, senderConfig]
  refine ⟨lo, hi, hlo, ?_, vl, vh, ?_⟩
  · simp only [roce_future_data_max_bytes, lift, bind_ok, hi]
  · intro psn h
    rw [vl, vh]
    exact ⟨tail_le _ _ h.2.1 h.2.2, min_le_min_left _ (Nat.sub_le_sub_left h.1 _)⟩

/-- The upper bound is attained by retransmitting the first unacknowledged
    packet. The final packet attains the lower bound. -/
theorem packet_bounds_tight (r : RoceGenerator) (h : remaining r r.snd_una.val) :
    ∃ lo hi, roce_future_data_min_bytes r = ok lo ∧ roce_future_data_max_bytes r = ok hi ∧
      (∃ psn, remaining r psn ∧ packetSize (senderConfig r) psn = lo.val) ∧
      packetSize (senderConfig r) r.snd_una.val = hi.val := by
  obtain ⟨lo, hi, hlo, hhi, vl, vh, bounds⟩ := packet_bounds_refine r
  refine ⟨lo, hi, hlo, hhi, ?_, vh.symm⟩
  obtain ⟨hl, _⟩ := bounds _ h
  by_cases hm : r.pacer.mtu_bytes.val = 0
  · refine ⟨_, h, ?_⟩
    simp [vl, terminalBytes, senderConfig, packetSize, hm]
  have ht := h.2.1
  have pos : 0 < lo.val := by
    simp only [vl, terminalBytes, senderConfig, hm, ite_false]
    by_cases full : r.pacer.total_bytes.val % r.pacer.mtu_bytes.val = 0 <;>
      simp only [full, ite_true, ite_false] <;> omega
  have dvd : r.pacer.mtu_bytes.val ∣ r.pacer.total_bytes.val - lo.val := by
    simp only [vl, terminalBytes, senderConfig, hm, ite_false]
    by_cases full : r.pacer.total_bytes.val % r.pacer.mtu_bytes.val = 0
    · simp only [full, ite_true]
      exact Nat.dvd_sub (Nat.dvd_of_mod_eq_zero full) (dvd_refl _)
    · simp only [full, ite_false]
      exact Nat.dvd_sub_mod _
  have width := le_trans hl (min_le_right _ _)
  have mtu := le_trans hl (min_le_left _ _)
  simp only [senderConfig] at width mtu
  refine ⟨r.pacer.total_bytes.val - lo.val, ⟨by omega, by omega, ?_⟩, ?_⟩
  · simp [boundary, senderConfig, Nat.mod_eq_zero_of_dvd dvd]
  · simp only [packetSize, senderConfig]
    rw [show r.pacer.total_bytes.val - (r.pacer.total_bytes.val - lo.val) = lo.val by omega,
      min_eq_right mtu]

end RoceGridProof
