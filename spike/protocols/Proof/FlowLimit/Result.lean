import Proof.FlowLimit.Extract

namespace FlowLimitProof
open Aeneas Aeneas.Std Result RustFlowLimit
open LeanGuard.Days.Semantics.Rate

def canPay (s : State) : Prop :=
  funded (packetCost s (s.totalBytes - s.emittedBytes)) s.creditQuanta (tickCredit s)

theorem paid_iff (s : State) : paid s (full s) (tail s) ↔ canPay s := by
  unfold paid canPay
  rw [decomposition s]
  simp only [packetCost, price, Nat.add_mul, Nat.mul_assoc]

/-- When the gain is zero and credit is short, no number of reference
    ticks can finish. This includes a shortage only at the final byte. -/
theorem never (s : State) (now k : Nat) (poor : ¬canPay s) :
    (run s now k).emittedBytes < s.totalBytes := by
  have deficit (u : State) (h : ¬canPay u) : u.emittedBytes < u.totalBytes := by
    by_contra! done
    simp [canPay, funded, Nat.sub_eq_zero_of_le done, packetCost] at h
  induction k generalizing s now with
  | zero => exact deficit s poor
  | succ k ih =>
    have left := deficit s poor
    rw [run, ite_eq_right (by omega)]
    dsimp only
    rw [tick_state]
    have none : tickCredit s = 0 := by unfold canPay funded at poor; omega
    split
    next h =>
      apply ih
      let p := min s.packetSizeBytes (s.totalBytes - s.emittedBytes)
      have fit : p ≤ s.totalBytes - s.emittedBytes := Nat.min_le_right ..
      have cost : packetCost s (s.totalBytes - s.emittedBytes) =
          packetCost s (s.totalBytes - (s.emittedBytes + p)) + packetCost s p := by
        have h : s.totalBytes - s.emittedBytes = s.totalBytes - (s.emittedBytes + p) + p := by omega
        rw [h]
        simp only [packetCost, Nat.add_mul]
      change ¬funded (packetCost s (s.totalBytes - (s.emittedBytes + p)))
        (s.creditQuanta + tickCredit s - packetCost s p) (tickCredit s)
      change packetCost s p ≤ _ at h
      unfold canPay funded at *
      omega
    next =>
      apply ih
      change ¬funded (packetCost s (s.totalBytes - s.emittedBytes))
        (s.creditQuanta + tickCredit s) (tickCredit s)
      rw [none, Nat.add_zero]
      simpa only [canPay, none] using poor

theorem exact_ticks (g : validate.StagedGenerator) (r : image.RateGenerator)
    (mode : selected g r) (valid : g.generator.bytes_emitted.val ≤ r.total_bytes.val)
    (size : 0 < r.packet_size_bytes.val) (pay : canPay (state g r)) :
    let s := state g r
    ∃ t, validate.remaining_rate_pacing_ticks g = ok (.Ok t) ∧
      ∀ now k, s.totalBytes ≤ (run s now k).emittedBytes ↔ t ≤ k := by
  let s := state g r
  have h : paid s (full s) (tail s) := (paid_iff s).mpr pay
  refine ⟨count s (full s) (tail s), ?_, fun now k =>
    run_iff s now k _ _ (Nat.mod_lt _ size) (decomposition s) h⟩
  rw [extracted g r mode valid size]
  exact formula_ok h

theorem no_ticks (g : validate.StagedGenerator) (r : image.RateGenerator)
    (mode : selected g r) (valid : g.generator.bytes_emitted.val ≤ r.total_bytes.val)
    (size : 0 < r.packet_size_bytes.val) (poor : ¬canPay (state g r)) :
    let s := state g r
    validate.remaining_rate_pacing_ticks g = fail .divisionByZero ∧
      ∀ now k, (run s now k).emittedBytes < s.totalBytes := by
  refine ⟨?_, fun now k => never _ now k poor⟩
  rw [extracted g r mode valid size]
  apply formula_error
  · intro z
    simp [packetCost, z]
  · exact fun hp => poor ((paid_iff _).mp hp)

/-- An exact success criterion with no precondition on the staged
    generator or returned value. The right side needs no gain assumption. -/
theorem remaining_iff (g : validate.StagedGenerator) (t : Nat) :
    validate.remaining_rate_pacing_ticks g = ok (.Ok t) ↔
      ∃ r, selected g r ∧ g.generator.bytes_emitted.val ≤ r.total_bytes.val ∧
        0 < r.packet_size_bytes.val ∧
        ∀ now k, (state g r).totalBytes ≤ (run (state g r) now k).emittedBytes ↔ t ≤ k := by
  constructor
  · intro h
    by_cases mode : ∃ r, selected g r
    · obtain ⟨r, pick⟩ := mode
      have valid : g.generator.bytes_emitted.val ≤ r.total_bytes.val := by
        by_contra! past
        rw [bad_counter g r pick past] at h
        simp at h
      have pos : 0 < r.packet_size_bytes.val := by
        by_contra! z
        rw [zero_size g r pick valid (by omega)] at h
        simp at h
      by_cases pay : canPay (state g r)
      · obtain ⟨n, found, criterion⟩ := exact_ticks g r pick valid pos pay
        rw [found] at h
        cases Result.ok_injective h
        exact ⟨r, pick, valid, pos, criterion⟩
      · rw [(no_ticks g r pick valid pos pay).1] at h
        simp at h
    · rw [wrong_mode g (fun r pick => mode ⟨r, pick⟩)] at h
      simp at h
  · rintro ⟨r, pick, valid, pos, criterion⟩
    have pay : canPay (state g r) := by
      by_contra poor
      exact Nat.not_le_of_lt (never _ 0 t poor) ((criterion 0 t).mpr (Nat.le_refl _))
    obtain ⟨n, found, truth⟩ := exact_ticks g r pick valid pos pay
    have eq : n = t := Nat.le_antisymm
      ((truth 0 t).mp ((criterion 0 t).mpr (Nat.le_refl _)))
      ((criterion 0 n).mp ((truth 0 n).mpr (Nat.le_refl _)))
    exact eq ▸ found

end FlowLimitProof
