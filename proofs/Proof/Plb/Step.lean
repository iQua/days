import Proof.Plb.Spec
import Proof.Time.Funs
import Proof.Words

/-!
# `config_valid`, `state_valid` and `compute_plb` are the rules of the specification

The premises of `compute_plb_refines` hold in every run that starts with `PlbState::default()` and whose windows are at most
`2^32` packets (`run_refines`).
-/

namespace PlbProof

open Aeneas Aeneas.Std Result Protocols RustTime

def configOf (c : plb.PlbConfig) : PlbSpec.Config :=
  { targetMultiplierQ16 := c.target_multiplier_q16.val
    congestionThresholdQ16 := c.congestion_threshold_q16.val
    attemptThreshold := c.attempt_threshold.val }

def stateOf (s : plb.PlbState) : PlbSpec.State :=
  { acked := s.acked.val, congested := s.congested.val, congestedRounds := s.congested_rounds.val, moves := s.moves.val }

def eventOf (e : plb.AckEvent) : PlbSpec.AckEvent :=
  { numAcked := e.packets_acked.val, smoothedDelayNs := e.smoothed_delay_ns.val, delayTargetNs := e.delay_target_ns.val
    oldWindowQ16 := e.old_window_q16.val }

/-- The bounds of the words, as numbers that `omega` reads. -/
theorem u32_lt (x : U32) : x.val < 4294967296 := by scalar_tac
theorem u64_lt (x : U64) : x.val < 18446744073709551616 := by scalar_tac

private theorem q16_val : plb.Q16.val = 65536 := by simp [plb.Q16]
private theorem spec_q16 : PlbSpec.Q16 = 65536 := by rfl
private theorem u128_max : U128.max = 340282366920938463463374607431768211455 := by simp [U128.max_eq]

private theorem wide32 (x : U32) : (UScalar.cast .U128 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq; scalar_tac
private theorem wide64 (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq; scalar_tac
private theorem word32 (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq; scalar_tac
private theorem narrow32 {x : U128} (h : x.val < 4294967296) : (UScalar.cast .U32 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq; scalar_tac

private theorem config_valid_iff (c : plb.PlbConfig) :
    (configOf c).valid = true ↔ 1 ≤ c.target_multiplier_q16.val ∧ 1 ≤ c.congestion_threshold_q16.val ∧
      c.congestion_threshold_q16.val ≤ 65536 ∧ 1 ≤ c.attempt_threshold.val := by
  have hk := u32_lt c.target_multiplier_q16
  have hh := u32_lt c.attempt_threshold
  simp only [PlbSpec.Config.valid, Bool.and_eq_true, decide_eq_true_eq]
  simp only [configOf, PlbSpec.maxU32, spec_q16]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, _⟩, h3⟩, h4⟩, h5⟩, _⟩
    exact ⟨h1, h3, h4, h5⟩
  · rintro ⟨h1, h3, h4, h5⟩
    exact ⟨⟨⟨⟨⟨h1, Nat.le_sub_one_of_lt hk⟩, h3⟩, h4⟩, h5⟩, Nat.le_sub_one_of_lt hh⟩

private theorem state_valid_iff (c : plb.PlbConfig) (s : plb.PlbState) :
    (stateOf s).valid (configOf c) = true ↔
      s.congested.val ≤ s.acked.val ∧ s.congested_rounds.val < c.attempt_threshold.val := by
  simp only [PlbSpec.State.valid, Bool.and_eq_true, decide_eq_true_eq]
  exact Iff.rfl

/-- **The ranges of the parameters.** -/
theorem config_valid_refines (c : plb.PlbConfig) :
    plb.config_valid c = ok (configOf c).valid := by
  have hw := wide32 c.congestion_threshold_q16
  have hq := q16_val
  have h1 : (1#u32).val = 1 := by simp
  suffices h : ∃ b, plb.config_valid c = ok b ∧ (b = true ↔ (configOf c).valid = true) by
    obtain ⟨b, hb, hiff⟩ := h
    rw [hb, Bool.eq_iff_iff.mpr hiff]
  simp only [config_valid_iff]
  unfold plb.config_valid
  simp only [lift, bind_ok, UScalar.le_equiv, ge_iff_le, hq, hw, h1]
  split
  · split
    · split
      · exact ⟨_, rfl, by simp only [decide_eq_true_eq]; omega⟩
      · exact ⟨_, rfl, by simp only [Bool.false_eq_true, false_iff]; omega⟩
    · exact ⟨_, rfl, by simp only [Bool.false_eq_true, false_iff]; omega⟩
  · exact ⟨_, rfl, by simp only [Bool.false_eq_true, false_iff]; omega⟩

/-- **A state that a run can have.** -/
theorem state_valid_refines (c : plb.PlbConfig) (s : plb.PlbState) :
    plb.state_valid c s = ok ((stateOf s).valid (configOf c)) := by
  suffices h : ∃ b, plb.state_valid c s = ok b ∧ (b = true ↔ (stateOf s).valid (configOf c) = true) by
    obtain ⟨b, hb, hiff⟩ := h
    rw [hb, Bool.eq_iff_iff.mpr hiff]
  simp only [state_valid_iff]
  unfold plb.state_valid
  simp only [UScalar.le_equiv, UScalar.lt_equiv]
  split
  · exact ⟨_, rfl, by simp only [decide_eq_true_eq]; omega⟩
  · exact ⟨_, rfl, by simp only [Bool.false_eq_true, false_iff]; omega⟩

/-- **`ComputePlb`.** The premise on the window makes the counts of a round that goes on fit in 32 bits. -/
theorem compute_plb_refines (c : plb.PlbConfig) (s : plb.PlbState) (e : plb.AckEvent)
    (hs : (stateOf s).valid (configOf c) = true)
    (hw : e.old_window_q16.val ≤ 2 ^ 48)
    (hm : s.moves.val + 1 < 2 ^ 64) :
    ∃ r, plb.compute_plb c s e = ok r ∧
      (stateOf r.1, r.2) = PlbSpec.computePlb (configOf c) (stateOf s) (eventOf e) := by
  have hq := q16_val
  have hmax := u128_max
  have ha := u32_lt s.acked
  have hg := u32_lt s.congested
  have hr := u32_lt s.congested_rounds
  have hn := u64_lt e.packets_acked
  have hd := u64_lt e.smoothed_delay_ns
  have ht := u64_lt e.delay_target_ns
  have hk := u32_lt c.target_multiplier_q16
  have hc := u32_lt c.congestion_threshold_q16
  have hh := u32_lt c.attempt_threshold
  have hle : s.congested.val ≤ s.acked.val := ((state_valid_iff c s).mp hs).1
  obtain ⟨acked, hacked, vacked⟩ := success (U128.add_spec (x := UScalar.cast .U128 s.acked)
    (y := UScalar.cast .U128 e.packets_acked) (by rw [wide32, wide64]; omega))
  obtain ⟨left, hleft, vleft⟩ := success (U128.mul_spec (x := UScalar.cast .U128 e.smoothed_delay_ns) (y := plb.Q16)
    (by rw [wide64, hq]; omega))
  have hprod : e.delay_target_ns.val * c.target_multiplier_q16.val ≤ 18446744073709551616 * 4294967296 :=
    Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨right, hright, vright⟩ := success (U128.mul_spec (x := UScalar.cast .U128 e.delay_target_ns)
    (y := UScalar.cast .U128 c.target_multiplier_q16) (by rw [wide32, wide64]; omega))
  rw [wide32, wide64] at vacked vright
  rw [wide64, hq] at vleft
  -- The packets that saw congestion.
  have hcong : ∃ g : U128, (if left > right then do
        let i6 ← lift (UScalar.cast .U128 s.congested)
        i6 + UScalar.cast .U128 e.packets_acked
      else ok (UScalar.cast .U128 s.congested)) = ok g ∧
      g.val = if PlbSpec.congestedAck (configOf c) (eventOf e) then s.congested.val + e.packets_acked.val
        else s.congested.val := by
    have hiff : (left > right) ↔ PlbSpec.congestedAck (configOf c) (eventOf e) = true := by
      simp only [PlbSpec.congestedAck, spec_q16, decide_eq_true_eq, gt_iff_lt, UScalar.lt_equiv, vleft, vright]
      exact Iff.rfl
    by_cases h : left > right
    · obtain ⟨g, hg1, hg2⟩ := success (U128.add_spec (x := UScalar.cast .U128 s.congested)
        (y := UScalar.cast .U128 e.packets_acked) (by rw [wide32, wide64]; omega))
      rw [wide32, wide64] at hg2
      exact ⟨g, by simp only [h, ↓reduceIte, lift, bind_ok, hg1], by rw [ite_eq_left (hiff.mp h), hg2]⟩
    · exact ⟨UScalar.cast .U128 s.congested, by simp only [h, ↓reduceIte], by rw [ite_eq_right (fun hc => h (hiff.mpr hc)), wide32]⟩
  obtain ⟨g, hgrun, vg⟩ := hcong
  have hga : g.val ≤ acked.val := by rw [vg, vacked]; split <;> omega
  have hacked_lt : acked.val < 18446744078004518912 := by omega
  obtain ⟨scaled, hscaled, vscaled⟩ := success (U128.mul_spec (x := acked) (y := plb.Q16) (by rw [hq]; omega))
  rw [hq] at vscaled
  unfold plb.compute_plb PlbSpec.computePlb
  simp only [lift, bind_ok, hacked, hleft, hright] at hgrun ⊢
  simp only [hgrun, bind_ok, hscaled]
  have hsum : (stateOf s).acked + (eventOf e).numAcked = acked.val := by rw [vacked]; rfl
  have hsumg : (if PlbSpec.congestedAck (configOf c) (eventOf e) = true
      then (stateOf s).congested + (eventOf e).numAcked else (stateOf s).congested) = g.val := by rw [vg]; rfl
  simp only [hsum, hsumg]
  have hround : (scaled < UScalar.cast .U128 e.old_window_q16) ↔
      ¬ PlbSpec.roundEnds acked.val (eventOf e).oldWindowQ16 = true := by
    simp only [PlbSpec.roundEnds, spec_q16, decide_eq_true_eq, UScalar.lt_equiv, vscaled, wide64, ge_iff_le, Nat.not_le]
    exact Iff.rfl
  by_cases h1 : scaled < UScalar.cast .U128 e.old_window_q16
  · -- The round goes on.
    have hsmall : acked.val < 4294967296 := by
      have := (UScalar.lt_equiv _ _).mp h1
      rw [vscaled, wide64] at this
      omega
    rw [ite_eq_left h1, ite_eq_right (hround.mp h1)]
    exact ⟨_, rfl, by simp only [stateOf, narrow32 hsmall, narrow32 (Nat.lt_of_le_of_lt hga hsmall)]⟩
  · rw [ite_eq_right h1, ite_eq_left (Classical.not_not.mp (fun h => h1 (hround.mpr h)))]
    obtain ⟨part, hpart, vpart⟩ := success (U128.mul_spec (x := g) (y := plb.Q16) (by rw [hq]; omega))
    have hprod2 : acked.val * c.congestion_threshold_q16.val ≤ 18446744078004518912 * 4294967296 :=
      Nat.mul_le_mul (by omega) (by omega)
    obtain ⟨whole, hwhole, vwhole⟩ := success (U128.mul_spec (x := acked)
      (y := UScalar.cast .U128 c.congestion_threshold_q16) (by rw [wide32]; omega))
    rw [hq] at vpart
    rw [wide32] at vwhole
    simp only [hpart, hwhole, bind_ok, plb.next_round]
    have hcongested : (part < whole) ↔ ¬ PlbSpec.roundCongested (configOf c) acked.val g.val = true := by
      simp only [PlbSpec.roundCongested, spec_q16, UScalar.lt_equiv, vpart, vwhole, Bool.not_eq_true',
        decide_eq_false_iff_not, Classical.not_not]
      exact Iff.rfl
    by_cases h2 : part < whole
    · rw [ite_eq_left h2, ite_eq_right (hcongested.mp h2)]
      exact ⟨_, rfl, by simp [stateOf]⟩
    · rw [ite_eq_right h2, ite_eq_left (Classical.not_not.mp (fun h => h2 (hcongested.mpr h)))]
      obtain ⟨next, hnext, vnext⟩ := success (U64.add_spec (x := UScalar.cast .U64 s.congested_rounds) (y := 1#u64)
        (by rw [word32]; scalar_tac))
      rw [word32] at vnext
      simp only [hnext, bind_ok]
      have hlast : (next >= UScalar.cast .U64 c.attempt_threshold) ↔
          (stateOf s).congestedRounds + 1 ≥ (configOf c).attemptThreshold := by
        simp only [ge_iff_le, UScalar.le_equiv, word32, vnext]
        exact Iff.rfl
      by_cases h3 : next >= UScalar.cast .U64 c.attempt_threshold
      · rw [ite_eq_left h3, ite_eq_left (hlast.mp h3)]
        refine ⟨_, rfl, ?_⟩
        have hmove : (core.num.U64.wrapping_add s.moves 1#u64).val = s.moves.val + 1 := by
          rw [core.num.U64.wrapping_add_val_eq, UScalar.size_def, UScalarTy.U64_numBits_eq]
          simp only [UScalar.ofNatCore_val_eq]
          exact Nat.mod_eq_of_lt hm
        simp [stateOf, hmove]
      · rw [ite_eq_right h3, ite_eq_right (fun h => h3 (hlast.mpr h))]
        have hroom : s.congested_rounds.val + 1 < 4294967296 := by
          have := fun h => h3 (hlast.mpr h)
          have : ¬ c.attempt_threshold.val ≤ s.congested_rounds.val + 1 := this
          omega
        obtain ⟨more, hmore, vmore⟩ := success (U32.add_spec (x := s.congested_rounds) (y := 1#u32) (by scalar_tac))
        simp only [hmore, bind_ok]
        exact ⟨_, rfl, by simp [stateOf, vmore]⟩

/-! ## A whole run -/

/-- The acknowledgments of a flow, one after the other, in the Rust and in the specification. -/
def run (c : plb.PlbConfig) : plb.PlbState → List plb.AckEvent → Result plb.PlbState
  | s, [] => ok s
  | s, e :: rest => do
    let (next, _) ← plb.compute_plb c s e
    run c next rest

def specRun (c : PlbSpec.Config) : PlbSpec.State → List PlbSpec.AckEvent → PlbSpec.State
  | s, [] => s
  | s, e :: rest => specRun c (PlbSpec.computePlb c s e).1 rest

/-- There are never more moves than acknowledged packets. -/
theorem moves_le_packets (c : PlbSpec.Config) (s : PlbSpec.State) (e : PlbSpec.AckEvent) (hw : 1 ≤ e.oldWindowQ16) :
    (PlbSpec.computePlb c s e).1.moves + (PlbSpec.computePlb c s e).1.acked ≤ s.moves + s.acked + e.numAcked := by
  unfold PlbSpec.computePlb
  dsimp only
  split
  · rename_i h
    have := PlbSpec.acked_pos_of_roundEnds hw h
    repeat' split
    all_goals simp only
    all_goals omega
  · simp only
    omega

/-- **The premises of `compute_plb_refines` hold along each run**: from a valid state, with valid parameters, with windows of
at least one and at most `2^48` units of Q16.16, and with fewer than `2^64 - 1` packets in all. -/
theorem run_refines (c : plb.PlbConfig) (hc : (configOf c).valid = true) (events : List plb.AckEvent) :
    ∀ s : plb.PlbState, (stateOf s).valid (configOf c) = true →
      (∀ e ∈ events, 1 ≤ e.old_window_q16.val ∧ e.old_window_q16.val ≤ 2 ^ 48) →
      s.moves.val + s.acked.val + (events.map (·.packets_acked.val)).sum + 1 < 2 ^ 64 →
      ∃ r, run c s events = ok r ∧
        stateOf r = specRun (configOf c) (stateOf s) (events.map eventOf) ∧
        (stateOf r).valid (configOf c) = true := by
  induction events with
  | nil => intro s hs _ _; exact ⟨s, rfl, rfl, hs⟩
  | cons e rest ih =>
    intro s hs hw hsum
    simp only [List.map_cons, List.sum_cons] at hsum
    obtain ⟨hw1, hw2⟩ := hw e (by simp)
    obtain ⟨⟨next, moved⟩, hrun, heq⟩ := compute_plb_refines c s e hs hw2 (by omega)
    have hstate : stateOf next = (PlbSpec.computePlb (configOf c) (stateOf s) (eventOf e)).1 := congrArg Prod.fst heq
    have hbound := moves_le_packets (configOf c) (stateOf s) (eventOf e) hw1
    rw [← hstate] at hbound
    simp only [stateOf, eventOf] at hbound
    obtain ⟨r, hr, hspec, hvalid⟩ := ih next (by rw [hstate]; exact PlbSpec.computePlb_valid hc hs)
      (fun e he => hw e (by simp [he])) (by omega)
    exact ⟨r, by simp only [run, hrun, bind_ok]; exact hr, by rw [hspec, hstate]; rfl, hvalid⟩

end PlbProof
