import Proof.Dcqcn.Timers

/-! A concrete run that meets every premise of `shipped_timers`, evaluated on both sides: 10 Gbit/s
with the gain 1/256, alpha every 1 us, decrease every 4 us and increase every 10 us. -/

namespace DcqcnTimersWitness

open Aeneas Aeneas.Std RustTime.dcqcn DcqcnProof DcqcnTimers
open LeanGuard.Days.Dcqcn (materialize onFeedback settle validConfig validState)

def controller : DcqcnController where
  config :=
    { initial_rate_bps := 10000000000#u64
      minimum_rate_bps := 100000000#u64
      maximum_rate_bps := 10000000000#u64
      additive_rate_bps := 50000000#u64
      hyper_rate_bps := 100000000#u64
      g_q63 := 36028797018963968#u64
      alpha_interval_ns := 1000#u64
      decrease_interval_ns := 4000#u64
      increase_interval_ns := 10000#u64
      fast_recovery_steps := 1#u32
      clamp_target_rate := false }
  alpha_q63 := 9223372036854775808#u64
  current_rate_bps := 10000000000#u64
  target_rate_bps := 10000000000#u64
  next_alpha_ns := 0#u64
  next_decrease_ns := 0#u64
  next_increase_ns := 0#u64
  stage := 0#u32
  armed := false
  alpha_pending := false
  decrease_pending := false
  increase_armed := false

/-- Three feedbacks, the last one long after the first cut, and two pacing ticks. -/
def calls : List (Call U64) :=
  [.feedback 100#u64, .advance 2001#u64, .feedback 3000#u64, .feedback 15000#u64,
    .advance 25001#u64]

abbrev c := cfg controller.config
def plain : List (Call Nat) := calls.map (Call.map (·.val))
def late (n : Nat) := (plain.take n).foldl (lateStep c) (state controller)
def machine (n : Nat) := (plain.take n).foldl (step c) (state controller)

/-- After the third call a report is pending. Both sides cut at 4101 ns with the alpha of the
fourth tick (4100 ns), and are then in the same state. -/
theorem first_cut :
    (late 3).nextDecreaseNs = 4101 ∧ (late 3).nextAlphaNs = 3100 ∧
      (run c (machine 3) 4101).alphaQ63 = 9115987136363888640 ∧
      (run c (machine 3) 4101).currentRateBps = 10000000000 ∧
      (materialize c (late 3) 4102).1 = run c (machine 3) 4102 ∧
      run c (machine 3) 4102 =
        { alphaQ63 := 9115987136363888640
          currentRateBps := 5058213471
          targetRateBps := 10000000000
          nextAlphaNs := 5100
          nextDecreaseNs := 8101
          nextIncreaseNs := 14101
          stage := 0
          armed := true
          alphaPending := false
          decreasePending := false
          increaseArmed := true } := by decide +kernel

/-- The calls also apply an increase (14,101 ns) and a second cut (16,101 ns). The late side is then
eight alpha ticks and two decrease instants behind, with the machine's rates. At 40,000 ns, after
two more increases, the rates agree again and `settle` has caught up with alpha. -/
theorem evaluated :
    late 5 =
        { alphaQ63 := 8733625333867976625
          currentRateBps := 3964445293
          targetRateBps := 7529106735
          nextAlphaNs := 17100
          nextDecreaseNs := 20101
          nextIncreaseNs := 26101
          stage := 0
          armed := true
          alphaPending := false
          decreasePending := false
          increaseArmed := true } ∧
      machine 5 =
        { late 5 with
          alphaQ63 := 8464401939771120354
          nextAlphaNs := 25100
          nextDecreaseNs := 28101 } ∧
      rates (materialize c (late 5) 40000).1 = (6662941373, 7579106735) ∧
      rates (run c (machine 5) 40000) = (6662941373, 7579106735) ∧
      (settle c (late 5) 40000).1.alphaQ63 = 7981775435200692377 ∧
      (run c (machine 5) 40000).alphaQ63 = 7981775435200692377 := by decide +kernel

/-- The run meets every premise of `shipped_timers`. -/
theorem shipped :
    ∃ l, calls.foldlM shippedStep controller = .ok l ∧
      rates (state l) = (3964445293, 7529106735) ∧
      ∃ a t, l.settle 40000#u64 = .ok (a, t) ∧ state t = run c (machine 5) 40000 := by
  obtain ⟨l, hl, -, -, h, a, t, ht, hs⟩ :=
    shipped_timers controller calls 40000#u64 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have he : (calls.map (Call.map (·.val))).foldl (step (cfg controller.config)) (state controller) =
      machine 5 := rfl
  rw [he] at h hs
  exact ⟨l, hl, h.now.trans (by decide +kernel), a, t, ht, hs⟩

end DcqcnTimersWitness
