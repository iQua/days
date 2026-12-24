import Proof.Swift.Arith

/-!
# A NACK cuts the Swift window

`nack_cuts_window` is the rule of point 8 of `Spec.lean` as a statement about one step: if an RTT has passed since the
last cut, a NACK that reports a loss cuts the window now.
-/

namespace SwiftSpec

/-- Moving the time marker does not change whether an RTT has passed. -/
theorem elapsed_marker {marker now rtt : Nat} (passed : hasRttElapsed marker now rtt = true) :
    hasRttElapsed (updateTimeMarker marker now rtt) now rtt = true := by
  simp only [hasRttElapsed, updateTimeMarker, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, gt_iff_lt] at *
  split <;> omega

theorem lossCut_le {c : SenderConfig} {w : Nat} (low : c.minCwndQ16 ≤ w) : lossCut c w ≤ w := by
  have : w * (Q16 - c.maxCutQ16) / Q16 ≤ w :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm Q16]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  simp only [lossCut, clampNat]
  omega

/-- The rule for each ACK, then the cut for a loss. `grown` is the window after the first. -/
theorem cutForLoss_cuts {c : SenderConfig} {w marker delay rtt now acked : Nat} (order : c.minCwndQ16 ≤ c.maxCwndQ16)
    (passed : hasRttElapsed marker now rtt = true) :
    let grown := computeFabricWindow c w marker delay rtt now acked
    let next := cutForLoss c grown rtt now
    next.2 = now ∧ (grown.1 < w ∧ next.1 ≤ grown.1 ∨ next.1 = lossCut c grown.1) := by
  intro grown next
  have low : c.minCwndQ16 ≤ grown.1 := by simp only [grown, computeFabricWindow, clampNat]; omega
  have marked : grown.2 = if grown.1 < w ∨ grown.1 = c.minCwndQ16 then now else updateTimeMarker marker now rtt := rfl
  by_cases again : hasRttElapsed grown.2 now rtt = true
  · have eq : next = (lossCut c grown.1, now) := by simp only [next, cutForLoss, again, ↓reduceIte]
    rw [eq]; exact ⟨rfl, .inr rfl⟩
  · have eq : next = grown := by simp only [next, cutForLoss, again, Bool.false_eq_true, ↓reduceIte]
    rw [eq]
    split at marked
    · rename_i cut
      refine ⟨marked, cut.imp (⟨·, Nat.le_refl _⟩) fun least => ?_⟩
      have := lossCut_le low
      have : c.minCwndQ16 ≤ lossCut c grown.1 := by simp only [lossCut, clampNat]; omega
      omega
    · rw [marked] at again; exact absurd (elapsed_marker passed) again

private theorem pace_keeps {c : SenderConfig} {s s' : SenderState} {now stop : Nat} {tick : Option Nat}
    (run : maybeSchedulePace c s now stop = .ok (s', tick)) :
    s'.fcwndQ16 = s.fcwndQ16 ∧ s'.fabricMarkerNs = s.fabricMarkerNs ∧ s'.smoothedDelayNs = s.smoothedDelayNs := by
  unfold maybeSchedulePace at run
  split at run
  · cases run; exact ⟨rfl, rfl, rfl⟩
  split at run
  · cases run; exact ⟨rfl, rfl, rfl⟩
  split at run
  · cases run; exact ⟨rfl, rfl, rfl⟩
  cases target : firstPermittedSend s now with
  | error _ => rw [target] at run; cases run
  | ok t =>
    rw [target] at run
    change (if t > stop then _ else _) = _ at run
    split at run <;> (cases run; exact ⟨rfl, rfl, rfl⟩)

private theorem bound {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {r : β} (run : x >>= f = .ok r) :
    ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x with
  | error _ => cases run
  | ok a => exact ⟨a, rfl, run⟩

/-- **A NACK that reports a loss cuts the window** (Kumar et al., Algorithm 1, lines 22-25). It is not stale and does not
finish the flow, and the RTT that it measured has passed since the time marker, so since the last cut. Then the marker
is now. `grown` is the window after the rule for each ACK. Either that rule already cut the window, or the window is
`grown` less the largest cut. -/
theorem nack_cuts_window {c : SenderConfig} {s : SenderState} {stop now : Nat} {h : FeedbackHeader} {r : FeedbackStepResult}
    (order : c.minCwndQ16 ≤ c.maxCwndQ16) (run : onFeedback c s stop now h = .ok r) (loss : h.kind = .nack)
    (fresh : s.sndUna ≤ h.acknowledgment) (more : h.acknowledgment < c.totalBytes)
    (passed : hasRttElapsed s.fabricMarkerNs now (now - h.t1Ns) = true) :
    let acked := if h.acknowledgment > s.sndUna then packetsForBytes (h.acknowledgment - s.sndUna) c.mtuBytes else 0
    let grown := (computeFabricWindow c s.fcwndQ16 s.fabricMarkerNs r.state.smoothedDelayNs (now - h.t1Ns) now acked).1
    r.state.fabricMarkerNs = now ∧
      (grown < s.fcwndQ16 ∧ r.state.fcwndQ16 ≤ grown ∨ r.state.fcwndQ16 = lossCut c grown) := by
  intro acked grown
  unfold onFeedback at run
  iterate 5
    split at run
    · cases run
  split at run
  · omega
  have up : max s.sndUna h.acknowledgment = h.acknowledgment := by omega
  have going : ¬h.acknowledgment ≥ c.totalBytes := by omega
  dsimp only at run
  simp only [up, going, loss, ↓reduceIte] at run
  split at run
  on_goal 1 => split at run
  on_goal 1 => split at run
  all_goals (
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨⟨last, tick⟩, paced, run⟩ := bound run
    cases run
    obtain ⟨window, marker, delay⟩ := pace_keeps paced
    simp only [grown]
    rw [window, marker, delay]
    exact cutForLoss_cuts order passed)

end SwiftSpec
