import Proof.Dcqcn.Transport

/-! Compose the two independent witness checks at the same dispatch.
The controller log does not say which tick should freeze. The transport
checker uses the logged rate even for that tick. Settling may change
the alpha estimate but cannot change the rate just materialized. -/

namespace DcqcnProof.Wire

open LeanGuard.Days LeanGuard.Days.Dcqcn LeanGuard.Days.DcqcnEventLog
open LeanGuard.Days.Transport LeanGuard.Shared.Witness

private theorem settle_rate (c : Config) (s : State) (b : Nat)
    (valid : validState c s) (bound : b ≤ maxU64) :
    (settle c s b).1.currentRateBps = (materialize c s b).1.currentRateBps := by
  cases armed : s.armed with
  | false =>
    have fresh : s = pristine c := by
      simp only [validState, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, armed,
        Bool.false_eq_true, false_or] at valid
      exact valid.2
    have skip : materialize c s b = (s, {}) := by
      apply materialize_skip
      rw [fresh]; simp [increaseDue, decreaseDue, pristine, maxU64] at bound ⊢; omega
    simp [settle, armed, skip]
  | true =>
    simp only [settle, armed, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    generalize materialize c s b = m
    cases m
    split
    · rfl
    · unfold alphaThrough
      split <;> rfl

private theorem tick_rate (w : Row) (ok : checkRow w = .ok ()) (tick : w.kind = .tick)
    (below : w.key.timeNs < maxU64) :
    w.after.currentRateBps =
      (materialize w.config w.before (DcqcnHostSpec.tickBound w.key.timeNs)).1.currentRateBps := by
  obtain ⟨-, valid, -, result⟩ := Trace.row_iff w |>.mp ⟨ok, by simp [tick]⟩
  rw [tick] at result
  obtain ⟨-, -, step⟩ := result
  have b : DcqcnHostSpec.tickBound w.key.timeNs = w.key.timeNs + 1 := by
    unfold DcqcnHostSpec.tickBound later; omega
  rw [b]
  have rate := congrArg (fun x : State × Counts => x.1.currentRateBps) step
  cases frozen : w.frozen
  · simpa only [frozen, Bool.false_eq_true, ↓reduceIte] using rate
  · simp only [frozen, ↓reduceIte] at rate
    exact rate.trans (settle_rate _ _ _ valid below)

/-- On the actual tick branch of replay the two checks recover the
whole host record. No external premise about the freeze bit is needed.
The enqueued payload, pacing bucket and successor match the same step. -/
theorem checked_tick (t : Trace) (src : Source) (s next : Sender) (step : Step)
    (w : Row) (host : DcqcnHostSpec.Source)
    (den : src.denominator = 1) (positive : 0 < min src.size (src.total - s.bytes))
    (before : host.controller = w.before) (credit : host.pacer = bucket s)
    (dispatch : step.row.event.key.time = w.key.timeNs) (below : w.key.timeNs < maxU64)
    (ok : checkRow w = .ok ())
    (accepted : DcqcnWitness.tick t src {s with rate := w.after.currentRateBps} step w = .ok next) :
    let x := DcqcnHostSpec.tick w.config (pacing src) host w.key.timeNs t.run.stop
    guardRow w.key w.nodeId w.flowId w.config x.record w.srcLine = w ∧
      bucket next = x.source.pacer ∧ step.row.enqueued = (if x.emitted then [s.nextPayload] else []) ∧
      next.nextTime = x.source.next.time ∧ next.status = statusName x.source.next.status := by
  have tick := beq_iff_eq.mp (Bool.and_eq_true_iff.mp
    ((reference_tick _ _ _ _ _ _).mp accepted).2.1).1
  have rate := tick_rate w ok tick below
  have facts := tick_witness t src {s with rate := w.after.currentRateBps} step w next den positive accepted
  have output :
      let x := DcqcnHostSpec.tick w.config (pacing src) host w.key.timeNs t.run.stop
      bucket next = x.source.pacer ∧ step.row.enqueued = (if x.emitted then [s.nextPayload] else []) ∧
        next.nextTime = x.source.next.time ∧ next.status = statusName x.source.next.status ∧
        w.frozen = !DcqcnHostSpec.pending x.source.next := by
    obtain ⟨ctrl, pacer, nx, arr⟩ := host
    dsimp only at before credit
    subst ctrl pacer
    rcases materialized : materialize w.config w.before (DcqcnHostSpec.tickBound w.key.timeNs)
      with ⟨ct, k⟩
    rw [materialized] at rate
    dsimp only at facts ⊢
    rw [spec_tick _ _ _ _ _ _ _ _ _ _ materialized]
    rw [rate, dispatch] at facts
    exact facts
  obtain ⟨balance, sent, time, status, freeze⟩ := output
  exact ⟨Trace.tick_converse w _ host _ ok tick before below freeze, balance, sent, time, status⟩

end DcqcnProof.Wire
