import LeanGuard.Days.RoceSelectiveEventLog
import Proof.Roce.Replay

/-!
# What the checker of a selective log accepts

`checkSenderItem` of LeanGuard goes through the rows of a log. **`accepts_iff`** says exactly when it accepts the row of a sender: the
row shows the state in which the row before it left the sender, and its new state and its packet are those of the step in the
specification. The proofs use only the checker, not the simulator. That the rows of the simulator pass is in `Rows.lean`.
-/

namespace SelectiveProof.Guard

open LeanGuard.Days LeanGuard.Days.RoceSelective LeanGuard.Days.RoceSelectiveEventLog
open LeanGuard.Days.RoceEventLog (checkStop stopFor)
open RoceProof.Guard (at_then at_last then_ok)

/-- **What the checker has compared when it accepts a row.** `old` is what it knows of the sender before the row, and `new` after
it. -/
structure Accepts (track : SenderTrack) (r : SenderRow) (d : Option DcqcnEventLog.Row) (after : SenderTrack) (old new : FlowState) :
    Prop where
  prior : old = knownFlow r (track.flows.get? (r.nodeId, r.flowId))
  config : validConfig r.config = true ∧ old.config = r.config ∧ new.config = r.config
  before : r.before = viewOfSender r.config old.rateBps old.state
  shape : checkSenderShape r old.state = .ok ()
  rate : r.rateBps = new.rateBps ∧ new.rateBps = (d.map (·.after.currentRateBps)).getD old.rateBps
  /-- The new state and the packet are those of the step in the specification. -/
  step : replaySenderStep r new.rateBps (stopFor none r.after.pacer) old.state = some (new.state, r.emission)
  shown : r.after = viewOfSender r.config new.rateBps new.state
  stop : checkStop none r.srcLine r.after.pacer track.stop = .ok after.stop
  flows : after.flows = track.flows.insert (r.nodeId, r.flowId) new

private theorem unit_ {p : Unit → Prop} : (∃ x, p x) ↔ p () := ⟨fun ⟨_, h⟩ => h, fun h => ⟨_, h⟩⟩

private theorem same {α : Type} {a b : α} : (pure a : Except String α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

/-- **The checker accepts a row exactly if it is the step of the specification**, from the state in which the row before it left the
sender. -/
theorem accepts_iff (track after : SenderTrack) (r : SenderRow) (d : Option DcqcnEventLog.Row) :
    checkSenderItem track r d = .ok after ↔ ∃ old new, Accepts track r d after old new := by
  unfold checkSenderItem
  simp only [then_ok, unit_, at_last, decide_eq_true_eq]
  generalize known : knownFlow r (track.flows.get? (r.nodeId, r.flowId)) = old
  generalize now : (d.map (·.after.currentRateBps)).getD old.rateBps = rate
  cases replay : replaySenderStep r rate (stopFor none r.after.pacer) old.state with
  | none =>
    constructor
    · rintro ⟨-, -, -, -, -, run⟩
      cases run
    · rintro ⟨_, new, h⟩
      cases h.prior.trans known
      have step := h.step
      rw [h.rate.2, now, replay] at step
      cases step
  | some out =>
    obtain ⟨state, emission⟩ := out
    simp only [then_ok, unit_, at_last, decide_eq_true_eq, same]
    constructor
    · rintro ⟨valid, config, before, shape, rate_, sent, after_, bounds, limits, rfl⟩
      exact ⟨old, ⟨r.config, state, rate⟩, ⟨known.symm, ⟨valid, config, rfl⟩, before, shape, ⟨rate_, now.symm⟩,
        by rw [sent]; exact replay, after_, limits, rfl⟩⟩
    · rintro ⟨_, new, h⟩
      cases h.prior.trans known
      have rate_ := h.rate.2.trans now
      have step := h.step
      rw [rate_, replay] at step
      cases step
      refine ⟨h.config.1, h.config.2.1, h.before, h.shape, h.rate.1.trans rate_, rfl, by rw [← rate_]; exact h.shown, _, h.stop, ?_⟩
      have flows := h.flows
      obtain ⟨config, state', rate'⟩ := new
      cases rate_
      cases h.config.2.2
      rw [← flows]

end SelectiveProof.Guard
