import LeanGuard.Days.DcqcnEventLog

/-!
# DCQCN controller histories for RoCE queue pairs

The Mellanox timer rules and their sources are given in `Proof.Dcqcn.TimerSpec`.
Days orders arrivals before timers and frames at the same time. A feedback row
reports a CE echo at arrival. An advance records a rate instant or the final
settlement on completion. The RoCE sender history determines which events
carry feedback and which event freezes the controller.
-/

namespace DcqcnHostSpec

open LeanGuard.Days LeanGuard.Days.Dcqcn

/-- A controller transition at the event's exclusive bound. An arrival leaves
timers at its own time pending. A timer or frame includes those instants. -/
def ControllerStep (w : DcqcnEventLog.Row) : Prop :=
  validConfig w.config ∧ validState w.config w.before ∧ validState w.config w.after ∧
    match w.kind with
    | .feedback => w.key.phase = 0 ∧ w.boundNs = w.key.timeNs ∧ w.frozen = false ∧
        (w.after, w.counts) = onFeedback w.config w.before w.key.timeNs
    | .advance => w.key.phase ≤ 2 ∧ w.boundNs = w.key.timeNs + min w.key.phase 1 ∧
        (w.frozen = true ∨ 0 < w.counts.increaseFires + w.counts.decreaseCuts) ∧
        (w.after, w.counts) =
          if w.frozen then settle w.config w.before w.boundNs
          else materialize w.config w.before w.boundNs

/-- A per-flow history starts pristine, keeps its sender and configuration,
and never steps a frozen controller. -/
def Continuous (previous : Option DcqcnEventLog.SourceState) (w : DcqcnEventLog.Row) : Prop :=
  match previous with
  | none => w.before = pristine w.config
  | some s =>
    s.node = w.nodeId ∧ s.frozen = false ∧ s.config = w.config ∧ s.after = w.before

end DcqcnHostSpec
