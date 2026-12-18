import Proof.Pfc.Controllers
import LeanGuard.Days.MechanismEventLog

namespace PfcControl

open DaysExecutor LeanGuard.Days.MechanismEventLog LeanGuard.Days.Semantics

/-- Typed projection to the control variant of `PfcLog.Row`. See Days
`docs/content/docs/reference/output-files.mdx`, “Priority flow control”,
and `configuration/l2.mdx`, “Host links”. Each LP owns one egress slot. -/
def Record.toRow (r : Record) (line : Nat) : PfcLog.Row :=
  { key := r.frame.event.key, nodeId := r.frame.node, queueId := 0, kind := .control
    controlledLink := r.frame.header.controlledLink, controller := some r.frame.controller
    priority := r.frame.header.priority
    xonBytes := none, xoffBytes := none, bufferCapacityBytes := none
    amountBytes := none, occupancyAction := none
    beforeOccupancyBytes := none, beforeAsserted := none
    afterOccupancyBytes := none, afterAsserted := none
    controlAction := some (if r.frame.header.pause then .pause else .resume)
    beforeControllers := r.before, afterControllers := r.after, srcLine := line }

private theorem increasing_iff (xs : List Nat) :
    PfcLog.strictlyIncreasing xs ↔ xs.Pairwise (· < ·) := by
  induction xs with
  | nil => simp [PfcLog.strictlyIncreasing]
  | cons x xs ih =>
    cases xs with
    | nil => simp [PfcLog.strictlyIncreasing]
    | cons y ys =>
      rw [PfcLog.strictlyIncreasing, Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨xy, ordered⟩
        refine List.pairwise_cons.mpr ⟨?_, ordered⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact xy
        · exact Nat.lt_trans xy (List.rel_of_pairwise_cons ordered hz)
      · exact fun h => ⟨List.rel_of_pairwise_cons h (by simp), h.tail⟩

private theorem bind_unit {α : Type} (x : Except String Unit) (f : Unit → Except String α) (y : α) :
    (x >>= f) = .ok y ↔ x = .ok () ∧ f () = .ok y := by
  cases x <;> simp [Bind.bind, Except.bind]

private theorem require_ok (line : Nat) (b : Bool) (msg : String) :
    LeanGuard.Shared.require line b msg = .ok () ↔ b := by
  cases b <;> simp [LeanGuard.Shared.require, Pure.pure, Except.pure, throw]

private theorem local_mask (m : Pfc.PauseMask) (i c : Nat) (action : Pfc.Control) :
    (Pfc.applyControl (({} : Pfc.PauseMask).insert i (m.getD i [])) i c action).getD i [] =
    (Pfc.applyControl m i c action).getD i [] := by
  cases action <;> simp [Pfc.applyControl]
  split <;> simp

/-- With the incoming frame and pre-state fixed, exactly one proposed
controller list passes, provided the priority and pre-state are valid. -/
theorem check_after_iff (o : Owner) (p : Port) (f : Frame) (line : Nat) (xs : List Nat) :
    PfcLog.checkRow { (step o p f).record.toRow line with afterControllers := xs } = .ok () ↔
      f.header.priority < 8 ∧ PfcLog.strictlyIncreasing (p.mask.getD f.header.priority []) ∧
      xs = (step o p f).record.after := by
  simp [PfcLog.checkRow, PfcLog.checkControl, PfcLog.requireSome, Record.toRow, step,
    Frame.event, eventPhase, Frame.maskAfter, bind_unit, require_ok, local_mask]
  constructor
  · rintro ⟨priority, ⟨ordered, _⟩, eq⟩
    exact ⟨of_decide_eq_true priority, ordered, eq.symm⟩
  · rintro ⟨priority, ordered, rfl⟩
    refine ⟨decide_eq_true priority, ⟨ordered, ?_⟩, rfl⟩
    exact (increasing_iff _).mpr (step_strict o p f _ ((increasing_iff _).mp ordered))

theorem check_row_iff (o : Owner) (p : Port) (f : Frame) (line : Nat) :
    PfcLog.checkRow ((step o p f).record.toRow line) = .ok () ↔
      f.header.priority < 8 ∧ PfcLog.strictlyIncreasing (p.mask.getD f.header.priority []) := by
  simpa [Record.toRow] using check_after_iff o p f line (step o p f).record.after

private theorem replay_iff (s : PfcLog.ReplayState) (r : PfcLog.Row) (h : r.kind = .control) :
    (∃ next, PfcLog.stepRow s r = .ok next) ↔
      (∀ k, s.lastKey = some k → k < r.key) ∧
      (∀ xs, s.queues[(r.nodeId, r.queueId, r.controlledLink, r.priority)]? = some xs →
        xs = r.beforeControllers) ∧ PfcLog.checkRow r = .ok () := by
  cases hk : s.lastKey <;>
    cases hq : s.queues[(r.nodeId, r.queueId, r.controlledLink, r.priority)]? <;>
    simp [PfcLog.stepRow, h, hk, hq, bind_unit, require_ok, Pure.pure, Except.pure]

/-- Replay additionally demands a later global key and continuity with
the previous controller list, whenever these entries are present. -/
theorem step_row_iff (s : PfcLog.ReplayState) (o : Owner) (p : Port) (f : Frame) (line : Nat) :
    (∃ next, PfcLog.stepRow s ((step o p f).record.toRow line) = .ok next) ↔
      (∀ k, s.lastKey = some k → k < f.event.key) ∧
      (∀ xs, s.queues[(f.node, 0, f.header.controlledLink, f.header.priority)]? = some xs →
        xs = p.mask.getD f.header.priority []) ∧
      f.header.priority < 8 ∧ PfcLog.strictlyIncreasing (p.mask.getD f.header.priority []) := by
  rw [replay_iff s _ rfl, check_row_iff]
  rfl

end PfcControl
