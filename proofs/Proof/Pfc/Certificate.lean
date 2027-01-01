import Proof.Pfc.Controllers
import LeanGuard.Days.MechanismEventLog

namespace PfcControl

open DaysExecutor LeanGuard.Days.MechanismEventLog LeanGuard.Days.Semantics

/-- Typed projection to the control variant of `PfcLog.Row`. See Days
`docs/content/docs/reference/transitions.mdx`, “pfc.csv”,
and `network/pfc.mdx`, “Host links”. The queue is the egress slot at this node. -/
def Record.toRow (r : Record) (line : Nat) (queue : Nat := 0) : PfcLog.Row :=
  { key := r.frame.event.key, nodeId := r.frame.node, queueId := queue, kind := .control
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
theorem check_after_iff (p : Port) (f : Frame) (line : Nat) (xs : List Nat) (queue : Nat := 0) :
    PfcLog.checkRow { (step p f).record.toRow line queue with afterControllers := xs } = .ok () ↔
      f.header.priority < 8 ∧ PfcLog.strictlyIncreasing (p.mask.getD f.header.priority []) ∧
      xs = (step p f).record.after := by
  simp [PfcLog.checkRow, PfcLog.checkControl, PfcLog.requireSome, Record.toRow, step,
    Frame.event, eventPhase, Frame.maskAfter, bind_unit, require_ok, local_mask]
  intro priority
  constructor
  · rintro ⟨⟨ordered, _⟩, eq⟩
    exact ⟨ordered, eq.symm⟩
  · rintro ⟨ordered, rfl⟩
    exact ⟨⟨ordered,
      (increasing_iff _).mpr (step_strict p f _ ((increasing_iff _).mp ordered))⟩, rfl⟩

theorem check_row_iff (p : Port) (f : Frame) (line : Nat) (queue : Nat := 0) :
    PfcLog.checkRow ((step p f).record.toRow line queue) = .ok () ↔
      f.header.priority < 8 ∧ PfcLog.strictlyIncreasing (p.mask.getD f.header.priority []) := by
  simpa [Record.toRow] using check_after_iff p f line (step p f).record.after queue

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
theorem step_row_iff (s : PfcLog.ReplayState) (p : Port) (f : Frame) (line : Nat) (queue : Nat := 0) :
    (∃ next, PfcLog.stepRow s ((step p f).record.toRow line queue) = .ok next) ↔
      (∀ k, s.lastKey = some k → k < f.event.key) ∧
      (∀ xs, s.queues[(f.node, queue, f.header.controlledLink, f.header.priority)]? = some xs →
        xs = p.mask.getD f.header.priority []) ∧
      f.header.priority < 8 ∧ PfcLog.strictlyIncreasing (p.mask.getD f.header.priority []) := by
  rw [replay_iff s _ rfl, check_row_iff p f line queue]
  rfl

/-- Requests from the other known ports just before this row. A trace
    may start part-way through a pause. Its first row at a port has no
    previous contribution to subtract. -/
def otherRequests (s : PfcLog.ReplayState) (r : PfcLog.Row) : Nat :=
  let holder := (r.nodeId, r.controlledLink, r.priority)
  let id := (r.nodeId, r.queueId, r.controlledLink, r.priority)
  let active := r.beforeAsserted == some true && s.monitors.contains id
  if active then s.asking.getD holder 0 - 1 else s.asking.getD holder 0

private theorem asking_count (s : PfcLog.ReplayState) (holder : Nat × Nat × Nat)
    (others : Nat) (bit : Bool) :
    let n := if bit then others + 1 else others
    (if n == s.asking.getD holder 0 then s.asking else s.asking.insert holder n).getD holder 0 =
      others + bit.toNat := by
  intro n
  have eq : n = others + bit.toNat := by cases bit <;> rfl
  split
  · rename_i same
    exact (beq_iff_eq.mp same).symm.trans eq
  · rw [Std.HashMap.getD_insert_self]; exact eq

private theorem pending_count (s : PfcLog.ReplayState) (r : PfcLog.Row)
    (others : Nat) (bit : Bool) :
    let pending := match r.controlAction with
      | some a =>
        let key := (r.nodeId, r.controlledLink, r.priority, a == Pfc.Control.pause)
        if others == 0 then s.pending.insert key (s.pending.getD key 0 + 1) else s.pending
      | none => s.pending
    let k := (r.nodeId, r.controlledLink, r.priority, bit)
    pending.getD k 0 = s.pending.getD k 0 +
      (decide (others = 0) && (r.controlAction == some (if bit then .pause else .resume))).toNat := by
  cases action : r.controlAction with
  | none => simp
  | some a =>
    by_cases one : others = 0
    · cases a <;> cases bit <;> simp [one, Std.HashMap.getD_insert, show
        (Pfc.Control.resume == .pause) = false by rfl, show (Pfc.Control.pause == .resume) = false by rfl]
    · simp [one]

/-- Replay counts the new bit of this port once and charges a delivery
    for a crossing precisely when no other recorded port is asking.
    In particular a silent crossing still updates the monitor. -/
theorem threshold_step {s next : PfcLog.ReplayState} {r : PfcLog.Row}
    (kind : r.kind = .threshold) (run : PfcLog.stepRow s r = .ok next) :
    let others := otherRequests s r
    let holder := (r.nodeId, r.controlledLink, r.priority)
    let id := (r.nodeId, r.queueId, r.controlledLink, r.priority)
    next.monitors[id]? = some ⟨r.xonBytes, r.xoffBytes, r.bufferCapacityBytes,
      r.afterOccupancyBytes, r.afterAsserted⟩ ∧
    next.asking.getD holder 0 = others + (r.afterAsserted == some true).toNat ∧
    ∀ bit : Bool, let k := (r.nodeId, r.controlledLink, r.priority, bit)
      next.pending.getD k 0 = s.pending.getD k 0 +
        (decide (others = 0) && (r.controlAction == some (if bit then .pause else .resume))).toNat := by
  cases hk : s.lastKey <;>
    cases prior : s.monitors[(r.nodeId, r.queueId, r.controlledLink, r.priority)]? <;>
    simp only [PfcLog.stepRow, kind, hk, Std.HashMap.get?_eq_getElem?, prior, bind_unit,
      Pure.pure, Except.pure, Except.ok.injEq] at run <;>
    (repeat' rcases run with ⟨_, run⟩)
  all_goals
    exact ⟨by simp, asking_count s (r.nodeId, r.controlledLink, r.priority) (otherRequests s r) (r.afterAsserted == some true),
      pending_count s r (otherRequests s r)⟩

end PfcControl
