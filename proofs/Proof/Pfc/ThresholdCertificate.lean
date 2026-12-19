import Proof.Pfc.ThresholdMonitor
import LeanGuard.Days.MechanismEventLog

namespace PfcControl.Threshold

open Aeneas.Std RustTime.image RustTime.scalar RustTime.mechanism_trace
open LeanGuard.Days.Semantics LeanGuard.Days.MechanismEventLog
open LeanGuard.Days.LinkReplay (Monitor)

/-- Typed threshold fields from the actual trace. The label is a parsed
occupancy action. The CSV writer and parser are outside this projection. -/
def toRow (r : PfcThresholdTransitionRecord) (label : PfcLog.OccupancyAction) (line : Nat) :
    PfcLog.Row :=
  { key := EventProof.key r.key, nodeId := r.node.val, queueId := r.queue_id.val, kind := .threshold
    controlledLink := r.controlled_link.val, controller := none, priority := r.priority.val
    xonBytes := some r.xon_bytes.val, xoffBytes := some r.xoff_bytes.val
    bufferCapacityBytes := some r.buffer_capacity_bytes.val
    amountBytes := some r.amount_bytes.val, occupancyAction := some label
    beforeOccupancyBytes := some r.before_occupancy_bytes.val
    beforeAsserted := some r.before_asserted
    afterOccupancyBytes := some r.after_occupancy_bytes.val, afterAsserted := some r.after_asserted
    controlAction := r.emitted.map signal
    beforeControllers := [], afterControllers := [], srcLine := line }

def classify (a : PfcLog.OccupancyAction) : Movement :=
  if a = .drain then .drain else .enqueue

/-- Each produced row has a unique matching typed action and passes
LeanGuard's existing local checker with that action. -/
def Checked (actual : Signals) : Prop :=
  ∀ r ∈ actual.2, ∀ line, ∃! label, classify label = movement r.action ∧
    PfcLog.checkRow (toRow r label line) = .ok ()

private theorem label_exists (a : Movement) : ∃ label, classify label = a := by
  cases a
  · exact ⟨by constructor!, rfl⟩
  · exact ⟨.drain, rfl⟩

private theorem labels : Function.Injective classify := by
  intro a b
  cases a <;> cases b <;> decide

private theorem checked_change {s : Trigger} {m : Monitor} {a : Movement}
    {d : Nat} {actual : Signals}
    (valid : Valid m) (on : m.xoff ≠ 0) (priority : s.priority < 8)
    (positive : 0 < s.bytes) (room : d ≤ m.capacity)
    (operation : match a with
      | .enqueue => s.key.phase = 0 ∧ d = m.occupancy + s.bytes
      | .drain => s.key.phase = 2 ∧ s.bytes ≤ m.occupancy ∧ d = m.occupancy - s.bytes)
    (rows : Option.Rel RecordView actual.2 (change s m a d).record) :
    Checked actual := by
  intro r hr line
  rw [show actual.2 = some r from hr] at rows
  change Option.Rel RecordView (some r) (some _) at rows
  cases rows with
  | some view =>
    obtain ⟨label, eq⟩ := label_exists (movement r.action)
    refine ⟨label, ⟨eq, ?_⟩, fun b hb => labels (hb.1.trans eq.symm)⟩
    have same : classify label = a := eq.trans view.action
    subst a
    obtain ⟨gap, cap, before, gate⟩ := valid.resolve_left on
    have paused : r.after_asserted =
        (Pfc.occupancyTransition ⟨m.xon, m.xoff, m.asserted⟩ d).1.asserted := view.paused
    have emitted : r.emitted.map signal =
        (Pfc.occupancyTransition ⟨m.xon, m.xoff, m.asserted⟩ d).2 := view.emitted
    cases label <;> simp [classify] at operation
    · obtain ⟨phase, rfl⟩ := operation
      simp [toRow, PfcLog.checkRow, PfcLog.checkThreshold, PfcLog.requireSome,
        LeanGuard.Shared.require, view.key, view.priority, view.xon, view.xoff, view.capacity,
        view.amount, view.before, view.asserted, view.after, paused, emitted,
        priority, gap, cap, positive, before, gate, room, phase]
      rfl
    · obtain ⟨phase, enough, rfl⟩ := operation
      simp only [Nat.sub_le_iff_le_add] at room
      simp [toRow, PfcLog.checkRow, PfcLog.checkThreshold, PfcLog.requireSome,
        LeanGuard.Shared.require, view.key, view.priority, view.xon, view.xoff, view.capacity,
        view.amount, view.before, view.asserted, view.after, paused, emitted,
        priority, gap, cap, positive, before, gate, room, phase, enough]
      rfl

private theorem silent {actual : Signals} (rows : Option.Rel RecordView actual.2 none) :
    Checked actual := by
  intro r hr
  rw [show actual.2 = some r from hr] at rows
  cases rows

variable {i j : Option PfcIngressState} {t : pfc.threshold.Trigger} {s : Trigger}
  {actual : Signals}

/-- The threshold row returned by arrival passes the existing checker
for a positive-sized packet in the remote arrival phase. -/
theorem arrival_checked {ε : Type} {result : Arrival} (inp : Input i t s)
    (policy : Except ε Aqm.Action) (positive : 0 < s.bytes) (phase : s.key.phase = 0)
    (spec : arrive s (selected i t.priority inp.bound) policy = .ok result)
    (out : Output i j t.priority inp.bound actual result.update) : Checked actual := by
  have valid := inp.valid
  have priority : s.priority < 8 := inp.priority ▸ inp.bound
  generalize selected i t.priority inp.bound = state at valid spec
  unfold arrive at spec
  split at spec
  · cases spec
    exact silent out.row
  rename_i fits
  cases policy with
  | error e => cases spec
  | ok choice =>
    cases spec
    have rows := out.row
    cases state with
    | none => exact silent rows
    | some m =>
      by_cases idle : m.xoff = 0 ∨ choice = .drop
      · simp only [idle, ↓reduceIte] at rows
        exact silent rows
      have on : m.xoff ≠ 0 := fun h => idle (.inl h)
      have room : m.occupancy + s.bytes ≤ m.capacity := by
        simpa [overflow, on] using fits
      simp only [idle, ↓reduceIte] at rows
      exact checked_change (valid _ rfl) on priority positive room
        (a := .enqueue) ⟨phase, rfl⟩ rows

/-- The service-start row uses the selected packet's byte count in the
ready phase. Underflow has no successful row. -/
theorem drain_checked {u : Update} (inp : Input i t s)
    (positive : 0 < s.bytes) (phase : s.key.phase = 2)
    (spec : drain s (selected i t.priority inp.bound) = some u)
    (out : Output i j t.priority inp.bound actual u) : Checked actual := by
  have valid := inp.valid
  have priority : s.priority < 8 := inp.priority ▸ inp.bound
  generalize selected i t.priority inp.bound = state at valid spec
  cases state with
  | none =>
    cases spec
    exact silent out.row
  | some m =>
    have ok := valid m rfl
    rw [drain] at spec
    split at spec
    · cases spec
      exact silent out.row
    rename_i on
    split at spec
    · rename_i enough
      cases spec
      have room : m.occupancy - s.bytes ≤ m.capacity :=
        Nat.le_trans (Nat.sub_le _ _) (ok.resolve_left on).2.2.1
      exact checked_change ok on priority positive room (a := .drain) ⟨phase, enough, rfl⟩ out.row
    · cases spec

end PfcControl.Threshold
