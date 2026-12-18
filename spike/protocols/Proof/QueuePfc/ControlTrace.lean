import Proof.QueuePfc.Control
import Proof.QueuePfc.Ingress

namespace QueuePfcProof

open Aeneas Aeneas.Std RustQueuePfc.mechanism_trace RustQueuePfc.image
open LeanGuard.Days.MechanismEventLog LeanGuard.Days.Semantics.Pfc

/-- Field projection of the extracted switch or host control record. -/
def controlRow (r : PfcControlTransitionRecord) (line : Nat) : PfcLog.Row :=
  ⟨key r.key, r.node.val, r.queue_id.val, .control, r.controlled_link.val,
    some r.controller.val, r.priority.val, none, none, none, none, none, none, none, none, none,
    some (action r.action), names r.before_controllers.val, names r.after_controllers.val, line⟩

theorem pause_command (c : PfcControlAction) : command (pause c) = c := by
  cases c <;> rfl

private theorem mask_equal (xs ys : List U64) (i : U8) (owner : U64) (c : PfcControlAction)
    (sorted : ordered xs) :
    let mask := ({} : PauseMask).insert i.val (names xs)
    (applyControl mask i.val owner.val (action c)).getD i.val [] = names ys ↔
      ys = update xs owner (pause c) := by
  intro mask
  have changed := (controllers_refine mask i.val xs owner (pause c) sorted
    (by simp [mask])).1
  rw [pause_command] at changed
  rw [changed, names_injective.eq_iff, eq_comm]

/-- Exact acceptance criteria, including the identity of the controller
    in the event key and the canonical order of both controller lists. -/
theorem check_control_iff (r : PfcControlTransitionRecord) (line : Nat) :
    PfcLog.checkRow (controlRow r line) = .ok () ↔
      r.priority.val < 8 ∧ r.key.phase.val = 0 ∧ r.controller = r.key.origin_node ∧
      ordered r.before_controllers.val ∧
      r.after_controllers.val = update r.before_controllers.val r.controller (pause r.action) := by
  simp [PfcLog.checkRow, PfcLog.checkControl, PfcLog.requireSome, controlRow, key,
    require_then, require_ok, increasing_iff, UScalar.eq_equiv]
  constructor
  · rintro ⟨i, phase, origin, sorted, _, equal⟩
    exact ⟨of_decide_eq_true i, of_decide_eq_true phase, of_decide_eq_true origin, sorted,
      (mask_equal _ _ _ _ _ sorted).mp (of_decide_eq_true equal)⟩
  · rintro ⟨i, phase, origin, sorted, equal⟩
    refine ⟨decide_eq_true i, decide_eq_true phase, decide_eq_true origin, sorted, ?_,
      decide_eq_true ((mask_equal _ _ _ _ _ sorted).mpr equal)⟩
    rw [equal]
    exact update_ordered _ _ _ sorted

/-- In both inline handlers the controller is the event origin. For the
    host record the queue ID is zero. The length bounds are exactly those
    required to hold the two Rust vectors. -/
def controlRecord (e : RustQueuePfc.event.Event) (queue : U64) (header : PfcHeader)
    (xs : List U64) (before : xs.length ≤ Usize.max)
    (after : (update xs e.key.origin_node header.pause).length ≤ Usize.max) :
    PfcControlTransitionRecord :=
  ⟨e.key, e.target, queue, header.controlled_link, e.key.origin_node, header.priority,
    command header.pause, alloc.vec.Vec.from xs before, alloc.vec.Vec.from _ after⟩

theorem control_trace_iff (e : RustQueuePfc.event.Event) (queue : U64) (header : PfcHeader)
    (xs : List U64) (before : xs.length ≤ Usize.max)
    (after : (update xs e.key.origin_node header.pause).length ≤ Usize.max) (line : Nat) :
    PfcLog.checkRow (controlRow (controlRecord e queue header xs before after) line) = .ok () ↔
      header.priority.val < 8 ∧ e.key.phase.val = 0 ∧ ordered xs := by
  have inverse : pause (command header.pause) = header.pause := by cases header.pause <;> rfl
  simp [check_control_iff, controlRecord, alloc.vec.Vec.from_val, inverse]

end QueuePfcProof
