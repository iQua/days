import Proof.QueuePfc.ControlTrace

namespace QueuePfcProof

open Aeneas Aeneas.Std RustQueuePfc.image
open LeanGuard.Days.LinkReplay LeanGuard.Days.MechanismEventLog.EcmpLog
open LeanGuard.Shared.Witness (Packet Event)
open private LeanGuard.Days.LinkReplay.applyFrame LeanGuard.Days.LinkReplay.park
  LeanGuard.Days.LinkReplay.Pacer from LeanGuard.Days.LinkReplay

structure SameFrame (e : RustQueuePfc.event.Event) (header : PfcHeader)
    (event : Event) (p : Packet) : Prop where
  target : event.target = e.target.val
  origin : event.key.origin = e.key.origin_node.val
  priority : p.priority = some header.priority.val
  controlled : p.controlledLink = some header.controlled_link.val
  direction : p.pause = some header.pause

def allowed (q : Queue) (e : RustQueuePfc.event.Event) (header : PfcHeader)
    (xs : List U64) : Bool :=
  header.controlled_link.val == q.link && xs.contains e.key.origin_node != header.pause

private theorem empty_on_release (xs : List U64) (owner : U64) (add : Bool)
    (different : xs.contains owner ≠ add) :
    (update xs owner add).isEmpty = resumed xs owner add := by
  cases add with
  | false =>
    have hit : xs.contains owner = true := by cases h : xs.contains owner <;> simp_all
    simp only [resumed, hit, Bool.not_false, Bool.true_and]
  | true =>
    have absent : owner ∉ xs := by simpa using different
    have nonempty : xs.orderedInsert (fun a b => a.val ≤ b.val) owner ≠ [] := by
      intro eq
      have len := List.orderedInsert_length (fun a b : U64 => a.val ≤ b.val) xs owner
      rw [eq] at len
      simp at len
    simp [resumed, update, absent, nonempty]

/-- Replay requires a real controller edge and the correct controlled
    link. This is stricter than the standalone control row checker. On
    success it drops parked entries exactly on the last effective resume. -/
theorem apply_frame_refines (ps : Pauses) (q : Queue) (event : Event) (p : Packet)
    (line : Nat) (e : RustQueuePfc.event.Event) (header : PfcHeader)
    (same : SameFrame e header event p) (xs : List U64) (sorted : ordered xs) (held : Pause)
    (found : lookup ps (e.target.val, header.priority.val) "PFC pause state" = .ok held)
    (controllers : held.controllers = names xs) :
    LeanGuard.Days.LinkReplay.applyFrame ps q event p line =
      (do
        LeanGuard.Shared.require line (allowed q e header xs) "invalid PFC controller transition"
        let next := names (update xs e.key.origin_node header.pause)
        let parked := if resumed xs e.key.origin_node header.pause then [] else held.parked
        return ps.insert (e.target.val, header.priority.val) ⟨next, parked⟩) := by
  have isPause : (some header.pause == some true) = header.pause := by
    cases header.pause <;> rfl
  have ctrl : (some header.controlled_link.val == some q.link) =
      (header.controlled_link.val == q.link) := by rfl
  simp only [LeanGuard.Days.LinkReplay.applyFrame, same.priority, same.target, same.origin,
    same.direction, same.controlled, Bind.bind, Except.bind, found, isPause, ctrl, controllers,
    names_contains, allowed]
  by_cases different : xs.contains e.key.origin_node ≠ header.pause
  · have next : (if header.pause then (e.key.origin_node.val :: names xs).mergeSort
        else (names xs).erase e.key.origin_node.val) =
        names (update xs e.key.origin_node header.pause) := by
      rw [update_names xs _ _ sorted, names_contains]
      cases h : header.pause with
      | false => rfl
      | true =>
        rw [h] at different
        simp only [ite_true, ite_eq_right different]
    rw [next, ← empty_on_release xs _ _ different]
    simp only [names, List.isEmpty_map]
  · rw [not_ne_iff.mp different]
    simp [LeanGuard.Shared.require, throw]
    rfl

theorem frame_accepted_iff (ps : Pauses) (q : Queue) (event : Event) (p : Packet)
    (line : Nat) (e : RustQueuePfc.event.Event) (header : PfcHeader)
    (same : SameFrame e header event p) (xs : List U64) (sorted : ordered xs) (held : Pause)
    (found : lookup ps (e.target.val, header.priority.val) "PFC pause state" = .ok held)
    (controllers : held.controllers = names xs) :
    (∃ out, LeanGuard.Days.LinkReplay.applyFrame ps q event p line = .ok out) ↔
      header.controlled_link.val = q.link ∧ xs.contains e.key.origin_node ≠ header.pause := by
  rw [apply_frame_refines ps q event p line e header same xs sorted held found controllers]
  simp [require_then, allowed, bne_iff_ne, Pure.pure, Except.pure]

theorem restart_refines (event : Event) (p : Packet) (e : RustQueuePfc.event.Event)
    (header : PfcHeader) (same : SameFrame e header event p) (xs : List U64)
    (held : Pause) (controllers : held.controllers = names xs) :
    resumed xs e.key.origin_node header.pause =
      (p.pause == some false && held.controllers == [event.key.origin]) := by
  have single : names xs = [e.key.origin_node.val] ↔ xs = [e.key.origin_node] := by
    change names xs = names [e.key.origin_node] ↔ _
    exact names_injective.eq_iff
  apply Bool.eq_iff_iff.mpr
  simp [resumed_iff, same.direction, same.origin, controllers, single]

/-- All controls except the last release preserve the parked flows and
    allow no pacing timers. Other child events remain unconstrained. -/
theorem park_refines (ps : Pauses) (net : Network)
    (pacers : Std.HashMap (Nat × Nat) (LeanGuard.Days.LinkReplay.Pacer × Nat))
    (step stop line : Nat) (event : Event) (p : Packet) (child : List Event) (sent : List Nat)
    (e : RustQueuePfc.event.Event) (header : PfcHeader) (same : SameFrame e header event p)
    (tag : p.kind = "pfc") (xs : List U64)
    (controllers : (ps.getD (e.target.val, header.priority.val) {}).controllers = names xs)
    (held : resumed xs e.key.origin_node header.pause = false) :
    LeanGuard.Days.LinkReplay.park ps net pacers step stop line event p child sent =
      (do
        LeanGuard.Shared.require line (child.filter (·.kind == "pacing_timer")).isEmpty
          "PFC restart grid mismatch"
        return ps) := by
  have inactive := (restart_refines event p e header same xs _ controllers).symm.trans held
  simp only [LeanGuard.Days.LinkReplay.park, tag, BEq.rfl, ite_true, same.target, same.priority,
    Option.getD_some, inactive, Bool.false_eq_true, ite_false]
  cases child.filter (·.kind == "pacing_timer") <;> rfl

end QueuePfcProof
