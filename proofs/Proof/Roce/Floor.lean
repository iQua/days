import Proof.Roce.Resume
import Proof.Dcqcn.Wrapper

namespace RoceProof

open PfcControl.Grid (senderConfig pacer senderState machineBound window_bound_all)

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.roce LeanGuard.Days.Roce

abbrev controllerDue := DcqcnProof.due

theorem due_refines (c : dcqcn.DcqcnController) :
    ∃ t, c.due_ns = ok t ∧ t.val = controllerDue c := DcqcnProof.due_ns_refines c

def dueBy (r : RoceGenerator) (floor : U64) : Bool :=
  r.variable_window && controllerDue r.controller ≤ floor.val

def heldAt (r : RoceGenerator) (floor : U64) : Bool :=
  machineBound r && !dueBy r floor

theorem closing_all (r : RoceGenerator) (floor : U64) :
    scalar.closing_send_should_park r floor =
      ok (heldAt r floor && !(r.rto_ns.val != 0 && r.rto_deadline_ns.val == floor.val)) := by
  obtain ⟨t, he, hv⟩ := due_refines r.controller
  simp [scalar.closing_send_should_park, window_bound_all, he, hv, heldAt, dueBy, branch]
  split_ifs <;> simp_all <;> rw [Bool.eq_iff_iff] <;> simp [and_assoc]

/-- The close-park conjuncts from onTick after the send. At that point
    there is outstanding data, so an enabled RTO is visible in the view. -/
theorem closing_refines (g : FlowGeneratorState) (r : RoceGenerator) (floor : U64)
    (h : boundDomain r) (ho : r.snd_una.val < g.bytes_emitted.val) :
    scalar.closing_send_should_park r floor =
      ok (windowBound (senderConfig r) r.controller.current_rate_bps.val (senderState g r) &&
        !((senderConfig r).variableWindow && controllerDue r.controller ≤ floor.val) &&
        (senderState g r).rtoDeadlineNs != some floor.val) := by
  simp only [closing_all, heldAt, dueBy, (bound_agrees_iff g r).mpr h]
  by_cases hz : r.rto_ns.val = 0 <;> simp [senderState, senderConfig, ho, hz]
  rw [Bool.eq_iff_iff]
  simp [hz]

abbrev RecheckReturn := Option U64 × FlowGeneratorState × RoceGenerator

def floorTick (g : FlowGeneratorState) (r : RoceGenerator) (stop : U64) : RecheckReturn :=
  if g.next_emission.departure_time_ns.val ≤ stop.val then
    (some g.next_emission.departure_time_ns, g, {r with pacer_armed := true, window_parked := false})
  else
    (none, updateStatus g .Stopped, {r with window_parked := false})

def returned (out : RecheckReturn) : PacerReturn :=
  (.Ok out.1, out.2)

theorem recheck_all (g : FlowGeneratorState) (r : RoceGenerator) (now stop : U64) :
    scalar.recheck_window_park_due g r now stop =
      ok (if now.val ≤ g.next_emission.departure_time_ns.val &&
          dueBy r g.next_emission.departure_time_ns then floorTick g r stop else (none, g, r)) := by
  obtain ⟨t, he, hv⟩ := due_refines r.controller
  simp [scalar.recheck_window_park_due, he, hv, dueBy, branch, floorTick, updateStatus]
  split_ifs <;> first | rfl | omega | simp_all

theorem restart_at_floor (g : FlowGeneratorState) (r : RoceGenerator) (now stop : U64)
    (h : canRestart r) (hw : r.window_parked = true)
    (ht : now.val ≤ g.next_emission.departure_time_ns.val) :
    scalar.restart_roce_pacer g r now stop true =
      ok (if heldAt r g.next_emission.departure_time_ns then (.Ok none, g, r)
        else returned (floorTick g r stop)) := by
  obtain ⟨t, he, hv⟩ := due_refines r.controller
  obtain ⟨armed, next, una⟩ := h
  unfold scalar.restart_roce_pacer
  simp [core.mem.replace]
  rw [ite_eq_right (Bool.eq_false_iff.mp armed), ite_eq_right (Nat.not_le_of_lt next),
    ite_eq_right (Nat.not_le_of_lt una), ite_eq_left hw, ite_eq_left ht]
  have win : window_bound {r with window_parked := false} = ok (machineBound r) :=
    window_bound_all _
  have restore : {r with window_parked := true} = r := by rw [← hw]
  simp [win, he, hv, heldAt, dueBy, branch, restore, returned, floorTick, updateStatus]
  split_ifs <;> first | rfl | omega | simp_all
  all_goals omega

def reanchor (r : RoceGenerator) (now : U64) : RoceGenerator :=
  {r with pacer := {r.pacer with first_pacing_time_ns := now}}

theorem restart_after_floor (g : FlowGeneratorState) (r : RoceGenerator) (now stop : U64)
    (h : canRestart r) (hw : r.window_parked = true)
    (ht : g.next_emission.departure_time_ns.val < now.val) :
    scalar.restart_roce_pacer g r now stop true = ok (atTick g (reanchor r now) now stop) := by
  obtain ⟨armed, next, una⟩ := h
  unfold scalar.restart_roce_pacer
  simp [core.mem.replace]
  rw [ite_eq_right (Bool.eq_false_iff.mp armed), ite_eq_right (Nat.not_le_of_lt next),
    ite_eq_right (Nat.not_le_of_lt una), ite_eq_left hw, ite_eq_right (Nat.not_le_of_lt ht)]
  simp only [hw, ite_true, branch, atTick, reanchor, timed, updateStatus]

end RoceProof
