import Proof.Pfc.Host
import Proof.Pfc.Grid

namespace PfcControl.Host

open Aeneas Aeneas.Std Result RustTime.image
open LeanGuard.Days.Semantics

/-- A missing stage table and an empty entry both identify an ordinary
generator. Only an explicit dependency-gated stage can be dormant. -/
def activeAt (stages : Slice (Option CollectiveStage)) (i : Nat) : Bool :=
  (stages.val[i]?).join.all (·.activated)

/-- Express the committed membership test in terms of the actual pacer
flags and sender frontiers. The blocked status alone does not prove
membership. A dormant stage and a window park are both excluded. -/
theorem member_iff (active : Bool) (mask : Pfc.PauseMask) (c : Nat)
    (g : FlowGeneratorState) (r : RoceGenerator) :
    member active r.window_parked mask c (Grid.senderConfig r) (Grid.senderState g r) ↔
      active ∧ !Pfc.eligible mask c ∧ r.pacer_armed = false ∧ r.window_parked = false ∧
      Grid.status g.next_emission.status ≠ .stopped ∧
      r.next_psn.val < r.pacer.total_bytes.val ∧ r.snd_una.val < r.pacer.total_bytes.val := by
  have parked : (Grid.senderState g r).pacer = .parked ↔
      r.pacer_armed = false ∧ Grid.status g.next_emission.status ≠ .stopped := by
    simp only [Grid.senderState, Grid.pacerFor]
    cases r.pacer_armed <;> cases Grid.status g.next_emission.status <;> decide
  simp only [member, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, parked, decide_eq_true_eq]
  simp only [Grid.senderState, Grid.senderConfig]
  tauto

/-- Admission gives precisely the control-state premises for one
restart. Identity and the static word and byte bounds come from the
generator and controller validation checks. -/
theorem grid_input {g : FlowGeneratorState} {r : RoceGenerator} {q : Parked}
    {active : Bool} {mask : Pfc.PauseMask}
    (selected : member active r.window_parked mask q.priority
      (Grid.senderConfig r) (Grid.senderState g r))
    (flow : g.flow.val = q.flow) (token : r.pacing_timer_payload.val = q.token)
    (anchor : r.pacer.first_pacing_time_ns.val = q.anchor)
    (interval : r.pacer.pacing_interval_ns.val = q.interval)
    (positive : 0 < q.interval) (outstanding : r.snd_una.val ≤ g.bytes_emitted.val)
    (maximum : r.variable_window = true → 0 < r.controller.config.maximum_rate_bps.val) :
    Grid.Input g r q := by
  obtain ⟨_, _, unarmed, noWindow, live, pending, unfinished⟩ :=
    (member_iff active mask q.priority g r).mp selected
  exact ⟨flow, token, anchor, interval, positive, unarmed, noWindow,
    fun h => live (by rw [h]; rfl), pending, unfinished, outstanding, maximum⟩

abbrev PriorityRead (P : Type) := core.ops.function.Fn P RustTime.event.FlowId (Option U8)
abbrev PauseRead (B : Type) := core.ops.function.Fn B Usize Bool
abbrev Visit (V : Type) := core.ops.function.FnMut V (Usize × Usize) Unit

/-- Reads use the flow table and the controller set at the data class.
The visitor exposes one insertion by class and generator position.
The contents, count and order of the calls are conclusions of the scan. -/
structure InventoryView {P B V : Type} (read : PriorityRead P) (gate : PauseRead B)
    (visit : Visit V) (p : P) (b : B) (classes : RustTime.event.FlowId → Option U8)
    (mask : Pfc.PauseMask) (put : V → Nat × Nat → V) : Prop where
  lookup : ∀ id, read.call p id = ok (classes id)
  bound : ∀ id c, classes id = some c → c.val < 8
  paused : ∀ c : Usize, c.val < 8 → gate.call b c = ok (!Pfc.eligible mask c.val)
  insert : ∀ (v : V) (c i : Usize), c.val < 8 →
    visit.call_mut v (c, i) = ok ((), put v (c.val, i.val))

/-- A position used by the host's class index names a concrete queue
pair with an admitted priority. -/
def Selected (generators : Slice FlowGeneratorState) (stages : Slice (Option CollectiveStage))
    (classes : RustTime.event.FlowId → Option U8) (mask : Pfc.PauseMask) (c i : Nat) : Prop :=
  ∃ g r p, generators.val[i]? = some g ∧ g.kind = .Roce r ∧ classes g.flow = some p ∧
    p.val = c ∧ member (activeAt stages i) r.window_parked mask c
      (Grid.senderConfig r) (Grid.senderState g r)

end PfcControl.Host
