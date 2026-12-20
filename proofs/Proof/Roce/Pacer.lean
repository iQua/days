import Proof.Roce.Settle

namespace RoceProof

open PfcControl.Grid (senderConfig pacer restart_time_refines limit)

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.roce LeanGuard.Days.Roce

def canRestart (r : RoceGenerator) : Prop :=
  r.pacer_armed = false ∧ r.next_psn.val < r.pacer.total_bytes.val ∧
    r.snd_una.val < r.pacer.total_bytes.val

def gridTick (r : RoceGenerator) (now : U64) : Nat :=
  restartTime (senderConfig r) r.pacer.first_pacing_time_ns.val now.val

def gridFits (r : RoceGenerator) (now : U64) : Prop :=
  canRestart r →
    (r.pacer.first_pacing_time_ns.val ≤ now.val → 0 < r.pacer.pacing_interval_ns.val) ∧
    gridTick r now ≤ maxU64

abbrev PacerReturn :=
  core.result.Result (Option U64) scalar.ExecutionError × FlowGeneratorState × RoceGenerator

def timed (g : FlowGeneratorState) (tick : U64) : FlowGeneratorState :=
  {g with next_emission := {g.next_emission with departure_time_ns := tick}}

/-- A tick beyond the stop time is recorded, but not scheduled. -/
def atTick (g : FlowGeneratorState) (r : RoceGenerator) (tick stop : U64) : PacerReturn :=
  if tick.val ≤ stop.val then
    (.Ok (some tick), timed g tick, {r with pacer_armed := true, window_parked := false})
  else
    (.Ok none, updateStatus (timed g tick) .Stopped, {r with window_parked := false})

theorem pacer_idle (g : FlowGeneratorState) (r : RoceGenerator) (now stop : U64)
    (feedback : Bool) (h : ¬canRestart r) :
    scalar.restart_roce_pacer g r now stop feedback =
      ok (.Ok none, g, {r with window_parked := false}) := by
  unfold scalar.restart_roce_pacer
  simp [core.mem.replace]
  intro ha hn hu
  exact False.elim (h ⟨ha, hn, hu⟩)

theorem pacer_grid (g : FlowGeneratorState) (r : RoceGenerator) (now stop : U64)
    (feedback : Bool) (h : canRestart r) (hm : feedback = false ∨ r.window_parked = false)
    (t : Option U64) (ht : restart_time_ns r now = ok t) :
    scalar.restart_roce_pacer g r now stop feedback = ok (match t with
      | some tick => atTick g r tick stop
      | none => (.Err (.GeneratorTimeOverflow g.flow), g, {r with window_parked := false})) := by
  obtain ⟨armed, next, una⟩ := h
  unfold scalar.restart_roce_pacer
  simp [core.mem.replace]
  rw [ite_eq_right (Bool.eq_false_iff.mp armed), ite_eq_right (Nat.not_le_of_lt next),
    ite_eq_right (Nat.not_le_of_lt una)]
  have grid : restart_time_ns {r with window_parked := false} now = ok t := ht
  rcases hm with hm | hm <;> simp only [hm, Bool.false_eq_true, ite_false, ite_self, grid]
  all_goals
    cases t <;> simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      atTick, timed, updateStatus]
    split <;> rfl

theorem pacer_grid_overflow (g : FlowGeneratorState) (r : RoceGenerator) (now stop : U64)
    (feedback : Bool) (h : canRestart r) (hm : feedback = false ∨ r.window_parked = false)
    (hi : r.pacer.first_pacing_time_ns.val ≤ now.val → 0 < r.pacer.pacing_interval_ns.val)
    (ho : maxU64 < gridTick r now) :
    scalar.restart_roce_pacer g r now stop feedback =
      ok (.Err (.GeneratorTimeOverflow g.flow), g, {r with window_parked := false}) := by
  obtain ⟨t, he, hv⟩ := restart_time_refines r now hi
  change t.map UScalar.val = limit (gridTick r now) at hv
  simp [limit, show PfcControl.maxWord = maxU64 by rfl, Nat.not_le_of_lt ho] at hv
  subst t
  exact pacer_grid g r now stop feedback h hm none he

end RoceProof
