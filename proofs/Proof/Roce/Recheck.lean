import Proof.Roce.HostTimeout
import Proof.Roce.Frontier

/-! For genuine replies the implementation restarts before handling
the ECN echo. If the echo creates an earlier rate instant the parked
floor is tested again. Establish equivalence to a single restart using
the final controller, including the checked no-double-tick assertion. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce RustTime.dcqcn LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState restart_time_refines machineBound)

structure EchoUpdate (r : RoceGenerator) (d : DcqcnController) (fed : Bool) : Prop where
  fixed : d.config = r.controller.config
  rate : d.current_rate_bps = r.controller.current_rate_bps
  inactive : fed = false → d = r.controller
  monotone : controllerDue d ≤ controllerDue r.controller

def retest (j : FlowGeneratorState) (a : RoceGenerator) (t : Option U64)
    (d : DcqcnController) (fed : Bool) (now stop : U64) : Result RecheckReturn :=
  if fed && a.variable_window && a.window_parked then
    recheck_window_park_due j (controlled a d) now stop
  else ok (t, j, controlled a d)

def Retested (j : FlowGeneratorState) (a : RoceGenerator) (t : Option U64)
    (d : DcqcnController) (fed : Bool) (now stop : U64) (run : Result PacerReturn) : Prop :=
  (a.window_parked = true → t = none) ∧
  ∃ out, retest j a t d fed now stop = ok out ∧ run = ok (returned out)

theorem tick_retest (g : FlowGeneratorState) (r : RoceGenerator) (tick : U64)
    (d : DcqcnController) (fed : Bool) (now stop : U64)
    {t : Option U64} {j : FlowGeneratorState} {a : RoceGenerator}
    (run : atTick g r tick stop = (.Ok t, j, a)) :
    Retested j a t d fed now stop (ok (atTick g (controlled r d) tick stop)) := by
  unfold atTick at run ⊢
  split at run <;> rename_i h <;> simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at run <;>
    rcases run with ⟨rfl, rfl, rfl⟩ <;>
    simp [Retested, retest, h, returned, controlled]

theorem EchoUpdate.bound {r : RoceGenerator} {d : DcqcnController} {fed : Bool}
    (change : EchoUpdate r d fed) : machineBound (controlled r d) = machineBound r := by
  unfold machineBound
  rw [same_config _ _ change.fixed]
  simp only [controlled, change.rate]
  rfl

theorem EchoUpdate.open {r : RoceGenerator} {d : DcqcnController} {fed : Bool} {t : U64}
    (change : EchoUpdate r d fed) (openBefore : ¬heldAt r t = true) :
    ¬heldAt (controlled r d) t = true := by
  unfold heldAt at *
  rw [change.bound]
  have earlier := change.monotone
  cases var : r.variable_window <;> simp [dueBy, controlled, var] at openBefore ⊢
  · exact openBefore
  · intro h
    exact earlier.trans (openBefore h)

theorem floor_retest (g : FlowGeneratorState) (r : RoceGenerator)
    (d : DcqcnController) (fed : Bool) (now stop : U64)
    (active : canRestart r) (parked : r.window_parked = true)
    (early : now.val ≤ g.next_emission.departure_time_ns.val)
    (change : EchoUpdate r d fed)
    {t : Option U64} {j : FlowGeneratorState} {a : RoceGenerator}
    (run : restart_roce_pacer g r now stop true = ok (.Ok t, j, a)) :
    Retested j a t d fed now stop (restart_roce_pacer g (controlled r d) now stop true) := by
  rw [restart_at_floor g r now stop active parked early] at run
  split at run
  · rename_i blocked
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    rcases run with ⟨rfl, rfl, rfl⟩
    have bound : machineBound r = true := by
      simp only [heldAt, Bool.and_eq_true] at blocked
      exact blocked.1
    refine ⟨fun _ => rfl, ?_⟩
    unfold retest
    split
    · exact recheck_when_bound g (controlled r d) now stop active parked early
        (change.bound.trans bound)
    · rename_i skip
      have still : heldAt (controlled r d) g.next_emission.departure_time_ns = true := by
        by_cases yes : fed = true
        · have off : r.variable_window = false := by simp [parked, yes] at skip; exact skip
          rw [heldAt, change.bound]
          simp [bound, dueBy, controlled, off]
        · rw [change.inactive (Bool.eq_false_iff.mpr yes)]
          exact blocked
      exact ⟨_, rfl, by rw [restart_at_floor g (controlled r d) now stop active parked early,
        ite_eq_left still]; rfl⟩
  · rename_i openBefore
    rw [restart_at_floor g (controlled r d) now stop active parked early,
      ite_eq_right (change.open openBefore)]
    simp only [floorTick, returned, ok.injEq] at run ⊢
    split at run <;> rename_i h <;> simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at run <;>
      rcases run with ⟨rfl, rfl, rfl⟩ <;>
      simp [Retested, retest, h, returned, controlled]

theorem restart_retest (g : FlowGeneratorState) (r : RoceGenerator)
    (d : DcqcnController) (fed : Bool) (now stop : U64)
    (fits : r.window_parked = false → gridFits r now)
    (change : canRestart r → EchoUpdate r d fed)
    {t : Option U64} {j : FlowGeneratorState} {a : RoceGenerator}
    (run : restart_roce_pacer g r now stop true = ok (.Ok t, j, a)) :
    Retested j a t d fed now stop (restart_roce_pacer g (controlled r d) now stop true) := by
  by_cases active : canRestart r
  · by_cases hw : r.window_parked = true
    · by_cases early : now.val ≤ g.next_emission.departure_time_ns.val
      · exact floor_retest g r d fed now stop active hw early (change active) run
      · have late := Nat.lt_of_not_ge early
        rw [restart_after_floor g r now stop active hw late, ok.injEq] at run
        rw [restart_after_floor g (controlled r d) now stop active hw late]
        exact tick_retest g (reanchor r now) now d fed now stop run
    · have clear := Bool.eq_false_iff.mpr hw
      obtain ⟨interval, ht⟩ := fits clear active
      obtain ⟨o, he, hv⟩ := restart_time_refines r now interval
      change o.map UScalar.val = PfcControl.Grid.limit (gridTick r now) at hv
      rw [PfcControl.Grid.limit, show PfcControl.maxWord = maxU64 by rfl, ite_eq_left ht] at hv
      obtain ⟨tick, rfl, _⟩ := Option.map_eq_some_iff.mp hv
      rw [pacer_grid g r now stop true active (.inr clear) (some tick) he, ok.injEq] at run
      rw [pacer_grid g (controlled r d) now stop true active (.inr clear) (some tick) he]
      exact tick_retest g r tick d fed now stop run
  · rw [pacer_idle g r now stop true active] at run
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    rcases run with ⟨rfl, rfl, rfl⟩
    rw [pacer_idle g (controlled r d) now stop true active]
    exact ⟨fun _ => rfl, (none, g, controlled {r with window_parked := false} d),
      by simp [retest], rfl⟩

end RoceProof
