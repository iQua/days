import Proof.Dispatch.OnSpec.AdaptiveFork
import Proof.Dispatch.OnSpec.SprayWrongSteps

/-! # A rank follows the history of just its packet

The first choice is zero, also for a newly numbered reply. Between two
comparisons the ordinal of the hop strictly increases while the ordered
endpoints remain the same. A saved rank needs its own cut fact only
when the induction reaches that rank in the initial table. -/

namespace DispatchProof.OnSpec.Adaptive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly AdaptiveArm
open AdaptiveProof (Ends Pending)

variable {H M A Y : Type} {r : Setting H M A Y} {plan : spray.SprayImage}
    {frames : List (Frame Rows)} {i : Nat} {v : Visit H M Rust} {x : Rust}
    {p : event.PayloadId} {value : U32} {swift : Bool}

def AtCut (r : Setting H M A Y) (plan : spray.SprayImage) (p : event.PayloadId) : Prop :=
  ∀ rank, ⟨p, rank⟩ ∈ plan.packet_choices.val → ∀ ends, EndsFor r plan p ends →
    ∀ slot k, Remaining r p.val k → BranchAt plan.fabric ends slot rank k →
      Pending plan.fabric ends slot rank k

theorem AtCut.fresh (new : ∀ row ∈ plan.packet_choices.val, row.payload ≠ p) : AtCut r plan p :=
  fun _ mem => absurd rfl (new _ mem)

structure Trail (r : Setting H M A Y) (plan : spray.SprayImage) (swift : Bool) (frames : List (Frame Rows)) : Prop where
  network : Network r plan
  ordered : Ordered r
  logged : Logged r plan frames
  calls : ∀ i v, r.log[i]? = some v →
    ∃ x n h f, frames[i]? = some f ∧ StartsAt r.d r.x₀ r.log i x ∧ SprayCall swift r.d r.net plan x v n h f
  origin : ∀ i v x, r.log[i]? = some v → StartsAt r.d r.x₀ r.log i x →
    ∀ p value, choiceNow x p = some value → ChoiceOf r.d r.net plan r.x₀ r.log i p value

theorem drew_zero {now : U64} (net : Network r plan) (drawn : DrawnBy r.net plan now p value) :
    value = 0#u32 := by
  cases drawn with
  | @drawn z w packet f g _ table draw _ =>
    obtain ⟨base, mem, aims⟩ := table.listed net.checked.present draw.was
    have plain := (plain_aimed aims).mpr (AdaptiveArm.plain net.checked mem)
    have step := draw.spec
    simp only [nextChoice, plain, net.checked.policy, Option.some.injEq, Prod.mk.injEq] at step
    exact UScalar.eq_of_val_eq step.1.symm

variable (tr : Trail r plan swift frames)
include tr

theorem Trail.image (at' : r.log[i]? = some v) (start : StartsAt r.d r.x₀ r.log i x) :
    x.image = r.net := by
  obtain ⟨z, _, _, _, _, there, call⟩ := tr.calls i v at'
  rw [same_start tr.network.machine.takes start there]
  exact call.table.net

/-- No image-wide assumption is used for packets born during this run. -/
theorem Trail.pending (origin : ChoiceOf r.d r.net plan r.x₀ r.log i p value) :
    AtCut r plan p → ∀ v, r.log[i]? = some v → v.parent.kind = .RemoteArrival →
      p = v.parent.payload → ∀ ends slot, EndsFor r plan p ends →
      BranchAt plan.fabric ends slot value (hop r v) →
        Pending plan.fabric ends slot value (hop r v) := by
  induction origin with
  | image mem =>
    rintro cut v at' remote rfl ends slot endpoints branch
    exact cut _ mem ends endpoints slot _ (tr.ordered _ _ at' remote).1 branch
  | drawn _ _ draw =>
    intro _ _ _ _ _ _ _ _ atHop
    cases drew_zero tr.network draw
    exact atHop.fresh
  | labelled _ at' start _ source =>
    obtain ⟨f, mem, label⟩ := source.needs_plb (tr.image at' start) tr.network.checked.present
    exact (label (AdaptiveArm.plain tr.network.checked mem)).elim
  | copied _ at' start _ _ off _ _ =>
    rw [tr.image at' start, tr.network.on] at off
    cases off
  | restart =>
    intro _ _ _ _ _ _ _ _ atHop
    exact atHop.fresh
  | @refined i j u z w node p value old earlier row start target _ id change _ ih =>
    intro cut v at' remote hit ends slot endpoints branch
    subst p
    obtain ⟨prev, port, fork⟩ := tr.logged.fork tr.network row start target change
    cases endpoints.unique fork.endpoints
    have prior := (Targeted.kind (r := r) (v := u) target).2
    have lt := (tr.ordered i v at' remote).2 j u earlier row prior hit
    have ready := ih cut u row prior rfl _ _ fork.endpoints fork.position
    exact fork.position.after branch lt (fork.refines ready) fork.width

end DispatchProof.OnSpec.Adaptive
