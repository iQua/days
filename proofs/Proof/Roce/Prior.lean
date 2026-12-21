import Proof.Roce.React
import Proof.Roce.HostTick

/-! Phase zero uses an exclusive bound. Keep the full diagnostic
budget for the alpha-only suffix of a freeze or an echo. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image RustTime.dcqcn
open DcqcnProof LeanGuard.Days.Dcqcn
open PfcControl.Grid (senderConfig senderState)
open PfcControl.HostRole (frozen)

structure Ready (r : RoceGenerator) : Prop where
  valid : validConfig (cfg r.controller.config) = true
  alpha : r.controller.alpha_q63.val ≤ alphaOne
  dormant : r.controller.armed = false → state r.controller = pristine (cfg r.controller.config)
  fixed : enabled r = false → r.controller.armed = false

theorem Ready.when_due {r : RoceGenerator} (valid : Ready r) (now : Nat) :
    PfcControl.Host.WhenDue r.controller now := fun _ => ⟨valid.valid, valid.alpha⟩

def PrefixCall (s : DcqcnController) (halt : Bool) (b : U64)
    (a : DcqcnAdvance) (c : DcqcnController) : Prop :=
  (dcqcn_materialize s halt b = ok (none, c) ∧ a = zeroAdvance) ∨
    dcqcn_materialize s halt b = ok (some (s, a), c)

structure Prior (r : RoceGenerator) (now : U64) (a : DcqcnAdvance) (c : DcqcnController) : Prop where
  run : PrefixCall r.controller (frozen r) now a c
  config : c.config = r.controller.config
  alpha : c.alpha_q63.val ≤ alphaOne
  ticks : a.alpha_ticks.val ≤ c.next_alpha_ns.val
  off : frozen r = true ∨ r.controller.armed = false → c = r.controller ∧ a = zeroAdvance
  early : frozen r = false → now.val ≤ due c
  view : frozen r = false → (state c, counts a) =
    materialize (cfg r.controller.config) (state r.controller) now.val

theorem prior_refines (r : RoceGenerator) (now : U64) (hv : Ready r) :
    ∃ a c, Prior r now a c := by
  have asleep (h : r.controller.armed = false) : now.val ≤ due r.controller := by
    simp only [due, hv.dormant h, increaseDue, decreaseDue, pristine,
      Bool.false_eq_true, ite_false, min_self]
    exact u64_le _
  by_cases skip : frozen r = true ∨ now.val ≤ due r.controller
  · have dormant := (skipped_iff r.controller (frozen r) now).mpr skip
    have le (live : frozen r = false) : now.val ≤ due r.controller :=
      skip.resolve_left (by simp [live])
    refine ⟨zeroAdvance, r.controller, .inl ⟨dormant, rfl⟩, rfl, hv.alpha, Nat.zero_le _,
      fun _ => ⟨rfl, rfl⟩, le, fun live => ?_⟩
    rw [materialize, dite_eq_left (by exact Or.inl (le live))]
    rfl
  · obtain ⟨a, c, run, same, spec, alpha, ticks, early⟩ :=
      materialize_spec _ now hv.valid hv.alpha
    obtain ⟨h, late⟩ := not_or.mp skip
    refine ⟨a, c, .inr ?_, same, alpha, ticks, ?_, fun _ => early, fun _ => spec⟩
    · obtain ⟨d, hd, dv⟩ := due_ns_refines r.controller
      change d.val = due r.controller at dv
      simp only [dcqcn_materialize, ite_eq_right h, hd, bind_ok, ge_iff_le, UScalar.le_equiv,
        dv, ite_eq_right late, run]
      rfl
    · exact fun off => (late (asleep (off.resolve_left h))).elim

/-- Rate steps change neither the armed flag nor the feedback phase. -/
theorem armed_materialize (v : Config) (s : State) (b : Nat) (k : Counts) :
    (materialize v s b k).1.armed = s.armed := by
  fun_induction materialize v s b k
  · rfl
  · rename_i ih
    exact ih
  · rename_i t ih
    rw [ih]
    simp only [decreaseCheck, t, alphaThrough]
    split <;> rfl

theorem Prior.armed {r : RoceGenerator} {now : U64} {a : DcqcnAdvance} {c : DcqcnController}
    (h : Prior r now a c) (live : frozen r = false) : (state c).armed = (state r.controller).armed := by
  have eq := congrArg (fun x : State × Counts => x.1.armed) (h.view live)
  exact eq.trans (armed_materialize _ _ _ _)

end RoceProof
