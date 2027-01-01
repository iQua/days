import Proof.Accept.AdaptiveInitial

/-! # The switch memory in the serial state

The validator checks the initial row at each physical switch, including
at a checkpoint. Only a choice can change that row. -/

namespace DispatchProof.Completion

open Aeneas Aeneas.Std Result RustTime AdaptiveProof

def Remembers (x : scalar.TransitionState) : Prop :=
  ∀ plan runtime (s : U32) ss, Initial.Passed x.image plan → x.spray = some runtime →
    x.image.switch_states.val[s.val]? = some ss →
    ∃ st, runtime.switches.val[s.val]? = some st ∧
      ∀ ports, (asSwitch s ports st).valid (model plan.fabric)

variable {x y : scalar.TransitionState} {plan : spray.SprayImage} {runtime : scalar.SprayRuntime}

theorem Remembers.start (has : x.image.spray = some plan) (loaded : x.spray = some runtime)
    (rows : runtime.switches = plan.switches) : Remembers x := by
  intro plan' rt s ss passed present found
  cases has.symm.trans passed.present
  cases loaded.symm.trans present
  obtain ⟨_, st, init⟩ := Initial.initial_row passed found
  exact ⟨st, by rw [rows]; exact init.row, fun ports => (init.consistent ports).valid⟩

theorem Remembers.kept (before : Remembers x) (net : y.image = x.image)
    (same : y.spray.map (·.switches) = x.spray.map (·.switches)) : Remembers y := by
  intro plan rt s ss passed present found
  rw [present, Option.map_some] at same
  obtain ⟨old, was, eq⟩ := Option.map_eq_some_iff.mp same.symm
  rw [net] at passed found
  rw [← eq]
  exact before _ _ _ _ passed was found

theorem Remembers.write {s p d : U32} {slot : Usize} {st : adaptive.AdaptiveState}
    (before : Remembers x) (net : y.image = x.image)
    (has : x.image.spray = some plan) (loaded : x.spray = some runtime)
    (at' : slot.val = s.val) (inside : slot.val < runtime.switches.val.length)
    (wrote : y.spray.map (·.switches) = some (runtime.switches.set slot st))
    (saved : st.memory = some p) (many : 1 < (candidates plan.fabric s d).length)
    (picked : p.val ∈ candidates plan.fabric s d) : Remembers y := by
  intro plan' rt t ss passed present found
  rw [net] at passed found
  cases has.symm.trans passed.present
  rw [present, Option.map_some, Option.some.injEq] at wrote
  rw [wrote]
  rw [alloc.vec.Vec.set_val_eq]
  by_cases eq : slot.val = t.val
  · obtain rfl : s = t := UScalar.eq_of_val_eq (at'.symm.trans eq)
    refine ⟨st, by rw [← eq, List.getElem?_set_self inside], ?_⟩
    intro ports u mem
    change st.memory.map (·.val) = some u at mem
    rw [saved, Option.map_some, Option.some.injEq] at mem
    rw [← mem]
    unfold candidates at picked
    rw [AdaptiveSpec.nextHops_choice _ _ _ many] at picked
    exact picked
  · rw [List.getElem?_set_ne eq]
    exact before _ _ _ _ passed loaded found

end DispatchProof.Completion
