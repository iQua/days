import Proof.Adaptive.Ports

/-! # Which ports the validator assigned to a switch

The placement check distinguishes the two representations. Ordinary
switch LPs have one queue each. Adaptive switch LPs are physical switches
and own their outgoing links in the order of the link table. -/

namespace DispatchProof.Routing

open Aeneas Aeneas.Std RustTime

def adaptive (im : image.SimulationImage) : Bool :=
  im.spray.any fun plan => match plan.config.mode with
    | .Adaptive => true
    | _ => false

theorem adaptive_iff {im : image.SimulationImage} :
    adaptive im = true ↔ ∃ plan, im.spray = some plan ∧ plan.config.mode = .Adaptive := by
  cases eq : im.spray with
  | none => simp [adaptive, eq]
  | some plan => cases mode : plan.config.mode <;> simp [adaptive, eq, mode]

theorem adaptive_off {im : image.SimulationImage}
    (off : ∀ plan, im.spray = some plan → plan.config.mode ≠ .Adaptive) : adaptive im = false := by
  apply Bool.eq_false_iff.mpr
  rintro on
  obtain ⟨plan, has, mode⟩ := adaptive_iff.mp on
  exact off _ has mode

abbrev links (s : image.SwitchState) := s.queues.val.map image.SwitchQueueState.egress_link

def Inventory (im : image.SimulationImage) (ss : List image.SwitchState) : Prop :=
  if adaptive im then
    ∀ i s, ss[i]? = some s → links s = (AdaptiveProof.outgoing im.nodes.val im.links.val i).map some
  else ∀ s ∈ ss, s.queues.val.length = 1

namespace Inventory

variable {im : image.SimulationImage} {ss : List image.SwitchState}

theorem one (off : adaptive im = false) :
    Inventory im ss ↔ ∀ s ∈ ss, s.queues.val.length = 1 := by simp [Inventory, off]

theorem ports (on : adaptive im = true) :
    Inventory im ss ↔ ∀ i s, ss[i]? = some s →
      links s = (AdaptiveProof.outgoing im.nodes.val im.links.val i).map some := by simp [Inventory, on]

theorem replace {i : Nat} {s t : image.SwitchState} (before : Inventory im ss)
    (at_i : ss[i]? = some s) (same : links t = links s) : Inventory im (ss.set i t) := by
  cases mode : adaptive im with
  | false =>
    rw [one mode] at before ⊢
    intro u mem
    rcases List.mem_or_eq_of_mem_set mem with old | rfl
    · exact before u old
    · have len := congrArg List.length same
      simpa only [links, List.length_map, before s (List.mem_of_getElem? at_i)] using len
  | true =>
    rw [ports mode] at before ⊢
    intro j u here
    by_cases equal : j = i
    · subst j
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_i).1] at here
      cases here
      exact same.trans (before i s at_i)
    · exact before _ _ (by rwa [List.getElem?_set_ne (Ne.symm equal)] at here)

/-- Replacing a queue by its next state never reassigns a link. -/
theorem write {i j : Nat} {s t : image.SwitchState} {q q' : image.SwitchQueueState}
    (before : Inventory im ss) (at_i : ss[i]? = some s) (at_j : s.queues.val[j]? = some q)
    (changed : t.queues.val = s.queues.val.set j q') (same : q'.egress_link = q.egress_link) :
    Inventory im (ss.set i t) := by
  apply before.replace at_i
  unfold links
  rw [changed, List.map_set, same]
  have hit : (s.queues.val.map image.SwitchQueueState.egress_link)[j]? = some q.egress_link := by
    rw [List.getElem?_map, at_j]; rfl
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp hit
  rw [← eq, List.set_getElem_self lt]

end Inventory

end DispatchProof.Routing
