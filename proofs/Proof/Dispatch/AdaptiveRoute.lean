import Proof.Dispatch.AdaptiveDecision

/-! # The routing part of an AdaptiveSpec switch step

A direct hop is forced by the destination or by the singleton list.
Otherwise, only the compared ports enter the load hypothesis. -/

namespace DispatchProof.AdaptiveArm

open Aeneas Aeneas.Std Result RustTime AdaptiveProof Completion
open RailSpec (Node)

def target (a : Arrival) : AdaptiveSpec.Target := ⟨a.ends.dst.val, a.ends.last.val⟩

def Forced (a : Arrival) (out : Node) : Prop :=
  (a.node.state_slot = a.ends.last ∧ out = .host a.ends.dst.val) ∨
  (a.node.state_slot ≠ a.ends.last ∧ ∃ p, a.hops = [p] ∧ out = .switch p)

variable {a : Arrival} {i j p : U32} {next : adaptive.AdaptiveState}

theorem Direct.forced (d : Direct a) (shape : Shape a.plan.fabric) : ∃ out, Forced a out := by
  by_cases last : a.node.state_slot = a.ends.last
  · exact ⟨_, .inl ⟨last, rfl⟩⟩
  obtain ⟨h, hops, order, _⟩ := next_hops_refines a.plan.fabric a.node.state_slot a.ends.last shape
  have single : h.count = 1#u32 := by
    by_contra many
    rcases d with ⟨_, probe⟩ | ⟨_, probe⟩ <;>
      simp only [Arrival.probe, adaptive.route, last, hops, bind_ok, many, ↓reduceIte] at probe <;>
      split at probe
    all_goals
      first
      | simp at probe
      | obtain ⟨draw, _, probe⟩ := bound probe
        cases draw with
        | none => simp at probe
        | some pair =>
          obtain ⟨_, _, probe⟩ := bound probe
          obtain ⟨_, _, probe⟩ := bound probe
          simp at probe
  have one : h.count.val = 1 := by rw [single]; rfl
  refine ⟨_, .inr ⟨last, h.first.val, ?_, rfl⟩⟩
  unfold Arrival.hops candidates
  rw [← order]
  simp [expand, one]

theorem Forced.route {out : Node} (forced : Forced a out) (ports : Node → QueueSpec.Port) :
    (a.sw ports).route (model a.plan.fabric) a.x.image.seed.val (target a) = some (out, a.sw ports) := by
  change (if a.node.state_slot.val = a.ends.last.val then some (.host a.ends.dst.val, a.sw ports)
    else ((a.sw ports).select a.x.image.seed.val a.hops).map (fun (n, sw') => (Node.switch n, sw'))) = _
  rcases forced with ⟨last, rfl⟩ | ⟨remote, p, hops, rfl⟩
  · rw [last, ite_eq_left rfl]
  · rw [ite_eq_right (fun eq => remote (UScalar.eq_of_val_eq eq)), hops]; rfl

theorem Poll.route (h : Poll a i j p next) {ports} (reads : Measures a i j (a.sw ports).load) :
    (a.sw ports).route (model a.plan.fabric) a.x.image.seed.val (target a) =
      some (.switch p.val, asSwitch a.node.state_slot ports next) := by
  have remote : a.node.state_slot.val ≠ a.ends.last.val := by
    intro eq
    have probe := h.probe
    simp [Arrival.probe, adaptive.route, UScalar.eq_of_val_eq eq] at probe
  change (if a.node.state_slot.val = a.ends.last.val then some (.host a.ends.dst.val, a.sw ports)
    else ((a.sw ports).select a.x.image.seed.val a.hops).map (fun (n, sw') => (Node.switch n, sw'))) = _
  rw [ite_eq_right remote, h.select reads]; rfl

end DispatchProof.AdaptiveArm
