module

public import Proof.Shortest.Spec
import all Proof.Shortest.Spec

public section

namespace ShortestSpec

variable {g : Graph} {s t goal cost : Nat} {path : List Nat} {label : Nat → Nat}

theorem Graph.Edge.symm {u v : Nat} (h : g.Edge u v) : g.Edge v u := Or.symm h

theorem Walk.nonempty (h : Walk g s t path) : path ≠ [] := by
  cases h <;> simp

/-- Summing edge inequalities along an arbitrary competing walk bounds
its improvement. No correctness assumption on the search is required. -/
theorem Walk.bound (h : Walk g s t path)
    (edge : ∀ u v, g.Edge u v → label v ≤ label u + cost) :
    label t ≤ label s + (path.length - 1) * cost := by
  induction h with
  | single => simp
  | @step u v t tail _ link rest ih =>
    have nz : 0 < tail.length := List.length_pos_iff.mpr rest.nonempty
    have len : (tail.length - 1).succ = tail.length := by omega
    have step := edge u v link
    rw [List.length_cons, Nat.add_sub_cancel]
    calc
      _ ≤ label v + (tail.length - 1) * cost := ih
      _ ≤ label u + cost + (tail.length - 1) * cost := Nat.add_le_add_right step _
      _ = _ := by rw [Nat.add_assoc, Nat.add_comm cost, ← Nat.succ_mul, len]

theorem Labels.minimum (h : Labels g s t goal 1 label) : Minimum g s t goal := by
  intro p path
  simpa only [h.source, h.target, Nat.mul_one, Nat.zero_add] using path.bound h.edge

theorem Labels.disconnected (h : Labels g s t 1 0 label) : Disconnected g s t := by
  intro p path
  have bound := path.bound h.edge
  rw [h.source, h.target, Nat.mul_zero] at bound
  contradiction

end ShortestSpec
