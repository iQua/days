import Proof.Shortest.Spec

namespace ShortestProof

open ShortestSpec

/-- A leaf can reach only an aggregation switch in its own pod.
An aggregation switch can also reach a core. Missing links are allowed. -/
def tierEdge (e w a b : Nat) : Prop :=
  let lo := min a b
  let hi := max a b
  (lo < e ∧ e ≤ hi ∧ hi - e < e ∧ lo / w = (hi - e) / w) ∨
  (e ≤ lo ∧ lo - e < e ∧ e ≤ hi ∧ e ≤ hi - e)

/-- Lower bounds from a leaf source. A candidate walk must attain the
bound at its destination before it can certify a minimum. -/
def podLabel (e w s v : Nat) : Nat :=
  if v < e then
    if v = s then 0 else if v / w = s / w then 2 else 4
  else if v - e < e then
    if (v - e) / w = s / w then 1 else 3
  else 2

private theorem tierEdge.symm {e w a b : Nat} (h : tierEdge e w a b) : tierEdge e w b a := by
  rwa [tierEdge, Nat.min_comm, Nat.max_comm]

private theorem ordered_step {e w s a b : Nat} (order : a ≤ b) (link : tierEdge e w a b) :
    podLabel e w s b ≤ podLabel e w s a + 1 ∧
    podLabel e w s a ≤ podLabel e w s b + 1 := by
  simp only [tierEdge, Nat.min_eq_left order, Nat.max_eq_right order] at link
  rcases link with ⟨leaf, lower, upper, pod⟩ | ⟨lower, upper, core, high⟩
  · simp only [podLabel, leaf, Nat.not_lt.mpr lower, upper, ← pod, ↓reduceIte]
    by_cases source : a = s
    · simp [source]
    · simp only [source, ↓reduceIte]
      split <;> decide
  · simp only [podLabel, Nat.not_lt.mpr lower, upper, Nat.not_lt.mpr core,
      Nat.not_lt.mpr high, ↓reduceIte]
    split <;> decide

theorem pod_labels {g : Graph} {e w s t : Nat}
    (_width : 0 < w) (start : s < e)
    (edges : ∀ a b, (a, b) ∈ g.links → tierEdge e w a b) :
    Labels g s t (podLabel e w s t) 1 (podLabel e w s) := by
  refine ⟨by simp [podLabel, start], rfl, ?_⟩
  intro a b adj
  have link : tierEdge e w a b := adj.elim (edges a b) (fun h => (edges b a h).symm)
  rcases Nat.le_total a b with order | order
  · exact (ordered_step order link).1
  · exact (ordered_step order link.symm).2

end ShortestProof
