import Proof.Shortest.Bounds

namespace ShortestSpec

variable {g : Graph} {s t : Nat} {path : List Nat}

private theorem Walk.snoc {v : Nat} (h : Walk g s t path)
    (link : g.Edge t v) (valid : v < g.size) : Walk g s v (path ++ [v]) := by
  induction h with
  | single here => exact .step here link (.single valid)
  | step here edge _ ih => exact .step here edge (ih link)

theorem Walk.reverse (h : Walk g s t path) : Walk g t s path.reverse := by
  induction h with
  | single here => exact .single here
  | step here edge _ ih =>
    rw [List.reverse_cons]
    exact ih.snoc edge.symm here

theorem Shortest.reverse (h : Shortest g s t path) : Shortest g t s path.reverse := by
  refine ⟨h.1.reverse, ?_⟩
  intro other walk
  simpa only [List.length_reverse] using h.2 other.reverse walk.reverse

theorem Disconnected.reverse (h : Disconnected g s t) : Disconnected g t s :=
  fun other walk => h other.reverse walk.reverse

theorem Answer.reverse {answer : Option (List Nat)} (h : Answer g s t answer) :
    Answer g t s (answer.map List.reverse) := by
  cases answer with
  | none => exact Disconnected.reverse h
  | some _ => exact Shortest.reverse h

/-- Feedback reverses each switch path and retains submission order. -/
theorem Table.reverse {requests : List (Nat × Nat)} {answers : List (Option (List Nat))}
    (h : Table g requests answers) :
    Table g (requests.map Prod.swap) (answers.map (Option.map List.reverse)) := by
  induction h with
  | nil => exact .nil
  | cons row _ ih => exact .cons (Answer.reverse row) ih

end ShortestSpec
