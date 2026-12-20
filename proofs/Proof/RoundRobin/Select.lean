import Proof.RoundRobin.Ticket

namespace RoundProof.Drr

open LeanGuard.Days.Semantics

abbrev Candidate := Option (Nat × Packet)

def consider (s : State) (best : Candidate) (i : Nat) : Candidate :=
  match s.head i with
  | some p =>
    let time := due s i p
    if best.all (fun (v, _) => time < v) then some (time, p) else best
  | _ => best

def select (s : State) : Candidate :=
  (List.range s.count).foldl (consider s) none

private def Best (s : State) (seen : List Nat) : Candidate → Prop
  | none => ∀ j ∈ seen, s.head j = none
  | some (v, p) =>
      (∃ j ∈ seen, s.head j = some p ∧ due s j p = v) ∧
      ∀ j ∈ seen, ∀ x, s.head j = some x → v ≤ due s j x

private theorem better {s : State} {seen : List Nat} {prev : Candidate} (i : Nat)
    (before : Best s seen prev) : Best s (i :: seen) (consider s prev i) := by
  cases h : s.head i with
  | none =>
    cases prev with
    | none => simpa [Best, consider, h] using before
    | some e =>
      obtain ⟨v, p⟩ := e
      simpa [Best, consider, h] using before
  | some p =>
    cases prev with
    | none =>
      have none : ∀ j ∈ seen, s.head j = Option.none := before
      simp only [consider, h, Option.all_none, ↓reduceIte, Best]
      refine ⟨⟨i, by simp, h, rfl⟩, ?_⟩
      intro j m x live
      rcases List.mem_cons.mp m with rfl | mem
      · rw [h] at live; cases live; exact le_rfl
      · rw [none j mem] at live; contradiction
    | some e =>
      obtain ⟨v, q⟩ := e
      obtain ⟨⟨k, mem, found, atK⟩, best⟩ := before
      simp only [consider, h, Option.all_some, decide_eq_true_eq]
      split
      next small =>
        refine ⟨⟨i, by simp, h, rfl⟩, ?_⟩
        intro j m x live
        rcases List.mem_cons.mp m with rfl | pass
        · rw [h] at live; cases live; exact le_rfl
        · exact Nat.le_trans (Nat.le_of_lt small) (best j pass x live)
      next later =>
        refine ⟨⟨k, List.mem_cons_of_mem _ mem, found, atK⟩, ?_⟩
        intro j m x live
        rcases List.mem_cons.mp m with rfl | pass
        · rw [h] at live; cases live; omega
        · exact best j pass x live

private theorem best (s : State) (n : Nat) :
    Best s (List.range n).reverse ((List.range n).foldl (consider s) none) := by
  induction n with
  | zero => simp [Best]
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact better n ih

variable {s : State} {v : Nat} {p : Packet}

theorem no_service_iff (s : State) :
    select s = none ↔ ∀ i, i < s.count → s.head i = none := by
  have choice : Best s (List.range s.count).reverse (select s) := best s s.count
  cases h : select s <;> rw [h] at choice
  · simpa [Best] using choice
  · rename_i c
    obtain ⟨v, p⟩ := c
    obtain ⟨⟨j, m, live, _⟩, _⟩ := choice
    simp only [List.mem_reverse, List.mem_range] at m
    constructor
    · intro; contradiction
    · intro none; rw [none _ m] at live; contradiction

theorem first_service (valid : Valid s) (selected : select s = some (v, p)) :
    First s v p := by
  have choice : Best s (List.range s.count).reverse (select s) := best s s.count
  rw [selected] at choice
  simp only [Best, List.mem_reverse, List.mem_range] at choice
  obtain ⟨⟨j, lt, live, rfl⟩, lower⟩ := choice
  refine ⟨due_eligible valid lt live, ?_⟩
  intro t q works
  exact (lower _ (Nat.mod_lt t (Nat.zero_lt_of_lt valid.1)) _ works.2.1).trans (earlier_due valid works)

theorem select_iff (valid : Valid s) : select s = some (v, p) ↔ First s v p := by
  refine ⟨first_service valid, ?_⟩
  intro first
  cases h : select s with
  | none =>
    have live := first.1.2.1
    rw [(no_service_iff s).mp h _ (Nat.mod_lt _ (Nat.zero_lt_of_lt valid.1))] at live
    contradiction
  | some c =>
    obtain ⟨u, q⟩ := c
    have other := first_service valid h
    have eq := Nat.le_antisymm (other.2 _ _ first.1) (first.2 _ _ other.1)
    subst u
    rw [show q = p from Option.some.inj (other.1.2.1.symm.trans first.1.2.1)]

end RoundProof.Drr
