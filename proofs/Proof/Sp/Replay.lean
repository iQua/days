import Proof.Sp.Order

/-! Relate the FIFO representation to the independently implemented SP checker.
The checker keeps arrival order and scans all eligible packets with a running best. -/
namespace SpSpec

open LeanGuard.Days.Sp.Semantics

private theorem best_go (x z : QueuedPacket) (xs : List QueuedPacket) (n : Nat)
    (bound : ∀ r ∈ x :: xs, r.priority ≤ n)
    (hit : (x :: xs).find? (fun r => r.priority == n) = some z) :
    bestQueued.go x xs = z := by
  induction xs generalizing x with
  | nil => by_cases eq : x.priority = n <;> simp [eq, bestQueued.go] at hit ⊢ <;> exact hit
  | cons y ys ih =>
    simp only [List.forall_mem_cons] at bound
    have hx := bound.1
    have hy := bound.2.1
    rw [bestQueued.go]
    split
    · rename_i less
      have ne : x.priority ≠ n := by omega
      exact ih y (List.forall_mem_cons.mpr bound.2) (by simpa [ne] using hit)
    · rename_i ge
      apply ih x (List.forall_mem_cons.mpr ⟨hx, bound.2.2⟩)
      by_cases eq : x.priority = n
      · simpa [eq] using hit
      · have ne : y.priority ≠ n := by omega
        simpa [eq, ne] using hit

variable {α : Type} {level : α → Nat} {physical history : List α}
  {allowed : α → Bool} {p : α}

private theorem win_at (q : List α) :
    q.find? (fun x => allowed x && level x == highest level allowed q) =
      select level allowed q := by
  rw [select, band, List.find?_filter]
  congr 1
  funext x
  rw [Bool.eq_iff_iff]
  simp [and_comm]

/-- A physical hit agrees with the checker over the projected *arrival* list.
Equal service levels need not come from the same class or PFC priority. -/
theorem Represents.best (rep : Represents level physical history)
    (hit : physical.find? allowed = some p)
    (project : α → QueuedPacket) (priority : ∀ x, (project x).priority = level x)
    (line : Nat) :
    bestQueued line ((history.filter allowed).map project) = .ok (project p) := by
  let n := highest level allowed history
  have bound : ∀ r ∈ (history.filter allowed).map project, r.priority ≤ n := by
    intro r hr
    obtain ⟨x, h, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hm, ha⟩ := List.mem_filter.mp h
    rw [priority]
    exact (highest_le allowed n).mp (Nat.le_refl n) x hm ha
  have first : ((history.filter allowed).map project).find? (fun r => r.priority == n) =
      some (project p) := by
    rw [List.find?_map, List.find?_filter]
    rw [rep.first allowed, ← win_at] at hit
    rw [← Option.map_some (f := project), ← hit]
    congr 2
    funext x
    rw [Bool.eq_iff_iff]
    simp [Function.comp, priority, n]
  cases eq : (history.filter allowed).map project with
  | nil => rw [eq] at first; contradiction
  | cons x xs =>
    rw [eq] at first bound
    simp only [bestQueued, best_go x _ xs n bound first]
    rfl

theorem Represents.idle (rep : Represents level physical history) :
    physical.find? allowed = none ↔ history.filter allowed = [] := by
  rw [List.find?_eq_none, List.filter_eq_nil_iff]
  constructor
  · intro empty x hx
    have mem : x ∈ band level (level x) history := by simp [band, hx]
    rw [← rep.2] at mem
    exact empty x (List.mem_filter.mp mem).1
  · intro empty x hx
    have mem : x ∈ band level (level x) physical := by simp [band, hx]
    rw [rep.2] at mem
    exact empty x (List.mem_filter.mp mem).1

private theorem erase_key (project : α → QueuedPacket) (test : α → Bool)
    (hit : history.find? test = some p)
    (unique : (history.map fun x => (project x).key).Nodup) :
    eraseQueued (project p).key (history.map project) = (history.eraseP test).map project := by
  induction history with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at unique
    cases hx : test x
    · simp [hx] at hit
      have ne : (project p).key ≠ (project x).key := by
        intro eq
        exact unique.1 (List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hit, eq⟩)
      simp [eraseQueued, Ne.symm ne, hx, ih hit unique.2]
    · simp [hx] at hit
      subst x
      simp [eraseQueued, hx]

/-- The checker removes by key. The simulator removes by physical index.
Under the queue's payload uniqueness invariant these agree occurrence by occurrence. -/
theorem Represents.erase (rep : Represents level physical history)
    (hit : physical.find? allowed = some p) (project : α → QueuedPacket)
    (unique : (history.map fun x => (project x).key).Nodup) :
    eraseQueued (project p).key (history.map project) =
      (remaining level allowed history).map project := by
  rw [rep.first allowed, ← win_at] at hit
  exact erase_key project _ hit unique

end SpSpec
