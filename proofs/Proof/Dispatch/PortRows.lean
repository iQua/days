import Proof.Dispatch.Initial

/-! # Transmission slots at a node

Port order is the order of the queues in the state. Waiting copies precede
all the frames on the wire, including when different ports are busy at
once. The origin sequence and departure count belong to the node. -/

namespace DispatchProof.Model

/-- The visible part of one port. The mark of a frame belongs to its
    sender until completion, even after a downstream write. -/
structure PortRow where
  queue : List Nat
  busy : Option Nat
  sent : Bool
  wake : Bool

namespace PortRow

def marks (p : PortRow) : List Nat := p.busy.toList.filter fun _ => p.sent

/-- A singleton uses the queue itself. This also gives the host projection. -/
def waiting : List PortRow → List Nat
  | [p] => p.queue
  | ps => ps.flatMap queue

def committed (ps : List PortRow) : List Nat := ps.filterMap busy

def marked : List PortRow → List Nat
  | [p] => p.marks
  | ps => ps.flatMap marks

theorem waiting_eq (ps : List PortRow) : waiting ps = ps.flatMap queue := by
  cases ps with
  | nil => rfl
  | cons p ps => cases ps <;> simp [waiting]

theorem marked_eq (ps : List PortRow) : marked ps = ps.flatMap marks := by
  cases ps with
  | nil => rfl
  | cons p ps => cases ps <;> simp [marked]

@[simp] theorem waiting_one (p : PortRow) : waiting [p] = p.queue := rfl

@[simp] theorem committed_one (p : PortRow) : committed [p] = p.busy.toList := by
  cases e : p.busy <;> simp [committed, e]

@[simp] theorem marked_one (p : PortRow) : marked [p] = p.busy.toList.filter (fun _ => p.sent) := rfl

theorem committed_iff {ps : List PortRow} {id : Nat} :
    id ∈ committed ps ↔ ∃ q ∈ ps, q.busy = some id := List.mem_filterMap

/-- Clearing the selected slot spends neither an existing wake nor a mark
    on any other port. -/
def finish (p : PortRow) (reserve : Bool) : PortRow :=
  { p with busy := none, sent := false, wake := p.wake || reserve }

theorem finish_one (p : PortRow) (reserve : Bool) :
    finish p reserve = ⟨p.queue, none, false, p.wake || reserve⟩ := rfl

/-- The slot of a completion is unique, including when the same physical
    switch has several services in progress. -/
theorem unique_busy {ps : List PortRow} {id i j : Nat} {p q : PortRow}
    (once : (committed ps).Nodup)
    (at_i : ps[i]? = some p) (at_j : ps[j]? = some q)
    (one : p.busy = some id) (two : q.busy = some id) : i = j := by
  induction ps generalizing i j with
  | nil => simp at at_i
  | cons head tail ih =>
    have rest : (committed tail).Nodup := by
      unfold committed at *
      cases has : head.busy <;> simp [has] at once <;> tauto
    cases i <;> cases j <;> try simp only [List.getElem?_cons_succ] at at_i at_j
    · rfl
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at at_i
      subst head
      simp only [committed, List.filterMap_cons, one, List.nodup_cons] at once
      exact (once.1 (committed_iff.mpr ⟨q, List.mem_of_getElem? at_j, two⟩)).elim
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at at_j
      subst head
      simp only [committed, List.filterMap_cons, two, List.nodup_cons] at once
      exact (once.1 (committed_iff.mpr ⟨p, List.mem_of_getElem? at_i, one⟩)).elim
    · exact congrArg Nat.succ (ih rest at_i at_j)

/-- Split the original port list and the list after writing one slot, with
    the same prefix and suffix. -/
theorem focus {α : Type} {ps : List α} {i : Nat} {p : α} (at_i : ps[i]? = some p) :
    ∃ l r, l.length = i ∧ ps = l ++ p :: r ∧ ∀ q, ps.set i q = l ++ q :: r := by
  induction ps generalizing i with
  | nil => simp at at_i
  | cons a tail ih =>
    cases i with
    | zero => cases Option.some.inj at_i; exact ⟨[], tail, rfl, rfl, fun _ => rfl⟩
    | succ i =>
      obtain ⟨l, r, size, split, written⟩ := ih (i := i) at_i
      exact ⟨a :: l, r, congrArg Nat.succ size, congrArg (a :: ·) split, fun q => congrArg (a :: ·) (written q)⟩

theorem finish_waiting {ps : List PortRow} {p : PortRow} {i : Nat}
    (at_i : ps[i]? = some p) (reserve : Bool) :
    waiting (ps.set i (finish p reserve)) = waiting ps := by
  obtain ⟨l, r, _, split, written⟩ := focus at_i
  rw [written, split, waiting_eq, waiting_eq]
  simp only [List.flatMap_append, List.flatMap_cons, finish]

theorem finish_service {ps : List PortRow} {p : PortRow} {i id : Nat}
    (at_i : ps[i]? = some p) (active : p.busy = some id) (reserve : Bool)
    (once : (committed ps).Nodup) :
    committed (ps.set i (finish p reserve)) = (committed ps).erase id := by
  obtain ⟨l, r, _, split, written⟩ := focus at_i
  rw [written, split]
  rw [split] at once
  simp only [committed, List.filterMap_append, List.filterMap_cons, finish, active] at once ⊢
  have away : id ∉ l.filterMap busy := fun mem =>
    (List.nodup_append.mp once).2.2 id mem id (List.mem_cons_self ..) rfl
  rw [List.erase_append_right _ away, List.erase_cons_head]

end PortRow

end DispatchProof.Model
