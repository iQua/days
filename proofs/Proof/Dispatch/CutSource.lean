import Proof.Dispatch.Drive

/-! The first stored header determines the possible cut of an attempt.
The log comes from the driver. It contains no proof of a handler and
needs no model image. Keep the parent and the events up to that point
so that a later observation cannot change an earlier wire copy. -/

namespace DispatchProof

open DaysExecutor FelProof.Live

inductive CutSource where
  | imported
  | arrival (event : Event) (parents emitted : List Event)

variable {H M X : Type} {header : X → Nat → Prop} {marks : Mark} {x : X} {p : Nat}
  {done rest log : List (Visit H M X)} {v : Visit H M X}

def parentsOf (marks : Mark) (visits : List (Visit H M X)) : List Event :=
  visits.map fun v => project marks v.parent

def emittedBy (marks : Mark) (visits : List (Visit H M X)) : List Event :=
  visits.flatMap fun v => v.children.val.map (project marks)

open Classical in
private noncomputable def locate (header : X → Nat → Prop) (marks : Mark) (p : Nat)
    (done : List (Visit H M X)) : List (Visit H M X) → Option CutSource
  | [] => none
  | v :: vs =>
    if header v.shown p then
      some (.arrival (project marks v.parent) (parentsOf marks done) (emittedBy marks done))
    else locate header marks p (done ++ [v]) vs

open Classical in
noncomputable def cutSource (header : X → Nat → Prop) (marks : Mark) (x : X)
    (log : List (Visit H M X)) (p : Nat) : Option CutSource :=
  if header x p then some .imported else locate header marks p [] log

private theorem skip_intact (intact : ∀ v ∈ done, ¬header v.shown p)
    (earlier : List (Visit H M X)) :
    locate header marks p earlier (done ++ rest) = locate header marks p (earlier ++ done) rest := by
  induction done generalizing earlier with
  | nil => simp
  | cons v vs ih =>
    rw [List.cons_append, locate, ite_eq_right (intact v List.mem_cons_self),
      ih (fun w mem => intact w (List.mem_cons_of_mem _ mem))]
    simp

theorem cutSource_imported (start : header x p) :
    cutSource header marks x log p = some .imported := by
  simp [cutSource, start]

theorem cutSource_now (split : log = done ++ v :: rest)
    (intact : ∀ z ∈ x :: done.map Visit.shown, ¬header z p) (cut : header v.shown p) :
    cutSource header marks x log p =
      some (.arrival (project marks v.parent) (parentsOf marks done) (emittedBy marks done)) := by
  have old : ∀ w ∈ done, ¬header w.shown p :=
    fun w mem => intact _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mem))
  rw [split, cutSource, ite_eq_right (intact x List.mem_cons_self), skip_intact old, List.nil_append,
    locate, ite_eq_left cut]

private theorem locate_some {source : CutSource} (found : locate header marks p done rest = some source) :
    ∃ more w, source = .arrival (project marks w.parent)
      (parentsOf marks (done ++ more)) (emittedBy marks (done ++ more)) ∧ w ∈ rest := by
  induction rest generalizing done with
  | nil => simp [locate] at found
  | cons w ws ih =>
    rw [locate] at found
    split at found
    · exact ⟨[], w, by simpa using (Option.some.inj found).symm, List.mem_cons_self⟩
    · obtain ⟨more, u, eq, mem⟩ := ih found
      exact ⟨w :: more, u, by simpa using eq, List.mem_cons_of_mem _ mem⟩

/-- Only a header that is stored at the start counts as cut before it. -/
theorem cutSource_imported_iff : cutSource header marks x log p = some .imported ↔ header x p := by
  refine ⟨fun found => ?_, cutSource_imported⟩
  by_contra whole
  rw [cutSource, ite_eq_right whole] at found
  obtain ⟨_, _, is, _⟩ := locate_some found
  cases is

/-- An intact call precedes any later first header, including when it
sends a completion whose execution follows the shortening. -/
theorem cutSource_future {source : CutSource} (split : log = done ++ v :: rest)
    (intact : ∀ z ∈ x :: done.map Visit.shown, ¬header z p) (plain : ¬header v.shown p)
    (found : cutSource header marks x log p = some source) :
    ∃ e parents emitted, source = .arrival e parents emitted ∧ project marks v.parent ∈ parents ∧
      ∀ a ∈ v.children.val, project marks a ∈ emitted := by
  have old : ∀ w ∈ done, ¬header w.shown p :=
    fun w mem => intact _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mem))
  rw [split, cutSource, ite_eq_right (intact x List.mem_cons_self), skip_intact old, List.nil_append,
    locate, ite_eq_right plain] at found
  obtain ⟨more, w, eq, _⟩ := locate_some found
  have mem : v ∈ (done ++ [v]) ++ more := by simp
  exact ⟨_, _, _, eq, List.mem_map_of_mem mem,
    fun a ma => List.mem_flatMap.mpr ⟨v, mem, List.mem_map_of_mem ma⟩⟩

end DispatchProof
