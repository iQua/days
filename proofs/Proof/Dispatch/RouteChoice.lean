import Proof.Dispatch.Course

/-! # A route for a finite trace

A path stored now may still be refined downstream. Each observation names
only the initial links already determined. Among the paths actually seen,
keep the candidates that agree with each observation in order, stopping
if a filter would empty the list. This defines a value even for a log
whose later calls have not yet been proved correct.

Two facts suffice. The selected path was seen. For *any* initial segment
of the log, if a path was seen that respects its commitments, then the
selected path respects them too. Neither fact assumes future correctness. -/

namespace DispatchProof

variable {W : Type}

open Classical in
noncomputable def settle : List (W → Prop) → List W → Option W
  | [], paths => paths.head?
  | test :: tests, paths =>
    let keep := paths.filter (fun w => decide (test w))
    if keep = [] then paths.head? else settle tests keep

theorem settle_seen {tests : List (W → Prop)} {paths : List W} {w : W}
    (eq : settle tests paths = some w) : w ∈ paths := by
  classical
  induction tests generalizing paths with
  | nil => exact List.mem_of_mem_head? eq
  | cons test tests ih =>
    rw [settle] at eq
    split at eq
    · exact List.mem_of_mem_head? eq
    · exact (List.mem_filter.mp (ih eq)).1

theorem settle_some {tests : List (W → Prop)} {paths : List W} (exists' : paths ≠ []) :
    ∃ w, settle tests paths = some w := by
  classical
  have start {l : List W} (h : l ≠ []) : ∃ w, l.head? = some w := by cases l <;> simp_all
  induction tests generalizing paths with
  | nil => exact start exists'
  | cons test tests ih =>
    rw [settle]
    split
    · exact start exists'
    · exact ih (by assumption)

theorem settle_agrees {done rest : List (W → Prop)} {paths : List W} {now : W}
    (seen : now ∈ paths) (fits : ∀ test ∈ done, test now) :
    ∃ w, settle (done ++ rest) paths = some w ∧ ∀ test ∈ done, test w := by
  classical
  induction done generalizing paths with
  | nil =>
    obtain ⟨w, eq⟩ := settle_some (tests := rest) (List.ne_nil_of_mem seen)
    exact ⟨w, eq, by simp⟩
  | cons test done ih =>
    have mem : now ∈ paths.filter (fun w => decide (test w)) :=
      List.mem_filter.mpr ⟨seen, decide_eq_true (fits _ List.mem_cons_self)⟩
    obtain ⟨w, eq, ok⟩ := ih mem (fun t h => fits t (List.mem_cons_of_mem _ h))
    refine ⟨w, ?_, List.forall_mem_cons.mpr ⟨of_decide_eq_true (List.mem_filter.mp (settle_seen eq)).2, ok⟩⟩
    simp only [List.cons_append, settle, ite_eq_right (List.ne_nil_of_mem mem), eq]

end DispatchProof
