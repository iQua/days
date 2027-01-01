import Proof.Dispatch.PathView

/-! # A downstream choice preserves every earlier commitment

The incoming LP occupies the same position on the current decoded
path and on the path of the run. No future decision is used to obtain
that fact. It follows from the prefix sent by the preceding LP. -/

namespace DispatchProof.Trip

open DaysExecutor DispatchSpec

variable {net : Network} {x y z : Path} {i j n : Nat} {xs ys : List Nat}

theorem index_at {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α}
    (unique : l.Nodup) (at' : l[i]? = some a) : l.idxOf a = i := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp at'
  exact unique.idxOf_getElem _ lt

theorem index_before (eq : xs.take (i+1) = ys.take (i+1)) (unique : ys.Nodup)
    (lt : i < xs.length) (early : xs.idxOf n ≤ i) : ys.idxOf n = xs.idxOf n := by
  have left := congrArg (·[xs.idxOf n]?) eq
  rw [List.getElem?_take_of_lt (Nat.lt_succ_of_le early),
    List.getElem?_take_of_lt (Nat.lt_succ_of_le early)] at left
  apply index_at unique
  rw [← left, List.getElem?_eq_getElem (Nat.lt_of_le_of_lt early lt), List.getElem_idxOf]

theorem incoming_prefix (aligned : Matches (Shares net) (.incoming n) (some x) (some z))
    (at' : (sources net x)[i]? = some n) (simple : Simple net x) :
    (sources net x).take (i+1) = (sources net z).take (i+1) ∧ i < (sources net z).length := by
  have same : (sources net x).take (i+1) = (sources net z).take (i+1) := by
    rcases aligned with eq | ⟨_, _, _, eq, eq', common⟩
    · cases eq; rfl
    · cases eq; cases eq'
      simpa only [span, index_at simple.distinct at'] using common.same.targets
  have pos := congrArg (·[i]?) same
  rw [List.getElem?_take_of_lt (Nat.lt_succ_self i), List.getElem?_take_of_lt (Nat.lt_succ_self i)] at pos
  exact ⟨same, (List.getElem?_eq_some_iff.mp (pos.symm.trans at')).1⟩

theorem preserved {scope : Scope} (left : Simple net x) (right : Simple net y)
    (prefix' : Prefix net x y i) (positive : 0 < i)
    (front : xs.take (i+1) = (sources net x).take (i+1)) (once : xs.Nodup)
    (at' : xs[i]? = some n) (before : Earlier xs n scope) :
    Common net scope x y := by
  have lt := (List.getElem?_eq_some_iff.mp at').1
  have indices (m : Nat) (early : xs.idxOf m ≤ i) :
      (sources net x).idxOf m = xs.idxOf m ∧ (sources net y).idxOf m = xs.idxOf m :=
    ⟨index_before front left.distinct lt early,
      index_before (front.trans prefix'.targets) right.distinct lt early⟩
  have result : span net x scope = span net y scope ∧ span net x scope ≤ i := by
    cases scope with
    | origin => exact ⟨rfl, positive⟩
    | incoming m =>
      simp only [Earlier, index_at once at'] at before
      simp only [span, (indices m before).1, (indices m before).2, before, and_self]
    | outgoing m =>
      simp only [Earlier, index_at once at'] at before
      simp only [span, (indices m before.le).1, (indices m before.le).2]
      exact ⟨trivial, before⟩
  exact ⟨left, right, result.1, prefix'.take result.2⟩

theorem update {course : Course} {e : Event} {terminal : Nat}
    (on : Routing.adaptive net = true) (arrival : e.kind = .remoteArrival)
    (left : Simple net x) (right : Simple net y) (prefix' : Prefix net x y i) (positive : 0 < i)
    (at' : (sources net x)[i]? = some e.target)
    (aligned : Matches (Shares net) (.incoming e.target) (some x) (some z))
    (route : course e.payload = sources net z ++ [terminal]) (once : (course e.payload).Nodup) :
    Update (Shares net) course e e.payload (some x) (some (some y)) := by
  obtain ⟨agree, bound⟩ := incoming_prefix aligned at' left
  have front : (course e.payload).take (i+1) = (sources net x).take (i+1) := by
    rw [route, agree, List.take_append_of_le_length (show i+1 ≤ (sources net z).length from bound)]
  have found : (course e.payload)[i]? = some e.target := by
    have eq := congrArg (·[i]?) front
    rw [List.getElem?_take_of_lt (Nat.lt_succ_self i), List.getElem?_take_of_lt (Nat.lt_succ_self i)] at eq
    exact eq.trans at'
  exact .inr ⟨arrival, rfl, _, rfl, fun _ earlier _ old =>
    extend on old (preserved left right prefix' positive front once found earlier)⟩

end DispatchProof.Trip
