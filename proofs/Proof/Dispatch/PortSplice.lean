import Proof.Dispatch.Serve
import Proof.Dispatch.PortRelease

/-! # The three lists of a switch after a port starts

Queue order is the concatenation of the local FIFO views. The active
and marked lists omit idle and unmarked slots respectively. The insertion
position in each of these lists counts just the preceding entries. -/

namespace DispatchProof.Model.PortRow

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec

variable {α T : Type} {ps : List PortRow} {j i id : Nat} {p : PortRow}

theorem insert_middle (l r : List α) (a : α) :
    (l ++ r).insertIdx l.length a = l ++ a :: r := by
  induction l <;> simp [*]

theorem insert_local (l q r : List α) (a : α) (fits : i ≤ q.length) :
    (l ++ (q ++ r)).insertIdx (l.length + i) a = l ++ (q.insertIdx i a ++ r) := by
  induction l with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.zero_add]
    induction q generalizing i with
    | nil => obtain rfl : i = 0 := Nat.eq_zero_of_le_zero fits; rfl
    | cons x xs ih =>
      cases i
      · rfl
      · simp only [List.cons_append, List.insertIdx_succ_cons]
        rw [ih (Nat.le_of_succ_le_succ fits)]
  | cons x l ih => simp only [List.cons_append, List.length_cons, Nat.succ_add, List.insertIdx_succ_cons, ih]

theorem lookup_local (l q r : List α) {a : α} (at_i : q[i]? = some a) :
    (l ++ (q ++ r))[l.length + i]? = some a := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_i).1, at_i]

theorem erase_local (l q r : List α) (fits : i < q.length) :
    (l ++ (q ++ r)).eraseIdx (l.length + i) = l ++ (q.eraseIdx i ++ r) := by
  rw [List.eraseIdx_append_of_length_le (by omega), Nat.add_sub_cancel_left, List.eraseIdx_append_of_lt_length fits]

def start (p : PortRow) (i id : Nat) (bit : Bool) : PortRow :=
  ⟨p.queue.eraseIdx i, some id, bit, false⟩

def offset (ps : List PortRow) (j : Nat) : Nat := (waiting (ps.take j)).length

theorem found_at (found : ps[j]? = some p) (at_i : p.queue[i]? = some id) :
    (waiting ps)[offset ps j + i]? = some id := by
  obtain ⟨l, r, size, split, _⟩ := focus found
  rw [offset, split, ← size, List.take_left, waiting_eq, waiting_eq, List.flatMap_append, List.flatMap_cons]
  exact lookup_local _ _ _ at_i

theorem start_waiting (found : ps[j]? = some p) (fits : i < p.queue.length) (id : Nat) (bit : Bool) :
    waiting (ps.set j (p.start i id bit)) = (waiting ps).eraseIdx (offset ps j + i) := by
  obtain ⟨l, r, size, split, written⟩ := focus found
  rw [written, offset, split, ← size, List.take_left]
  simp only [waiting_eq, List.flatMap_append, List.flatMap_cons, start]
  exact (erase_local _ _ _ fits).symm

theorem start_service {k : Private T} (layout : k.layout = some ps)
    (found : ps[j]? = some p) (idle : p.busy = none) (i id : Nat) (bit : Bool) :
    committed (ps.set j (p.start i id bit)) = k.engage j id := by
  obtain ⟨l, r, size, split, written⟩ := focus found
  simp only [Private.engage, layout, Private.occupied, Private.before, Option.map_some, Option.getD_some]
  rw [written, split, ← size, List.take_left]
  simp only [committed, List.filterMap_append, List.filterMap_cons, start, idle]
  exact (insert_middle ..).symm

theorem start_views {k : Private T} (layout : k.layout = some ps)
    (found : ps[j]? = some p) (idle : p.busy = none) (i id : Nat) (bit : Bool) (view : Nat → α) :
    (committed (ps.set j (p.start i id bit))).map view =
      ((committed ps).map view).take (k.before j) ++ [view id] ++ ((committed ps).map view).drop (k.before j) := by
  obtain ⟨l, r, size, split, written⟩ := focus found
  simp only [Private.before, layout, Option.map_some, Option.getD_some]
  rw [written, split, ← size, List.take_left]
  simp only [committed, List.filterMap_append, List.filterMap_cons, start, idle, List.map_append, List.map_cons]
  rw [← show ((l.filterMap busy).map view).length = (l.filterMap busy).length from List.length_map view, List.take_left, List.drop_left, List.append_assoc]
  rfl

/-- An acquired or retained CE mark goes exactly between the earlier
    services and the later services. -/
theorem start_marks {k : Private T} (layout : k.layout = some ps)
    (found : ps[j]? = some p) (idle : p.busy = none)
    {queue : List Nat} {pos : Nat} (at_i : queue[pos]? = some id) (unique : (queue ++ committed ps).Nodup)
    (old : Nat → Bool) (i : Nat) (bit : Bool)
    (keeps : (queue.filter old ++ marked ps).contains id = true → bit = true) :
    (queue.eraseIdx pos).filter old ++ marked (ps.set j (p.start i id bit)) =
      k.moveMark j (atService (queue.filter old ++ marked ps) id bit) id := by
  have away : id ∉ marked ps :=
    fun mem => List.disjoint_of_nodup_append unique (List.mem_of_getElem? at_i) (marks_committed _ mem)
  have unchanged : (marked ps).filter (· != id) = marked ps :=
    List.filter_eq_self.mpr fun x mem => bne_iff_ne.mpr fun eq => away (eq ▸ mem)
  have erase : (queue.eraseIdx pos).filter old = (queue.filter old).filter (· != id) := by
    obtain ⟨fits, rfl⟩ := List.getElem?_eq_some_iff.mp at_i
    have uq := (List.nodup_append.mp unique).1
    rw [← List.Nodup.erase_getElem uq pos fits, uq.erase_eq_filter, List.filter_filter, List.filter_filter]
    exact List.filter_congr fun _ _ => Bool.and_comm ..
  let prior := queue.filter old ++ marked ps
  have rest : (atService prior id bit).filter (· != id) = (queue.eraseIdx pos).filter old ++ marked ps := by
    rw [erase, atService]
    split <;> simp [prior, List.filter_append, unchanged]
  have sent : (atService prior id bit).contains id = bit := by
    by_cases mem : id ∈ prior
    · rw [keeps (List.contains_iff_mem.mpr mem)]; simp [atService, mem]
    · cases bit <;> simp [atService, List.contains_iff_mem, mem]
  have priorEq : queue.filter old ++ marked ps = prior := rfl
  simp only [Private.moveMark, layout, priorEq, rest, sent]
  obtain ⟨l, r, size, split, written⟩ := focus found
  rw [written, split, ← size, List.drop_left]
  simp only [marked_eq, List.flatMap_append, List.flatMap_cons, marks, idle, start, Option.toList_none,
    Option.toList_some, List.filter_nil, List.nil_append]
  cases bit
  · simp
  · simp only [ite_true, List.filter_cons, List.filter_nil, List.append_assoc, List.nil_append]
    rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc _ (l.flatMap marks), List.length_append, Nat.add_sub_cancel, insert_middle]
    rw [List.append_assoc]; rfl

end DispatchProof.Model.PortRow
