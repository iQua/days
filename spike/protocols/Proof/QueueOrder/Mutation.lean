import Proof.QueueOrder.Fifo

namespace QueueOrderProof

open Aeneas Aeneas.Std Result
open Protocols (success)
open RustQueueOrder.scalar
open RustQueueOrder.alloc.collections.vec_deque (VecDeque)

def emptyOrder : PfcClassOrder :=
  ⟨0#u64, Aeneas.Std.Array.repeat 8#usize ⟨[]⟩⟩

theorem new_refines :
    PfcClassOrder.new = ok emptyOrder ∧ Tracks emptyOrder [] := by
  refine ⟨?_, .mk .nil (by simp) ?_⟩
  · simp [PfcClassOrder.new, emptyOrder, core.default.DefaultArray.default,
      RustQueueOrder.alloc.collections.vec_deque.VecDequeTGlobal.Insts.CoreDefaultDefault.default]
  · intro i row found
    rw [emptyOrder, Aeneas.Std.Array.repeat_val, List.getElem?_replicate] at found
    split at found
    · cases found
      rfl
    · contradiction

theorem push_refines (q : PfcClassOrder) (i : Usize) (row : Row)
    (found : q.classes.val[i.val]? = some row) (room : q.next_seq.val < U64.max) :
    ∃ next, q.push i = ok next ∧ next.next_seq.val = q.next_seq.val + 1 ∧
      next.classes.val = q.classes.val.set i.val ⟨row.items ++ [q.next_seq]⟩ := by
  obtain ⟨n, add, val⟩ := success (U64.add_spec (x := q.next_seq) (y := 1#u64)
    (by rw [show (1#u64).val = 1 from rfl]; omega))
  refine ⟨⟨n, q.classes.set i ⟨row.items ++ [q.next_seq]⟩⟩, ?_, val, Aeneas.Std.Array.set_val_eq ..⟩
  simp [PfcClassOrder.push, Aeneas.Std.Array.index_mut_usize, Aeneas.Std.Array.index_usize,
    Aeneas.Std.Array.getElem?_Usize_eq, found, VecDeque.push_back, add]

theorem push_overflow (q : PfcClassOrder) (i : Usize)
    (valid : i.val < 8) (full : q.next_seq.val = U64.max) :
    q.push i = fail .integerOverflow := by
  have overflow : q.next_seq + 1#u64 = fail .integerOverflow := by
    change UScalar.tryMk .U64 (q.next_seq.val + (1#u64).val) = _
    rw [full, U64.max_eq]
    rfl
  have bound : i.val < q.classes.val.length := by rwa [class_count]
  simp [PfcClassOrder.push, Aeneas.Std.Array.index_mut_usize, Aeneas.Std.Array.index_usize,
    Aeneas.Std.Array.getElem?_Usize_eq, List.getElem?_eq_getElem bound, VecDeque.push_back, overflow]

theorem pop_refines (q : PfcClassOrder) (i : Usize) (row : Row)
    (found : q.classes.val[i.val]? = some row) :
    ∃ next, q.pop i = ok (row.items.head?, next) ∧ next.next_seq = q.next_seq ∧
      next.classes.val = q.classes.val.set i.val ⟨row.items.tail⟩ := by
  refine ⟨⟨q.next_seq, q.classes.set i ⟨row.items.tail⟩⟩, ?_, rfl, Aeneas.Std.Array.set_val_eq ..⟩
  simp [PfcClassOrder.pop, Aeneas.Std.Array.index_mut_usize, Aeneas.Std.Array.index_usize,
    Aeneas.Std.Array.getElem?_Usize_eq, found, VecDeque.pop_front]

theorem invalid_class (q : PfcClassOrder) (i : Usize) (invalid : 8 ≤ i.val) :
    q.push i = fail .arrayOutOfBounds ∧ q.pop i = fail .arrayOutOfBounds := by
  have bound : q.classes.val.length ≤ i.val := by rwa [class_count]
  simp [PfcClassOrder.push, PfcClassOrder.pop, Aeneas.Std.Array.index_mut_usize,
    Aeneas.Std.Array.index_usize, Aeneas.Std.Array.getElem?_Usize_eq, List.getElem?_eq_none bound]

/-- A further admission uses a fresh key. Selection itself never needs this
    bound and is still correct when the sequence counter has reached MAX. -/
def Fresh (q : PfcClassOrder) (xs : List Entry) : Prop :=
  ∀ x ∈ xs, x.2.val < q.next_seq.val

theorem push_tracks (q : PfcClassOrder) (i : Usize) (xs : List Entry)
    (tracks : Tracks q xs) (fresh : Fresh q xs)
    (valid : i.val < 8) (room : q.next_seq.val < U64.max) :
    ∃ next, q.push i = ok next ∧ next.next_seq.val = q.next_seq.val + 1 ∧
      Tracks next (xs ++ [(i.val, q.next_seq)]) ∧ Fresh next (xs ++ [(i.val, q.next_seq)]) := by
  have bound : i.val < q.classes.val.length := by rwa [class_count]
  have get := List.getElem?_eq_getElem bound
  obtain ⟨next, run, seq, updated⟩ := push_refines q i _ get room
  refine ⟨next, run, seq, .mk ?_ ?_ ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨tracks.ordered, by simp, ?_⟩
    intro x mem y hy
    obtain rfl := List.mem_singleton.mp hy
    exact fresh x mem
  · intro x mem
    rcases List.mem_append.mp mem with old | new
    · exact tracks.valid x old
    · obtain rfl := List.mem_singleton.mp new
      exact valid
  · intro j r found
    rw [updated] at found
    by_cases same : i.val = j
    · subst j
      rw [List.getElem?_set_self bound] at found
      cases found
      simp [tracks.rows _ _ get, rowItems]
    · rw [List.getElem?_set_ne same] at found
      simp [tracks.rows _ _ found, rowItems, same]
  · intro x mem
    rw [seq]
    rcases List.mem_append.mp mem with old | new
    · exact Nat.lt_succ_of_lt (fresh x old)
    · obtain rfl := List.mem_singleton.mp new
      exact Nat.lt_succ_self _

theorem pop_tracks (q : PfcClassOrder) (i : Usize)
    (before after : List Entry) (k : U64)
    (tracks : Tracks q (before ++ (i.val, k) :: after))
    (first : ∀ x ∈ before, x.1 ≠ i.val) :
    ∃ next, q.pop i = ok (some k, next) ∧ next.next_seq = q.next_seq ∧
      Tracks next (before ++ after) := by
  have valid : i.val < 8 := tracks.valid (i.val, k) (by simp)
  have bound : i.val < q.classes.val.length := by rwa [class_count]
  have get := List.getElem?_eq_getElem bound
  have empty : before.filter (fun x => x.1 == i.val) = [] :=
    List.filter_eq_nil_iff.mpr (fun x hx eq => first x hx (beq_iff_eq.mp eq))
  have row : q.classes.val[i.val].items = k :: rowItems after i.val := by
    rw [tracks.rows _ _ get]
    simp [rowItems, empty]
  obtain ⟨next, run, seq, updated⟩ := pop_refines q i _ get
  rw [row, List.head?_cons] at run
  have sub : (before ++ after).Sublist (before ++ (i.val, k) :: after) :=
    (List.Sublist.refl _).append (.cons _ (List.Sublist.refl _))
  refine ⟨next, run, seq, .mk (tracks.ordered.sublist sub)
    (fun x mem => tracks.valid x (sub.subset mem)) ?_⟩
  intro j r found
  rw [updated] at found
  by_cases same : i.val = j
  · subst j
    rw [List.getElem?_set_self bound] at found
    cases found
    simp [row, rowItems, empty]
  · rw [List.getElem?_set_ne same] at found
    simp [tracks.rows _ _ found, rowItems, same]

end QueueOrderProof
