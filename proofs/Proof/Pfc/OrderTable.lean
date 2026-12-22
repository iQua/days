import Proof.Pfc.StorageService
import Proof.Pfc.SwitchRole

/-! The live FIFO index. Only the three operations on an individual
`VecDeque<u64>` use library contracts. Selection, class addressing,
sequence arithmetic, the persistent writes and all eight reads execute
the generated definitions. -/

namespace PfcControl.Switch.Storage

open Aeneas Aeneas.Std Result RustTime.event RustTime.scalar
open LeanGuard.Days.Semantics
open RustTime.scalar.pfc.order (Lane PfcClassOrder)

/-- Logical contents of one ring. Successful allocation is assumed for
the same nonzero-sized collections as in the queue storage contract. -/
structure Rings {K : Type} (ops : Lane K) (contents : K → List U64) : Prop where
  append : ∀ k key, (contents k).length < Usize.max →
    ∃ k', ops.append k key = ok k' ∧ contents k' = contents k ++ [key]
  pop : ∀ k, ∃ k', ops.take_front k = ok ((contents k).head?, k') ∧
    contents k' = (contents k).tail
  slices : ∀ k, (contents k).length ≤ Usize.max → ∃ left right, ops.slices k = ok (left, right) ∧
    left.val ++ right.val = contents k

/-- The stored class rings are precisely the stable partition of the
physical queue by the priority of its resident packets. -/
structure Table {K : Type} (contents : K → List U64) (o : PfcClassOrder K)
    (es : List Entry) (cursor : U64) : Prop where
  valid : Inv es o.next_seq cursor
  read : ∀ p : Nat, p < 8 → ∃ k, o.classes.val[p]? = some k ∧ contents k = classKeys es p

variable {K : Type} {ops : Lane K} {contents : K → List U64}
  {o : PfcClassOrder K} {es : List Entry} {cursor : U64}

/-- A first PAUSE, or restoring a FIFO already paused, builds once.
An existing order survives all later controller changes. -/
theorem activate (controlled fifo present paused : Bool) :
    ∃ needed, pfc.order.needed controlled fifo present = ok needed ∧
      (present || (paused && needed)) = SwitchRole.indexed (controlled && fifo) present paused := by
  cases controlled <;> cases fifo <;> cases present <;> cases paused <;> exact ⟨_, rfl, rfl⟩

private theorem Table.update (table : Table contents o es cursor)
    (i : Usize) (hi : i.val < 8) (value : K) (next after : U64) (es' : List Entry)
    (valid : Inv es' next after)
    (here : contents value = classKeys es' i.val)
    (other : ∀ p, i.val ≠ p → classKeys es' p = classKeys es p) :
    Table contents ⟨next, o.classes.set i value⟩ es' after := by
  refine ⟨valid, ?_⟩
  intro p hp
  simp only [Array.set_val_eq]
  by_cases same : i.val = p
  · subst p
    exact ⟨value, List.getElem?_set_self (by simpa using hi), here⟩
  · rw [List.getElem?_set_ne same, other p same]
    exact table.read p hp

/-- Admission appends the current key to the physical class of the new
waiter. The queue bound and past service costs pay for the increment. -/
theorem Table.push (table : Table contents o es cursor) (rings : Rings ops contents)
    (deque : es.length < 2 ^ 63) (room : es.length < Usize.max) (w : Waiting) (i : Usize)
    (hi : i.val = w.priority) (bound : w.priority < 8) :
    ∃ o', PfcClassOrder.push ops o i = ok o' ∧ o'.next_seq.val = o.next_seq.val + 1 ∧
      Table contents o' (es ++ [(o.next_seq, w)]) cursor := by
  obtain ⟨next, add, inc, valid, classes⟩ := table.valid.push deque w bound
  have small : i.val < 8 := hi ▸ bound
  obtain ⟨k, get, view⟩ := table.read _ small
  have fits : (contents k).length < Usize.max := by
    rw [view, classKeys, List.length_map]
    exact lt_of_le_of_lt (List.length_filter_le _ _) room
  obtain ⟨k', run, after⟩ := rings.append k o.next_seq fits
  refine ⟨⟨next, o.classes.set i k'⟩, ?_, inc, table.update i small _ _ _ _ valid ?_ ?_⟩
  · simp only [PfcClassOrder.push, Array.index_mut_usize, Array.index_usize,
      Array.getElem?_Usize_eq, get, bind_tc_ok, bind_ok, uncurry, run, add]
  · rw [classes, after, view, ite_eq_left hi.symm]
  · intro p different
    rw [classes, ite_eq_right (by rwa [← hi])]

/-- The selected packet is the first remaining member of its class.
Its physical removal and the class-front write preserve the same table. -/
theorem Table.pop (table : Table contents o es cursor) (rings : Rings ops contents)
    {m : Pfc.PauseMask} {pos : Usize} {id : PayloadId} {after : U64}
    (hit : First m (es.map Prod.snd) 0 (some (pos, id)))
    (spent : cursor.val + 2 ≤ after.val) (i : Usize)
    (priority : ∀ w key, es[pos.val]? = some (key, w) → i.val = w.priority) :
    ∃ key o', PfcClassOrder.pop ops o i = ok (some key, o') ∧ o'.next_seq = o.next_seq ∧
      Table contents o' (es.eraseIdx pos.val) after ∧
      (es.eraseIdx pos.val).map Prod.snd = (es.map Prod.snd).eraseIdx pos.val := by
  obtain ⟨key, w, found, _, front, valid, queue, classes⟩ := table.valid.pop hit spent
  have hi := priority w key found
  have small : i.val < 8 := by
    rw [hi]
    exact table.valid.priority (key, w) (List.mem_of_getElem? found)
  obtain ⟨k, get, view⟩ := table.read _ small
  obtain ⟨k', run, rest⟩ := rings.pop k
  refine ⟨key, ⟨o.next_seq, o.classes.set i k'⟩, ?_, rfl,
    table.update i small _ _ _ _ valid ?_ ?_, queue⟩
  · rw [← hi] at front
    simp only [PfcClassOrder.pop, Array.index_mut_usize, Array.index_usize,
      Array.getElem?_Usize_eq, get, bind_tc_ok, bind_ok, uncurry, run, view, front]
  · rw [classes, rest, view, ite_eq_left hi.symm]
  · intro p different
    rw [classes, ite_eq_right (by rwa [← hi])]

end PfcControl.Switch.Storage
