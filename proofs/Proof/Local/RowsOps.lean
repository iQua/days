import Proof.Local.RowsTable

/-! # Operations on a table while some of its rows are in flight -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (same)
open DispatchProof.SwitchArm (ReplyTable replyIn)
open DispatchProof.HostArm.SackTable (inserted)

variable {F G : Rows} {t u v : ReplyTable} {q : event.PayloadId} {r : image.SackReply}

/-- Add the rows of the second message set to the first. The second lookup, when present,
must have succeeded in the table left by the first filter. -/
def Rows.join (F G : Rows) : Rows := fun p => (G p).or (F p)

theorem less_join (F G : Rows) (t : ReplyTable) :
    lessRows G (lessRows F t) = lessRows (Rows.join F G) t := by
  unfold lessRows
  congr 1
  rw [List.filter_filter]
  refine List.filter_congr fun e _ => ?_
  unfold Rows.join
  cases F e.1.val <;> cases G e.1.val <;> rfl

theorem Holding.join (H : Holding F t) (J : Holding G (lessRows F t)) :
    Holding (Rows.join F G) t := by
  refine ⟨H.sorted, fun p r due => ?_⟩
  unfold Rows.join at due
  cases h : G p with
  | none => rw [h] at due; exact H.has p r due
  | some a =>
    rw [h] at due
    cases due
    have found := J.has p _ h
    rw [less_lookup] at found
    split at found <;> first | exact found | cases found

/-- Removing a key outside the flight set commutes with the filter, including an unsuccessful
lookup. This is also the operation inside sender feedback and switch drops. -/
@[agree] theorem Holding.remove (H : Holding F t) (own : F q.val = none) :
    Follow (Calls fun x y => x.1 = y.1 ∧ y.2 = lessRows F x.2 ∧ Holding F x.2)
      (takeReply t q) (takeReply (lessRows F t) q) := by
  rintro ⟨o, u⟩ run -
  have borrow : (core.borrow.Borrow.Blanket.borrow : event.PayloadId → Result event.PayloadId) = ok := rfl
  simp only [takeReply, alloc.collections.btree.map.BTreeMap.remove, Entries.remove, borrow,
    Library.found, Library.others, bind_ok] at run ⊢
  cases same run
  refine ⟨_, rfl, ?_, ?_, List.Pairwise.filter _ H.sorted, fun p r due => ?_⟩
  · exact (show replyIn t q.val = replyIn (lessRows F t) q.val by rw [less_lookup, ite_eq_left own])
  · simp only [lessRows, List.filter_filter, Bool.and_comm]
  · have ne : p ≠ q.val := fun h => by rw [h, own] at due; cases due
    rw [← H.has p r due]
    simp only [replyIn, List.find?_filter]
    congr 2
    funext e
    by_cases eq : e.1.val = p <;> simp [eq, ne]

/-- A successful insertion itself proves that the key was not in flight. -/
theorem Holding.insert (H : Holding F t) (run : putReply t q r = ok (none, u)) :
    putReply (lessRows F t) q r = ok (none, lessRows F u) ∧ Holding F u := by
  have change := inserted run
  have own : F q.val = none := by
    cases h : F q.val with
    | none => rfl
    | some a => cases change.was.symm.trans (H.has _ _ h)
  have sorted := (put_rows run).2 H.sorted
  obtain ⟨v, second⟩ := put_exists (t := lessRows F t) q r (by rw [less_lookup, ite_eq_left own, change.was])
  have next := inserted second
  refine ⟨?_, sorted, fun p a h => ?_⟩
  · have eq : v = lessRows F u := by
      refine rows_ext ((put_rows second).2 (less_sorted F H.sorted)) (less_sorted F sorted) fun p => ?_
      by_cases same : p = q.val
      · subst p; rw [next.now, less_lookup, ite_eq_left own, change.now]
      · rw [next.other p same, less_lookup, less_lookup, change.other p same]
    rwa [← eq]
  · rw [change.other p (fun eq => by rw [eq, own] at h; cases h)]
    exact H.has p a h

/-- After the serial put, hide this key as well. All the other keys are unchanged. -/
theorem Holding.leaves (H : Holding F t) (run : putReply u q r = ok (none, lessRows F t))
    (more : ∀ p, G p = if p = q.val then some r else F p) :
    Holding G t ∧ lessRows G t = u := by
  have found := (inserted run).now
  rw [less_lookup] at found
  split at found
  swap
  · cases found
  refine ⟨⟨H.sorted, fun p a h => ?_⟩, ?_⟩
  · rw [more] at h
    split at h
    · subst_vars; cases h; exact found
    · exact H.has p a h
  · have cut := (put_rows run).1
    simp only [lessRows, List.filter_filter] at cut
    cases u
    dsimp only at cut
    unfold lessRows
    congr 1
    rw [← cut]
    apply List.filter_congr
    intro e _
    rw [more]
    by_cases eq : e.1.val = q.val <;> simp [eq]

/-- Deliver one row in an arbitrary merge order. The output is a list equality. -/
theorem Holding.arrives (H : Holding F t) (due : F q.val = some r)
    (run : putReply (lessRows F t) q r = ok (none, v))
    (less : ∀ p, G p = if p = q.val then none else F p) :
    Holding G t ∧ v = lessRows G t := by
  refine ⟨⟨H.sorted, fun p a h => ?_⟩, ?_⟩
  · rw [less] at h
    split at h
    · cases h
    · exact H.has p a h
  · have change := inserted run
    refine rows_ext ((put_rows run).2 (less_sorted F H.sorted)) (less_sorted G H.sorted) fun p => ?_
    by_cases same : p = q.val
    · subst p; rw [change.now, less_lookup, less, ite_eq_left rfl, ite_eq_left rfl, H.has _ _ due]
    · rw [change.other p same, less_lookup, less_lookup, less, ite_eq_right same]

end LocalProof
