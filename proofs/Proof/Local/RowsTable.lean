import Proof.Local.Rows

/-! # The live reply table, before and after a row moves

The library model stores entries in key order. Equality of the lookups therefore gives equality of the
whole table. This matters at a merge, which can receive several replies in any order. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (same)
open DispatchProof.SwitchArm (ReplyTable replyIn)
open DispatchProof.HostArm.SackTable (inserted removed)

abbrev InOrder (t : ReplyTable) := t.entries.Pairwise (·.1.val < ·.1.val)

abbrev putReply (t : ReplyTable) (q : event.PayloadId) (r : image.SackReply) :=
  alloc.collections.btree.map.BTreeMap.insert alloc.alloc.Global.Insts.CoreAllocAllocatorClone
    event.PayloadId.Insts.CoreCmpOrd t q r

abbrev takeReply (t : ReplyTable) (q : event.PayloadId) :=
  alloc.collections.btree.map.BTreeMap.remove alloc.alloc.Global.Insts.CoreAllocAllocatorClone
    (core.borrow.Borrow.Blanket event.PayloadId) event.PayloadId.Insts.CoreCmpOrd event.PayloadId.Insts.CoreCmpOrd t q

variable {F G : Rows} {t u v : ReplyTable} {q : event.PayloadId} {r : image.SackReply}

theorem less_lookup (F : Rows) (t : ReplyTable) (p : Nat) :
    replyIn (lessRows F t) p = if F p = none then replyIn t p else none := by
  simp only [replyIn, lessRows, List.find?_filter]
  cases h : F p with
  | none =>
    simp only [ite_true]
    congr 2
    funext e
    by_cases eq : e.1.val = p <;> simp [eq, h]
  | some a =>
    rw [List.find?_eq_none.mpr]
    · rfl
    · intro e _
      by_cases eq : e.1.val = p <;> simp [eq, h]

theorem less_sorted (F : Rows) (order : InOrder t) : InOrder (lessRows F t) :=
  List.Pairwise.filter _ order

private theorem present (order : InOrder t) (e : event.PayloadId × image.SackReply) :
    e ∈ t.entries ↔ replyIn t e.1.val = some e.2 := by
  constructor
  · intro mem
    obtain ⟨l, a, eq⟩ := List.append_of_mem mem
    unfold InOrder at order
    rw [eq, List.pairwise_append] at order
    have low : ∀ x ∈ l, x.1.val ≠ e.1.val := fun x m => (order.2.2 x m e List.mem_cons_self).ne
    simp [replyIn, eq, List.find?_append, List.find?_eq_none.mpr (by simpa using low : ∀ x ∈ l, ¬decide (x.1.val = e.1.val) = true)]
  · intro h
    obtain ⟨⟨k, b⟩, found, eq⟩ := Option.map_eq_some_iff.mp h
    have named : k.val = e.1.val := by simpa using List.find?_some found
    have mem := List.mem_of_find?_eq_some found
    rw [show (k, b) = e from Prod.ext (UScalar.eq_of_val_eq named) eq] at mem
    exact mem

theorem rows_ext (a : InOrder t) (b : InOrder u) (look : ∀ p, replyIn t p = replyIn u p) : t = u := by
  have nodup {x : ReplyTable} (s : InOrder x) : x.entries.Nodup :=
    List.Pairwise.imp (fun h e => by subst e; exact lt_irrefl _ h) s
  have perm := (List.perm_ext_iff_of_nodup (nodup a) (nodup b)).mpr
    (fun e => by rw [present a, present b, look])
  have eq := List.Perm.eq_of_pairwise (le := fun x y : event.PayloadId × image.SackReply => x.1.val < y.1.val)
    (fun _ _ _ _ h k => absurd (h.trans k) (lt_irrefl _)) a b perm
  cases t; cases u; cases eq; rfl

/-- The library's insertion places a missing key between its smaller and larger neighbours. -/
private theorem place_order {es fs : List (event.PayloadId × image.SackReply)}
    (absent : ∀ e ∈ es, e.1.val ≠ q.val)
    (run : Entries.place event.PayloadId.Insts.CoreCmpOrd.cmp q r es = ok fs) :
    fs.filter (·.1.val ≠ q.val) = es ∧
    (es.Pairwise (·.1.val < ·.1.val) → fs.Pairwise (·.1.val < ·.1.val)) := by
  induction es generalizing fs with
  | nil => cases same run; simp
  | cons a es ih =>
    obtain ⟨k, b⟩ := a
    have no : k.val ≠ q.val := absent _ List.mem_cons_self
    have rest : ∀ e ∈ es, e.1.val ≠ q.val := fun e m => absent _ (.tail _ m)
    rcases Nat.lt_or_gt_of_ne no with lt | gt
    · simp only [Entries.place, Library.compared, Nat.compare_eq_gt.mpr lt, bind_ok] at run
      obtain ⟨tail, placed, run⟩ := Completion.bound run
      cases same run
      obtain ⟨cut, sorted'⟩ := ih rest placed
      refine ⟨by rw [List.filter_cons_of_pos (by simpa using no), cut], fun order => ?_⟩
      obtain ⟨first, sorted⟩ := List.pairwise_cons.mp order
      refine List.pairwise_cons.mpr ⟨fun e m => ?_, sorted' sorted⟩
      by_cases h : e.1.val = q.val
      · exact h.symm ▸ lt
      · apply first e
        rw [← cut]
        exact List.mem_filter.mpr ⟨m, by simpa using h⟩
    · simp only [Entries.place, Library.compared, Nat.compare_eq_lt.mpr gt, bind_ok] at run
      cases same run
      have keep : es.filter (·.1.val ≠ q.val) = es := List.filter_eq_self.mpr (by simpa using rest)
      refine ⟨by rw [List.filter_cons_of_neg (by simp), List.filter_cons_of_pos (by simpa using no), keep], fun order => List.pairwise_cons.mpr ⟨?_, order⟩⟩
      intro e mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact gt
      · exact lt_trans gt ((List.pairwise_cons.mp order).1 e mem)

/-- Hiding a newly inserted row restores the previous list, including its order. -/
theorem put_rows (run : putReply t q r = ok (none, u)) :
    u.entries.filter (·.1.val ≠ q.val) = t.entries ∧ (InOrder t → InOrder u) := by
  rcases Library.split q t.entries with ⟨split, absent⟩ | ⟨_, _, _, _, split, _⟩
  · obtain ⟨rows, placed, _⟩ := Library.place q r t.entries absent
    simp only [putReply, alloc.collections.btree.map.BTreeMap.insert, Entries.insert, split, placed, bind_ok] at run
    cases same run
    exact place_order absent placed
  · simp [putReply, alloc.collections.btree.map.BTreeMap.insert, Entries.insert, split] at run

theorem put_exists (q : event.PayloadId) (r : image.SackReply) (absent : replyIn t q.val = none) :
    ∃ u, putReply t q r = ok (none, u) := by
  rcases Library.split q t.entries with ⟨split, no⟩ | ⟨l, k, w, a, _, eq, named, no⟩
  · obtain ⟨rows, placed, _⟩ := Library.place q r t.entries no
    simp [putReply, alloc.collections.btree.map.BTreeMap.insert, Entries.insert, split, placed]
  · have gone : l.find? (·.1.val = q.val) = none := List.find?_eq_none.mpr (by simpa using no)
    simp [replyIn, eq, List.find?_append, gone, named] at absent

end LocalProof
