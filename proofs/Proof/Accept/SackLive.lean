import Proof.Dispatch.Ways
import Proof.Dispatch.SackTable
import Proof.Dispatch.PfcChoice

/-! # Collecting SACK blocks and Falcon bitmaps into the same map

A Falcon host contributes its bitmap table first. The validator checks that
each row has zero acknowledged bytes and refuses a second entry for the same
payload. Preserve that information until the packet removes the entry. -/

namespace DispatchProof.Accept.Options

open Aeneas Aeneas.Std Result RustTime Completion SwitchArm
open DispatchProof.Start (optioned)
open DispatchProof.Route (next_step)

abbrev Live := alloc.collections.btree.map.BTreeMap event.PayloadId (event.NodeId × image.SackReply) alloc.alloc.Global

/-- The map has an entry for `k`. -/
def Has {V : Type} (m : alloc.collections.btree.map.BTreeMap event.PayloadId V alloc.alloc.Global) (k : ℕ) : Prop := ∃ e ∈ m.entries, e.1.val = k

theorem has_iff {V : Type} {m : alloc.collections.btree.map.BTreeMap event.PayloadId V alloc.alloc.Global} {k : ℕ} :
    Has m k ↔ m.entries.find? (·.1.val = k) ≠ none := by
  simp [Has, List.find?_eq_none]

/-- A row is still present, with the bitmap check if it came from a Falcon host. -/
def Present (m : Live) (j : ℕ) (bitmap : Bool) : Prop :=
  ∃ e, m.entries.find? (·.1.val = j) = some e ∧ (bitmap = true → e.2.2.is_bitmap = ok true)

def Keeps (m m' : Live) : Prop := ∀ j b, Present m j b → Present m' j b

theorem Keeps.trans {m n p : Live} (a : Keeps m n) (b : Keeps n p) : Keeps m p :=
  fun j flag h => b j flag (a j flag h)

private theorem put {m m' : Live} {k : event.PayloadId} {v : event.NodeId × image.SackReply}
    {o : Option (event.NodeId × image.SackReply)} {bit : Bool}
    (run : alloc.collections.btree.map.BTreeMap.insert alloc.alloc.Global.Insts.CoreAllocAllocatorClone
      event.PayloadId.Insts.CoreCmpOrd m k v = ok (o, m')) (fresh : core.option.Option.is_some o = false)
    (checked : bit = true → v.2.is_bitmap = ok true) : Keeps m m' ∧ Present m' k.val bit := by
  rcases Library.split k m.entries with ⟨split, absent⟩ | ⟨_, _, _, _, split, _⟩
  · obtain ⟨rows, placed, look⟩ := Library.place k v m.entries absent
    simp only [alloc.collections.btree.map.BTreeMap.insert, Entries.insert, split, placed, bind_ok] at run
    cases same run
    refine ⟨fun j b ⟨e, hit, ok'⟩ => ?_, (k, v), by simp [look], checked⟩
    have ne : j ≠ k.val := by
      rintro rfl
      exact absent _ (List.mem_of_find?_eq_some hit) (by simpa using List.find?_some hit)
    exact ⟨e, (look j).trans (by simpa only [ne, ite_false] using hit), ok'⟩
  · simp only [alloc.collections.btree.map.BTreeMap.insert, Entries.insert, split, bind_ok] at run
    cases same run
    simp [core.option.Option.is_some] at fresh

theorem removed {m m' : Live} {k : event.PayloadId} {o : Option (event.NodeId × image.SackReply)}
    (run : alloc.collections.btree.map.BTreeMap.remove alloc.alloc.Global.Insts.CoreAllocAllocatorClone (core.borrow.Borrow.Blanket event.PayloadId)
      event.PayloadId.Insts.CoreCmpOrd event.PayloadId.Insts.CoreCmpOrd m k = ok (o, m')) {j : ℕ} {bit : Bool} (has : Present m j bit) :
    (j = k.val ∧ ∃ owner row, o = some (owner, row) ∧ (bit = true → row.is_bitmap = ok true)) ∨ Present m' j bit := by
  have borrow : (core.borrow.Borrow.Blanket.borrow : event.PayloadId → Result event.PayloadId) = ok := rfl
  simp only [alloc.collections.btree.map.BTreeMap.remove, Entries.remove, borrow, Library.found, Library.others, bind_ok] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (same run)
  obtain ⟨e, found, is⟩ := has
  by_cases eq : j = k.val
  · subst j
    exact .inl ⟨rfl, e.2.1, e.2.2, by rw [found]; rfl, is⟩
  · have keep (l : List (event.PayloadId × (event.NodeId × image.SackReply))) :
        (l.filter (·.1.val ≠ k.val)).find? (·.1.val = j) = l.find? (·.1.val = j) := by
      rw [List.find?_filter]
      congr 1
      funext e
      by_cases same' : e.1.val = j <;> simp [same', eq]
    exact .inr ⟨e, (keep _).trans found, is⟩

private theorem all_from_zero {V : Type} (es : List (event.PayloadId × V)) :
    Entries.cut core.borrow.Borrow.Blanket.borrow event.PayloadId.Insts.CoreCmpOrd.cmp 0#u64 es = ok ([], es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have borrow : (core.borrow.Borrow.Blanket.borrow : event.PayloadId → Result event.PayloadId) e.1 = ok e.1 := rfl
    simp only [Entries.cut, borrow, bind_ok, Library.compared, ih]
    cases c : compare (0#u64 : event.PayloadId).val e.1.val with
    | gt => have := Nat.compare_eq_gt.mp c; simp at this
    | _ => rfl

private def Ascends (previous : Option U64) (l : List (event.PayloadId × image.SackReply)) : Prop :=
  (∀ p ∈ previous, ∀ a ∈ l, p.val < a.1.val) ∧ l.Pairwise (·.1.val < ·.1.val)

private theorem take_run {node : event.NodeId} {bit : Bool} {l : List (event.PayloadId × image.SackReply)}
    {previous : Option U64} {live live' : Live}
    (run : validate.sack.take_loop ⟨l⟩ node live bit previous = ok (true, live')) :
    Keeps live live' ∧ (∀ e ∈ l, Present live' e.1.val bit) ∧ Ascends previous l := by
  induction l generalizing live previous with
  | nil =>
    rw [validate.sack.take_loop] at run
    simp only [alloc.collections.btree.map.Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next, bind_ok, List.head?_nil] at run
    cases same run
    exact ⟨fun _ _ h => h, by simp, by simp, .nil⟩
  | cons e l ih =>
    rw [validate.sack.take_loop] at run
    simp only [alloc.collections.btree.map.Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
      bind_ok, List.head?_cons, List.tail_cons] at run
    have step (check : bit = true → e.2.is_bitmap = ok true) {o mid next}
        (insert : alloc.collections.btree.map.BTreeMap.insert alloc.alloc.Global.Insts.CoreAllocAllocatorClone
          event.PayloadId.Insts.CoreCmpOrd live e.1 (node, e.2) = ok (o, mid))
        (rest : (if core.option.Option.is_some o then ok (false, mid)
          else validate.sack.take_loop ⟨l⟩ node mid bit next) = ok (true, live'))
        (order : next = some e.1 ∧ ∀ p ∈ previous, p.val < e.1.val) :
        Keeps live live' ∧ (∀ a ∈ e :: l, Present live' a.1.val bit) ∧ Ascends previous (e :: l) := by
      split at rest
      · simp at rest
      rename_i fresh
      obtain ⟨before, here⟩ := put insert (by simpa using fresh) check
      obtain ⟨after, all, asc⟩ := ih rest
      refine ⟨before.trans after, ?_, ?_⟩
      · intro a mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact after _ _ here
        · exact all a mem
      · obtain ⟨rfl, above⟩ := order
        obtain ⟨higher, sorted⟩ := asc
        have first := higher e.1 rfl
        refine ⟨fun p mp x mx => ?_, List.pairwise_cons.mpr ⟨first, sorted⟩⟩
        rcases List.mem_cons.mp mx with rfl | mx
        · exact above p mp
        · exact (above p mp).trans (first x mx)
    -- The comparison with the key before, and the rest of the loop.
    have tail (check : bit = true → e.2.is_bitmap = ok true)
        (run : (do
          let (rows2, id1, b) ← match previous with
            | none => ok ((⟨l⟩ : alloc.collections.btree.map.Range event.PayloadId image.SackReply), e.1, false)
            | some last => do
              let b1 ← if last ≥ e.1 then ok true else ok false
              ok (⟨l⟩, e.1, b1)
          if b then ok (false, live)
          else do
            let (o, mid) ← alloc.collections.btree.map.BTreeMap.insert alloc.alloc.Global.Insts.CoreAllocAllocatorClone
              event.PayloadId.Insts.CoreCmpOrd live id1 (node, e.2)
            if core.option.Option.is_some o then ok (false, mid)
            else validate.sack.take_loop rows2 node mid bit (some id1)) = ok (true, live')) :
        Keeps live live' ∧ (∀ a ∈ e :: l, Present live' a.1.val bit) ∧ Ascends previous (e :: l) := by
      cases previous with
      | none =>
        simp only [bind_ok, uncurry, Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨⟨o, mid⟩, insert, run⟩ := bound run
        exact step check insert run ⟨rfl, by simp⟩
      | some p =>
        by_cases bad : p ≥ e.1
        · simp [bad] at run
        simp only [bad, bind_ok, uncurry, Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨⟨o, mid⟩, insert, run⟩ := bound run
        refine step check insert run ⟨rfl, ?_⟩
        intro q eq
        cases eq
        exact (UScalar.lt_equiv _ _).mp (lt_of_not_ge bad)
    cases bit with
    | true =>
      simp only [ite_true] at run
      obtain ⟨b, check, run⟩ := bound run
      cases b with
      | false => simp at run
      | true => exact tail (fun _ => check) run
    | false => exact tail nofun run

theorem taken {node : event.NodeId} {bit : Bool} {table : ReplyTable} {live live' : Live}
    (take : validate.sack.take table node live bit = ok (true, live')) :
    Keeps live live' ∧ (∀ j, Has table j → Present live' j bit) ∧
      table.entries.Pairwise (·.1.val < ·.1.val) := by
  unfold validate.sack.take alloc.collections.btree.map.BTreeMap.range at take
  simp only [core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound, bind_ok, all_from_zero] at take
  obtain ⟨keeps, all, sorted⟩ := take_run take
  exact ⟨keeps, fun j ⟨e, mem, eq⟩ => eq ▸ all e mem, sorted.2⟩

theorem add_run {rows : Option ReplyTable} {node : event.NodeId} {live live' : Live}
    (run : validate.sack.add rows node live = ok (.Ok (), live')) :
    Keeps live live' ∧ ∀ table, rows = some table → (∀ j, Has table j → Present live' j false) ∧ table.entries.Pairwise (·.1.val < ·.1.val) := by
  unfold validate.sack.add at run
  cases rows with
  | none =>
    simp only [bind_ok] at run
    cases same run
    exact ⟨fun _ _ h => h, by simp⟩
  | some table =>
    simp only at run
    obtain ⟨⟨mid, single⟩, one, run⟩ := bound run
    obtain ⟨⟨whole, after⟩, take, one⟩ := bound one
    cases same one
    cases single with
    | false => simp at run
    | true =>
      rw [uncurry] at run
      simp only [↓reduceIte] at run
      cases same run
      obtain ⟨keeps, all⟩ := taken take
      refine ⟨keeps, fun t is => ?_⟩
      cases Option.some.inj is
      exact all

end DispatchProof.Accept.Options
