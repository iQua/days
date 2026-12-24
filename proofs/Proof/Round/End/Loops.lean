import Proof.Dispatch.Started
import Proof.Dispatch.Library

/-! # The loops of `cpu/end.rs`

Each function of `cpu/end.rs` has one loop at most: over a slice, or over a map that `pop_last` empties. `Steps f l x y` says what such a loop does: it takes the elements `l`,
one after the other, and `f` makes one step for each. -/

namespace EndCode

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start (bound same next slice_at)

/-- The steps `f` for the elements of the list, one after the other. They take `x` to `y`. -/
inductive Steps {α σ : Type} (f : α → σ → Result σ) : List α → σ → σ → Prop
  | nil (x) : Steps f [] x x
  | cons {a l x y z} (one : f a x = ok y) (rest : Steps f l y z) : Steps f (a :: l) x z

variable {α β σ : Type} {f : α → σ → Result σ}

/-- **A loop over a slice.** -/
theorem over_slice {s : Slice α} {loop : σ → Usize → Result σ}
    (eq : ∀ x i, loop x i = if i < Slice.len s then (do let a ← Slice.index_usize s i; let y ← f a x; let j ← i + 1#usize; loop y j) else ok x) (n : Nat) :
    ∀ {x y : σ} {i : Usize}, s.val.length - i.val = n → loop x i = ok y → Steps f (s.val.drop i.val) x y := by
  induction n with
  | zero =>
    intro x y i size run
    rw [eq, ite_eq_right (by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega)] at run
    cases same run
    rw [List.drop_eq_nil_of_le (by omega)]
    exact .nil _
  | succ n ih =>
    intro x y i size run
    rw [eq, ite_eq_left (by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega)] at run
    obtain ⟨a, read, run⟩ := bound run
    obtain ⟨z, one, run⟩ := bound run
    obtain ⟨j, step, run⟩ := bound run
    have step := next step
    obtain ⟨low, at'⟩ := List.getElem?_eq_some_iff.mp (slice_at read)
    rw [List.drop_eq_getElem_cons low, at', ← step]
    exact .cons one (ih (by omega) run)

/-- **A loop that empties a map** from its last key down. -/
theorem over_map {K V : Type} {ord : core.cmp.Ord K} {f : V → σ → Result σ} {loop : alloc.collections.btree.map.BTreeMap K V alloc.alloc.Global → σ → Result σ}
    (eq : ∀ m x, loop m x = do
      let (o, m') ← alloc.collections.btree.map.BTreeMap.pop_last alloc.alloc.Global.Insts.CoreAllocAllocatorClone ord m
      match o with
      | none => ok x
      | some p => do let y ← f p.2 x; loop m' y) (n : Nat) :
    ∀ {m : alloc.collections.btree.map.BTreeMap K V alloc.alloc.Global} {x y : σ}, m.entries.length = n → loop m x = ok y →
      Steps f (m.entries.reverse.map (·.2)) x y := by
  induction n with
  | zero =>
    intro m x y size run
    have none' := List.eq_nil_of_length_eq_zero size
    rw [eq] at run
    simp only [alloc.collections.btree.map.BTreeMap.pop_last, none', List.getLast?_nil, bind_ok] at run
    cases same run
    rw [none']; exact .nil _
  | succ n ih =>
    intro m x y size run
    obtain ⟨front, last, is⟩ : ∃ front last, m.entries = front ++ [last] := ⟨_, _, (List.dropLast_append_getLast (List.ne_nil_of_length_eq_add_one size)).symm⟩
    rw [eq] at run
    simp only [alloc.collections.btree.map.BTreeMap.pop_last, is, List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat, bind_ok] at run
    obtain ⟨z, one, run⟩ := bound run
    rw [is, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]
    exact .cons one (ih (by rw [is] at size; simpa using size) run)

/-- The steps push to a list. -/
theorem Steps.pushes {f : α → alloc.vec.Vec β → Result (alloc.vec.Vec β)} {out : α → List β} {l : List α} {x y : alloc.vec.Vec β} (steps : Steps f l x y)
    (one : ∀ a ∈ l, ∀ x y, f a x = ok y → y.val = x.val ++ out a) : y.val = x.val ++ l.flatMap out := by
  induction steps with
  | nil => simp
  | cons step _ ih =>
    rw [ih fun a mem => one a (List.mem_cons_of_mem _ mem), one _ List.mem_cons_self _ _ step, List.flatMap_cons, List.append_assoc]

theorem pushed {x y : alloc.vec.Vec β} {b : β} (run : alloc.vec.Vec.push x b = ok y) : y.val = x.val ++ [b] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · cases same run; simp
  · simp at run

/-- `append` puts the second list behind the first. -/
theorem appended {x y y' : alloc.vec.Vec β} {z : alloc.vec.Vec β} (run : alloc.vec.Vec.append alloc.alloc.Global x y = ok (z, y')) : z.val = x.val ++ y.val := by
  unfold alloc.vec.Vec.append sliceOf at run
  split at run
  · simp only [bind_ok] at run; cases same run; exact Slice.from_val _ _
  · simp at run

/-! ## Sets of packets -/

abbrev PacketSet := alloc.collections.btree.set.BTreeSet event.PayloadId alloc.alloc.Global

private theorem placed {k : event.PayloadId} : ∀ {es out : List (event.PayloadId × Unit)}, Entries.place event.PayloadId.Insts.CoreCmpOrd.cmp k () es = ok out → out.Perm ((k, ()) :: es)
  | [], out, run => by cases same run; exact .refl _
  | (t, w) :: es, out, run => by
    unfold Entries.place at run
    rw [DispatchProof.Library.compared] at run
    obtain ⟨o, eq, run⟩ := bound run
    cases o with
    | lt => cases same run; exact .refl _
    | _ =>
      obtain ⟨tail, go, run⟩ := bound run
      cases same run
      exact ((placed go).cons _).trans (.swap ..)

/-- The step from `r` to `r'` adds the packets `ids`. -/
def Refers (ids : List event.PayloadId) (r r' : PacketSet) : Prop := ∀ q, q ∈ r'.entries ↔ q ∈ ids ∨ q ∈ r.entries

theorem Refers.trans {a b : List event.PayloadId} {r s t : PacketSet} (one : Refers a r s) (two : Refers b s t) : Refers (a ++ b) r t := fun q => by
  rw [two, one, List.mem_append]; tauto

theorem inserted {s s' : PacketSet} {b : Bool} {k : event.PayloadId}
    (run : alloc.collections.btree.set.BTreeSet.insert alloc.alloc.Global.Insts.CoreAllocAllocatorClone event.PayloadId.Insts.CoreCmpOrd s k = ok (b, s')) : Refers [k] s s' := by
  unfold alloc.collections.btree.set.BTreeSet.insert Entries.insert at run
  have units (q : event.PayloadId) : (q, ()) ∈ s.units ↔ q ∈ s.entries := by simp [alloc.collections.btree.set.BTreeSet.units]
  intro q
  rw [List.mem_singleton, ← units]
  rcases DispatchProof.Library.split k s.units with ⟨none', _⟩ | ⟨before, t, w, after, some', is, eq, _⟩
  · rw [none'] at run
    simp only [bind_ok] at run
    obtain ⟨⟨_, es⟩, go, run⟩ := bound run
    obtain ⟨out, place, go⟩ := bound go
    cases same go
    cases same run
    have := placed place
    simp only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨u, mem⟩; simpa using this.mem_iff.mp mem
    · exact fun mem => ⟨(), this.mem_iff.mpr (by simpa using mem)⟩
  · rw [some'] at run
    simp only [bind_ok] at run
    cases same run
    obtain rfl : t = k := UScalar.eq_of_val_eq eq
    rw [is]
    simp
    tauto

theorem contained {s : PacketSet} {b : Bool} {k : event.PayloadId}
    (run : alloc.collections.btree.set.BTreeSet.contains alloc.alloc.Global.Insts.CoreAllocAllocatorClone (core.borrow.Borrow.Blanket event.PayloadId)
      event.PayloadId.Insts.CoreCmpOrd event.PayloadId.Insts.CoreCmpOrd s k = ok b) : b = true ↔ k ∈ s.entries := by
  unfold alloc.collections.btree.set.BTreeSet.contains at run
  obtain ⟨o, look, run⟩ := bound run
  cases same (look.symm.trans (DispatchProof.Library.found k s.units))
  cases same run
  rw [Option.isSome_map, List.find?_isSome]
  constructor
  · rintro ⟨e, mem, is⟩
    obtain ⟨q, inside, rfl⟩ := List.mem_map.mp mem
    obtain rfl : q = k := UScalar.eq_of_val_eq (by simpa using is)
    exact inside
  · exact fun mem => ⟨(k, ()), List.mem_map_of_mem mem, by simp⟩

/-- The steps add packets to a set. -/
theorem Steps.refers {f : α → PacketSet → Result PacketSet} {ids : α → List event.PayloadId} {l : List α} {r r' : PacketSet} (steps : Steps f l r r')
    (one : ∀ a r r', f a r = ok r' → Refers (ids a) r r') : Refers (l.flatMap ids) r r' := by
  induction steps with
  | nil => intro q; simp
  | cons step _ ih => rw [List.flatMap_cons]; exact (one _ _ _ step).trans ih

end EndCode
