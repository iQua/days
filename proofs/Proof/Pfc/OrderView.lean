import Proof.Pfc.OrderBuild

/-! Bind all eight physical rings to the queue used by the extracted
selector. The first-eligible theorem allows every possible ring split. -/

namespace PfcControl.Switch.Storage

open Aeneas Aeneas.Std Result RustTime.event RustTime.scalar
open RustTime.scalar.pfc.order (Lane PfcClassOrder)
open LeanGuard.Days.Semantics

variable {K T : Type} {ops : Lane K} {contents : K → List U64}
  {read : ClassRead T} {ctx : T} {left right : Slice PayloadId}
  {o : PfcClassOrder K} {es : List Entry} {cursor : U64}

private theorem Table.lane (table : Table contents o es cursor)
    (rings : Rings ops contents) (fits : es.length ≤ Usize.max) (p : Usize) (h : p.val < 8) :
    ∃ k, PfcClassOrder.lane ops o p = ok k ∧ keys k = classKeys es p.val := by
  obtain ⟨s, get, state⟩ := table.read _ h
  have short : (contents s).length ≤ Usize.max := by
    rw [state, classKeys, List.length_map]
    exact (List.length_filter_le _ _).trans fits
  obtain ⟨l, r, view, eq⟩ := rings.slices s short
  refine ⟨(l, r), ?_, eq.trans state⟩
  simp only [PfcClassOrder.lane, Array.index_usize, Array.getElem?_Usize_eq,
    get, bind_ok, view, uncurry]

theorem Table.split (table : Table contents o es cursor) (rings : Rings ops contents)
    (fits : es.length ≤ Usize.max) (left right : Slice PayloadId) :
    ∃ lanes, pfc.order.Waiting.from_slices ops (left, right) (some o) =
      ok ⟨(left, right), some lanes⟩ ∧ Split lanes es := by
  obtain ⟨k0, run0, view0⟩ := table.lane rings fits 0#usize (by decide)
  obtain ⟨k1, run1, view1⟩ := table.lane rings fits 1#usize (by decide)
  obtain ⟨k2, run2, view2⟩ := table.lane rings fits 2#usize (by decide)
  obtain ⟨k3, run3, view3⟩ := table.lane rings fits 3#usize (by decide)
  obtain ⟨k4, run4, view4⟩ := table.lane rings fits 4#usize (by decide)
  obtain ⟨k5, run5, view5⟩ := table.lane rings fits 5#usize (by decide)
  obtain ⟨k6, run6, view6⟩ := table.lane rings fits 6#usize (by decide)
  obtain ⟨k7, run7, view7⟩ := table.lane rings fits 7#usize (by decide)
  simp only [pfc.order.Waiting.from_slices, bind_ok, run0, run1, run2, run3,
    run4, run5, run6, run7]
  refine ⟨_, rfl, ?_⟩
  intro p h
  have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact view0
  · exact view1
  · exact view2
  · exact view3
  · exact view4
  · exact view5
  · exact view6
  · exact view7

/-- The same resident payloads feed the indexed and unindexed views.
In particular no correspondence between key fronts and eligible packets
is required from the map storing the order. -/
theorem queue_view (rings : Rings ops contents) (order : Option (PfcClassOrder K))
    {xs : List Waiting} (rows : Rows read ctx left right xs) (fits : xs.length ≤ Usize.max)
    (stored : ∀ v ∈ order, ∃ es cursor, Table contents v es cursor ∧ es.map Prod.snd = xs) :
    ∃ q, pfc.order.Waiting.from_slices ops (left, right) order = ok q ∧
      q.order.isSome = order.isSome ∧ QueueView read ctx q xs := by
  cases order with
  | none => exact ⟨_, rfl, rfl, rows, by simp⟩
  | some v =>
    obtain ⟨es, cursor, table, rfl⟩ := stored v rfl
    obtain ⟨lanes, run, split⟩ := table.split rings (by simpa using fits) left right
    refine ⟨_, run, rfl, table.valid.queueView rows ?_⟩
    intro other same
    cases same
    exact split

/-- Interface of the map update at a control arrival. The owner resolves
the queue and reads its map slot once. Otherwise the map and payload ring
can be arbitrary. -/
theorem activation (rings : Rings ops contents)
    {xs : List Waiting} (rows : Rows read ctx left right xs) (deque : xs.length < 2 ^ 63)
    (cursor : U64) (emptyRings : Aeneas.Std.Array K 8#usize)
    (initial : ∀ p : Nat, p < 8 → ∃ k, emptyRings.val[p]? = some k ∧ contents k = [])
    (fifo present : Bool) :
    ∃ need, pfc.order.needed true fifo present = ok need ∧
      (present || need) = (present || fifo) ∧
      (need → ∃ o es, PfcClassOrder.build ops read emptyRings left right ctx = ok (.Ok o) ∧
        Table contents o es cursor ∧ es.map Prod.snd = xs ∧ o.next_seq.val = xs.length) := by
  obtain ⟨need, call, updated⟩ := activate true fifo present true
  exact ⟨need, call, by simpa [SwitchRole.indexed] using updated,
    fun _ => build_table rings rows deque cursor emptyRings initial⟩

/-- A concrete instance for the live witnesses. A ring is represented
by one bounded slice. Appending to an already full slice really fails.
The proof above permits any two-piece representation. -/
def bounded : Lane (Slice U64) where
  append k key :=
    if h : k.val.length < Usize.max then
      ok (Slice.from (k.val ++ [key]) (by simp; omega))
    else fail .maximumSizeExceeded
  take_front k :=
    ok (k.val.head?, Slice.from k.val.tail (by have := k.property; simp; omega))
  slices k := ok (k, Slice.new U64)

theorem bounded_rings : Rings bounded Slice.val := by
  constructor
  · intro k key room
    exact ⟨_, dite_eq_left room, Slice.from_val _ _⟩
  · intro k
    exact ⟨_, rfl, Slice.from_val _ _⟩
  · intro k _
    exact ⟨_, _, rfl, List.append_nil _⟩

end PfcControl.Switch.Storage
