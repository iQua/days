import Proof.Horizon.Heap

/-! # `OwnerFrontierIndex` is a map with a least entry

The index of a worker (`executor/src/cpu.rs`) stands for a finite map from slots to pending least times (`entries`). `new` is the empty map,
`update` sets or removes one entry, `peek_min` returns the least entry in the order (time, node, slot), and `pop_before` returns and removes
it exactly when its time is below the horizon. No call panics on a valid state, and each call leaves one. -/

namespace HorizonProof

open Aeneas Aeneas.Std Result RustTime

/-- The number of slots, fixed by `new`. -/
def slots (x : Index) : Nat := x.next_time_ns.val.length

/-- **What the index stands for**: for each slot its pending least time, and the node that `update` gave with it. -/
def entries (x : Index) (slot : Nat) : Option (U64 × event.NodeId) :=
  (x.heap.val.find? fun e => e.owner_slot.val = slot).map fun e => (e.time_ns, e.node)

/-- The state between two calls: the links hold, and no entry comes before its parent in the heap. -/
structure Valid (x : Index) : Prop extends Linked x where
  order : ∀ i, Above x.heap.val i

/-- `o` is the least entry of the map `m`, or `m` is empty. -/
def Least (m : Nat → Option (U64 × event.NodeId)) : Option Entry → Prop
  | none => ∀ slot, m slot = none
  | some e => m e.owner_slot.val = some (e.time_ns, e.node) ∧
      ∀ f : Entry, m f.owner_slot.val = some (f.time_ns, f.node) → ¬ Before f e

/-- The least entry is unique. -/
theorem Least.eq {m : Nat → Option (U64 × event.NodeId)} {o : Option Entry} {e : Entry} (least : Least m o)
    (is : Least m (some e)) : o = some e := by
  cases o with
  | none => exact absurd (least e.owner_slot.val) (by rw [is.1]; simp)
  | some f =>
    have one := least.2 e is.1
    have two := is.2 f least.1
    unfold Before at one two
    cases e
    cases f
    simp only [Option.some.injEq, cpu.FrontierEntry.mk.injEq, UScalar.eq_equiv] at *
    omega

/-- Entries with the same slot are at the same position. -/
theorem Linked.once {x : Index} (linked : Linked x) {i j : Nat} {e f : Entry} (hi : x.heap.val[i]? = some e) (hj : x.heap.val[j]? = some f)
    (same : e.owner_slot.val = f.owner_slot.val) : i = j := by
  obtain ⟨_, p, atI, isI⟩ := linked.placed i e hi
  obtain ⟨_, q, atJ, isJ⟩ := linked.placed j f hj
  rw [same, atJ] at atI; cases atI; omega

theorem Linked.entry {x : Index} (linked : Linked x) {e : Entry} (mem : e ∈ x.heap.val) :
    entries x e.owner_slot.val = some (e.time_ns, e.node) := by
  unfold entries
  cases found : x.heap.val.find? fun f => f.owner_slot.val = e.owner_slot.val with
  | none => exact absurd (List.find?_eq_none.mp found e mem) (by simp)
  | some f =>
    have same : f.owner_slot.val = e.owner_slot.val := by simpa using List.find?_some found
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some found)
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp mem
    cases linked.once hi hj same
    rw [hi] at hj; cases hj; rfl

theorem Linked.entries_iff {x : Index} (linked : Linked x) (e : Entry) :
    entries x e.owner_slot.val = some (e.time_ns, e.node) ↔ e ∈ x.heap.val := by
  refine ⟨fun is => ?_, linked.entry⟩
  unfold entries at is
  obtain ⟨f, found, eq⟩ := Option.map_eq_some_iff.mp is
  have same : f.owner_slot.val = e.owner_slot.val := by simpa using List.find?_some found
  have : f = e := by
    cases f; cases e
    simp only [Prod.mk.injEq] at eq
    simp only [cpu.FrontierEntry.mk.injEq]
    exact ⟨eq.1, eq.2, UScalar.eq_equiv _ _ |>.mpr same⟩
  exact this ▸ List.mem_of_find?_eq_some found

theorem entries_none {x : Index} {slot : Nat} (no : ∀ e ∈ x.heap.val, e.owner_slot.val ≠ slot) : entries x slot = none := by
  unfold entries
  rw [List.find?_eq_none.mpr (by simpa using no)]; rfl

/-- The map is read off the entries of the heap, in any order. -/
theorem Linked.entries_eq {x : Index} (linked : Linked x) {m : Nat → Option (U64 × event.NodeId)}
    (some' : ∀ e ∈ x.heap.val, m e.owner_slot.val = some (e.time_ns, e.node))
    (none' : ∀ slot, (∀ e ∈ x.heap.val, e.owner_slot.val ≠ slot) → m slot = none) : entries x = m := by
  funext slot
  by_cases has : ∃ e ∈ x.heap.val, e.owner_slot.val = slot
  · obtain ⟨e, mem, rfl⟩ := has
    rw [linked.entry mem, some' e mem]
  · have no : ∀ e ∈ x.heap.val, e.owner_slot.val ≠ slot := fun e mem is => has ⟨e, mem, is⟩
    rw [entries_none no, none' slot no]

theorem Moved.entries {x y : Index} (moved : Moved x y) (linked : Linked x) : entries y = entries x :=
  moved.linked.entries_eq (fun _ mem => linked.entry (moved.same.mem_iff.mp mem))
    fun _ no => entries_none fun e mem => no e (moved.same.mem_iff.mpr mem)

theorem Moved.slots {x y : Index} (moved : Moved x y) : slots y = slots x := by unfold HorizonProof.slots; rw [moved.times]

/-- The first entry of the heap is the least one. -/
theorem Valid.root {x : Index} (valid : Valid x) {first : Entry} (at' : x.heap.val[0]? = some first) :
    ∀ (i : Nat) (e : Entry), x.heap.val[i]? = some e → ¬ Before e first := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro e get
    by_cases root : i = 0
    · subst root; rw [at'] at get; cases get; exact not_before_self _
    · have inside := (List.getElem?_eq_some_iff.mp get).1
      have parent := List.getElem?_eq_getElem (show (i - 1) / 2 < x.heap.val.length by omega)
      exact not_before_trans (valid.order i e _ (by omega) get parent) (ih _ (by omega) _ parent)

theorem Valid.least {x : Index} (valid : Valid x) : Least (entries x) x.heap.val.head? := by
  cases first : x.heap.val.head? with
  | none =>
    rw [List.head?_eq_none_iff] at first
    exact fun slot => entries_none (by simp [first])
  | some e =>
    have at' : x.heap.val[0]? = some e := by rw [← List.head?_eq_getElem?]; exact first
    refine ⟨valid.entry (List.mem_of_getElem? at'), fun f is => ?_⟩
    obtain ⟨i, get⟩ := List.mem_iff_getElem?.mp ((valid.entries_iff f).mp is)
    exact valid.root at' i f get

/-- A slot that is not active leaves room for one more entry. -/
theorem Linked.room {x : Index} (linked : Linked x) {slot : Nat} (off : x.active.val[slot]? = some false) :
    x.heap.val.length < slots x := by
  have nodup : (x.heap.val.map fun e => e.owner_slot.val).Nodup := by
    rw [List.nodup_iff_getElem?_ne_getElem?]
    intro i j lt inside same
    simp only [List.getElem?_map] at same
    rw [List.length_map] at inside
    rw [List.getElem?_eq_getElem (by omega : i < _), List.getElem?_eq_getElem inside] at same
    exact absurd (linked.once (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem inside) (Option.some.inj same)) (by omega)
  have fresh : slot ∉ x.heap.val.map fun e => e.owner_slot.val := by
    intro mem
    obtain ⟨e, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨i, get⟩ := List.mem_iff_getElem?.mp inside
    rw [(linked.placed i e get).1] at off; cases off
  have all : (slot :: x.heap.val.map fun e => e.owner_slot.val) ⊆ List.range (slots x) := by
    intro s mem
    rw [List.mem_range, slots, ← linked.active]
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (List.getElem?_eq_some_iff.mp off).1
    · obtain ⟨e, inside, rfl⟩ := List.mem_map.mp mem
      obtain ⟨i, get⟩ := List.mem_iff_getElem?.mp inside
      exact (List.getElem?_eq_some_iff.mp (linked.placed i e get).1).1
  have := (List.nodup_cons.mpr ⟨fresh, nodup⟩).subperm all |>.length_le
  simp at this
  omega

theorem pop_last {v : alloc.vec.Vec Entry} {front : List Entry} {last : Entry} (is : v.val = front ++ [last]) :
    ∃ w, RustTime.alloc.vec.Vec.pop Aeneas.Std.alloc.alloc.Global v = ok (some last, w) ∧ w.val = front := by
  have run : RustTime.alloc.vec.Vec.pop Aeneas.Std.alloc.alloc.Global v = ok (v.val.getLast?, _) := rfl
  exact ⟨_, run.trans (by rw [show v.val.getLast? = some last by simp [is]]), by
    change (Slice.from v.val.dropLast _).val = front
    rw [Slice.from_val, is, List.dropLast_concat]⟩

/-- The map after the entry of one slot has left the heap. -/
theorem Linked.without {x y : Index} (linked : Linked x) (after : Linked y) {slot : Nat}
    (keeps : ∀ g : Entry, g ∈ y.heap.val ↔ g ∈ x.heap.val ∧ g.owner_slot.val ≠ slot) :
    entries y = Function.update (entries x) slot none := by
  refine after.entries_eq (fun g mem => ?_) fun s no => ?_
  · obtain ⟨mem, ne⟩ := (keeps g).mp mem
    rw [Function.update_of_ne ne, linked.entry mem]
  · by_cases same : s = slot
    · rw [same, Function.update_self]
    · rw [Function.update_of_ne same]
      exact entries_none fun g mem is => no g ((keeps g).mpr ⟨mem, is ▸ same⟩) is

/-- `remove_at` takes out the entry at a live position, and nothing else. -/
theorem remove_at_refines {x : Index} (valid : Valid x) {i : Usize} {e : Entry} (get : x.heap.val[i.val]? = some e) :
    ∃ y, cpu.OwnerFrontierIndex.remove_at x i = ok (e, y) ∧ Valid y ∧ slots y = slots x ∧
      entries y = Function.update (entries x) e.owner_slot.val none := by
  have inside := (List.getElem?_eq_some_iff.mp get).1
  obtain ⟨front, last, is⟩ : ∃ front last, x.heap.val = front ++ [last] :=
    ⟨_, _, (List.dropLast_append_getLast (List.ne_nil_of_length_pos (by omega))).symm⟩
  have size : x.heap.val.length = front.length + 1 := by rw [is]; simp
  have at' (j : Nat) : x.heap.val[j]? = if j < front.length then front[j]? else if j = front.length then some last else none := by
    rw [is, List.getElem?_append]
    split_ifs <;> grind
  obtain ⟨w, pop, isW⟩ := pop_last is
  obtain ⟨onE, p, slotE, isI⟩ := valid.placed _ _ get
  have getLast : x.heap.val[front.length]? = some last := by rw [at']; simp
  obtain ⟨onL, q, slotL, isQ⟩ := valid.placed _ _ getLast
  have len : (alloc.vec.Vec.len w).val = front.length := by simp [isW]
  unfold cpu.OwnerFrontierIndex.remove_at
  simp only [read get, pop, bind_ok, uncurry, core.option.Option.expect, ofOption, write onE, write slotE]
  by_cases more : i.val < front.length
  · have getW : w.val[i.val]? = some e := by rw [isW]; rw [at', ite_eq_left more] at get; exact get
    have apart : last.owner_slot.val ≠ e.owner_slot.val := fun same => by
      have := valid.once getLast get same; omega
    have slotL' : (x.index_slot.set e.owner_slot cpu.NO_INDEX_SLOT).val[last.owner_slot.val]? = some q := by
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm apart)]; exact slotL
    rw [ite_eq_left (show i < alloc.vec.Vec.len w by rw [UScalar.lt_equiv, len]; exact more)]
    simp only [write getW, write slotL', bind_ok, uncurry]
    obtain ⟨y, made⟩ : ∃ y : Index, y = { x with
        heap := w.set i last, active := x.active.set e.owner_slot false,
        index_slot := (x.index_slot.set e.owner_slot cpu.NO_INDEX_SLOT).set last.owner_slot i } := ⟨_, rfl⟩
    rw [← made]
    have times : y.next_time_ns = x.next_time_ns := by rw [made]
    have heap (j : Nat) : y.heap.val[j]? = if j = i.val then some last else if j < front.length then x.heap.val[j]? else none := by
      rw [made]; change (w.set i last).val[j]? = _
      rw [alloc.vec.Vec.set_val_eq, isW, at', List.getElem?_set]
      grind
    have flags : y.active.val = x.active.val.set e.owner_slot.val false := by rw [made]; exact alloc.vec.Vec.set_val_eq ..
    have spots : y.index_slot.val = (x.index_slot.val.set e.owner_slot.val cpu.NO_INDEX_SLOT).set last.owner_slot.val i := by
      rw [made]; change ((x.index_slot.set _ _).set _ _).val = _; rw [alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq]
    have keeps (g : Entry) : g ∈ y.heap.val ↔ g ∈ x.heap.val ∧ g.owner_slot.val ≠ e.owner_slot.val := by
      simp only [List.mem_iff_getElem?, heap]
      constructor
      · rintro ⟨j, atJ⟩
        by_cases hole : j = i.val
        · rw [ite_eq_left hole] at atJ; cases atJ; exact ⟨⟨_, getLast⟩, apart⟩
        · rw [ite_eq_right hole] at atJ
          have atJ : x.heap.val[j]? = some g := by split_ifs at atJ; exact atJ
          exact ⟨⟨j, atJ⟩, fun same => hole (valid.once atJ get same)⟩
      · rintro ⟨⟨j, atJ⟩, ne⟩
        have hole : j ≠ i.val := fun same => ne (by rw [same, get] at atJ; cases atJ; rfl)
        have below := (List.getElem?_eq_some_iff.mp atJ).1
        by_cases inner : j < front.length
        · exact ⟨j, by rw [ite_eq_right hole, ite_eq_left inner]; exact atJ⟩
        · rw [show j = front.length by omega, getLast] at atJ; cases atJ
          exact ⟨i.val, ite_eq_left rfl⟩
    have linked : Linked y := by
      refine ⟨by rw [flags, times, List.length_set]; exact valid.active, by rw [spots, times, List.length_set, List.length_set]; exact valid.places, ?_, ?_⟩
      · intro j g atJ
        have ne := ((keeps g).mp (List.mem_of_getElem? atJ)).2
        rw [heap] at atJ
        rw [flags, spots, List.getElem?_set_ne (Ne.symm ne)]
        by_cases hole : j = i.val
        · rw [ite_eq_left hole] at atJ; cases atJ
          exact ⟨onL, i, List.getElem?_set_self (by rw [List.length_set]; exact (List.getElem?_eq_some_iff.mp slotL).1), hole.symm⟩
        · rw [ite_eq_right hole] at atJ
          split_ifs at atJ with inner
          have other : last.owner_slot.val ≠ g.owner_slot.val := fun same => by have := valid.once getLast atJ same; omega
          rw [List.getElem?_set_ne other, List.getElem?_set_ne (Ne.symm ne)]
          exact valid.placed j g atJ
      · intro slot on
        rw [flags, List.getElem?_set] at on
        split_ifs at on with same
        · cases on
        obtain ⟨g, mem, is⟩ := valid.live slot on
        exact ⟨g, (keeps g).mpr ⟨mem, is ▸ Ne.symm same⟩, is⟩
    have insideY : i.val < y.heap.val.length := (List.getElem?_eq_some_iff.mp ((heap i.val).trans (ite_eq_left rfl))).1
    obtain ⟨z, run, moved, order⟩ := restore_heap_at_refines linked insideY (fun j ne away g h pos hg hh => by
        rw [heap] at hg hh
        have := valid.order j g h pos
        grind) (fun j g h pos pos' child hg hh => by
        rw [heap] at hg hh
        have := valid.order j g e pos'
        have := valid.order i.val e h pos
        have := @not_before_trans
        grind)
    refine ⟨z, by rw [run]; simp only [bind_ok], ⟨moved.linked, order⟩, by rw [moved.slots, slots, times]; rfl, ?_⟩
    rw [moved.entries linked]
    exact valid.without linked keeps
  · rw [ite_eq_right (show ¬ i < alloc.vec.Vec.len w by rw [UScalar.lt_equiv, len]; exact more)]
    have isLast : i.val = front.length := by omega
    rw [isLast, getLast] at get; cases get
    obtain ⟨y, made⟩ : ∃ y : Index, y = { x with
        heap := w, active := x.active.set e.owner_slot false, index_slot := x.index_slot.set e.owner_slot cpu.NO_INDEX_SLOT } := ⟨_, rfl⟩
    rw [← made]
    have times : y.next_time_ns = x.next_time_ns := by rw [made]
    have heap (j : Nat) : y.heap.val[j]? = if j < front.length then x.heap.val[j]? else none := by
      rw [made]; change w.val[j]? = _; rw [isW, at']; grind
    have flags : y.active.val = x.active.val.set e.owner_slot.val false := by rw [made]; exact alloc.vec.Vec.set_val_eq ..
    have spots : y.index_slot.val = x.index_slot.val.set e.owner_slot.val cpu.NO_INDEX_SLOT := by rw [made]; exact alloc.vec.Vec.set_val_eq ..
    have keeps (g : Entry) : g ∈ y.heap.val ↔ g ∈ x.heap.val ∧ g.owner_slot.val ≠ e.owner_slot.val := by
      simp only [List.mem_iff_getElem?, heap]
      constructor
      · rintro ⟨j, atJ⟩
        split_ifs at atJ with inner
        exact ⟨⟨j, atJ⟩, fun same => by have := valid.once atJ getLast same; omega⟩
      · rintro ⟨⟨j, atJ⟩, ne⟩
        have hole : j ≠ front.length := fun same => ne (by rw [same, getLast] at atJ; cases atJ; rfl)
        have below := (List.getElem?_eq_some_iff.mp atJ).1
        exact ⟨j, by rw [ite_eq_left (by omega)]; exact atJ⟩
    have linked : Linked y := by
      refine ⟨by rw [flags, times, List.length_set]; exact valid.active, by rw [spots, times, List.length_set]; exact valid.places, ?_, ?_⟩
      · intro j g atJ
        have ne := ((keeps g).mp (List.mem_of_getElem? atJ)).2
        rw [heap] at atJ
        split_ifs at atJ with inner
        rw [flags, spots, List.getElem?_set_ne (Ne.symm ne), List.getElem?_set_ne (Ne.symm ne)]
        exact valid.placed j g atJ
      · intro slot on
        rw [flags, List.getElem?_set] at on
        split_ifs at on with same
        · cases on
        obtain ⟨g, mem, is⟩ := valid.live slot on
        exact ⟨g, (keeps g).mpr ⟨mem, is ▸ Ne.symm same⟩, is⟩
    refine ⟨y, rfl, ⟨linked, fun j g h pos hg hh => ?_⟩, by rw [slots, times]; rfl, valid.without linked keeps⟩
    rw [heap] at hg hh
    split_ifs at hg hh
    exact valid.order j g h pos hg hh

/-- The map after the entry of one slot has been set. -/
theorem Linked.with {x y : Index} (linked : Linked x) (after : Linked y) {new : Entry}
    (keeps : ∀ g : Entry, g ∈ y.heap.val ↔ g = new ∨ g ∈ x.heap.val ∧ g.owner_slot.val ≠ new.owner_slot.val) :
    entries y = Function.update (entries x) new.owner_slot.val (some (new.time_ns, new.node)) := by
  refine after.entries_eq (fun g mem => ?_) fun s no => ?_
  · rcases (keeps g).mp mem with rfl | ⟨mem, ne⟩
    · rw [Function.update_self]
    · rw [Function.update_of_ne ne, linked.entry mem]
  · have ne : s ≠ new.owner_slot.val := fun is => no new ((keeps new).mpr (.inl rfl)) is.symm
    rw [Function.update_of_ne ne]
    exact entries_none fun g mem is => no g ((keeps g).mpr (.inr ⟨mem, is ▸ ne⟩)) is

/-! ## The calls -/

/-- **`new` is the empty map.** -/
theorem new_refines (n : Usize) :
    ∃ x, cpu.OwnerFrontierIndex.new n = ok x ∧ Valid x ∧ slots x = n.val ∧ entries x = fun _ => none := by
  obtain ⟨times, runT, isT, _⟩ := success (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 n rfl)
  obtain ⟨on, runA, isA, _⟩ := success (alloc.vec.from_elem_global_spec core.clone.CloneBool false n rfl)
  obtain ⟨places, runP, isP, _⟩ := success (alloc.vec.from_elem_global_spec core.clone.CloneUsize cpu.NO_INDEX_SLOT n rfl)
  have empty : (alloc.vec.Vec.with_capacity cpu.FrontierEntry n).val = [] := rfl
  unfold cpu.OwnerFrontierIndex.new
  simp only [runT, runA, runP, bind_ok]
  refine ⟨_, rfl, ⟨⟨by simp [isA, isT], by simp [isP, isT], fun i e get => ?_, fun s active => ?_⟩, fun i e f _ get => ?_⟩,
    by simp [slots, isT], funext fun s => entries_none fun e mem => ?_⟩
  · simp [empty] at get
  · simp [isA, List.getElem?_replicate] at active
  · simp [empty] at get
  · simp [empty] at mem

/-- **`update` sets or removes the entry of one slot.** It refuses a slot that does not exist, and then it changes nothing. -/
theorem update_refines {x : Index} (valid : Valid x) (slot : Usize) (node : event.NodeId) (next : Option event.EventKey) (probes : U64) :
    ∃ r y probes', cpu.OwnerFrontierIndex.update x slot node next probes = ok (r, y, probes') ∧ Valid y ∧ slots y = slots x ∧
      if slot.val < slots x then r = .Ok () ∧ entries y = Function.update (entries x) slot.val (next.map fun key => (key.time_ns, node))
      else r = .Err (.UnknownNode node) ∧ y = x := by
  unfold cpu.OwnerFrontierIndex.update
  simp only [lift, bind_ok]
  have len : (alloc.vec.Vec.len x.next_time_ns).val = slots x := by simp [slots]
  by_cases inside : slot.val < slots x
  · rw [ite_eq_right (show ¬ slot ≥ alloc.vec.Vec.len x.next_time_ns by rw [ge_iff_le, UScalar.le_equiv, len]; omega)]
    simp only [inside, ite_true]
    have getT := List.getElem?_eq_getElem (show slot.val < x.next_time_ns.val.length from inside)
    obtain ⟨on, getA⟩ : ∃ on, x.active.val[slot.val]? = some on :=
      ⟨_, List.getElem?_eq_getElem (show slot.val < x.active.val.length by rw [valid.active]; exact inside)⟩
    obtain ⟨i, getP⟩ : ∃ i, x.index_slot.val[slot.val]? = some i :=
      ⟨_, List.getElem?_eq_getElem (show slot.val < x.index_slot.val.length by rw [valid.places]; exact inside)⟩
    simp only [read getA, bind_ok]
    cases on with
    | true =>
      obtain ⟨e, mem, isSlot⟩ := valid.live slot.val getA
      obtain ⟨k, getE⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨_, p, atP, isK⟩ := valid.placed k e getE
      rw [isSlot, getP] at atP; cases atP
      rw [← isK] at getE
      simp only [ite_true]
      cases next with
      | none =>
        obtain ⟨y, run, good, size, is⟩ := remove_at_refines valid getE
        refine ⟨_, y, _, by simp only [read getP, run, bind_ok, uncurry]; rfl, good, size, rfl, ?_⟩
        rw [is, isSlot]; rfl
      | some key =>
        have length := (List.getElem?_eq_some_iff.mp getE).1
        obtain ⟨y, made⟩ : ∃ y : Index, y = { x with
            heap := x.heap.set i ⟨key.time_ns, node, slot⟩, next_time_ns := x.next_time_ns.set slot key.time_ns } := ⟨_, rfl⟩
        simp only [write getT, read getP, write getE, bind_ok, uncurry]
        rw [← made]
        have heap (j : Nat) : y.heap.val[j]? = if j = i.val then some ⟨key.time_ns, node, slot⟩ else x.heap.val[j]? := by
          rw [made]; change (x.heap.set i _).val[j]? = _; rw [alloc.vec.Vec.set_val_eq, List.getElem?_set]; grind
        have times : y.next_time_ns.val.length = x.next_time_ns.val.length := by
          rw [made]; change (x.next_time_ns.set _ _).val.length = _; rw [alloc.vec.Vec.set_val_eq, List.length_set]
        have flags : y.active = x.active := by rw [made]
        have spots : y.index_slot = x.index_slot := by rw [made]
        have keeps (g : Entry) : g ∈ y.heap.val ↔ g = ⟨key.time_ns, node, slot⟩ ∨ g ∈ x.heap.val ∧ g.owner_slot.val ≠ slot.val := by
          simp only [List.mem_iff_getElem?, heap]
          constructor
          · rintro ⟨j, atJ⟩
            by_cases hole : j = i.val
            · rw [ite_eq_left hole] at atJ; cases atJ; exact .inl rfl
            · rw [ite_eq_right hole] at atJ
              exact .inr ⟨⟨j, atJ⟩, fun same => hole (valid.once atJ getE (same.trans isSlot.symm))⟩
          · rintro (rfl | ⟨⟨j, atJ⟩, ne⟩)
            · exact ⟨i.val, ite_eq_left rfl⟩
            · exact ⟨j, by rw [ite_eq_right fun hole => ne (by rw [hole, getE] at atJ; cases atJ; exact isSlot)]; exact atJ⟩
        have linked : Linked y := by
          refine ⟨by rw [flags, times]; exact valid.active, by rw [spots, times]; exact valid.places, fun j g atJ => ?_, fun s on => ?_⟩
          · rw [heap] at atJ
            rw [flags, spots]
            split_ifs at atJ with hole
            · cases atJ; exact ⟨getA, i, getP, hole.symm⟩
            · exact valid.placed j g atJ
          · rw [flags] at on
            obtain ⟨g, mem, is⟩ := valid.live s on
            by_cases same : s = slot.val
            · exact ⟨_, (keeps _).mpr (.inl rfl), same.symm⟩
            · exact ⟨g, (keeps g).mpr (.inr ⟨mem, is ▸ same⟩), is⟩
        obtain ⟨z, run, moved, order⟩ := restore_heap_at_refines (x := y) (i := i) linked
          (List.getElem?_eq_some_iff.mp ((heap i.val).trans (ite_eq_left rfl))).1 (fun j ne away g h pos hg hh => by
            rw [heap, ite_eq_right ne] at hg; rw [heap, ite_eq_right away] at hh
            exact valid.order j g h pos hg hh) (fun j g h pos pos' child hg hh => by
            rw [heap, ite_eq_right (by omega)] at hg hh
            exact not_before_trans (valid.order j g e pos' hg (child ▸ getE)) (valid.order i.val e h pos getE hh))
        refine ⟨_, z, _, by rw [run, bind_ok], ⟨moved.linked, order⟩, by rw [moved.slots, slots, times]; rfl, rfl, ?_⟩
        rw [moved.entries linked]
        exact valid.with linked keeps
    | false =>
      have idle : ∀ e ∈ x.heap.val, e.owner_slot.val ≠ slot.val := fun e mem is => by
        obtain ⟨j, get⟩ := List.mem_iff_getElem?.mp mem
        have on := (valid.placed j e get).1
        rw [is, getA] at on; cases on
      simp only [Bool.false_eq_true, ite_false]
      cases next with
      | none =>
        refine ⟨_, x, _, rfl, valid, rfl, rfl, (Function.update_eq_self_iff.mpr (entries_none fun e mem is => ?_).symm).symm⟩
        exact idle e mem is
      | some key =>
        have room := valid.room getA
        obtain ⟨v, push, isV⟩ := success (alloc.vec.Vec.push_spec x.heap (⟨key.time_ns, node, slot⟩ : Entry)
          (by have := x.next_time_ns.property; unfold slots at room; omega))
        obtain ⟨y, made⟩ : ∃ y : Index, y = { x with
            heap := v, next_time_ns := x.next_time_ns.set slot key.time_ns, active := x.active.set slot true,
            index_slot := x.index_slot.set slot (alloc.vec.Vec.len x.heap) } := ⟨_, rfl⟩
        simp only [write getT, write getA, push, write getP, bind_ok, uncurry]
        rw [← made]
        have lenH : (alloc.vec.Vec.len x.heap).val = x.heap.val.length := by simp
        have heap : y.heap.val = x.heap.val ++ [⟨key.time_ns, node, slot⟩] := by rw [made]; exact isV
        have times : y.next_time_ns.val.length = x.next_time_ns.val.length := by
          rw [made]; change (x.next_time_ns.set _ _).val.length = _; rw [alloc.vec.Vec.set_val_eq, List.length_set]
        have flags : y.active.val = x.active.val.set slot.val true := by rw [made]; exact alloc.vec.Vec.set_val_eq ..
        have spots : y.index_slot.val = x.index_slot.val.set slot.val (alloc.vec.Vec.len x.heap) := by rw [made]; exact alloc.vec.Vec.set_val_eq ..
        have keeps (g : Entry) : g ∈ y.heap.val ↔ g = ⟨key.time_ns, node, slot⟩ ∨ g ∈ x.heap.val ∧ g.owner_slot.val ≠ slot.val := by
          rw [heap, List.mem_append, List.mem_singleton]
          exact ⟨fun h => h.elim (fun mem => .inr ⟨mem, idle g mem⟩) .inl, fun h => h.elim .inr fun h => .inl h.1⟩
        have old {j : Nat} {g : Entry} (atJ : y.heap.val[j]? = some g) (ne : j ≠ x.heap.val.length) : x.heap.val[j]? = some g := by
          have := (List.getElem?_eq_some_iff.mp atJ).1
          rw [heap, List.length_append, List.length_singleton] at this
          rwa [heap, List.getElem?_append_left (by omega)] at atJ
        have linked : Linked y := by
          refine ⟨by rw [flags, times, List.length_set]; exact valid.active, by rw [spots, times, List.length_set]; exact valid.places,
            fun j g atJ => ?_, fun s on => ?_⟩
          · rw [flags, spots]
            by_cases last : j = x.heap.val.length
            · rw [heap, last, List.getElem?_concat_length] at atJ; cases atJ
              exact ⟨List.getElem?_set_self (List.getElem?_eq_some_iff.mp getA).1, _,
                List.getElem?_set_self (List.getElem?_eq_some_iff.mp getP).1, lenH.trans last.symm⟩
            · have atJ := old atJ last
              have ne : slot.val ≠ g.owner_slot.val := fun same => idle g (List.mem_of_getElem? atJ) same.symm
              rw [List.getElem?_set_ne ne, List.getElem?_set_ne ne]
              exact valid.placed j g atJ
          · rw [flags] at on
            by_cases same : s = slot.val
            · exact ⟨_, (keeps _).mpr (.inl rfl), same.symm⟩
            · rw [List.getElem?_set_ne (Ne.symm same)] at on
              obtain ⟨g, mem, is⟩ := valid.live s on
              exact ⟨g, (keeps g).mpr (.inr ⟨mem, is ▸ same⟩), is⟩
        obtain ⟨z, run, moved, order⟩ := sift_up_refines (x := y) (i := alloc.vec.Vec.len x.heap) linked
          (by rw [lenH, heap, List.length_append, List.length_singleton]; omega) (fun j ne g h pos hg hh => by
            have := (List.getElem?_eq_some_iff.mp hg).1
            rw [heap, List.length_append, List.length_singleton] at this
            exact valid.order j g h pos (old hg (by omega)) (old hh (by omega))) (fun j g h pos pos' child hg hh => by
            have := (List.getElem?_eq_some_iff.mp hg).1
            rw [heap, List.length_append, List.length_singleton] at this
            omega)
        refine ⟨_, z, _, by rw [run, bind_ok], ⟨moved.linked, order⟩, by rw [moved.slots, slots, times]; rfl, rfl, ?_⟩
        rw [moved.entries linked]
        exact valid.with linked keeps
  · rw [ite_eq_left (show slot ≥ alloc.vec.Vec.len x.next_time_ns by rw [ge_iff_le, UScalar.le_equiv, len]; omega)]
    simp only [inside, ite_false]
    exact ⟨_, _, _, rfl, valid, rfl, rfl, rfl⟩

theorem peek {x : Index} (pops probes : U64) :
    ∃ probes', cpu.OwnerFrontierIndex.peek_min x pops probes = ok (x.heap.val.head?, x, pops, probes') := by
  unfold cpu.OwnerFrontierIndex.peek_min RustTime.core.slice.Slice.first
  simp only [bind_ok, lift, show (alloc.vec.Vec.deref x.heap).val = x.heap.val from Slice.from_val ..]
  cases x.heap.val.head? <;>
    simp only [RustTime.core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      RustTime.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- **`peek_min` returns the least entry**, and it does not change the index. -/
theorem peek_min_refines {x : Index} (valid : Valid x) (pops probes : U64) :
    ∃ o probes', cpu.OwnerFrontierIndex.peek_min x pops probes = ok (o, x, pops, probes') ∧ Least (entries x) o := by
  obtain ⟨probes', run⟩ := peek (x := x) pops probes
  exact ⟨_, _, run, valid.least⟩

/-- **`pop_before` returns the least entry and removes it, exactly when its time is below the horizon.** Otherwise it returns `None` and
    changes nothing. -/
theorem pop_before_refines {x : Index} (valid : Valid x) (horizon : U128) (pops probes : U64) :
    ∃ least o y pops' probes', Least (entries x) least ∧
      cpu.OwnerFrontierIndex.pop_before x horizon pops probes = ok (o, y, pops', probes') ∧ Valid y ∧ slots y = slots x ∧
      match least with
      | none => o = none ∧ y = x
      | some e =>
        if e.time_ns.val < horizon.val then o = some e ∧ entries y = Function.update (entries x) e.owner_slot.val none
        else o = none ∧ y = x := by
  obtain ⟨probes', run⟩ := peek (x := x) pops probes
  refine ⟨x.heap.val.head?, ?_⟩
  have least := valid.least
  unfold cpu.OwnerFrontierIndex.pop_before
  simp only [run, bind_ok, uncurry]
  cases first : x.heap.val.head? with
  | none =>
    simp only [RustTime.core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      RustTime.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    exact ⟨_, _, _, _, first ▸ least, rfl, valid, rfl, rfl, rfl⟩
  | some e =>
    have get : x.heap.val[(0#usize).val]? = some e := by rw [show (0#usize).val = 0 from rfl, ← List.head?_eq_getElem?]; exact first
    have wide : (core.convert.num.FromU128U64.from e.time_ns).val = e.time_ns.val := core.convert.num.FromU128U64.from_val_eq _
    simp only [RustTime.core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok, lift]
    by_cases early : e.time_ns.val < horizon.val
    · rw [ite_eq_right (show ¬ core.convert.num.FromU128U64.from e.time_ns ≥ horizon by rw [ge_iff_le, UScalar.le_equiv, wide]; omega)]
      obtain ⟨y, run, good, size, is⟩ := remove_at_refines valid get
      refine ⟨_, y, _, _, first ▸ least, by simp only [run, bind_ok, uncurry]; rfl, good, size, ?_⟩
      rw [ite_eq_left early]
      exact ⟨rfl, is⟩
    · rw [ite_eq_left (show core.convert.num.FromU128U64.from e.time_ns ≥ horizon by rw [ge_iff_le, UScalar.le_equiv, wide]; omega)]
      refine ⟨_, _, _, _, first ▸ least, rfl, valid, rfl, ?_⟩
      rw [ite_eq_right early]
      exact ⟨rfl, rfl⟩

end HorizonProof
