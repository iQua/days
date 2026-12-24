import Proof.Time.Funs

/-! # The binary heap of `OwnerFrontierIndex`

`swap_heap`, `sift_up`, `sift_down` and `restore_heap_at` of the shipped code. Each keeps the entries and the links between the heap and
`index_slot`, and `restore_heap_at` puts an entry that is out of order at one position back in order. -/

namespace HorizonProof

open Aeneas Aeneas.Std Result RustTime

abbrev Index := cpu.OwnerFrontierIndex
abbrev Entry := cpu.FrontierEntry

/-- `a` comes before `b`: it has the earlier time, then the smaller node, then the smaller slot. -/
def Before (a b : Entry) : Prop :=
  a.time_ns.val < b.time_ns.val ∨ a.time_ns.val = b.time_ns.val ∧
    (a.node.val < b.node.val ∨ a.node.val = b.node.val ∧ a.owner_slot.val < b.owner_slot.val)

instance (a b : Entry) : Decidable (Before a b) := inferInstanceAs (Decidable (_ ∨ _))

theorem Before.asymm {a b : Entry} (h : Before a b) : ¬ Before b a := by unfold Before at *; omega
theorem not_before_trans {a b c : Entry} (h : ¬ Before a b) (k : ¬ Before b c) : ¬ Before a c := by unfold Before at *; omega
theorem not_before_self (a : Entry) : ¬ Before a a := by unfold Before; omega

theorem cmp_refines (a b : Entry) : cpu.FrontierEntry.Insts.CoreCmpOrd.cmp a b =
    ok (if Before a b then .lt else if Before b a then .gt else .eq) := by
  simp only [cpu.FrontierEntry.Insts.CoreCmpOrd.cmp, event.NodeId.Insts.CoreCmpOrd.cmp, lift, bind_ok, core.cmp.impls.OrdU64.cmp,
    core.cmp.impls.OrdUsize.cmp, Nat.compare_eq_ite_lt a.owner_slot.val]
  repeat' split
  all_goals simp only [Before, Nat.compare_eq_lt, Nat.compare_eq_eq, Nat.compare_eq_gt] at *
  all_goals omega

theorem lt_refines (a b : Entry) :
    core.cmp.PartialOrd.lt.trait_default cpu.FrontierEntry.Insts.CoreCmpPartialOrdFrontierEntry a b = ok (decide (Before a b)) := by
  simp only [core.cmp.PartialOrd.lt.trait_default, core.cmp.PartialOrd.lt.default, core.cmp.PartialOrd.lt_body,
    cpu.FrontierEntry.Insts.CoreCmpPartialOrdFrontierEntry.partial_cmp, cmp_refines, bind_tc_ok, bind_ok]
  split_ifs <;> simp_all

theorem ge_refines (a b : Entry) :
    core.cmp.PartialOrd.ge.trait_default cpu.FrontierEntry.Insts.CoreCmpPartialOrdFrontierEntry a b = ok (decide (¬ Before a b)) := by
  simp only [core.cmp.PartialOrd.ge.trait_default, core.cmp.PartialOrd.ge.default, core.cmp.PartialOrd.ge_body,
    cpu.FrontierEntry.Insts.CoreCmpPartialOrdFrontierEntry.partial_cmp, cmp_refines, bind_tc_ok, bind_ok]
  split_ifs <;> simp_all

section Vectors

variable {α : Type}

theorem success {β : Type} {m : Result β} {p : β → Prop} (h : WP.spec m p) : ∃ x, m = ok x ∧ p x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis => simp at h
  | div => simp at h

theorem read {v : alloc.vec.Vec α} {i : Usize} {e : α} (h : v.val[i.val]? = some e) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok e := by
  rw [alloc.vec.Vec.index_slice_index]
  simp only [alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq, h]

theorem write {v : alloc.vec.Vec α} {i : Usize} {e : α} (h : v.val[i.val]? = some e) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (e, v.set i) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  simp only [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq, h, bind_tc_ok]

/-- The slice after a swap of two elements. -/
theorem swapped {v : Slice α} {a b : Usize} {e f : α} (ha : v.val[a.val]? = some e) (hb : v.val[b.val]? = some f) :
    ∃ s, core.slice.Slice.swap v a b = ok s ∧ s.val = (v.val.set a.val f).set b.val e := by
  have one : v.index_usize a = ok e := by simp only [Slice.index_usize, Slice.getElem?_Usize_eq, ha]
  have two : v.index_usize b = ok f := by simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hb]
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨lt', _⟩ := List.getElem?_eq_some_iff.mp hb
  obtain ⟨u, first, is⟩ := success (Slice.update_spec v a f lt)
  obtain ⟨w, second, is'⟩ := success (Slice.update_spec u b e (by rw [Slice.length, is, Slice.set_val_eq, List.length_set]; exact lt'))
  refine ⟨w, by simp only [core.slice.Slice.swap, one, two, first, second, bind_tc_ok], ?_⟩
  rw [is', is, Slice.set_val_eq, Slice.set_val_eq]

end Vectors

/-- What the operations of the heap keep: each entry is where `index_slot` says, its slot is active, and an active slot has an entry. The place of
    another slot is `NO_INDEX_SLOT`: `lower` reads the place without looking at `active`. -/
structure Linked (x : Index) : Prop where
  active : x.active.val.length = x.next_time_ns.val.length
  places : x.index_slot.val.length = x.next_time_ns.val.length
  placed : ∀ (i : Nat) (e : Entry), x.heap.val[i]? = some e →
    x.active.val[e.owner_slot.val]? = some true ∧ ∃ p, x.index_slot.val[e.owner_slot.val]? = some p ∧ p.val = i
  live : ∀ s, x.active.val[s]? = some true → ∃ e ∈ x.heap.val, e.owner_slot.val = s
  bare : ∀ s : Nat, x.active.val[s]? = some false → x.index_slot.val[s]? = some cpu.NO_INDEX_SLOT

/-- The entry at `i` does not come before its parent. -/
def Above (l : List Entry) (i : Nat) : Prop :=
  ∀ e f, 0 < i → l[i]? = some e → l[(i - 1) / 2]? = some f → ¬ Before e f

/-- The children of `i` do not come before the parent of `i`. -/
def Bridge (l : List Entry) (i : Nat) : Prop :=
  ∀ j e f, 0 < i → 0 < j → (j - 1) / 2 = i → l[j]? = some e → l[(i - 1) / 2]? = some f → ¬ Before e f

/-- Only the order and the places of the entries may differ. -/
structure Moved (x y : Index) : Prop where
  linked : Linked y
  same : y.heap.val.Perm x.heap.val
  times : y.next_time_ns = x.next_time_ns
  flags : y.active = x.active

theorem Moved.trans {x y z : Index} (a : Moved x y) (b : Moved y z) : Moved x z :=
  ⟨b.linked, b.same.trans a.same, b.times.trans a.times, b.flags.trans a.flags⟩

theorem swap_heap_refines {x : Index} (linked : Linked x) {a b : Usize} {e f : Entry} (ne : a.val ≠ b.val)
    (ha : x.heap.val[a.val]? = some e) (hb : x.heap.val[b.val]? = some f) :
    ∃ y, cpu.OwnerFrontierIndex.swap_heap x a b = ok y ∧ Moved x y ∧
      ∀ i, y.heap.val[i]? = if i = b.val then some e else if i = a.val then some f else x.heap.val[i]? := by
  obtain ⟨s, swap, is⟩ := swapped (v := x.heap.slice) ha hb
  change s.val = (x.heap.val.set a.val f).set b.val e at is
  obtain ⟨lt, atA⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨lt', atB⟩ := List.getElem?_eq_some_iff.mp hb
  obtain ⟨onE, p, slotE, isA⟩ := linked.placed _ _ ha
  obtain ⟨onF, q, slotF, isB⟩ := linked.placed _ _ hb
  have apart : e.owner_slot.val ≠ f.owner_slot.val := fun same => ne (by rw [same, slotF] at slotE; cases slotE; omega)
  have heap (i : Nat) : ((x.heap.val.set a.val f).set b.val e)[i]? =
      if i = b.val then some e else if i = a.val then some f else x.heap.val[i]? := by
    simp only [List.getElem?_set, List.length_set, lt', lt, ite_true]
    grind
  have getA : (⟨s⟩ : alloc.vec.Vec Entry).val[a.val]? = some f := by
    change s.val[a.val]? = _; rw [is, heap, ite_eq_right ne, ite_eq_left rfl]
  have getB : (⟨s⟩ : alloc.vec.Vec Entry).val[b.val]? = some e := by
    change s.val[b.val]? = _; rw [is, heap, ite_eq_left rfl]
  have getP : (x.index_slot.set f.owner_slot a).val[e.owner_slot.val]? = some p := by
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm apart)]; exact slotE
  refine ⟨{ x with heap := ⟨s⟩, index_slot := (x.index_slot.set f.owner_slot a).set e.owner_slot b }, ?_, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, rfl, rfl⟩, ?_⟩
  · simp only [cpu.OwnerFrontierIndex.swap_heap, lift, alloc.vec.Vec.deref_mut, bind_ok, uncurry, swap, read getA, write slotF, read getB, write getP]
  · exact linked.active
  · simpa using linked.places
  · intro i g get
    change s.val[i]? = _ at get
    rw [is, heap] at get
    change x.active.val[g.owner_slot.val]? = some true ∧ ∃ p, ((x.index_slot.set f.owner_slot a).set e.owner_slot b).val[g.owner_slot.val]? = some p ∧ p.val = i
    have := linked.placed i g
    have := linked.placed a.val e ha
    have := linked.placed b.val f hb
    have := linked.places
    rw [alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq]
    grind
  · intro slot on
    obtain ⟨g, mem, is'⟩ := linked.live slot on
    refine ⟨g, ?_, is'⟩
    change g ∈ s.val
    rw [is, ← atA, ← atB]
    exact (List.set_set_perm lt lt').mem_iff.mpr mem
  · intro slot off
    change x.active.val[slot]? = _ at off
    change ((x.index_slot.set f.owner_slot a).set e.owner_slot b).val[slot]? = _
    rw [alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (fun is => by rw [is, off] at onE; cases onE),
      List.getElem?_set_ne (fun is => by rw [is, off] at onF; cases onF)]
    exact linked.bare slot off
  · change s.val.Perm _
    rw [is, ← atA, ← atB]
    exact List.set_set_perm lt lt'
  · intro i
    change s.val[i]? = _
    rw [is, heap]

theorem sift_up_refines {x : Index} (linked : Linked x) {i : Usize} (inside : i.val < x.heap.val.length)
    (order : ∀ j, j ≠ i.val → Above x.heap.val j) (bridge : Bridge x.heap.val i.val) :
    ∃ y, cpu.OwnerFrontierIndex.sift_up x i = ok y ∧ Moved x y ∧ ∀ j, Above y.heap.val j := by
  obtain ⟨n, is⟩ : ∃ n, n = i.val := ⟨_, rfl⟩
  unfold cpu.OwnerFrontierIndex.sift_up
  induction n using Nat.strongRecOn generalizing x i with
  | ind n ih =>
    unfold cpu.OwnerFrontierIndex.sift_up_loop
    by_cases root : i = 0#usize
    · refine ⟨x, by simp [root], ⟨linked, .refl _, rfl, rfl⟩, fun j => ?_⟩
      by_cases at' : j = i.val
      · intro e f pos; exact absurd pos (by simp [at', root])
      · exact order j at'
    · have pos : 0 < i.val := by scalar_tac
      obtain ⟨one, sub, isOne⟩ := success (Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
      obtain ⟨parent, div, isParent⟩ := success (Usize.div_spec one (y := 2#usize) (by simp))
      have isParent : parent.val = (i.val - 1) / 2 := by simp_all
      have inside' : parent.val < x.heap.val.length := by omega
      have getI := List.getElem?_eq_getElem inside
      have getP := List.getElem?_eq_getElem inside'
      generalize x.heap.val[i.val] = e at getI
      generalize x.heap.val[parent.val] = f at getP
      simp only [bne_iff_ne, ne_eq, root, not_false_eq_true, ite_true, sub, div, bind_ok, read getI, read getP, ge_refines]
      by_cases early : Before e f
      · obtain ⟨y, run, moved, at'⟩ := swap_heap_refines linked (a := i) (b := parent) (by omega) getI getP
        simp only [early, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, run, bind_ok]
        have order' : ∀ j, j ≠ parent.val → Above y.heap.val j := by
          intro j ne g h pos' hg hh
          rw [at'] at hg hh
          have := order j; have := bridge j
          have t := @not_before_trans; have s := @Before.asymm; have r := not_before_self
          unfold Above Bridge at *
          grind
        have bridge' : Bridge y.heap.val parent.val := by
          intro j g h pos' pos'' child hg hh
          rw [at'] at hg hh
          have := order j; have := order parent.val
          have t := @not_before_trans; have s := @Before.asymm; have r := not_before_self
          unfold Above Bridge at *
          grind
        obtain ⟨z, run', moved', done⟩ := ih parent.val (by omega) moved.linked (by rw [moved.same.length_eq]; exact inside') order' bridge' rfl
        exact ⟨z, run', moved.trans moved', done⟩
      · refine ⟨x, by simp [early], ⟨linked, .refl _, rfl, rfl⟩, fun j => ?_⟩
        by_cases at' : j = i.val
        · intro g h _ hg hh
          rw [at', getI] at hg; rw [at', ← isParent, getP] at hh
          cases hg; cases hh; exact early
        · exact order j at'

/-- The position of the left child. When `2 * i + 1` does not fit in a word, both are past the end of every vector. -/
theorem left_child (i : Usize) : ∃ two : Usize, core.num.Usize.saturating_mul i 2#usize = ok two ∧
    (core.num.Usize.saturating_add two 1#usize).val = min Usize.max (2 * i.val + 1) := by
  refine ⟨_, rfl, ?_⟩
  have pos : 0 < 2 ^ UScalarTy.Usize.numBits := by positivity
  have max := UScalar.max_USize_eq
  have small (n : Nat) : (⟨BitVec.ofNat _ (min Usize.max n)⟩ : Usize).val = min Usize.max n := by
    have : Usize.max < 2 ^ UScalarTy.Usize.numBits := by rw [← max, UScalar.max]; omega
    simp only [UScalar.val, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [core.num.Usize.saturating_add, UScalar.saturating_add, max, small, small, show (2#usize).val = 2 from rfl, show (1#usize).val = 1 from rfl]
  omega

theorem sift_down_refines {x : Index} (linked : Linked x) {i : Usize} (inside : i.val < x.heap.val.length)
    (order : ∀ j, (j - 1) / 2 ≠ i.val → Above x.heap.val j) (bridge : Bridge x.heap.val i.val) :
    ∃ y, cpu.OwnerFrontierIndex.sift_down x i = ok y ∧ Moved x y ∧ ∀ j, Above y.heap.val j := by
  suffices ∃ y, cpu.OwnerFrontierIndex.sift_down_loop x i = ok (y.heap, y.next_time_ns, y.active, y.index_slot) ∧
      Moved x y ∧ ∀ j, Above y.heap.val j by
    obtain ⟨y, run, rest⟩ := this
    exact ⟨y, by simp only [cpu.OwnerFrontierIndex.sift_down, run, bind_ok, uncurry], rest⟩
  obtain ⟨n, is⟩ : ∃ n, n = x.heap.val.length - i.val := ⟨_, rfl⟩
  induction n using Nat.strongRecOn generalizing x i with
  | ind n ih =>
    unfold cpu.OwnerFrontierIndex.sift_down_loop
    obtain ⟨two, mul, isLeft⟩ := left_child i
    simp only [mul, lift, bind_ok]
    generalize core.num.Usize.saturating_add two 1#usize = left at isLeft
    have bound := x.heap.property
    have len : (alloc.vec.Vec.len x.heap).val = x.heap.val.length := by simp
    by_cases leaf : x.heap.val.length ≤ left.val
    · rw [ite_eq_left (show left ≥ alloc.vec.Vec.len x.heap by scalar_tac)]
      refine ⟨x, rfl, ⟨linked, .refl _, rfl, rfl⟩, fun j => ?_⟩
      by_cases child : (j - 1) / 2 = i.val
      · intro e f pos get
        obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp get
        omega
      · exact order j child
    · rw [ite_eq_right (show ¬ left ≥ alloc.vec.Vec.len x.heap by scalar_tac)]
      have isLeft : left.val = 2 * i.val + 1 := by omega
      obtain ⟨right, add, isRight⟩ := success (Usize.add_spec (x := left) (y := 1#usize) (by have : (1#usize).val = 1 := rfl; omega))
      have isRight : right.val = 2 * i.val + 2 := by have : (1#usize).val = 1 := rfl; omega
      have getL := List.getElem?_eq_getElem (show left.val < x.heap.val.length by omega)
      have getI := List.getElem?_eq_getElem inside
      generalize x.heap.val[left.val] = l at getL
      generalize x.heap.val[i.val] = e at getI
      simp only [add, bind_ok]
      -- The child that is taken is the lesser one.
      obtain ⟨child, c, pick, isChild, getC, least⟩ : ∃ (child : Usize) (c : Entry),
          (if right < alloc.vec.Vec.len x.heap then do
              let fe ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice cpu.FrontierEntry) x.heap right
              let fe1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice cpu.FrontierEntry) x.heap left
              let b ← core.cmp.PartialOrd.lt.trait_default cpu.FrontierEntry.Insts.CoreCmpPartialOrdFrontierEntry fe fe1
              if b then ok right else ok left
            else ok left) = ok child ∧ (child.val = 2 * i.val + 1 ∨ child.val = 2 * i.val + 2) ∧ x.heap.val[child.val]? = some c ∧
          ∀ j g, 0 < j → (j - 1) / 2 = i.val → x.heap.val[j]? = some g → ¬ Before g c := by
        have children : ∀ j, 0 < j → (j - 1) / 2 = i.val → j = left.val ∨ j = right.val := by omega
        by_cases both : right.val < x.heap.val.length
        · have getR := List.getElem?_eq_getElem both
          generalize x.heap.val[right.val] = r at getR
          rw [ite_eq_left (show right < alloc.vec.Vec.len x.heap by rw [UScalar.lt_equiv, len]; exact both)]
          simp only [read getR, read getL, lt_refines, bind_ok]
          by_cases first : Before r l
          · refine ⟨right, r, ite_eq_left (decide_eq_true first), .inr isRight, getR, fun j g pos child get => ?_⟩
            rcases children j pos child with rfl | rfl
            · rw [getL] at get; cases get; exact first.asymm
            · rw [getR] at get; cases get; exact not_before_self _
          · refine ⟨left, l, ite_eq_right (by rw [decide_eq_false first]; exact Bool.false_ne_true), .inl isLeft, getL, fun j g pos child get => ?_⟩
            rcases children j pos child with rfl | rfl
            · rw [getL] at get; cases get; exact not_before_self _
            · rw [getR] at get; cases get; exact first
        · rw [ite_eq_right (show ¬ right < alloc.vec.Vec.len x.heap by rw [UScalar.lt_equiv, len]; exact both)]
          refine ⟨left, l, rfl, .inl isLeft, getL, fun j g pos child get => ?_⟩
          rcases children j pos child with rfl | rfl
          · rw [getL] at get; cases get; exact not_before_self _
          · exact absurd (List.getElem?_eq_some_iff.mp get).1 both
      rw [pick]
      simp only [bind_ok, read getC, read getI, ge_refines]
      by_cases early : Before c e
      · obtain ⟨y, run, moved, at'⟩ := swap_heap_refines linked (a := i) (b := child) (by omega) getI getC
        simp only [early, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, run, bind_ok]
        have inside' : child.val < y.heap.val.length := by
          rw [moved.same.length_eq]; exact (List.getElem?_eq_some_iff.mp getC).1
        have order' : ∀ j, (j - 1) / 2 ≠ child.val → Above y.heap.val j := by
          intro j ne g h pos hg hh
          rw [at'] at hg hh
          have := order j; have := bridge j; have := least j
          have t := @not_before_trans; have s := @Before.asymm; have r := not_before_self
          unfold Above Bridge at *
          grind
        have bridge' : Bridge y.heap.val child.val := by
          intro j g h pos pos' parent hg hh
          rw [at'] at hg hh
          have := order j
          have t := @not_before_trans; have s := @Before.asymm; have r := not_before_self
          unfold Above Bridge at *
          grind
        obtain ⟨z, run', moved', done⟩ := ih (y.heap.val.length - child.val) (by rw [moved.same.length_eq]; omega) moved.linked inside' order' bridge' rfl
        exact ⟨z, run', moved.trans moved', done⟩
      · refine ⟨x, ite_eq_left (decide_eq_true early), ⟨linked, .refl _, rfl, rfl⟩, fun j => ?_⟩
        by_cases child' : (j - 1) / 2 = i.val
        · intro g h pos hg hh
          rw [child', getI] at hh; cases hh
          exact not_before_trans (least j g pos child' hg) early
        · exact order j child'

/-- **One entry out of order is put back in order.** Every other entry is in order with its parent, except that the children of `i`
    are compared with the parent of `i`. -/
theorem restore_heap_at_refines {x : Index} (linked : Linked x) {i : Usize} (inside : i.val < x.heap.val.length)
    (order : ∀ j, j ≠ i.val → (j - 1) / 2 ≠ i.val → Above x.heap.val j) (bridge : Bridge x.heap.val i.val) :
    ∃ y, cpu.OwnerFrontierIndex.restore_heap_at x i = ok y ∧ Moved x y ∧ ∀ j, Above y.heap.val j := by
  unfold cpu.OwnerFrontierIndex.restore_heap_at
  by_cases root : i = 0#usize
  · simp only [root, bne_self_eq_false, Bool.false_eq_true, ite_false]
    subst root
    refine sift_down_refines linked inside (fun j away => ?_) bridge
    by_cases at' : j = (0#usize).val
    · intro e f pos; exact absurd pos (by simp [at'])
    · exact order j at' away
  · have pos : 0 < i.val := by scalar_tac
    obtain ⟨one, sub, isOne⟩ := success (Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
    obtain ⟨parent, div, isParent⟩ := success (Usize.div_spec one (y := 2#usize) (by simp))
    have isParent : parent.val = (i.val - 1) / 2 := by simp_all
    have getI := List.getElem?_eq_getElem inside
    have getP := List.getElem?_eq_getElem (show parent.val < x.heap.val.length by omega)
    generalize x.heap.val[i.val] = e at getI
    generalize x.heap.val[parent.val] = f at getP
    simp only [bne_iff_ne, ne_eq, root, not_false_eq_true, ite_true, sub, div, bind_ok, read getI, read getP, lt_refines]
    by_cases early : Before e f
    · simp only [early, decide_true, ite_true]
      refine sift_up_refines linked inside (fun j ne g h pos' hg hh => ?_) bridge
      by_cases child : (j - 1) / 2 = i.val
      · rw [child, getI] at hh; cases hh
        exact fun first => (bridge j g f pos pos' child hg (isParent ▸ getP)) (by
          have := @not_before_trans; have := @Before.asymm; grind)
      · exact order j ne child g h pos' hg hh
    · simp only [early, decide_false, Bool.false_eq_true, ite_false]
      refine sift_down_refines linked inside (fun j away => ?_) bridge
      by_cases at' : j = i.val
      · intro g h _ hg hh
        rw [at', getI] at hg; rw [at', ← isParent, getP] at hh
        cases hg; cases hh; exact early
      · exact order j at' away

end HorizonProof
