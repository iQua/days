import Proof.Pfc.Controllers
import Proof.Time.Funs
import Proof.Words

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result alloc.vec RustTime.event
open RustTime.scalar.pfc (assign assign_loop0 assign_loop1 assign_loop2)

private theorem read_at (xs : Slice NodeId) (i : Usize) (h : i.val < xs.val.length) :
    xs.index_usize i = ok xs.val[i.val] := by
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

private theorem advance (xs : Slice NodeId) (i : Usize) (h : i.val < xs.val.length) :
    ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  apply Protocols.success (Usize.add_spec (x := i) (y := 1#usize) _)
  exact Nat.le_trans h xs.length_ineq

/-- The search stops at the first controller no smaller than the sender. -/
private theorem lower_bound (xs : Slice NodeId) (c : NodeId) (i : Usize)
    (hi : i.val ≤ xs.val.length) (lt : ∀ x ∈ xs.val.take i.val, x.val < c.val) :
    ∃ k, assign_loop0 xs c i = ok (c, k) ∧ k.val ≤ xs.val.length ∧
      (∀ x ∈ xs.val.take k.val, x.val < c.val) ∧
      ∀ h : k.val < xs.val.length, c.val ≤ xs.val[k.val].val := by
  rw [assign_loop0]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  by_cases h : i.val < xs.val.length
  · simp only [h, ↓reduceIte, read_at xs i h, bind_ok]
    by_cases small : xs.val[i.val].val < c.val
    · obtain ⟨j, add, hj⟩ := advance xs i h
      simp only [small, ↓reduceIte, add, bind_ok]
      apply lower_bound xs c j (by omega)
      rw [hj, List.take_succ_eq_append_getElem h]
      intro x hx
      rcases List.mem_append.mp hx with mem | mem
      · exact lt x mem
      · obtain rfl := List.mem_singleton.mp mem
        exact small
    · exact ⟨i, by simp [small], hi, lt, fun _ => Nat.le_of_not_lt small⟩
  · exact ⟨i, by simp [h], hi, lt, fun h' => False.elim (h h')⟩
termination_by xs.val.length - i.val
decreasing_by omega

private theorem copy_left (xs : Slice NodeId) (k : Usize) (hk : k.val ≤ xs.val.length)
    (acc : Vec NodeId) (i : Usize) (hi : i.val ≤ k.val) (ha : acc.val = xs.val.take i.val) :
    ∃ out, assign_loop1 xs k acc i = ok (out, k) ∧ out.val = xs.val.take k.val := by
  rw [assign_loop1]
  simp only [UScalar.lt_equiv]
  by_cases h : i.val < k.val
  · have bound := Nat.lt_of_lt_of_le h hk
    obtain ⟨a, push, va⟩ := Protocols.success (Vec.push_spec acc xs.val[i.val] (by
      rw [ha, List.length_take]
      have := xs.length_ineq
      omega))
    obtain ⟨j, add, hj⟩ := advance xs i bound
    simp only [h, ↓reduceIte, read_at xs i bound, bind_ok, push, add]
    apply copy_left xs k hk a j (by omega)
    rw [va, ha, hj, List.take_succ_eq_append_getElem bound]
  · have eq : i = k := (UScalar.eq_equiv _ _).mpr (by omega)
    subst i
    exact ⟨acc, by simp, ha⟩
termination_by k.val - i.val
decreasing_by omega

private theorem copy_right (xs : Slice NodeId) (acc : Vec NodeId) (i : Usize)
    (hi : i.val ≤ xs.val.length) (room : acc.val.length + (xs.val.length - i.val) ≤ Usize.max) :
    ∃ out, assign_loop2 xs acc i = ok out ∧ out.val = acc.val ++ xs.val.drop i.val := by
  rw [assign_loop2]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  by_cases h : i.val < xs.val.length
  · obtain ⟨a, push, va⟩ := Protocols.success (Vec.push_spec acc xs.val[i.val] (by omega))
    obtain ⟨j, add, hj⟩ := advance xs i h
    obtain ⟨out, run, val⟩ := copy_right xs a j (by omega) (by
      rw [va, List.length_append, List.length_singleton]
      omega)
    refine ⟨out, by simp only [h, ↓reduceIte, read_at xs i h, bind_ok, push, add, run], ?_⟩
    rw [val, va, hj, List.drop_eq_getElem_cons h, List.append_assoc]
    rfl
  · exact ⟨acc, by simp [h], by simp [List.drop_eq_nil_of_le (by omega : xs.val.length ≤ i.val)]⟩
termination_by xs.val.length - i.val
decreasing_by omega

/-- Skip the matching controller, if present. The untouched suffix consists
of strictly larger controllers. -/
private theorem skip_match (xs : Slice NodeId) (c : NodeId) (k : Usize)
    (hk : k.val ≤ xs.val.length)
    (stop : ∀ h : k.val < xs.val.length, c.val ≤ xs.val[k.val].val)
    (strict : xs.val.Pairwise (fun a b => a.val < b.val)) :
    ∃ b : Bool,
      (if k < xs.len then do
          let x ← xs.index_usize k
          ok (c, decide (x = c))
        else ok (c, false)) = ok (c, b) ∧
      k.val + b.toNat ≤ xs.val.length ∧
      xs.val.drop k.val = (if b then [c] else []) ++ xs.val.drop (k.val + b.toNat) ∧
      ∀ x ∈ xs.val.drop (k.val + b.toNat), c.val < x.val := by
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  by_cases h : k.val < xs.val.length
  · have rest := strict.drop (i := k.val)
    rw [List.drop_eq_getElem_cons h, List.pairwise_cons] at rest
    simp only [h, ↓reduceIte, read_at xs k h, bind_ok]
    by_cases eq : xs.val[k.val] = c
    · subst c
      exact ⟨true, by simp, h, List.drop_eq_getElem_cons h, rest.1⟩
    · have lt := Nat.lt_of_le_of_ne (stop h) (Ne.symm (mt (UScalar.eq_equiv _ _).mpr eq))
      refine ⟨false, by simp [eq], hk, rfl, ?_⟩
      change ∀ x ∈ xs.val.drop k.val, c.val < x.val
      rw [List.drop_eq_getElem_cons h]
      exact List.forall_mem_cons.mpr ⟨lt, fun x hx => Nat.lt_trans lt (rest.1 x hx)⟩
  · refine ⟨false, by simp [h], hk, rfl, ?_⟩
    simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt h)]

private theorem bool_size (b : Bool) :
    (core.convert.num.FromUsizeBool.from b).val = b.toNat := by
  cases b <;> rfl

private theorem insert_if (acc : Vec NodeId) (c : NodeId) (pause : Bool)
    (room : pause = true → acc.val.length < Usize.max) :
    ∃ out, (if pause then acc.push c else ok acc) = ok out ∧
      out.val = acc.val ++ (if pause then [c] else []) := by
  cases pause
  · exact ⟨acc, rfl, by simp⟩
  · exact Protocols.success (Vec.push_spec acc c (room rfl))

/-- A strictly ordered list is determined by the membership law of the
specification. No particular implementation of sorting is needed here. -/
private theorem edit_eq (p : Port) (f : Frame) (left right : List Nat) (b : Bool)
    (eq : p.mask.getD f.header.priority [] =
      left ++ (if b then [f.controller] else []) ++ right)
    (strict : (p.mask.getD f.header.priority []).Pairwise (· < ·))
    (small : ∀ x ∈ left, x < f.controller) (large : ∀ x ∈ right, f.controller < x) :
    left ++ (if f.header.pause then [f.controller] else []) ++ right =
      (f.maskAfter p.mask).getD f.header.priority [] := by
  have sides := strict
  rw [eq, List.pairwise_append, List.pairwise_append] at sides
  have cross : ∀ x ∈ left, ∀ y ∈ right, x < y :=
    fun x hx y hy => Nat.lt_trans (small x hx) (large y hy)
  have sorted : (left ++ (if f.header.pause then [f.controller] else []) ++ right).Pairwise
      (· < ·) := by
    rw [List.append_assoc]
    cases f.header.pause
    · exact List.pairwise_append.mpr ⟨sides.1.1, sides.2.1, cross⟩
    · refine List.pairwise_append.mpr ⟨sides.1.1, List.pairwise_cons.mpr ⟨large, sides.2.1⟩, ?_⟩
      exact fun x hx => List.forall_mem_cons.mpr ⟨small x hx, cross x hx⟩
  refine sorted.eq_of_mem_iff (step_strict .switch p f _ strict) ?_
  intro a
  refine Iff.trans ?_ (step_controller_mem .switch p f a (strict.imp Nat.ne_of_lt)).symm
  have nl : f.controller ∉ left := fun h => Nat.lt_irrefl _ (small _ h)
  have nr : f.controller ∉ right := fun h => Nat.lt_irrefl _ (large _ h)
  by_cases ha : a = f.controller <;> cases b <;> cases f.header.pause <;> simp_all

/-- The list after the edit fits. A controller that is already in it needs no new place. -/
def Room (before : List NodeId) (controller : NodeId) (pause : Bool) : Prop :=
  before.length + pause.toNat ≤ Usize.max + if controller ∈ before then 1 else 0

theorem Room.small {before : List NodeId} {controller : NodeId} {pause : Bool}
    (h : before.length < Usize.max) : Room before controller pause := by
  have := pause.toNat_le
  unfold Room
  omega

/-- The search finds the controller if it is in the list. -/
private theorem found_iff {xs : Slice NodeId} {c : NodeId} {k : Usize} {b : Bool}
    (small : ∀ x ∈ xs.val.take k.val, x.val < c.val)
    (skip : xs.val.drop k.val = (if b then [c] else []) ++ xs.val.drop (k.val + b.toNat))
    (large : ∀ x ∈ xs.val.drop (k.val + b.toNat), c.val < x.val) :
    (if c ∈ xs.val then 1 else 0) = b.toNat := by
  have mem : c ∈ xs.val ↔ c ∈ xs.val.take k.val ∨ c ∈ xs.val.drop k.val := by
    rw [← List.mem_append, List.take_append_drop]
  rw [skip, List.mem_append] at mem
  have nl : c ∉ xs.val.take k.val := fun h => Nat.lt_irrefl _ (small _ h)
  have nr : c ∉ xs.val.drop (k.val + b.toNat) := fun h => Nat.lt_irrefl _ (large _ h)
  cases b <;> simp_all

/-- The generated search and both copy loops terminate and return exactly
the controller list of the updated priority, if the new list fits. -/
theorem assign_refines (p : Port) (f : Frame) (before : Slice NodeId) (controller : NodeId)
    (hbefore : before.val.map (·.val) = p.mask.getD f.header.priority [])
    (hcontroller : controller.val = f.controller)
    (hstrict : (p.mask.getD f.header.priority []).Pairwise (· < ·))
    (hroom : Room before.val controller f.header.pause) :
    ∃ after, assign before controller f.header.pause = ok after ∧
      after.val.map (·.val) = (f.maskAfter p.mask).getD f.header.priority [] := by
  obtain ⟨k, search, hk, small, stop⟩ :=
    lower_bound before controller 0#usize (Nat.zero_le _) (by simp)
  obtain ⟨b, found, fits, skip, large⟩ := skip_match before controller k hk stop
    (List.pairwise_map.mp (hbefore.symm ▸ hstrict))
  have hroom : before.val.length + f.header.pause.toNat ≤ Usize.max + b.toNat := by
    rw [← found_iff small skip large]; exact hroom
  let size := core.convert.num.FromUsizeBool.from
  obtain ⟨n, sub, vn, _⟩ := Protocols.success
    (Usize.sub_spec (x := before.len) (y := size b) (by
      simp only [size, bool_size, Slice.len_val, Slice.length]
      omega))
  obtain ⟨cap, add, _⟩ := Protocols.success
    (Usize.add_spec (x := n) (y := size f.header.pause) (by
      simp only [size, bool_size, Slice.len_val, Slice.length] at vn ⊢
      omega))
  obtain ⟨l, copy, vl⟩ := copy_left before k hk (Vec.with_capacity NodeId cap) 0#usize
    (Nat.zero_le _) rfl
  obtain ⟨mid, ins, vm⟩ := insert_if l controller f.header.pause (fun on => by
    rw [vl, List.length_take]
    rw [on, Bool.toNat_true] at hroom
    omega)
  obtain ⟨j, advanceBy, vj⟩ := Protocols.success
    (Usize.add_spec (x := k) (y := size b) (by
      rw [show (size b).val = _ from bool_size b]; exact Nat.le_trans fits before.length_ineq))
  rw [show (size b).val = _ from bool_size b] at vj
  obtain ⟨out, tail, val⟩ := copy_right before mid j (by omega) (by
    rw [vm, vl, List.length_append, List.length_take]
    have : (if f.header.pause then [controller] else []).length = f.header.pause.toNat := by
      cases f.header.pause <;> rfl
    rw [this]
    omega)
  refine ⟨out, ?_, ?_⟩
  · simp +zetaDelta only [assign, search, bind_ok, uncurry, found, lift, sub, add, copy, ins,
      advanceBy, tail]
  · have mapped (t : Bool) : (if t then [controller] else []).map (·.val) =
        (if t then [f.controller] else []) := by cases t <;> simp [hcontroller]
    rw [val, vm, vl, vj, List.map_append, List.map_append, mapped]
    apply edit_eq p f _ _ b _ hstrict
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hcontroller ▸ small y hy
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hcontroller ▸ large y hy
    · rw [← hbefore]
      have split := List.take_append_drop k.val before.val
      rw [skip, ← List.append_assoc] at split
      exact (congrArg (List.map (fun x : NodeId => x.val)) split).symm.trans
        (by rw [List.map_append, List.map_append, mapped])

/-- **A call that returned had room.** -/
theorem assign_room {before : Slice NodeId} {controller : NodeId} {pause : Bool} {after : Vec NodeId}
    (strict : before.val.Pairwise (fun a b => a.val < b.val))
    (run : assign before controller pause = ok after) : Room before.val controller pause := by
  obtain ⟨k, search, hk, small, stop⟩ :=
    lower_bound before controller 0#usize (Nat.zero_le _) (by simp)
  obtain ⟨b, found, fits, skip, large⟩ := skip_match before controller k hk stop strict
  unfold Room
  rw [found_iff small skip large]
  let size := core.convert.num.FromUsizeBool.from
  obtain ⟨n, sub, vn, _⟩ := Protocols.success
    (Usize.sub_spec (x := before.len) (y := size b) (by
      simp only [size, bool_size, Slice.len_val, Slice.length]
      omega))
  simp only [size, bool_size, Slice.len_val, Slice.length] at vn sub
  simp only [assign, search, bind_ok, uncurry, found, lift, sub] at run
  have add := UScalar.add_equiv n (core.convert.num.FromUsizeBool.from pause)
  cases sum : n + core.convert.num.FromUsizeBool.from pause with
  | ret m =>
    have small := m.hBounds
    rw [sum] at add
    have eq : m.val = n.val + pause.toNat := by rw [add.2.1, bool_size]
    have : m.val ≤ Usize.max := by scalar_tac
    omega
  | vis e k => rw [sum] at run; simp at run
  | div => rw [sum] at run; simp at run

end PfcControl.Switch
