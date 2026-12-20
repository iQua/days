import Proof.Wfq.Mask

/-! The first class with an uncontrolled bypass wins over the global
departure check. Each remaining nonzero class costs one departure,
regardless of how many bits its mask contains. -/
namespace WfqProof.History

open Aeneas Aeneas.Std Result RustTime RustTime.validate WfqSpec alloc.vec

abbrev Reply := core.result.Result (Option (Vec U8)) wfq.BypassRefusal

def project : Reply → Except WfqSpec.Refusal (Option (List Mask))
  | .Err (.Uncontrolled c) => .error (.uncontrolled c.val)
  | .Err (.Departures n) => .error (.departures n.val)
  | .Ok out => .ok (out.map fun v => v.val.map mask)

def supplied (busy : Option Resident) (c : Nat) :=
  busy.any (fun x => x.classId == c && !x.older)

def Latest (busy : Option Resident) (latest : Option Usize) : Prop :=
  ∀ i : Usize, latest = some i ↔ supplied busy i.val = true

private theorem matched {busy : Option Resident} {latest : Option Usize} (h : Latest busy latest)
    (i : Usize) :
    (match (generalizing := false) latest with
     | none => ok false
     | some c => if c = i then ok true else ok false) = ok (supplied busy i.val) := by
  have test := h i
  cases latest <;> cases e : supplied busy i.val <;> simp [e] at test ⊢ <;> simp [test]

private def missing (busy : Option Resident) (waiting : List Resident) (c : Nat) :=
  outstanding busy c (skipped busy waiting c)

private def bad (busy : Option Resident) (waiting : List Resident)
    (controlled : Nat → Bool) (c : Nat) := violation controlled (skipped busy waiting c)

private def needed (masks : List Mask) := (masks.filter (· != 0)).length

private theorem enough {pre : List Mask} {d : U64} {i : Usize} (size : pre.length = i.val)
    (count : d.val = needed pre) (room : i.val < Usize.max) : d.val + (1#u64).val ≤ U64.max := by
  have h := List.length_filter_le (· != 0) pre
  have limit : Usize.max ≤ U64.max := by
    rcases Usize.bounds_eq with p | p <;> simp [p, U32.max_eq, U64.max_eq]
  unfold needed at count
  change d.val + 1 ≤ _
  omega

variable {C : Type} {ctrl : Control C} {ctx : C} {controlled : Nat → Bool}
  {busy : Option Resident} {latest : Option Usize} {waiting : List Resident} {n : Nat}

private theorem verdict {v : Vec U8} {d : U64} (departures : U64)
    (all : (List.range n).find? (bad busy waiting controlled) = none)
    (masks : v.val.map mask = (List.range n).map (missing busy waiting))
    (count : d.val = needed (v.val.map mask)) :
    ∃ r, (if d > departures then ok (.Err (.Departures d) : Reply) else do
      let o ← core.bool.Bool.then_some (d != 0#u64) v
      ok (.Ok o)) = ok r ∧ project r = history n busy waiting controlled departures.val := by
  have badEq := all
  unfold bad violation at badEq
  unfold history
  simp only [badEq, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have amount : ((List.range n).map (missing busy waiting) |>.filter (· != 0)).length =
      d.val := by rw [← masks]; exact count.symm
  unfold missing at amount masks
  rw [amount]
  by_cases over : departures.val < d.val
  · exact ⟨.Err (.Departures d), by simp [gt_iff_lt, UScalar.lt_equiv, over], by rw [ite_eq_left over]; rfl⟩
  · by_cases zero : d = 0#u64
    · exact ⟨.Ok none, by simp [gt_iff_lt, UScalar.lt_equiv, zero, core.bool.Bool.then_some],
        by simp [project, zero]⟩
    · have nz : d.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
      exact ⟨.Ok (some v),
        by simp [gt_iff_lt, UScalar.lt_equiv, over, zero, core.bool.Bool.then_some],
        by simp [project, over, nz, masks]⟩

set_option maxHeartbeats 1300000 in
private theorem check_loop (read : Controls ctrl ctx controlled) (last : Latest busy latest)
    (departures : U64) (pre todo : List Nat) (v : Vec U8) (i : Usize) (d : U64)
    (classes : List.range n = pre ++ todo)
    (passed : pre.find? (bad busy waiting controlled) = none)
    (masks : v.val.map mask =
      pre.map (missing busy waiting) ++ todo.map (skipped busy waiting))
    (pos : i.val = pre.length) (count : d.val = needed (pre.map (missing busy waiting))) :
    ∃ r, wfq.check_loop ctrl v latest ctx departures d i = ok r ∧
      project r = history n busy waiting controlled departures.val := by
  induction todo generalizing pre i d v with
  | nil =>
    simp only [List.append_nil, List.map_nil] at classes masks
    have len : v.val.length = i.val := by
      simpa [pos] using congrArg List.length masks
    rw [wfq.check_loop.eq_def]
    simp only [UScalar.lt_equiv, Vec.len_val, Vec.length, len, lt_self_iff_false, ite_false]
    exact verdict departures (by rw [classes]; exact passed)
      (by rw [classes]; exact masks) (by rw [masks]; exact count)
  | cons c todo ih =>
    have length := congrArg List.length classes
    simp only [List.length_range, List.length_append, List.length_cons] at length
    have here : c = i.val := by
      have idx := List.getElem?_range (i := i.val) (n := n) (by omega)
      rw [classes, pos, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq] at idx
      exact idx.trans pos.symm
    subst c
    have size := congrArg List.length masks
    simp only [List.length_append, List.length_cons, List.length_map] at size
    have inRange : i.val < v.val.length := by omega
    have take : (v.val.map mask)[i.val]? = some (skipped busy waiting i.val) := by
      rw [masks, List.getElem?_append_right (by simp [pos])]
      simp [pos]
    rw [List.getElem?_map] at take
    obtain ⟨m, atI, value⟩ := Option.map_eq_some_iff.mp take
    obtain ⟨j, add, inc⟩ := increment (s := v.slice) (i := i) inRange
    rw [wfq.check_loop.eq_def]
    simp only [UScalar.lt_equiv, Vec.len_val, Vec.length, inRange, ite_true, index atI,
      bind_ok, bne_iff_ne, allowed_refines read, value, add]
    by_cases veto : bad busy waiting controlled i.val = true
    · have fail : violation controlled (skipped busy waiting i.val) = true := veto
      have active : m ≠ 0#u8 := by
        intro eq
        rw [← value, eq, show mask 0#u8 = 0 from rfl, violation_zero] at fail
        contradiction
      have rejected : (List.range n).find? (bad busy waiting controlled) = some i.val := by
        rw [classes, List.find?_append, passed]; simp [veto]
      unfold bad violation at rejected
      refine ⟨.Err (.Uncontrolled i), ?_, ?_⟩
      · simp [active, fail]
      · unfold history
        simp only [rejected]
        rfl
    have step := ih (pre ++ [i.val])
    have classes' : List.range n = (pre ++ [i.val]) ++ todo := by simp [classes]
    have passed' : (pre ++ [i.val]).find? (bad busy waiting controlled) = none := by
      simp [List.find?_append, passed, veto]
    have pos' : j.val = (pre ++ [i.val]).length := by simp [inc, pos]
    have fail : violation controlled (skipped busy waiting i.val) = false := Bool.eq_false_iff.mpr veto
    have advance : ∀ (v' : Vec U8) (d' : U64), v'.val.map mask =
          (pre ++ [i.val]).map (missing busy waiting) ++ todo.map (skipped busy waiting) →
        d'.val = needed ((pre ++ [i.val]).map (missing busy waiting)) →
        ∃ r, wfq.check_loop ctrl v' latest ctx departures d' j = ok r ∧
          project r = history n busy waiting controlled departures.val :=
      fun v' d' next amount => step v' j d' classes' passed' next pos' amount
    by_cases empty : m = 0#u8
    · have zero : skipped busy waiting i.val = 0 := value.symm.trans ((zero_iff m).mp empty)
      have no : missing busy waiting i.val = 0 := by simp [missing, outstanding, zero]
      simp only [empty, ne_eq, not_true_eq_false, ite_false]
      apply advance
      · simp [masks, no, zero]
      · simp [count, needed, no]
    simp only [ite_eq_left empty, ite_true, fail, Bool.not_false]
    conv =>
      enter [1, r, 1, 1, 1]
      equals ok (supplied busy i.val) => exact matched last i
    rw [bind_ok]
    cases eq : supplied busy i.val with
    | true =>
      have no : missing busy waiting i.val = 0 := by
        unfold supplied at eq
        simp [missing, outstanding, eq]
      simp only [ite_true, index_mut atI, bind_ok, uncurry]
      apply advance
      · rw [Vec.set_val_eq, List.map_set, masks,
          List.set_append_right _ _ (by simp [pos])]
        rw [pos] at no
        simp [pos, no, show mask 0#u8 = 0 from rfl]
      · simp [count, needed, no]
    | false =>
      have unchanged : missing busy waiting i.val = skipped busy waiting i.val := by
        unfold supplied at eq
        simp [missing, outstanding, eq]
      have nz : skipped busy waiting i.val ≠ 0 := by rw [← value]; exact mt (zero_iff m).mpr empty
      have room : i.val < Usize.max := inRange.trans_le v.slice.property
      obtain ⟨d', sum, val⟩ := Protocols.success (U64.add_spec (x := d) (y := 1#u64)
        (enough (by rw [List.length_map, pos]) count room))
      simp only [Bool.false_eq_true, ite_false, sum, bind_ok, uncurry]
      apply advance
      · simp [masks, unchanged]
      · change skipped busy waiting i.val ≠ 0#8 at nz
        simp [val, count, needed, unchanged, bne_iff_ne, nz]

theorem check_refines (read : Controls ctrl ctx controlled) (last : Latest busy latest)
    (departures : U64) (v : Vec U8)
    (masks : v.val.map mask = (List.range n).map (skipped busy waiting)) :
    ∃ r, wfq.check ctrl v latest ctx departures = ok r ∧
      project r = history n busy waiting controlled departures.val :=
  check_loop read last departures [] (List.range n) v 0#usize 0#u64 rfl rfl masks rfl rfl

end WfqProof.History
