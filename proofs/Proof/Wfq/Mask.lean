import Proof.Wfq.Classes

/-! Validation uses an eight-bit mask. The control check quantifies
over its set bits. A route can discharge a missing departure only at
a priority outside that bypassed set. -/
namespace WfqProof.History

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.validate WfqSpec

abbrev Control (C : Type) := core.ops.function.Fn C U8 Bool

def mask (m : U8) : Mask := m.bv

theorem zero_iff (m : U8) : m = 0#u8 ↔ mask m = 0 :=
  U8.eq_equiv_bv_eq m 0#u8

theorem shift (p : U8) (small : p.val < 8) :
    ∃ m, 1#u8 <<< p = ok m ∧ mask m = bit p.val := by
  obtain ⟨m, run, _, eq⟩ := Protocols.success (U8.ShiftLeft_spec 1#u8 p small)
  exact ⟨m, run, eq⟩

theorem update {α : Type} {xs : Slice α} {i : Usize} {x : α}
    (found : xs.val[i.val]? = some x) (y : α) :
    Slice.update xs i y = ok (xs.set i y) := by
  obtain ⟨out, run, eq⟩ := Protocols.success
    (Slice.update_spec xs i y (List.getElem?_eq_some_iff.mp found).choose)
  exact eq ▸ run

private theorem set_bit (m : Mask) (p : Nat) (small : p < 8) :
    m &&& bit p ≠ 0 ↔ m.getLsbD p = true := by
  constructor
  · intro nonzero
    by_contra missing
    apply nonzero
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    by_cases eq : i = p
    · simp [eq, Bool.eq_false_iff.mpr missing]
    · have lt : i < p ∨ 0 < i - p := by omega
      rcases lt with lt | lt
      · simp [bit, lt]
      · simp [bit, ne_of_gt lt]
  · intro hit zero
    have eq := congrArg (fun x : Mask => x.getLsbD p) zero
    simp [bit, small] at eq
    simp [small, eq] at hit

def violation (controlled : Nat → Bool) (m : Mask) :=
  (List.range 8).any fun i => m.getLsbD i && !controlled i

@[simp] theorem violation_zero (controlled : Nat → Bool) : violation controlled 0 = false := by
  simp [violation]

variable {C : Type} {ctrl : Control C} {ctx : C} {controlled : Nat → Bool}

def Controls (ctrl : Control C) (ctx : C) (controlled : Nat → Bool) : Prop :=
  ∀ p : U8, p.val < 8 → ctrl.call ctx p = ok (controlled p.val)

private theorem allowed_loop (read : Controls ctrl ctx controlled) (m p : U8) :
    wfq.allowed_loop ctrl m ctx p =
      ok (!((List.range' p.val (8 - p.val)).any fun i =>
        (mask m).getLsbD i && !controlled i)) := by
  rw [wfq.allowed_loop.eq_def]
  simp only [UScalar.lt_equiv, show (8#u8).val = 8 by rfl]
  split
  case isFalse =>
    rename_i done
    simp [Nat.sub_eq_zero_of_le (le_of_not_gt done)]
  case isTrue =>
    rename_i small
    obtain ⟨x, run, eq⟩ := shift p small
    obtain ⟨j, add, inc⟩ := Protocols.success (U8.add_spec (x := p) (y := 1#u8) (by scalar_tac))
    change j.val = p.val + 1 at inc
    have next := allowed_loop read m j
    rw [inc] at next
    have test : m &&& x ≠ 0#u8 ↔ (mask m).getLsbD p.val = true := by
      rw [ne_eq, zero_iff, show mask (m &&& x) = mask m &&& mask x by rfl, eq]
      exact set_bit _ _ small
    have len : 8 - p.val = 8 - (p.val + 1) + 1 := by omega
    rw [len, List.range'_succ, List.any_cons]
    rw [run]
    simp only [bind_ok, lift, bne_iff_ne, test, read p small, add, next]
    cases (mask m).getLsbD p.val <;> cases controlled p.val <;> simp
termination_by 8 - p.val
decreasing_by omega

theorem allowed_refines (read : Controls ctrl ctx controlled) (m : U8) :
    wfq.allowed ctrl m ctx = ok (!(violation controlled (mask m))) := by
  rw [violation, List.range_eq_range']
  exact allowed_loop read m 0#u8

/-- One route discharges just its own flow class, with no change at all
if every route priority was one of the priorities that had to pause. -/
theorem route_refines (xs : Slice U8) (flow : FlowId) (priorities : U8)
    (pos : 0 < xs.val.length) :
    let c := flow.val % xs.val.length
    let masks := xs.val.map mask
    ∃ out, wfq.route xs flow priorities = ok out ∧
      out.val.map mask = if mask priorities &&& ~~~(masks.getD c 0) ≠ 0
        then masks.set c 0 else masks := by
  obtain ⟨r, run, eq⟩ := modulo flow (n := xs.len)
    (by simpa only [Slice.len_val, Slice.length] using pos)
  rw [Slice.len_val, Slice.length] at eq
  let i := UScalar.cast .Usize r
  have member : i.val < xs.val.length := eq.trans_lt (Nat.mod_lt _ pos)
  have entry : xs.val[i.val]? = some xs.val[i.val] := List.getElem?_eq_getElem member
  dsimp only
  have test : mask (priorities &&& ~~~xs.val[i.val]) =
      mask priorities &&& ~~~(mask xs.val[i.val]) := rfl
  rw [← eq]
  dsimp only [i] at entry test
  simp only [wfq.route, lift, bind_ok, run, read_slice entry, List.getD, List.getElem?_map,
    entry, Option.map_some, Option.getD_some, bne_iff_ne, ne_eq, zero_iff, test]
  split
  · exact ⟨_, update entry 0#u8, by rw [Slice.set_val_eq, List.map_set]; rfl⟩
  · exact ⟨_, rfl, rfl⟩

end WfqProof.History
