import Proof.Pfc.ValidatedTable

namespace PfcControl.Validated.Forecast

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate RustTime.validate.pfc.forecast
open Admission (Counters word word_at)

/-- One primitive mutable lookup into the per-link BTreeMap. -/
structure Maxima {D : Type} (ops : Limits D) where
  row : D → LinkId → Option Counters
  lookup : ∀ s k old back, ops.maximum s k = ok (old, back) →
    old = row s k ∧ ∀ value, value.isSome = old.isSome →
      ∀ l, row (back value) l = if l = k then value else row s l

def reaches (position : PacketPosition) (hop : Nat) : Prop :=
  position.first_crossing = core.num.Usize.MAX ∨ position.first_crossing.val ≤ hop

theorem crosses {position : PacketPosition} {hop : Usize} {b : Bool}
    (run : position.can_cross hop = ok b) :
    b = true ↔ reaches position hop.val := by
  rw [PacketPosition.can_cross] at run
  split at run <;> rw [← ok.injEq.mp run] <;> clear run <;> simp_all [reaches, UScalar.le_equiv]

variable {D : Type} {ops : Limits D} (db : Maxima ops)
  {s t : D} {before : Counters} {link : LinkId} {p : Nat}

private theorem update {bytes : U64} {c : Usize} {row out : Counters} {x : U64}
    (_hp : p < 8) (get : row.index_usize c = ok x)
    (put : row.update c (core.cmp.impls.OrdU64.max x bytes) = ok out) :
    word row p ≤ word out p ∧ (c.val = p → bytes.val ≤ word out p) := by
  have hc : c.val < 8 := by
    by_contra! bad
    have off : row.val[c.val]? = none := List.getElem?_eq_none (by simpa using bad)
    simp [Array.index_usize, off] at get
  rw [Admission.index_slot _ _ hc, ok.injEq] at get
  subst x
  obtain ⟨a, write, rfl⟩ := Protocols.success
    (Array.update_spec row c (core.cmp.impls.OrdU64.max (row.val[c.val]'(by simpa using hc)) bytes)
      (by simpa using hc))
  rw [write, ok.injEq] at put
  rw [← put]
  by_cases same : c.val = p
  · subst p
    simp [word, hc, core.cmp.impls.OrdU64.max_val]
  · simp [word, same]

/-- One target link and class, with monotonicity for all unrelated
updates. The starting value can be any entry, including zero. -/
private theorem scan {s : D} {before : Counters} (route : Slice LinkId) (position : PacketPosition) (bytes : U64)
    (c hop : Usize) (hp : p < 8) (present : db.row s link = some before)
    (run : include_loop ops s route position bytes c hop = ok t) :
    ∃ after, db.row t link = some after ∧ word before p ≤ word after p ∧
      ∀ i, hop.val ≤ i → route.val[i]? = some link → reaches position i →
        c.val = p → bytes.val ≤ word after p := by
  rw [include_loop] at run
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at run
  split at run
  case isFalse stop =>
    rw [← ok.injEq.mp run]
    refine ⟨before, present, le_rfl, ?_⟩
    intro i lower eq
    rw [List.getElem?_eq_none (by omega)] at eq
    contradiction
  case isTrue more =>
    obtain ⟨can, checked, run⟩ := bound run
    obtain ⟨mid, write, run⟩ := bound run
    obtain ⟨next, add, inc⟩ := increment hop (by scalar_tac)
    simp only [add, bind_ok] at run
    suffices step : ∃ row, db.row mid link = some row ∧ word before p ≤ word row p ∧
        (route.val[hop.val]? = some link → reaches position hop.val → c.val = p →
          bytes.val ≤ word row p) by
      obtain ⟨row, atMid, grows, current⟩ := step
      obtain ⟨after, final, big, tail⟩ := scan route position bytes c next hp atMid run
      refine ⟨after, final, grows.trans big, ?_⟩
      intro i lo eq on classId
      by_cases same : hop.val = i
      · subst i
        exact (current eq on classId).trans big
      · exact tail i (by omega) eq on classId
    split at write
    case isFalse skip =>
      rw [← ok.injEq.mp write]
      exact ⟨before, present, le_rfl, fun _ on => (skip ((crosses checked).mpr on)).elim⟩
    case isTrue =>
      obtain ⟨k, index, write⟩ := bound write
      obtain ⟨⟨old, back⟩, get, write⟩ := bound write
      obtain ⟨readRow, change⟩ := db.lookup _ _ _ _ get
      rw [read index]
      cases old with
      | none =>
        simp only [uncurry, ok.injEq] at write
        rw [← write, change none rfl link]
        by_cases same : link = k
        · subst k
          rw [present] at readRow
          contradiction
        · exact ⟨before, by simp [same, present], le_rfl, by simp [Ne.symm same]⟩
      | some row =>
        simp only [uncurry, lift, bind_ok] at write
        obtain ⟨x, load, write⟩ := bound write
        obtain ⟨out, store, write⟩ := bound write
        rw [← ok.injEq.mp write, change (some out) rfl link]
        by_cases same : link = k
        · subst k
          rw [present, Option.some.injEq] at readRow
          subst row
          obtain ⟨grows, large⟩ := update hp load store
          exact ⟨out, by simp, grows, fun _ _ => large⟩
        · exact ⟨before, by simp [same, present], le_rfl, by simp [Ne.symm same]⟩
termination_by route.val.length - hop.val
decreasing_by omega

theorem included {route : Slice LinkId} {position : PacketPosition} {bytes : U64} {c : U8}
    (hp : p < 8) (present : db.row s link = some before)
    (run : «include» ops s route position c bytes = ok t) :
    ∃ after, db.row t link = some after ∧ word before p ≤ word after p ∧
      ∀ i, route.val[i]? = some link → reaches position i → c.val = p →
        bytes.val ≤ word after p := by
  simp only [«include», lift, bind_ok] at run
  obtain ⟨after, final, grows, all⟩ := scan db route position bytes _ _ hp present run
  refine ⟨after, final, grows, fun i eq on same => all i (Nat.zero_le i) eq on ?_⟩
  rwa [core.convert.num.FromUsizeU8.from_val_eq]

end PfcControl.Validated.Forecast
