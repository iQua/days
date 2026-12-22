import Proof.Pfc.ReceptionHostRead

/-! Reuse the inventory left by a tick, settlement or control arrival.
The next reception needs the validator's equality with the stored sets.
It follows from membership for every generator position and class. -/

namespace PfcControl.Reception

open Aeneas Aeneas.Std Result RustTime.event RustTime.image
open LeanGuard.Days.Semantics

variable {S W A B V : Type} {ids : S → List NodeId} {sets : Sets S}
  {entries : W → List Nat} {holds : Sets W} {table : Host.Generators}
  {stages : Slice (Option CollectiveStage)} {classes : FlowId → Option U8}
  {mask : Pfc.PauseMask} {lookup : Host.PriorityRead A} {arg : A}
  {gate : Host.PauseRead B} {b : B} {visit : Host.Visit V}
  {put : V → Nat × Nat → V} {initial : V} {contains : V → Nat × Nat → Prop}

/-- The validator reads the addressed controller set through
`HostPfcState::is_paused`, which tests that set for nonemptiness. -/
theorem Holds.pause_read (current : Holds ids sets mask)
    (read : ∀ (c : Usize) s, sets.val[c.val]? = some s →
      gate.call b c = ok (!(ids s).isEmpty)) :
    ∀ c : Usize, c.val < 8 → gate.call b c = ok (!Pfc.eligible mask c.val) := by
  intro c small
  obtain ⟨s, slot, row⟩ := current c.val small
  simp [read c s slot, Pfc.eligible, ← row]

def positionsOf (entries : W → List Nat) (holds : Sets W) (c : Nat) : List Nat :=
  ((holds.val[c]?).map entries).getD []

/-- The scan uses the same generator and stage slices as the persisted
index. Its only other inputs are descriptor and collection operations.
No equality between the new scan and the index is assumed. -/
theorem Inventory.recheck (index : Inventory entries holds table stages classes mask)
    (current : Holds ids sets mask)
    (noHpcc : ∀ g ∈ table.items.val, ∀ h, g.kind ≠ .Hpcc h)
    (priority : ∀ id, lookup.call arg id = ok (classes id))
    (bound : ∀ id c, classes id = some c → c.val < 8)
    (read : ∀ (c : Usize) s, sets.val[c.val]? = some s →
      gate.call b c = ok (!(ids s).isEmpty))
    (add : ∀ (v : V) (c i : Usize), c.val < 8 →
      visit.call_mut v (c, i) = ok ((), put v (c.val, i.val)))
    (empty : ∀ x, ¬ contains initial x)
    (insert : ∀ v x y, y.1 < 8 → y.2 < table.items.val.length →
      (contains (put v y) x ↔ x = y ∨ contains v x)) :
    Positions entries holds (positionsOf entries holds) ∧
      Checked lookup gate visit arg b put initial contains table.items stages classes mask
        (positionsOf entries holds) := by
  have view : Host.InventoryView lookup gate visit arg b classes mask put :=
    ⟨priority, bound, current.pause_read read, add⟩
  refine ⟨?_, view, noHpcc, empty, insert, ?_⟩
  · intro c small
    have h : c < holds.val.length := by simpa using small
    have slot := List.getElem?_eq_getElem h
    exact ⟨holds.val[c], slot, by simp [positionsOf, slot]⟩
  · intro out run e
    obtain ⟨ys, scan, same⟩ :=
      Host.inventory_sets view table.items stages noHpcc initial contains empty insert
    rw [run] at scan
    simp only [Result.ok.injEq] at scan
    subst ys
    rcases e with ⟨c, i⟩
    rw [same, ← index]
    cases slot : holds.val[c]? <;> simp [positionsOf, Contains, slot]

end PfcControl.Reception
