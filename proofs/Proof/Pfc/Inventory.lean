import Proof.Pfc.InventoryMember

namespace PfcControl.Host

open Aeneas Aeneas.Std Result RustTime.image RustTime.validate.parked
open LeanGuard.Days.Semantics

variable {P B V : Type} {read : PriorityRead P} {gate : PauseRead B}
  {visit : Visit V} {p : P} {b : B} {classes : RustTime.event.FlowId → Option U8}
  {mask : Pfc.PauseMask} {put : V → Nat × Nat → V}

/-- An empty table and missing entries pass through the stage gate. -/
theorem dormant_eq (read : PriorityRead P) (gate : PauseRead B) (visit : Visit V)
    (stages : Slice (Option CollectiveStage)) (i : Usize) :
    (if i < stages.len then do
        let o ← stages.index_usize i
        core.option.Option.is_some_and
          (inventory.closure.Insts.CoreOpsFunctionFnOnceTupleCollectiveStageBool read gate visit) o ()
      else ok false) = ok (!activeAt stages i.val) := by
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length, activeAt]
  split
  · rename_i hi
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi]
    cases stages.val[i.val] with
    | none => simp [core.option.Option.is_some_and]
    | some s =>
      cases ha : s.activated <;> simp [core.option.Option.is_some_and, ha,
        inventory.closure.Insts.CoreOpsFunctionFnOnceTupleCollectiveStageBool.call_once]
  · rename_i hi
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hi)]

theorem unstopped (s : GeneratorStatus) :
    core.cmp.PartialEq.ne.trait_default GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus
      s .Stopped = ok (decide (Grid.status s ≠ .stopped)) := by
  cases s <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq] <;> decide

/-- Project the data class only for members of the specified inventory. -/
private def slot (g : FlowGeneratorState) (active : Bool)
    (classes : RustTime.event.FlowId → Option U8) (mask : Pfc.PauseMask) : Option Nat :=
  match g.kind, classes g.flow with
  | .Roce r, some c =>
    if member active r.window_parked mask c.val (Grid.senderConfig r) (Grid.senderState g r)
    then some c.val else none
  | _, _ => none

/-- **A Go-back-N pair waits** if it has data to send and no tick, and neither its window nor the stop of the run holds it. -/
theorem waits_bare {g : FlowGeneratorState} {r : RoceGenerator} (kind : g.kind = .Roce r) :
    waits g none = ok (decide (r.next_psn.val < r.pacer.total_bytes.val ∧ r.snd_una.val < r.pacer.total_bytes.val ∧
      r.pacer_armed = false ∧ r.window_parked = false ∧ Grid.status g.next_emission.status ≠ .stopped)) := by
  simp only [waits, kind, UScalar.lt_equiv, unstopped]
  by_cases next : r.next_psn.val < r.pacer.total_bytes.val <;>
    by_cases una : r.snd_una.val < r.pacer.total_bytes.val <;>
      cases r.pacer_armed <;> cases r.window_parked <;> simp [next, una]

private theorem visit_eq (view : InventoryView read gate visit p b classes mask put)
    (g : FlowGeneratorState) (i : Usize) (v : V) (noHpcc : ∀ h, g.kind ≠ .Hpcc h) :
    visit_parked read gate visit g i none none p b v = ok ((slot g true classes mask).elim v fun c => put v (c, i.val)) := by
  unfold visit_parked slot
  cases hk : g.kind <;> try (simp only [waits, hk, bind_ok]; rfl)
  · rename_i r
    simp only [waits_bare hk, bind_ok, view.lookup]
    cases hp : classes g.flow with
    | none => simp
    | some c =>
      let k := core.convert.num.FromUsizeU8.from c
      have small : k.val < 8 := by
        rw [show k.val = c.val from core.convert.num.FromUsizeU8.from_val_eq c]
        exact view.bound _ _ hp
      simp [lift, view.paused k small, view.insert v k i small, member_iff, ite_and, k]
      simp only [Bool.eq_false_iff, ite_not]
      split_ifs <;> rfl
  · rename_i h
    exact absurd hk (noHpcc h)

/-- One round of the scan, for a host without selective records. -/
private theorem round_eq (view : InventoryView read gate visit p b classes mask put)
    (g : FlowGeneratorState) (active : Bool) (i : Usize) (v : V) (noHpcc : ∀ h, g.kind ≠ .Hpcc h) :
    (if (!active) = true then ok v else do
        let record ← RustTime.scalar.selective.find_sender none g.flow
        visit_parked read gate visit g i record none p b v) =
      ok ((slot g active classes mask).elim v fun c => put v (c, i.val)) := by
  cases active with
  | true => simpa [RustTime.scalar.selective.find_sender] using visit_eq view g i v noHpcc
  | false =>
    have none' : slot g false classes mask = none := by
      unfold slot
      split <;> simp [member]
    simp [none']

variable {generators : Slice FlowGeneratorState} {stages : Slice (Option CollectiveStage)}

private theorem slot_iff {i c : Nat} (h : i < generators.val.length) :
    slot generators.val[i] (activeAt stages i) classes mask = some c ↔
      Selected generators stages classes mask c i := by
  simp only [Selected, List.getElem?_eq_getElem h, Option.some.injEq]
  unfold slot
  constructor
  · intro choice
    split at choice
    · rename_i r p kind priority
      split at choice
      · rename_i selected
        obtain rfl := Option.some.inj choice
        exact ⟨_, r, p, rfl, kind, priority, rfl, selected⟩
      · contradiction
    · contradiction
  · rintro ⟨_, r, p, rfl, kind, priority, rfl, selected⟩
    simp [kind, priority, selected]

theorem Selected.inBounds {c i : Nat} (selected : Selected generators stages classes mask c i) :
    i < generators.val.length := by
  obtain ⟨_, _, _, at_i, _⟩ := selected
  exact (List.getElem?_eq_some_iff.mp at_i).choose

/-- The tail of the actual scan visits the selected positions at or above
its starting index. The current insertion therefore precedes every later
one, even when two successive entries belong to different classes. -/
private theorem scan (view : InventoryView read gate visit p b classes mask put)
    (generators : Slice FlowGeneratorState) (stages : Slice (Option CollectiveStage))
    (noHpcc : ∀ g ∈ generators.val, ∀ h, g.kind ≠ .Hpcc h)
    (v : V) (i : Usize) :
    ∃ entries : List (Nat × Nat),
      inventory_loop read gate visit generators stages none none p b v i = ok (entries.foldl put v) ∧
      entries.Pairwise (fun x y => x.2 < y.2) ∧
      ∀ c n, (c, n) ∈ entries ↔ i.val ≤ n ∧ Selected generators stages classes mask c n := by
  rw [inventory_loop.eq_def]
  simp only [dormant_eq]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  by_cases h : i.val < generators.val.length
  · have at_i : generators.index_usize i = ok generators.val[i.val] := by
      simp [Slice.index_usize, List.getElem?_eq_getElem h]
    obtain ⟨j, add, eq⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize)
      (Nat.le_trans h generators.length_ineq))
    change j.val = i.val + 1 at eq
    let choice := slot generators.val[i.val] (activeAt stages i.val) classes mask
    let v' := choice.elim v fun c => put v (c, i.val)
    obtain ⟨es, run, order, visited⟩ := scan view generators stages noHpcc v' j
    rw [eq] at visited
    simp only [h, ↓reduceIte, at_i, bind_ok,
      round_eq view _ _ _ _ (noHpcc _ (List.getElem_mem h)), add]
    cases selected : slot generators.val[i.val] (activeAt stages i.val) classes mask with
    | none =>
      refine ⟨es, by simpa [v', choice, selected] using run, order, ?_⟩
      intro c n
      rw [visited]
      by_cases same : n = i.val
      · subst n
        simp [← slot_iff h, selected]
      · exact and_congr_left' (by omega)
    | some cl =>
      refine ⟨(cl, i.val) :: es, by simpa [v', choice, selected] using run, ?_, ?_⟩
      · apply List.pairwise_cons.mpr
        exact ⟨fun ⟨c, n⟩ mem => ((visited c n).mp mem).1, order⟩
      · intro c n
        rw [List.mem_cons, visited]
        by_cases same : n = i.val
        · subst n
          simp [← slot_iff h, selected, eq_comm]
        · simp only [Prod.mk.injEq, same, and_false, false_or]
          exact and_congr_left' (by omega)
  · refine ⟨[], by simp [h], by simp, ?_⟩
    intro c n
    simp only [List.not_mem_nil, false_iff, not_and]
    exact fun le selected => h (le.trans_lt selected.inBounds)
termination_by generators.val.length - i.val
decreasing_by omega

/-- The PFC branch of the shipped admission scan. The returned visitor
state is exactly the fold over all and only the selected class/position
pairs. The scan makes no request to sort or deduplicate positions. -/
theorem inventory_refines (view : InventoryView read gate visit p b classes mask put)
    (generators : Slice FlowGeneratorState) (stages : Slice (Option CollectiveStage))
    (noHpcc : ∀ g ∈ generators.val, ∀ h, g.kind ≠ .Hpcc h) (initial : V) :
    ∃ entries : List (Nat × Nat),
      inventory read gate visit generators stages none none p b initial = ok (entries.foldl put initial) ∧
      entries.Pairwise (fun x y => x.2 < y.2) ∧
      ∀ c i, (c, i) ∈ entries ↔ Selected generators stages classes mask c i := by
  simpa [inventory] using scan view generators stages noHpcc initial 0#usize

/-- Generator validation requires strict flow order. In that order, each
pair of visited positions names two concrete senders in strict flow order.
Filtering the visits to a single class preserves this property. -/
theorem inventory_order {entries : List (Nat × Nat)}
    (ordered : entries.Pairwise (fun x y => x.2 < y.2))
    (listed : ∀ c i, (c, i) ∈ entries ↔ Selected generators stages classes mask c i)
    (sorted : generators.val.Pairwise (fun g h => g.flow.val < h.flow.val)) :
    entries.Pairwise (fun x y => ∃ g h, generators.val[x.2]? = some g ∧
      generators.val[y.2]? = some h ∧ g.flow.val < h.flow.val) := by
  apply ordered.imp_of_mem
  intro x y hx hy lt
  have i := ((listed x.1 x.2).mp hx).inBounds
  have j := ((listed y.1 y.2).mp hy).inBounds
  exact ⟨_, _, List.getElem?_eq_getElem i, List.getElem?_eq_getElem j,
    List.pairwise_iff_getElem.mp sorted _ _ i j lt⟩

private theorem fold_mem (contains : V → Nat × Nat → Prop)
    (insert : ∀ v x y, y.1 < 8 → y.2 < generators.val.length →
      (contains (put v y) x ↔ x = y ∨ contains v x))
    (entries : List (Nat × Nat)) (bounds : ∀ e ∈ entries, e.1 < 8 ∧ e.2 < generators.val.length)
    (v : V) (x : Nat × Nat) :
    contains (entries.foldl put v) x ↔ x ∈ entries ∨ contains v x := by
  induction entries generalizing v with
  | nil => simp
  | cons e es ih =>
    obtain ⟨small, valid⟩ := bounds e List.mem_cons_self
    rw [List.foldl_cons, ih (fun y h => bounds y (List.mem_cons_of_mem _ h)), insert _ _ _ small valid,
      List.mem_cons]
    tauto

/-- With the empty-set and insertion laws of the caller's per-class
sets, their final contents are exactly the specified inventory. -/
theorem inventory_sets (view : InventoryView read gate visit p b classes mask put)
    (generators : Slice FlowGeneratorState) (stages : Slice (Option CollectiveStage))
    (noHpcc : ∀ g ∈ generators.val, ∀ h, g.kind ≠ .Hpcc h) (initial : V)
    (contains : V → Nat × Nat → Prop) (empty : ∀ x, ¬ contains initial x)
    (insert : ∀ v x y, y.1 < 8 → y.2 < generators.val.length →
      (contains (put v y) x ↔ x = y ∨ contains v x)) :
    ∃ out, inventory read gate visit generators stages none none p b initial = ok out ∧
      ∀ c i, contains out (c, i) ↔ Selected generators stages classes mask c i := by
  obtain ⟨entries, run, _, listed⟩ := inventory_refines view generators stages noHpcc initial
  have bounds : ∀ e ∈ entries, e.1 < 8 ∧ e.2 < generators.val.length := by
    intro e he
    have selected := (listed e.1 e.2).mp he
    refine ⟨?_, selected.inBounds⟩
    obtain ⟨_, _, _, _, _, priority, eq, _⟩ := selected
    rw [← eq]
    exact view.bound _ _ priority
  refine ⟨_, run, fun c i => ?_⟩
  rw [fold_mem contains insert entries bounds, listed, or_iff_left (empty _)]

end PfcControl.Host
