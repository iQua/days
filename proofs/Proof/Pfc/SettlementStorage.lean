import Proof.Pfc.PortStateInventory

/-! Writes to the data-class set and the owner generator table.
The primitive interface describes just an ordered set of indices. -/

namespace PfcControl.HostRole

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Semantics Reception

structure SetLaws {W : Type} (ops : pfc.reception.Parked W) (entries : W → List Nat) : Prop where
  sorted : ∀ s, (entries s).Pairwise (· < ·)
  insert : ∀ s i, (entries s).length < Usize.max →
    ∃ t, ops.insert s i = ok t ∧ ∀ j, j ∈ entries t ↔ j ∈ entries s ∨ i.val = j
  remove : ∀ s i, ∃ t, ops.remove s i = ok t ∧ ∀ j, j ∈ entries t ↔ j ∈ entries s ∧ i.val ≠ j

/-- Index and descriptor coherence for a sender event. The data class
belongs to the queue pair, even for a reverse-path feedback payload. -/
structure Located (table : Host.Generators) (classes : FlowId → Option U8)
    (i : Usize) (g : FlowGeneratorState) (r : RoceGenerator) (flow : FlowDescriptor) : Prop where
  slot : table.items.val[i.val]? = some g
  kind : g.kind = .Roce r
  id : flow.id = g.flow
  priority : classes g.flow = some flow.priority
  bound : flow.priority.val < 8

variable {W : Type} {ops : pfc.reception.Parked W} {entries : W → List Nat}
  {sets out : Sets W} {s : W} {i : Usize} {p : U8} {c : Nat} {g t : FlowGeneratorState}
  {table initial : Host.Generators} {stages : Slice (Option CollectiveStage)}
  {classes : FlowId → Option U8} {mask : Pfc.PauseMask} {r : RoceGenerator}

/-- An armed sender cannot already be parked. All set indices, plus
this new one, fit in the physical generator table. -/
theorem insert_room (laws : SetLaws ops entries)
    (inv : Inventory entries sets table stages classes mask)
    (slot : table.items.val[i.val]? = some g) (kind : g.kind = .Roce r)
    (armed : r.pacer_armed = true) (row : sets.val[c]? = some s) :
    (entries s).length < Usize.max := by
  have selected (j : Nat) (mem : j ∈ entries s) :=
    (inv c j).mp ⟨s, row, mem⟩
  have absent : i.val ∉ entries s := by
    intro here
    obtain ⟨g', r', p', hit, found, _, _, member⟩ := selected _ here
    rw [slot, Option.some.injEq] at hit
    subst g'
    rw [kind, FlowGeneratorKind.Roce.injEq] at found
    subst r'
    rw [Host.member_iff] at member
    exact Bool.noConfusion (armed.symm.trans member.2.2.1)
  have unique := List.nodup_cons.mpr ⟨absent, (laws.sorted s).nodup⟩
  have sub : i.val :: entries s ⊆ List.range table.items.val.length := by
    intro j hj
    apply List.mem_range.mpr
    rcases List.mem_cons.mp hj with rfl | mem
    · exact (List.getElem?_eq_some_iff.mp slot).choose
    · obtain ⟨_, _, _, hit, _⟩ := selected _ mem
      exact (List.getElem?_eq_some_iff.mp hit).choose
  exact (unique.length_le_of_subset sub).trans (by
    rw [List.length_range]
    exact table.items.length_ineq)

private theorem cell {sets : Sets W} (p : U8) (bound : p.val < 8) :
    ∃ s, sets.val[p.val]? = some s ∧
      sets.index_usize (core.convert.num.FromUsizeU8.from p) = ok s := by
  have h : p.val < sets.val.length := by simpa using bound
  refine ⟨_, List.getElem?_eq_getElem h, ?_⟩
  simp only [Array.index_usize, Array.getElem?_Usize_eq, core.convert.num.FromUsizeU8.from_val_eq,
    List.getElem?_eq_getElem h]

private theorem written (row : sets.val[p.val]? = some s) (t : W) (c j : Nat) :
    Contains entries (sets.set (core.convert.num.FromUsizeU8.from p) t) c j ↔
      if p.val = c then j ∈ entries t else Contains entries sets c j := by
  have h := (List.getElem?_eq_some_iff.mp row).choose
  by_cases same : p.val = c
  · subst c
    simp only [Contains, Array.set_val_eq, core.convert.num.FromUsizeU8.from_val_eq,
      List.getElem?_set_self h, Option.some.injEq, exists_eq_left', ↓reduceIte]
  · simp only [Contains, Array.set_val_eq, core.convert.num.FromUsizeU8.from_val_eq,
      List.getElem?_set_ne same, same, ↓reduceIte]

theorem insert_refines (laws : SetLaws ops entries) (step : pfc.park.Blocked)
    (bound : step.class.val < 8)
    (room : ∀ s, sets.val[step.class.val]? = some s → (entries s).length < Usize.max) :
    ∃ out, step.insert ops sets = ok out ∧ ∀ c j,
      Contains entries out c j ↔ Contains entries sets c j ∨
        (step.class.val = c ∧ step.parked.map UScalar.val = some j) := by
  cases held : step.parked with
  | none => exact ⟨sets, by simp [pfc.park.Blocked.insert, held], by simp⟩
  | some i =>
    obtain ⟨s, row, get⟩ := cell (sets := sets) step.class bound
    obtain ⟨t, add, mem⟩ := laws.insert s i (room _ row)
    simp only [pfc.park.Blocked.insert, held, lift, bind_ok, Array.index_mut_usize, get,
      bind_tc_ok, uncurry, add]
    refine ⟨_, rfl, fun c j => ?_⟩
    rw [written row]
    by_cases same : step.class.val = c
    · subst c
      simp [Contains, row, mem]
    · simp [same]

theorem remove_refines (laws : SetLaws ops entries) (p : U8) (bound : p.val < 8)
    (discard : Option Usize) (sets : Sets W) :
    ∃ out, pfc.host.remove ops (some sets) p discard = ok (some out) ∧ ∀ c j,
      Contains entries out c j ↔ Contains entries sets c j ∧
        ¬(p.val = c ∧ discard.map UScalar.val = some j) := by
  cases discard with
  | none => exact ⟨sets, rfl, by simp⟩
  | some i =>
    obtain ⟨s, row, get⟩ := cell (sets := sets) p bound
    obtain ⟨t, erase, mem⟩ := laws.remove s i
    simp only [pfc.host.remove, lift, bind_ok, Array.index_mut_usize, get, bind_tc_ok, uncurry, erase]
    refine ⟨_, rfl, fun c j => ?_⟩
    rw [written row]
    by_cases same : p.val = c
    · subst c
      simp [Contains, row, mem]
    · simp [same]

theorem selected_at (slot : table.items.val[i.val]? = some g) (kind : g.kind = .Roce r)
    (priority : classes g.flow = some p) (c : Nat) :
    Host.Selected table.items stages classes mask c i.val ↔
      p.val = c ∧ Host.member (Host.activeAt stages i.val) r.window_parked mask c
        (Grid.senderConfig r) (Grid.senderState g r) := by
  simp [Host.Selected, slot, kind, priority]

/-- Replacing one generator and editing one class preserves the
inventory when that slot has the new sender's exact membership. -/
theorem inventory_write (inv : Inventory entries sets initial stages classes mask)
    (slot : table.items.val[i.val]? = some g)
    (unchanged : ∀ j, i.val ≠ j → table.items.val[j]? = initial.items.val[j]?)
    (kind : t.kind = .Roce r) (priority : classes t.flow = some p)
    (post : ∀ c, Contains entries out c i.val ↔ p.val = c ∧
      Host.member (Host.activeAt stages i.val) r.window_parked mask c
        (Grid.senderConfig r) (Grid.senderState t r))
    (other : ∀ c j, i.val ≠ j → (Contains entries out c j ↔ Contains entries sets c j)) :
    Inventory entries out ⟨table.items.set i t⟩ stages classes mask := by
  intro c j
  by_cases target : i.val = j
  · subst j
    have hit : (table.items.set i t).val[i.val]? = some t := by
      rw [Slice.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp slot).choose]
    exact (post c).trans (selected_at (table := ⟨table.items.set i t⟩) hit kind priority c).symm
  · rw [other _ _ target, inv]
    simp only [Host.Selected, Slice.set_val_eq, List.getElem?_set_ne target, unchanged _ target]

end PfcControl.HostRole
