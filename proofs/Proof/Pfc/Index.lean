import Proof.Pfc.Minimum
import Proof.Pfc.Rank
import Proof.Pfc.Scan

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result
open RustTime.scalar.pfc (Keys first_position)
open LeanGuard.Days.Semantics

variable {lanes : Aeneas.Std.Array Keys 8#usize} {bits : Aeneas.Std.Array Bool 8#usize}
  {m : Pfc.PauseMask} {xs : List Waiting}

/-- Each physical waiter has a strictly increasing arrival key. The eight
lanes partition those keys and preserve arrival order within each class. -/
def Indexed (lanes : Aeneas.Std.Array Keys 8#usize) (xs : List Waiting) : Prop :=
  ∃ entries : List (U64 × Waiting), entries.map Prod.snd = xs ∧
    (entries.map Prod.fst).Pairwise (fun x y => x.val < y.val) ∧
    (lanes.val.flatMap keys).Perm (entries.map Prod.fst) ∧
    ∀ i : Nat, ∀ h : i < 8, keys (lanes.val[i]'(by simpa using h)) =
      (entries.filter (fun e => e.2.priority == i)).map Prod.fst

private theorem selectable_iff {entries : List (U64 × Waiting)}
    (order : (entries.map Prod.fst).Pairwise (fun x y => x.val < y.val))
    (inventory : (lanes.val.flatMap keys).Perm (entries.map Prod.fst))
    (classes : ∀ i : Nat, ∀ h : i < 8, keys (lanes.val[i]'(by simpa using h)) =
      (entries.filter (fun e => e.2.priority == i)).map Prod.fst)
    (mask : Mask bits m) (k : U64) :
    Selectable lanes bits k ↔ ∃ w, (k, w) ∈ entries ∧ Pfc.eligible m w.priority := by
  have clear (i : Nat) (h : i < 8) :
      bits.val[i]'(by simpa using h) = false ↔ Pfc.eligible m i := by
    have bit := mask i h
    rw [List.getElem?_eq_getElem (by simpa using h)] at bit
    simp only [Option.some.inj bit, Bool.not_eq_false']
  constructor
  · rintro ⟨i, hi, free, mem⟩
    rw [classes i hi] at mem
    obtain ⟨⟨_, w⟩, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨member, eq⟩ := List.mem_filter.mp inside
    exact ⟨w, member, (beq_iff_eq.mp eq).symm ▸ (clear i hi).mp free⟩
  · rintro ⟨w, member, free⟩
    have cached := inventory.mem_iff.mpr (List.mem_map_of_mem (f := Prod.fst) member)
    obtain ⟨s, hs, mem⟩ := List.mem_flatMap.mp cached
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
    have bound : i < 8 := by simpa using hi
    refine ⟨i, bound, (clear i bound).mpr ?_, mem⟩
    rw [classes i bound] at mem
    obtain ⟨e, inside, eq⟩ := List.mem_map.mp mem
    obtain ⟨he, priority⟩ := List.mem_filter.mp inside
    have unique : (entries.map Prod.fst).Nodup := by
      apply order.imp
      exact fun lt same => (Nat.ne_of_lt lt) (congrArg (fun x : U64 => x.val) same)
    have same : e = (k, w) := List.inj_on_of_nodup_map unique he member eq
    subst e
    rwa [← beq_iff_eq.mp priority]

private theorem earliest {entries : List (U64 × Waiting)} {k : U64} {w : Waiting}
    (order : (entries.map Prod.fst).Pairwise (fun x y => x.val < y.val))
    (member : (k, w) ∈ entries) (free : Pfc.eligible m w.priority)
    (least : ∀ e ∈ entries, Pfc.eligible m e.2.priority → k.val ≤ e.1.val) :
    ((entries.map Prod.snd).find? fun y => Pfc.eligible m y.priority) = some w ∧
    ((entries.map Prod.fst).filter (fun x => x.val < k.val)).length =
      ((entries.map Prod.snd).takeWhile fun y => !Pfc.eligible m y.priority).length := by
  induction entries with
  | nil => contradiction
  | cons e es ih =>
    rw [List.map_cons, List.pairwise_cons] at order
    rcases List.mem_cons.mp member with eq | later
    · subst e
      have empty : (es.map Prod.fst).filter (fun x => x.val < k.val) = [] := by
        simp only [List.filter_eq_nil_iff, decide_eq_true_eq]
        exact fun x h => Nat.not_lt_of_ge (order.1 x h).le
      simp [free, empty]
    · have lt := order.1 k (List.mem_map_of_mem (f := Prod.fst) later)
      have closed : Pfc.eligible m e.2.priority = false :=
        Bool.eq_false_iff.mpr fun h => Nat.not_le_of_lt lt (least e List.mem_cons_self h)
      obtain ⟨found, count⟩ := ih order.2 later (fun x h => least x (List.mem_cons_of_mem e h))
      simp [closed, lt, found, count]

/-- The cached selector returns the physical position of the first eligible
waiter, including when preceding entries belong to several paused classes. -/
theorem index_refines (index : Indexed lanes xs) (mask : Mask bits m)
    (room : xs.length ≤ Usize.max) :
    ∃ ans, first_position lanes bits = ok ans ∧
      ans.map (·.val) = (xs.find? fun w => Pfc.eligible m w.priority).map
        (fun _ => (xs.takeWhile fun w => !Pfc.eligible m w.priority).length) := by
  obtain ⟨entries, rfl, order, inventory, classes⟩ := index
  have sorted : ∀ s ∈ lanes.val, (keys s).Pairwise (fun x y => x.val < y.val) := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
    rw [classes i (by simpa using hi), List.pairwise_map]
    exact (List.pairwise_map.mp order).filter _
  have eligible := selectable_iff order inventory classes mask
  obtain ⟨best, run, least⟩ := minimum_refines lanes bits sorted
  cases best with
  | none =>
    have absent : ((entries.map Prod.snd).find? fun w => Pfc.eligible m w.priority) = none := by
      apply List.find?_eq_none.mpr
      intro w hw free
      obtain ⟨⟨k, _⟩, mem, rfl⟩ := List.mem_map.mp hw
      exact least k ((eligible k).mpr ⟨_, mem, free⟩)
    exact ⟨none, by simp only [first_position, run, bind_ok], by simp [absent]⟩
  | some k =>
    obtain ⟨chosen, minKey⟩ := least
    obtain ⟨w, mem, free⟩ := (eligible k).mp chosen
    obtain ⟨found, count⟩ := earliest order mem free fun e he h =>
      minKey e.1 ((eligible e.1).mpr ⟨e.2, he, h⟩)
    have fits : (lanes.val.flatMap keys).length ≤ Usize.max := by
      simpa only [inventory.length_eq, List.length_map] using room
    obtain ⟨n, sum, rank⟩ := rank_sum lanes k sorted fits
    refine ⟨some n, by simp only [first_position, run, bind_ok, sum], ?_⟩
    rw [found]
    exact congrArg some (rank.trans ((inventory.filter _).length_eq.trans count))

end PfcControl.Switch
