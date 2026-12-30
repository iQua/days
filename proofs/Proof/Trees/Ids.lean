import Proof.Trees.Groups
import Proof.Trees.Observe
import Proof.Trees.Bridge
import Proof.Collective.Joins

/-! The identity table for the tree fixture. Its 40 transfer keys precede
the two five-rank compute groups in canonical flow order. -/

namespace TreeGroups

open Aeneas Aeneas.Std Result Protocols RustEndpoints TreeSpec TreeProof CollectiveProof
open CollectiveWitness (w64)

deriving instance DecidableEq for RustTime.image.CollectivePhase
deriving instance DecidableEq for scenario.compile.CollectiveStagePosition
deriving instance DecidableEq for scenario.compile.rendezvous.Task
deriving instance DecidableEq for scenario.compile.rendezvous.Position
deriving instance DecidableEq for scenario.compile.rendezvous.StagePlace
deriving instance DecidableEq for scenario.compile.StageKey

def oddStamp : Stamp := stampOf oddKey (w64 0) (w64 0) (w64 0)
def evenStamp : Stamp := stampOf evenKey (w64 1) (w64 0) (w64 1)

private def keyList (xs ys : List Edge) : List SKey :=
  (xs.map (stageKey oddStamp odd) ++ ys.map (stageKey evenStamp even)) ++
  ((List.range finish.hosts.length).map (fun r => .Compute (ordOf finish.name) (u32 r)) ++
    (List.range start.hosts.length).map (fun r => .Compute (ordOf start.name) (u32 r)))

/-- The same ordered edge lists and rank orders as the real-run observer. -/
def canonical : List SKey := keyList (TreeWitness.sorted odd) (TreeWitness.sorted even)

private theorem perm : canonical.Perm (keyList (edges odd) (edges even)) := by
  have h (p : Profile) : (TreeWitness.sorted p).Perm (edges p) := List.mergeSort_perm _ _
  exact (((h odd).map (stageKey oddStamp odd)).append
    ((h even).map (stageKey evenStamp even))).append_right _

def known (k : SKey) : Prop := k ∈ canonical

/-- Membership is independent of the final flow order. -/
theorem known_iff (k : SKey) : known k ↔ k ∈ keyList (edges odd) (edges even) :=
  perm.mem_iff

def idOf (k : SKey) : U64 := w64 (canonical.idxOf k)

/-- Stage IDs start at 0, 16, 40 and 45, respectively. -/
theorem block_sizes : (TreeWitness.sorted odd).length = 16 ∧
    (TreeWitness.sorted even).length = 24 ∧ finish.hosts.length = 5 ∧ start.hosts.length = 5 := by
  simp only [TreeWitness.sorted, List.length_mergeSort]
  decide +kernel

theorem key_count : canonical.length = 50 := perm.length_eq.trans (by decide +kernel)

theorem keys_nodup : canonical.Nodup := perm.nodup_iff.mpr (by decide +kernel)

theorem id_index {k : SKey} (h : known k) : (idOf k).val = canonical.idxOf k := by
  have hi := List.idxOf_lt_length_iff.mpr (show k ∈ canonical from h)
  rw [key_count] at hi
  simp only [idOf, w64, UScalar.ofNatCore_val_eq,
    Nat.mod_eq_of_lt (by omega : canonical.idxOf k < 2^64)]

theorem id_lt {k : SKey} (h : known k) : (idOf k).val < 50 := by
  rw [id_index h, ← key_count]; exact List.idxOf_lt_length_iff.mpr h

theorem id_inj {a b : SKey} (ha : known a) (hb : known b)
    (eq : (idOf a).val = (idOf b).val) : a = b := by
  rw [id_index ha, id_index hb] at eq
  have ea := List.getElem?_idxOf (show a ∈ canonical from ha)
  rw [eq, List.getElem?_idxOf hb] at ea
  exact (Option.some.inj ea).symm

theorem id_at (i : Nat) (hi : i < canonical.length) : (idOf canonical[i]).val = i := by
  rw [id_index (List.getElem_mem _)]
  exact keys_nodup.idxOf_getElem i hi

theorem ids_order : canonical.map (fun k => (idOf k).val) = List.range 50 := by
  apply List.ext_getElem
  · simp [key_count]
  · intro i hi h
    rw [List.getElem_map, List.getElem_range, id_at]

private def ascending (v : alloc.vec.Vec U64) : alloc.vec.Vec U64 :=
  alloc.vec.Vec.from (v.val.dedup.mergeSort (fun a b => decide (a.val ≤ b.val))) (by
    rw [List.length_mergeSort]
    exact (List.dedup_sublist _).length_le.trans v.property)

private theorem ascending_spec (v : alloc.vec.Vec U64) :
    FlowSpec.Ascending (v.val.map (·.val)) ((ascending v).val.map (·.val)) := by
  have le : (ascending v).val.Pairwise (fun a b => a.val ≤ b.val) := by
    simpa [ascending] using List.pairwise_mergeSort
      (le := fun a b : U64 => decide (a.val ≤ b.val))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => Nat.le_trans)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => Nat.le_total _ _) v.val.dedup
  have nd : (ascending v).val.Nodup := by
    simpa [ascending] using (List.mergeSort_perm v.val.dedup
      (fun a b => decide (a.val ≤ b.val))).nodup_iff.mpr (List.nodup_dedup _)
  constructor
  · rw [List.pairwise_map]
    exact (List.pairwise_and_iff.mpr ⟨le, nd⟩).imp fun h =>
      lt_of_le_of_ne h.1 (fun eq => h.2 (UScalar.eq_of_val_eq eq))
  · intro x
    simp [ascending, List.mem_map]

/-- Out-of-table identities and appends that exceed the address space fail. -/
def ids : scenario.compile.identities.Ids Unit where
  id _ k := if k ∈ canonical then ok (idOf k) else fail .panic
  ascending _ v := ok (ascending v)
  append _ a b :=
    if h : a.val.length + b.val.length ≤ Usize.max then
      ok (alloc.vec.Vec.from (a.val ++ b.val) (by simpa using h))
    else fail .panic

theorem ids_ok : IdsOk ids () known (fun k => (idOf k).val) := by
  constructor
  · intro k hk
    exact ⟨idOf k, by simp [ids, show k ∈ canonical from hk], rfl⟩
  · intro v
    exact ⟨ascending v, rfl, ascending_spec v⟩
  · intro a b h
    exact ⟨alloc.vec.Vec.from (a.val ++ b.val) (by simpa using h), by simp [ids, h], by simp⟩

theorem odd_known (e : Edge) (he : e ∈ edges odd) : known (stageKey oddStamp odd e) :=
  perm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem he)))

theorem even_known (e : Edge) (he : e ∈ edges even) : known (stageKey evenStamp even e) :=
  perm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem he)))

theorem named_entries_known : ∀ h ∈ named.hosts, ∀ k ∈
    (entryModel P depth named h).1.map (toR ordOf) ++
      ((entryModel P depth named h).2.map Prod.fst).map (toR ordOf), known k := by
  simp only [known, perm.mem_iff]
  decide +kernel

theorem anon_entries_known : ∀ h ∈ anon.hosts, ∀ k ∈
    (entryModel P depth anon h).1.map (toR ordOf) ++
      ((entryModel P depth anon h).2.map Prod.fst).map (toR ordOf), known k := by
  simp only [known, perm.mem_iff]
  decide +kernel

end TreeGroups
