import Proof.Hierarchy.Groups
import Proof.Hierarchy.Keys
import Proof.Trees.Ids

/-!
A hierarchy occupies the first block of flow IDs, followed by each timer
in declaration order. Both the completion waits on the second timer and
the entry waits on the hierarchy resolve against this same finite table.
-/

namespace HierarchyGroups

open Aeneas Aeneas.Std Result Protocols RustEndpoints HierarchySpec HierarchyCompiler CollectiveProof
open DependencySpec (Group)
open CollectiveWitness (w64)
open HierarchyWitness (flowId Table)

def Fixture.stamp (c : Fixture) := stampOf c.key (w64 0) (w64 0) (w64 0)

private def timerKeys (q : Group) : List SKey :=
  (List.range q.hosts.length).map fun r => .Compute (ordOf q.name) (u32 r)

def Fixture.canonical (c : Fixture) :=
  (edges c.p).map (stageKey c.p c.stride c.stamp) ++ c.timers.flatMap timerKeys

def Fixture.known (c : Fixture) (k : SKey) : Prop := k ∈ c.canonical

def Fixture.idOf (c : Fixture) (k : SKey) : U64 := w64 (c.canonical.idxOf k)

def Fixture.idFn (c : Fixture) (k : SKey) := (c.idOf k).val

def Fixture.total (c : Fixture) (n : Nat) :=
  ((c.capture.rows[n]?).map fun z => z.carrier.getD 1 0).getD 0

variable (c : Fixture)

theorem rows : Table c.capture.rows c.p c.stride c.hosts c.entry := by
  cases c
  · exact HierarchyWitness.wide_table
  · exact HierarchyWitness.single_table

theorem key_count : c.canonical.length = c.capture.rows.length := by
  rw [Fixture.canonical, List.length_append, List.length_map, edges_length]
  cases c <;> simp only [Fixture.capture, HierarchyWitness.wide, HierarchyWitness.single,
    HierarchyWitness.observe_length] <;> rfl

theorem row_limit : c.capture.rows.length ≤ 80 := by
  cases c <;> simp only [Fixture.capture, HierarchyWitness.wide, HierarchyWitness.single,
    HierarchyWitness.observe_length] <;> decide

theorem keys_nodup : c.canonical.Nodup := by cases c <;> decide +kernel

theorem id_index {k : SKey} (h : c.known k) : c.idFn k = c.canonical.idxOf k := by
  have hi := List.idxOf_lt_length_iff.mpr (show k ∈ c.canonical from h)
  rw [key_count] at hi
  have := row_limit c
  simp only [Fixture.idFn, Fixture.idOf, w64, UScalar.ofNatCore_val_eq,
    Nat.mod_eq_of_lt (by omega : c.canonical.idxOf k < 2^64)]

theorem id_lt {k : SKey} (h : c.known k) : c.idFn k < c.capture.rows.length := by
  rw [id_index c h, ← key_count]; exact List.idxOf_lt_length_iff.mpr h

theorem id_inj {a b : SKey} (ha : c.known a) (hb : c.known b)
    (eq : c.idFn a = c.idFn b) : a = b := by
  rw [id_index c ha, id_index c hb] at eq
  have ea := List.getElem?_idxOf (show a ∈ c.canonical from ha)
  rw [eq, List.getElem?_idxOf hb] at ea
  exact (Option.some.inj ea).symm

theorem id_at (i : Nat) (hi : i < c.canonical.length) : c.idFn c.canonical[i] = i := by
  rw [id_index c (List.getElem_mem _)]
  exact (keys_nodup c).idxOf_getElem i hi

theorem ids_order : c.canonical.map c.idFn = List.range c.capture.rows.length := by
  apply List.ext_getElem
  · simp [key_count]
  · intro i hi h
    rw [List.getElem_map, List.getElem_range, id_at]

def Fixture.ids (c : Fixture) : scenario.compile.identities.Ids Unit :=
  { TreeGroups.ids with id := fun _ k =>
    if k ∈ c.canonical then ok (c.idOf k) else fail .panic }

theorem ids_ok : IdsOk c.ids () c.known c.idFn := by
  refine ⟨?_, TreeGroups.ids_ok.ascending, TreeGroups.ids_ok.append⟩
  intro k hk
  exact ⟨c.idOf k, by simp [Fixture.ids, show k ∈ c.canonical from hk], rfl⟩

private theorem stage_at (e : Edge) (he : e ∈ edges c.p) :
    c.known (stageKey c.p c.stride c.stamp e) ∧
    c.idFn (stageKey c.p c.stride c.stamp e) = flowId c.p e := by
  have hit : c.canonical[flowId c.p e]? = some (stageKey c.p c.stride c.stamp e) := by
    have lt := List.idxOf_lt_length_of_mem he
    rw [Fixture.canonical, flowId, List.getElem?_append_left (by simpa using lt),
      List.getElem?_map, List.getElem?_idxOf he]
    rfl
  obtain ⟨hi, found⟩ := List.getElem?_eq_some_iff.mp hit
  rw [← found]
  exact ⟨List.getElem_mem _, id_at c _ hi⟩

theorem known_stage (e : Edge) (he : e ∈ edges c.p) :
    c.known (stageKey c.p c.stride c.stamp e) := (stage_at c e he).1

theorem ids_stage (e : Edge) (he : e ∈ edges c.p) :
    c.idFn (stageKey c.p c.stride c.stamp e) = flowId c.p e := (stage_at c e he).2

theorem entries_known : ∀ q ∈ c.group :: c.timers, ∀ h ∈ q.hosts, ∀ k ∈
    (entryModel c.P depth q h).1.map (toR ordOf) ++
    ((entryModel c.P depth q h).2.map Prod.fst).map (toR ordOf), c.known k := by
  unfold Fixture.known
  cases c <;> decide +kernel

theorem bytes : ∀ q ∈ c.group :: c.timers, ∀ h ∈ q.hosts, ∀ kn ∈ (entryModel c.P depth q h).2,
    c.total (c.idFn (toR ordOf kn.1)) = kn.2 := by
  cases c <;> decide +kernel

theorem covered : Covers c.P depth ordOf c.group c.p c.stride c.stamp c.known 1 := by
  refine ⟨known_stage c, ?_⟩
  intro r hr
  have len : c.group.hosts.length = c.p.ranks := hosts_length c
  have lt : r < c.group.hosts.length := len ▸ hr
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some]
  refine ⟨?_, entries_known c _ (by simp) _ (List.getElem_mem lt)⟩
  have one : ∀ h ∈ c.group.hosts, let w := entryModel c.P depth c.group h
      w.1.length + w.2.length ≤ 1 := by cases c <;> decide +kernel
  exact one _ (List.getElem_mem lt)

theorem sizes : Sizes c.P depth ordOf c.group c.p c.stride c.stamp c.idFn c.total := by
  constructor
  · intro e he
    rw [ids_stage c e he, Fixture.total, rows c e he, Option.map_some, Option.getD_some]
    unfold HierarchyWitness.sent HierarchyWitness.transfer
    cases e.rail c.p <;> rfl
  · intro r hr
    have len : c.group.hosts.length = c.p.ranks := hosts_length c
    have lt : r < c.group.hosts.length := len ▸ hr
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some]
    exact bytes c _ (by simp) _ (List.getElem_mem lt)

def Aligned (c : Fixture) (q : Group) (entry : Nat → HierarchyWitness.Waits) : Prop :=
  ∀ h ∈ q.hosts, let w := entryModel c.P depth q h
    FlowSpec.Ascending ((w.1.map (toR ordOf)).map c.idFn) (entry h).1 ∧
    FlowSpec.Ascending (((w.2.map Prod.fst).map (toR ordOf)).map c.idFn) (entry h).2.1 ∧
    isum w.2 = (entry h).2.2

private theorem resolved (q : Group) (entry : Nat → HierarchyWitness.Waits)
    (agree : ∀ h ∈ q.hosts, let w := entryModel c.P depth q h
      ((w.1.map (toR ordOf)).map c.idFn,
        ((w.2.map Prod.fst).map (toR ordOf)).map c.idFn, isum w.2) = entry h ∧
        (entry h).1.Pairwise (· < ·) ∧ (entry h).2.1.Pairwise (· < ·)) :
    Aligned c q entry := by
  intro h hh
  obtain ⟨eq,hl,hi⟩ := agree h hh
  refine ⟨⟨hl, ?_⟩, ⟨hi, ?_⟩, ?_⟩
  · simp [← eq]
  · simp [← eq]
  · rw [← eq]

theorem waits : Aligned c c.group c.entry :=
  resolved c c.group c.entry (by cases c <;> decide +kernel)

def beginEntry (_ : Nat) : HierarchyWitness.Waits := ([],[],0)
def outEntry := HierarchyWitness.finish Fixture.wide.p Fixture.wide.hosts

theorem begin_waits : Aligned c c.start beginEntry :=
  resolved c c.start beginEntry (by cases c <;> decide +kernel)

theorem out_waits : Aligned .wide finish outEntry :=
  resolved .wide finish outEntry (by decide +kernel)

def TimerIds (c : Fixture) (q : Group) (base : Nat) : Prop :=
  ∀ r ∈ List.range q.hosts.length, let k : SKey := .Compute (ordOf q.name) (u32 r)
    c.known k ∧ c.idFn k = base + r

theorem begin_ids : TimerIds c c.start c.p.count := by
  unfold TimerIds Fixture.known
  cases c <;> decide +kernel

theorem out_ids : TimerIds .wide finish 72 := by
  unfold TimerIds Fixture.known
  decide +kernel

end HierarchyGroups
