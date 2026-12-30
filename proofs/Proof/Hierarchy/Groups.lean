import Proof.Hierarchy.Capture
import Proof.Hierarchy.Declaration
import Proof.Collective.DependencyWitness

/-!
Both fixtures have a compute predecessor and one hierarchy at ordinal zero.
Only the 2×4 group has a name and a compute successor. The 3×1 hierarchy
can look up its predecessor but does not itself occur in the name table.
-/

namespace HierarchyGroups

open Aeneas Aeneas.Std Result Protocols RustEndpoints HierarchySpec HierarchyCompiler
open CollectiveProof DependencySpec
open CollectiveWitness (w64 w32 w8 vec usize_ge plainTraffic)
open DependencyWitness (names afterOf sorted search search_ok)

inductive Fixture | wide | single
  deriving DecidableEq

def Fixture.p : Fixture → Profile
  | .wide => HierarchyWitness.wideProfile
  | .single => HierarchyWitness.singleProfile

def Fixture.stride : Fixture → Nat
  | .wide => 2
  | .single => 3

def Fixture.hosts : Fixture → List Nat
  | .wide => HierarchyWitness.wideHosts
  | .single => HierarchyWitness.singleHosts

def Fixture.capture : Fixture → HierarchyWitness.Capture
  | .wide => HierarchyWitness.wide
  | .single => HierarchyWitness.single

def Fixture.entry (c : Fixture) := HierarchyWitness.entry c.p c.hosts

def Fixture.C (c : Fixture) : CollectiveSpec.Collective :=
  ⟨.hierarchy, c.p.ranks, c.p.total, .equalRemainderLast, [], dimensions c.p c.stride⟩

def Fixture.group (c : Fixture) : Group :=
  ⟨if c == .wide then "wide" else "", c.hosts, ["begin"], .collective c.C⟩

def Fixture.start (c : Fixture) : Group := ⟨"begin", c.hosts, [], .compute⟩

def finish : Group := ⟨"out", Fixture.wide.hosts, ["wide"], .compute⟩

def Fixture.P (c : Fixture) : Plan :=
  if c == .wide then [c.start, finish, c.group] else [c.start]

def Fixture.timers (c : Fixture) : List Group :=
  if c == .wide then [c.start, finish] else [c.start]

def Fixture.grid (c : Fixture) : Grid :=
  ⟨w32 c.p.localRanks, w32 c.p.servers, w32 c.p.steps, w32 (c.p.channel c.stride)⟩

def Fixture.key (c : Fixture) : CollectiveProof.Key where
  issue_order := w32 0
  algorithm := .HierarchicalAllReduce
  flow_count := w64 c.p.ranks
  sources := vec (c.hosts.map w64)
  sinks := vec []
  priority := w8 0
  traffic := { plainTraffic c.p.total with interval_ns := w64 0 }
  «name» := if c == .wide then some "wide" else none
  after := afterOf c.group.after
  shape := some (.Hierarchy c.grid)
  chunk := .EqualRemainderLast
  rendezvous := none

def layout : Layout := ⟨vec [], vec [], vec []⟩

def ordOf (s : String) : U64 := if s = "out" then w64 1 else w64 0

def depth : String → Nat
  | "begin" => 0
  | "out" => 2
  | _ => 1

variable (c : Fixture)

theorem shape : Shape c.p c.key c.grid (w32 c.stride) := by
  cases c <;> exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,by decide +kernel⟩

theorem small : c.p.ranks * c.p.ranks ≤ Usize.max := by
  have h : c.p.ranks * c.p.ranks ≤ 64 := by cases c <;> decide
  exact h.trans (le_trans (by decide) usize_ge)

theorem hosts_length : c.hosts.length = c.p.ranks := by cases c <;> rfl

theorem source_count : c.key.sources.length = c.p.ranks := by cases c <;> rfl

theorem total_bytes : (w64 c.p.total).val = c.p.total := by cases c <;> rfl

theorem stride_val : (w32 c.stride).val = c.stride := by cases c <;> rfl

theorem timer_mem : ∀ q ∈ c.timers, q ∈ c.P := by
  intro q hq
  cases c <;> simp [Fixture.P, Fixture.timers] at hq ⊢ <;> grind

theorem follows : Follows c.P c.group := by
  apply DependencyWitness.follows_of
  cases c <;> decide +kernel

theorem named_follows (g : Group) (hg : g ∈ c.P) : Follows c.P g := by
  apply DependencyWitness.follows_of
  have all : ∀ q ∈ c.P, DependencyWitness.followsB c.P q = true := by
    cases c <;> decide +kernel
  exact all g hg

theorem plan_ok : PlanOk c.P depth :=
  ⟨by cases c <;> decide +kernel, fun g hg => (named_follows c g hg).known,
    by cases c <;> decide +kernel, by cases c <;> decide +kernel, by cases c <;> decide +kernel⟩

theorem admissible : Admissible c.P :=
  ⟨(plan_ok c).unique, named_follows c, depth, (plan_ok c).down⟩

def Fixture.table (c : Fixture) : scenario.compile.entries.Groups Plan where
  names _ a := ok (names a)
  lists _ sl nm := ok (decide (nm ∈ sl.val))
  group rows nm :=
    match find rows nm with
    | none => fail .panic
    | some q => ok (if q.isCompute then .Compute (ordOf nm) else .Collective (ordOf nm))
  hosts rows nm :=
    match find rows nm with
    | none => fail .panic
    | some q => ok (alloc.vec.Vec.deref (vec (q.hosts.map w64)))
  sorted _ t := ok (sorted t)
  search _ sl host := ok (search sl host)
  collective _ id := if id.val = 0 then ok (c.key, layout) else fail .panic

theorem lookup : c.table.collective c.P (ordOf c.group.name) = ok (c.key, layout) := by
  cases c <;> rfl

private theorem tables_ok :
    TablesOk c.table c.P (fun nm => ∃ q ∈ c.P, q.name = nm) (hostsOf c.P) := by
  constructor
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨alloc.vec.Vec.deref (vec (q.hosts.map w64)), ?_⟩
    simp only [Fixture.table, hostsOf, find_self (plan_ok c).unique hq, true_and]
    have hosts : ∀ g ∈ c.P, ulist (vec (g.hosts.map w64)).val = g.hosts ∧
        (vec (g.hosts.map w64)).val.length < 2 ^ 32 := by cases c <;> decide +kernel
    simpa using hosts q hq
  · intro t
    refine ⟨sorted t, rfl, ?_, fun h => ⟨_, rfl, ?_⟩⟩
    · simpa [sorted] using List.mergeSort_perm t.val (fun a b => decide (a.1.val ≤ b.1.val))
    · simpa using search_ok (alloc.vec.Vec.deref (sorted t)) h

theorem entry_bounds : ∀ g ∈ c.group :: c.timers, ∀ h ∈ g.hosts,
    (entryModel c.P depth g h).1.length ≤ 1 ∧ (entryModel c.P depth g h).2.length ≤ 1 ∧
    isum (entryModel c.P depth g h).2 ≤ 4000 := by
  cases c <;> decide +kernel

theorem bounds {q : Group} (hq : q ∈ c.group :: c.timers) (r : Nat)
    (hr : r < q.hosts.length) :
    (entryModel c.P depth q q.hosts[r]!).1.length + 2 ^ 31 < Usize.max ∧
    (entryModel c.P depth q q.hosts[r]!).2.length + 2 ^ 31 < Usize.max ∧
    isum (entryModel c.P depth q q.hosts[r]!).2 ≤ 4000 := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
  obtain ⟨a,b,t⟩ := entry_bounds c q hq _ (List.getElem_mem hr)
  have := usize_ge
  exact ⟨by omega, by omega, t⟩

theorem room : ∀ r < c.C.n,
    (entryModel c.P depth c.group c.group.hosts[r]!).1.length + 2 ^ 31 < Usize.max ∧
    (entryModel c.P depth c.group c.group.hosts[r]!).2.length + 2 ^ 31 < Usize.max := by
  intro r hr
  have len : c.group.hosts.length = c.C.n := hosts_length c
  have b := bounds c (q := c.group) (by simp) r (by omega)
  exact ⟨b.1,b.2.1⟩

theorem coll_ok : CollOk c.group c.C c.key layout (w64 c.p.total) := by
  have spec : c.C = specOf c.key (w64 c.p.total).val c.C.pairs := by cases c <;> rfl
  have admitted := (shape c).admitted (S := w64 c.p.total) rfl (source_count c) (small c)
  refine ⟨admitted, spec, ?_, by cases c <;> rfl, by cases c <;> rfl,
    by simp [Fixture.C], by simp [Fixture.C], by simp [Fixture.C], by simp [Fixture.C], ?_, by simp [Fixture.C], by simp [Fixture.C]⟩
  · rw [spec]
    exact identity_agrees c.key (w64 c.p.total) _ rfl _ rfl rfl
  · intro _
    exact completion_spec (shape c) rfl (S := w64 c.p.total) rfl rfl (total_bytes c) rfl
      (by rw [stride_val]; rfl)

theorem groups_ok : GroupsOk c.table c.P c.P ordOf := by
  refine ⟨?_, ?_, tables_ok c, ?_, by cases c <;> decide +kernel, ?_⟩
  · intro a
    refine ⟨names a, rfl, ?_⟩
    cases a with
    | none => rfl
    | some a => cases a <;> rfl
  · intro sl nm
    exact ⟨_, rfl, decide_eq_true_eq.to_iff⟩
  · intro q hq
    simp only [Fixture.table, find_self (plan_ok c).unique hq]
  · intro q hq C hk
    cases c with
    | wide =>
      change q ∈ [Fixture.wide.start, finish, Fixture.wide.group] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> cases hk
      exact ⟨_,_,_,lookup .wide,coll_ok .wide⟩
    | single =>
      change q ∈ [Fixture.single.start] at hq
      cases List.mem_singleton.mp hq
      cases hk

theorem inj : Inj ordOf (KeyOk c.P) := keyOk_inj (groups_ok c).ordInj (plan_ok c).unique

/-- The rank builder and the entry callback run on the explicit source
order in both fixtures. The dependent's own name is never looked up. -/
def Ranked (c : Fixture) : Prop :=
  ∃ R, scenario.compile.entries.ranks c.table c.P c.key.after
    (alloc.vec.Vec.deref c.key.sources) = ok R

theorem ranked : Ranked c := by
  obtain ⟨R, hr, _⟩ := after_ranks_spec c.table c.P (fun nm => ∃ q ∈ c.P, q.name = nm)
    (hostsOf c.P) (groups_ok c).tables afterNamesOf (groups_ok c).names c.key.after (by
      rw [(coll_ok c).after]
      intro nm hm
      obtain ⟨g, hg, _⟩ := (follows c).known nm hm
      exact ⟨g, find_mem hg⟩) (alloc.vec.Vec.deref c.key.sources)
  exact ⟨R, hr⟩

def Rooted (c : Fixture) : Prop :=
  ∃ R, scenario.compile.entries.ranks c.table c.P c.key.after
      (alloc.vec.Vec.deref c.key.sources) = ok R ∧
    ∃ ent : Nat → core.result.Result CollectiveProof.Waits scenario.compile.entries.Overflow,
      (∀ r : U32, r.val < c.key.flow_count.val →
        (scenario.compile.entries.Entries.Insts.DaysScenarioCompileStagesEntriesOverflow
          c.table).entry (RootsOf c.P c.key R) r = ok (ent r.val)) ∧
      ∀ r < c.C.n, let h := c.group.hosts[r]!
        Out ordOf (entryModel c.P depth c.group h) (ent r) ∧
        EntryWaits c.P c.group.after h (entryModel c.P depth c.group h).1
          (entryModel c.P depth c.group h).2 (isum (entryModel c.P depth c.group h).2)

theorem roots : Rooted c := by
  obtain ⟨R,hr⟩ := ranked c
  exact ⟨R, hr, roots_entries (groups_ok c) (plan_ok c) (inj c) c.group (follows c)
    (by cases c <;> decide) c.C rfl c.key layout (w64 c.p.total) (coll_ok c) R hr (room c)⟩

end HierarchyGroups
