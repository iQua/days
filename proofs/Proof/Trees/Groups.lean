import Proof.Trees.Completion
import Proof.Collective.DependencyWitness

/-! The group table for `tests/fixtures/tree_witness.toml`. The unnamed
four-rank operation has its own collective ID and entry list. The three
named groups form the dependency plan used for predecessor lookups. -/

namespace TreeGroups

open Aeneas Aeneas.Std Result Protocols RustEndpoints TreeSpec TreeProof
open CollectiveProof DependencySpec
open CollectiveWitness (w64 w32 w8 vec usize_ge plainTraffic)
open DependencyWitness (names afterOf sorted search search_ok)

def odd : Profile := ⟨5, [0,1,2,3,4], 2, 2001⟩
def even : Profile := ⟨4, [0,1,2,3], 4, 4007⟩

private def branch (up : Nat) (a b : Nat := 2^32 - 1) : Branch :=
  ⟨w32 up, Array.from [w32 a, w32 b, w32 (2^32 - 1)] (by rfl)⟩

/-- Rank order for each of the two trees, with unused child slots set to MAX. -/
def oddBranches : alloc.vec.Vec Branch := vec [
  branch 0 4, branch 2, branch 4 1 3, branch 2, branch 0 2,
  branch 1 3, branch 1 0, branch 3, branch 0 2 4, branch 3]

def evenBranches : alloc.vec.Vec Branch := vec [
  branch 0 2, branch 2, branch 0 1 3, branch 2,
  branch 1, branch 3 0 2, branch 1, branch 3 1]

def oddC : CollectiveSpec.Collective :=
  ⟨.treeAllReduce, 5, 2001, .equalRemainderLast, [], [2,0,1,2,3,4]⟩
def evenC : CollectiveSpec.Collective :=
  ⟨.treeAllReduce, 4, 4007, .equalRemainderLast, [], [4,0,1,2,3]⟩

def finish : Group := ⟨"finish", [4,3,2,1,0], ["odd"], .compute⟩
def start : Group := ⟨"start", [0,1,2,3,4], [], .compute⟩
def named : Group := ⟨"odd", [0,1,2,3,4], ["start"], .collective oddC⟩
def anon : Group := ⟨"", [3,1,2,0], ["finish","odd"], .collective evenC⟩
def P : Plan := [finish, start, named]

/-- TCP ignores the arrival distribution and records a zero interval. -/
def oddKey : CollectiveProof.Key where
  issue_order := w32 1
  algorithm := .TreeAllReduce
  flow_count := w64 5
  sources := vec (named.hosts.map w64)
  sinks := vec []
  priority := w8 0
  traffic := { plainTraffic 2001 with interval_ns := w64 0 }
  «name» := some "odd"
  after := afterOf named.after
  shape := some (.Trees (w32 2) oddBranches)
  chunk := .EqualRemainderLast
  rendezvous := none

def evenKey : CollectiveProof.Key where
  issue_order := w32 2
  algorithm := .TreeAllReduce
  flow_count := w64 4
  sources := vec (anon.hosts.map w64)
  sinks := vec []
  priority := w8 0
  traffic := { plainTraffic 4007 with interval_ns := w64 500, kind := .Roce (w64 0) }
  «name» := none
  after := afterOf anon.after
  shape := some (.Trees (w32 4) evenBranches)
  chunk := .EqualRemainderLast
  rendezvous := none

def layout : Layout := ⟨vec [], vec [], vec []⟩

private def represents (p : Profile) (bs : alloc.vec.Vec Branch) : Prop :=
  ∀ k ∈ [0,1], ∀ r ∈ List.range p.ranks,
    bs.val[k * p.ranks + r]?.map (fun b => (b.parent.val, b.children.val.map (·.val))) =
      some (parent p k r, children p k r ++ List.replicate (3 - (children p k r).length) (2^32-1))

private theorem atRank {p : Profile} {bs : alloc.vec.Vec Branch} (h : represents p bs)
    (k r : Nat) (hr : r < p.ranks) :
    ∃ b, bs.val[(k%2)*p.ranks+r]? = some b ∧ Packed b p k r := by
  have hm : k%2 ∈ [0,1] := by simp; omega
  have rep := h _ hm _ (List.mem_range.mpr hr)
  rw [parent_mod, children_mod] at rep
  obtain ⟨b, hb, eq⟩ := Option.map_eq_some_iff.mp rep
  exact ⟨b, hb, Prod.mk.inj eq⟩

theorem odd_shape : Shape odd oddKey (w32 2) oddBranches :=
  ⟨profile_valid (servers := named.hosts) (channels := 2) (total := 2001) rfl,
    rfl, rfl, rfl, rfl, rfl, atRank (by unfold represents; decide +kernel)⟩

theorem even_shape : Shape even evenKey (w32 4) evenBranches :=
  ⟨profile_valid (servers := anon.hosts) (channels := 4) (total := 4007) rfl,
    rfl, rfl, rfl, rfl, rfl, atRank (by unfold represents; decide +kernel)⟩

private theorem coll_ok {q : Group} {C : CollectiveSpec.Collective} {k : CollectiveProof.Key}
    {c : U32} {bs : alloc.vec.Vec Branch} {S : U64}
    (h : Shape (treeProfile C) k c bs) (ha : C.algorithm = .treeAllReduce)
    (hs : k.traffic.termination = .Bytes S) (ht : S.val = C.total)
    (spec : C = specOf k S.val C.pairs) (small : k.flow_count.val ≤ 5)
    (len : k.sources.length = k.flow_count.val) (hosts : ulist k.sources.val = q.hosts)
    (after : afterNamesOf k.after = q.after) : CollOk q C k layout S := by
  have ch : channelsOf k = [] := by simp [channelsOf, h.shape]
  refine ⟨⟨hs, by omega, len, by simp [ch], by simp [ch], by simp [ch], ?_, ?_, ?_⟩,
    spec, ?_, hosts, after, by simp [ha], by simp [ha], fun _ => TreeProof.completion_spec h ha hs ht, by simp [ha], by simp [ha], by simp [ha], by simp [ha]⟩
  · simp [h.algorithm, algOf, CollectiveSpec.Algorithm.standard]
  · simp [h.algorithm]
  · exact (Nat.mul_le_mul small small).trans (le_trans (by decide) usize_ge)
  · rw [spec]
    exact identity_agrees _ _ _ ch _ rfl rfl

theorem odd_ok : CollOk named oddC oddKey layout (w64 2001) :=
  coll_ok odd_shape rfl rfl rfl rfl (by decide) rfl rfl rfl

theorem even_ok : CollOk anon evenC evenKey layout (w64 4007) :=
  coll_ok even_shape rfl rfl rfl rfl (by decide) rfl rfl rfl

/-- Ordinals are local to each kind. The empty name is used only for
the model of the unnamed dependent, never for a predecessor lookup. -/
def ordOf : String → U64
  | "start" | "" => w64 1
  | _ => w64 0

def depth : String → Nat
  | "start" => 0
  | "odd" => 1
  | "finish" => 2
  | _ => 3

theorem follows (g : Group) (hg : g ∈ P) : Follows P g := by
  apply DependencyWitness.follows_of
  exact (show ∀ q ∈ P, DependencyWitness.followsB P q = true by decide +kernel) g hg

theorem named_follows : Follows P named := follows _ (by simp [P])

theorem anon_follows : Follows P anon := DependencyWitness.follows_of (by decide +kernel)

theorem plan_ok : PlanOk P depth :=
  ⟨by decide +kernel, fun g hg => (follows g hg).known, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem admissible : Admissible P := ⟨plan_ok.unique, follows, depth, plan_ok.down⟩

def table : scenario.compile.entries.Groups Plan where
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
  collective _ id :=
    match id.val with
    | 0 => ok (oddKey, layout)
    | 1 => ok (evenKey, layout)
    | _ => fail .panic

theorem named_lookup : table.collective P (ordOf named.name) = ok (oddKey, layout) := rfl
theorem anon_lookup : table.collective P (ordOf anon.name) = ok (evenKey, layout) := rfl

private theorem tables_ok :
    TablesOk table P (fun nm => ∃ q ∈ P, q.name = nm) (hostsOf P) := by
  constructor
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨alloc.vec.Vec.deref (vec (q.hosts.map w64)), ?_⟩
    simp only [table, hostsOf, find_self plan_ok.unique hq, true_and]
    have hosts : ∀ g ∈ P, ulist (vec (g.hosts.map w64)).val = g.hosts ∧
        (vec (g.hosts.map w64)).val.length < 2 ^ 32 := by decide +kernel
    simpa using hosts q hq
  · intro t
    refine ⟨sorted t, rfl, ?_, fun h => ⟨_, rfl, ?_⟩⟩
    · simpa [sorted] using List.mergeSort_perm t.val (fun a b => decide (a.1.val ≤ b.1.val))
    · simpa using search_ok (alloc.vec.Vec.deref (sorted t)) h

theorem groups_ok : GroupsOk table P P ordOf := by
  refine ⟨?_, ?_, tables_ok, ?_, by decide +kernel, ?_⟩
  · intro a
    refine ⟨names a, rfl, ?_⟩
    cases a with
    | none => rfl
    | some a => cases a <;> rfl
  · intro sl nm
    exact ⟨_, rfl, decide_eq_true_eq.to_iff⟩
  · intro q hq
    simp only [table, find_self plan_ok.unique hq]
  · intro q hq C hk
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · cases hk
    · cases hk
    · cases hk
      exact ⟨oddKey, layout, w64 2001, named_lookup, odd_ok⟩

theorem inj : Inj ordOf (KeyOk P) := keyOk_inj groups_ok.ordInj plan_ok.unique

/-- The shipped rank builder on each collective's own participant order. -/
def Ranked (key : CollectiveProof.Key) : Prop :=
  ∃ R, scenario.compile.entries.ranks table P key.after (alloc.vec.Vec.deref key.sources) = ok R

private theorem ranked {q : Group} {C : CollectiveSpec.Collective}
    {key : CollectiveProof.Key} {S : U64}
    (hq : Follows P q) (hco : CollOk q C key layout S) : Ranked key := by
  obtain ⟨R, hr, _⟩ := after_ranks_spec table P (fun nm => ∃ q ∈ P, q.name = nm) (hostsOf P)
    groups_ok.tables afterNamesOf groups_ok.names key.after (by
      rw [hco.after]
      intro nm hm
      obtain ⟨g, hg, _⟩ := hq.known nm hm
      exact ⟨g, find_mem hg⟩) (alloc.vec.Vec.deref key.sources)
  exact ⟨R, hr⟩

theorem odd_ranks : Ranked oddKey := ranked named_follows odd_ok
theorem even_ranks : Ranked evenKey := ranked anon_follows even_ok

/-- Compute the capacity and byte bounds of the actual parent lists. -/
theorem entry_bounds : ∀ g ∈ [named, anon], ∀ h ∈ g.hosts,
    (entryModel P depth g h).1.length ≤ 5 ∧ (entryModel P depth g h).2.length ≤ 2 ∧
    isum (entryModel P depth g h).2 ≤ 2001 := by
  decide +kernel

def Room (q : Group) (C : CollectiveSpec.Collective) : Prop :=
  ∀ r < C.n, (entryModel P depth q q.hosts[r]!).1.length + 2 ^ 31 < Usize.max ∧
    (entryModel P depth q q.hosts[r]!).2.length + 2 ^ 31 < Usize.max

private theorem room {q : Group} {C : CollectiveSpec.Collective}
    {key : CollectiveProof.Key} {S : U64} (hq : q ∈ [named, anon]) (hco : CollOk q C key layout S) :
    Room q C := by
  intro r hr
  have hr' : r < q.hosts.length := by rw [collOk_len hco]; exact hr
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hr', Option.getD_some]
  obtain ⟨hl, hi, _⟩ := entry_bounds q hq _ (List.getElem_mem hr')
  have := usize_ge
  constructor <;> omega

theorem odd_room : Room named oddC := room (by simp) odd_ok
theorem even_room : Room anon evenC := room (by simp) even_ok

/-- The concrete table supplies both rank construction and typed waits to
the shipped root callback for every rank, without looking up the dependent. -/
def Rooted (q : Group) (C : CollectiveSpec.Collective) (key : CollectiveProof.Key) : Prop :=
  ∃ R, scenario.compile.entries.ranks table P key.after (alloc.vec.Vec.deref key.sources) = ok R ∧
    ∃ ent : Nat → core.result.Result CollectiveProof.Waits scenario.compile.entries.Overflow,
      (∀ r : U32, r.val < key.flow_count.val →
        (scenario.compile.entries.Entries.Insts.DaysScenarioCompileStagesEntriesOverflow table).entry
          (RootsOf P key R) r = ok (ent r.val)) ∧
      ∀ r < C.n, Out ordOf (entryModel P depth q q.hosts[r]!) (ent r) ∧
        EntryWaits P q.after q.hosts[r]! (entryModel P depth q q.hosts[r]!).1
          (entryModel P depth q q.hosts[r]!).2
          (isum (entryModel P depth q q.hosts[r]!).2)

theorem odd_roots : Rooted named oddC oddKey := by
  obtain ⟨R, hr⟩ := odd_ranks
  exact ⟨R, hr, roots_entries groups_ok plan_ok inj named named_follows (by decide)
    oddC rfl oddKey layout (w64 2001) odd_ok R hr odd_room⟩

theorem even_roots : Rooted anon evenC evenKey := by
  obtain ⟨R, hr⟩ := even_ranks
  exact ⟨R, hr, roots_entries groups_ok plan_ok inj anon anon_follows (by decide)
    evenC rfl evenKey layout (w64 4007) even_ok R hr even_room⟩

end TreeGroups
