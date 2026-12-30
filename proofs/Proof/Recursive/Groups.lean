import Proof.Recursive.Capture
import Proof.Recursive.Declaration
import Proof.Collective.DependencyWitness

/-!
The six groups in tests/fixtures/recursive_witness.toml. The plan lists
the named timers and collectives. The unnamed gather has an ordinal in
the collective table and can depend on the plan, but cannot be a parent.
-/

namespace RecursiveGroups

open Aeneas Aeneas.Std Result Protocols RustEndpoints RecursiveSpec RecursiveCompiler
open CollectiveProof DependencySpec
open CollectiveWitness (w64 w32 w8 vec usize_ge plainTraffic)
open DependencyWitness (names afterOf sorted search search_ok)
open RecursiveWitness (xs ys middleHosts globalProfile shardProfile gatherProfile)

/-- The actual permutation of physical slots by logical rank. -/
def slots : RecursiveProof.Slots := vec ([0,4,2,6,1,5,3,7].map w32)

private def collective (p : Profile) : CollectiveSpec.Collective :=
  ⟨.recursive p.op, p.ranks, p.total, .equalRemainderLast, [], []⟩

def globalC := collective globalProfile
def shardC := collective shardProfile
def gatherC := collective gatherProfile

def beginGroup : Group := ⟨"begin", xs, [], .compute⟩
def middleGroup : Group := ⟨"middle", middleHosts, ["global"], .compute⟩
def outGroup : Group := ⟨"out", ys, ["shard"], .compute⟩
def globalGroup : Group := ⟨"global", xs, ["begin"], .collective globalC⟩
def shardGroup : Group := ⟨"shard", ys, ["middle","global"], .collective shardC⟩
def gatherGroup : Group := ⟨"", ys, ["out","shard"], .collective gatherC⟩

def P : Plan := [beginGroup, middleGroup, outGroup, globalGroup, shardGroup]

/-- Issue order encodes the declared zero-based ordinal plus one.
TCP has a zero arrival interval. The RoCE pacer uses 500 ns. -/
private def key (p : Profile) (g : Group) (issue : Nat)
    (traffic : scenario.compile.TrafficKey) : CollectiveProof.Key where
  issue_order := w32 (issue+1)
  algorithm := RecursiveProof.algorithm p.op
  flow_count := w64 p.ranks
  sources := vec (g.hosts.map w64)
  sinks := vec []
  priority := w8 0
  traffic := traffic
  «name» := if g.name = "" then none else some g.name
  after := afterOf g.after
  shape := some (.Recursive (w32 3) slots)
  chunk := .EqualRemainderLast
  rendezvous := none

def globalKey := key globalProfile globalGroup 0
  { plainTraffic 8000 with interval_ns := w64 0 }

def shardKey := key shardProfile shardGroup 1
  { plainTraffic 4008 with interval_ns := w64 500, kind := .Roce (w64 0) }

def gatherKey := key gatherProfile gatherGroup 2
  { plainTraffic 4008 with interval_ns := w64 0 }

def layout : Layout := ⟨vec [], vec [], vec []⟩

private theorem permutation (p : Profile) (n : p.ranks = 8) : RecursiveProof.SlotsOk p slots := by
  constructor
  · exact n.symm
  · intro r hr
    have facts : ∀ i ∈ List.range 8, slots.val[i]?.map (·.val) = some (rev 3 i) := by
      decide +kernel
    have depth : p.depth = 3 := by rw [Profile.depth,n]; rfl
    rw [depth]
    exact Option.map_eq_some_iff.mp (facts r (List.mem_range.mpr (by omega)))

theorem global_shape : Shape globalProfile globalKey (w32 3) slots :=
  ⟨rfl,rfl,rfl,rfl,rfl,permutation _ rfl⟩

theorem shard_shape : Shape shardProfile shardKey (w32 3) slots :=
  ⟨rfl,rfl,rfl,rfl,rfl,permutation _ rfl⟩

theorem gather_shape : Shape gatherProfile gatherKey (w32 3) slots :=
  ⟨rfl,rfl,rfl,rfl,rfl,permutation _ rfl⟩

def ordOf : String → U64
  | "middle" | "shard" => w64 1
  | "out" | "" => w64 2
  | _ => w64 0

def depth : String → Nat
  | "begin" => 0
  | "global" => 1
  | "middle" => 2
  | "shard" => 3
  | "out" => 4
  | _ => 5

theorem follows (g : Group) (hg : g ∈ P) : Follows P g := by
  apply DependencyWitness.follows_of
  exact (show ∀ q ∈ P, DependencyWitness.followsB P q = true by decide +kernel) g hg

theorem global_follows : Follows P globalGroup := follows _ (by simp [P])
theorem shard_follows : Follows P shardGroup := follows _ (by simp [P])
theorem gather_follows : Follows P gatherGroup := DependencyWitness.follows_of (by decide +kernel)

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
    | 0 => ok (globalKey, layout)
    | 1 => ok (shardKey, layout)
    | 2 => ok (gatherKey, layout)
    | _ => fail .panic

theorem global_lookup : table.collective P (ordOf globalGroup.name) = ok (globalKey, layout) := rfl
theorem shard_lookup : table.collective P (ordOf shardGroup.name) = ok (shardKey, layout) := rfl
theorem gather_lookup : table.collective P (ordOf gatherGroup.name) = ok (gatherKey, layout) := rfl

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

/-- The two mixed lists contain one timer and one collective ACK.
Only the collective contributes a delivery, of at most 4000 bytes. -/
theorem entry_bounds : ∀ g ∈ P ++ [gatherGroup], ∀ h ∈ g.hosts,
    (entryModel P depth g h).1.length ≤ 2 ∧ (entryModel P depth g h).2.length ≤ 1 ∧
    isum (entryModel P depth g h).2 ≤ 4000 := by
  decide +kernel

theorem bounds {q : Group} (hq : q ∈ P ++ [gatherGroup]) (r : Nat) (hr : r < q.hosts.length) :
    (entryModel P depth q q.hosts[r]!).1.length + 2 ^ 31 < Usize.max ∧
    (entryModel P depth q q.hosts[r]!).2.length + 2 ^ 31 < Usize.max ∧
    isum (entryModel P depth q q.hosts[r]!).2 ≤ 4000 := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
  obtain ⟨a,b,t⟩ := entry_bounds q hq _ (List.getElem_mem hr)
  have := usize_ge
  exact ⟨by omega, by omega, t⟩

def Room (q : Group) (C : CollectiveSpec.Collective) : Prop :=
  ∀ r < C.n, (entryModel P depth q q.hosts[r]!).1.length + 2 ^ 31 < Usize.max ∧
    (entryModel P depth q q.hosts[r]!).2.length + 2 ^ 31 < Usize.max

private theorem room {q : Group} {C : CollectiveSpec.Collective}
    (hq : q ∈ P ++ [gatherGroup]) (hn : q.hosts.length = C.n) : Room q C := by
  intro r hr
  have b := bounds hq r (by omega)
  exact ⟨b.1,b.2.1⟩

theorem global_room : Room globalGroup globalC := room (by simp [P]) rfl
theorem shard_room : Room shardGroup shardC := room (by simp [P]) rfl
theorem gather_room : Room gatherGroup gatherC := room (by simp) rfl

private theorem coll_ok {q : Group} {p : Profile} {k : CollectiveProof.Key} {S : U64}
    (h : Shape p k (w32 3) slots) (hs : k.traffic.termination = .Bytes S)
    (ht : S.val = p.total) (n : p.ranks = 8) (spec : collective p = specOf k S.val [])
    (len : k.sources.length = k.flow_count.val) (hosts : ulist k.sources.val = q.hosts)
    (after : afterNamesOf k.after = q.after) : CollOk q (collective p) k layout S := by
  have ch : channelsOf k = [] := by simp [channelsOf, h.layout]
  have admitted := h.admitted hs (len.trans h.ranks) (by rw [n]; exact le_trans (by decide) usize_ge)
  refine ⟨admitted, spec, ?_, hosts, after, by simp [collective], by simp [collective],
    by simp [collective], ?_, by simp [collective], by simp [collective], by simp [collective]⟩
  · rw [spec]
    exact identity_agrees _ _ _ ch _ rfl rfl
  · intro op eq
    cases CollectiveSpec.Algorithm.recursive.inj eq
    exact completion_spec h rfl hs rfl ht rfl

theorem global_ok : CollOk globalGroup globalC globalKey layout (w64 8000) :=
  coll_ok global_shape rfl rfl rfl rfl rfl rfl rfl

theorem shard_ok : CollOk shardGroup shardC shardKey layout (w64 4008) :=
  coll_ok shard_shape rfl rfl rfl rfl rfl rfl rfl

theorem gather_ok : CollOk gatherGroup gatherC gatherKey layout (w64 4008) :=
  coll_ok gather_shape rfl rfl rfl rfl rfl rfl rfl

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
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> cases hk
    · exact ⟨globalKey, layout, w64 8000, global_lookup, global_ok⟩
    · exact ⟨shardKey, layout, w64 4008, shard_lookup, shard_ok⟩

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

theorem global_ranks : Ranked globalKey := ranked global_follows global_ok
theorem shard_ranks : Ranked shardKey := ranked shard_follows shard_ok
theorem gather_ranks : Ranked gatherKey := ranked gather_follows gather_ok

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

theorem global_roots : Rooted globalGroup globalC globalKey := by
  obtain ⟨R,hr⟩ := global_ranks
  exact ⟨R, hr, roots_entries groups_ok plan_ok inj globalGroup global_follows (by decide)
    globalC rfl globalKey layout (w64 8000) global_ok R hr global_room⟩

theorem shard_roots : Rooted shardGroup shardC shardKey := by
  obtain ⟨R,hr⟩ := shard_ranks
  exact ⟨R, hr, roots_entries groups_ok plan_ok inj shardGroup shard_follows (by decide)
    shardC rfl shardKey layout (w64 4008) shard_ok R hr shard_room⟩

theorem gather_roots : Rooted gatherGroup gatherC gatherKey := by
  obtain ⟨R,hr⟩ := gather_ranks
  exact ⟨R, hr, roots_entries groups_ok plan_ok inj gatherGroup gather_follows (by decide)
    gatherC rfl gatherKey layout (w64 4008) gather_ok R hr gather_room⟩

end RecursiveGroups
