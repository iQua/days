import Proof.Nvls.Capture
import Proof.Nvls.Declaration
import Proof.Nvls.Build
import Proof.Collective.DependencyWitness

/-! Bind the two external timers and the placed stripe table to the same
declaration, physical sources and host ordinals as the live witness. -/

namespace NvlsGroups

open Aeneas Aeneas.Std Result Protocols RustEndpoints NvlsSpec NvlsCompiler
open CollectiveProof DependencySpec
open CollectiveWitness (w64 w32 w8 vec usize_ge plainTraffic)
open DependencyWitness (names afterOf sorted search search_ok)

open NvlsWitness (p a hosts timerHosts)

def C : CollectiveSpec.Collective :=
  ⟨.nvls, p.ranks, p.total, .equalRemainderLast, [], parameters p a⟩

def group : Group := ⟨"nvls", hosts, ["begin"], .collective C⟩
def start : Group := ⟨"begin", timerHosts, [], .compute⟩
def finish : Group := ⟨"out", timerHosts, ["nvls"], .compute⟩
def timers := [start,finish]
def P : Plan := [start,finish,group]

def slot (j : Nat) : Slot :=
  { channel := w32 (a.width + j), head := w32 (p.head j)
    chunk := (w64 (p.range j).1,w64 (p.range j).2), duration := w64 (p.duration a j) }

def plan : NvlsCompiler.Table :=
  { heads := vec (p.heads.map w32), chunk := w64 p.chunk, reduce := w64 p.reduceNs
    stripes := w32 p.stripes, slots := vec ((List.range p.stripes).map slot) }

def key : CollectiveProof.Key where
  issue_order := w32 0
  algorithm := .NvlsAllReduce
  flow_count := w64 p.ranks
  sources := vec (hosts.map w64)
  sinks := vec []
  priority := w8 0
  traffic := { plainTraffic p.total with interval_ns := w64 0, packet_size_bytes := w64 a.mtu }
  «name» := some "nvls"
  after := afterOf group.after
  shape := some (.Nvls plan)
  chunk := .EqualRemainderLast
  rendezvous := none

def layout : Layout := { rings := vec [], positions := vec [], pair_bytes := vec [] }

def ordOf (s : String) : U64 := if s = "out" then w64 1 else w64 0

def depth : String → Nat
  | "begin" => 0
  | "out" => 2
  | _ => 1

theorem placed : Placed p a plan := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  intro j hj
  change j < 4 at hj
  have alternatives : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem slots :
    ∃ slots, RustNvls.nvls.slots (w64 p.total) (alloc.vec.Vec.deref plan.heads) plan.chunk plan.reduce
    (w32 a.width) (w64 a.rate) plan.stripes = ok (some slots) ∧
      slots.val.map translateSlot = plan.slots.val :=
  slots_refines (total := w64 p.total) (width := w32 a.width) (rate := w64 a.rate)
    NvlsWitness.valid placed rfl rfl rfl (by decide)

theorem produced : Produced p a key (w64 p.total) plan (w32 a.width) (w64 a.rate) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide,?_,?_,by decide,slots⟩
  · exact (checks_iff (p := p) (plan := plan) (key := key) (S := w64 p.total)
      rfl rfl rfl rfl rfl (w32 a.width)).mpr ⟨NvlsWitness.valid,by decide,rfl⟩
  · obtain ⟨k,call,kv⟩ := count_eq (plan := plan) (S := w64 p.total) NvlsWitness.valid rfl rfl rfl
    have eq : k = w64 p.stripes := UScalar.eq_of_val_eq kv
    exact ⟨k,call,by rw [eq]; rfl⟩

theorem shape : Shape p a key := produced.shape.1

theorem small : p.ranks ≤ 2^31 := by decide

theorem square : p.ranks * p.ranks ≤ Usize.max := le_trans (by decide) usize_ge

theorem hosts_length : hosts.length = p.ranks := rfl

theorem source_count : key.sources.length = p.ranks := rfl

theorem total_bytes : (w64 p.total).val = p.total := rfl

theorem timer_mem : ∀ q ∈ timers, q ∈ P := by simp [P,timers]

theorem named_follows (g : Group) (hg : g ∈ P) : Follows P g := by
  apply DependencyWitness.follows_of
  have all : ∀ q ∈ P, DependencyWitness.followsB P q = true := by decide +kernel
  exact all g hg

theorem follows : Follows P group := named_follows _ (by simp [P])

theorem plan_ok : PlanOk P depth :=
  ⟨by decide +kernel, fun g hg => (named_follows g hg).known,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem admissible : Admissible P :=
  ⟨plan_ok.unique, named_follows, depth, plan_ok.down⟩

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
  collective _ id := if id.val = 0 then ok (key, layout) else fail .panic

theorem lookup : table.collective P (ordOf group.name) = ok (key, layout) := rfl

private theorem tables_ok :
    TablesOk table P (fun nm => ∃ q ∈ P, q.name = nm) (hostsOf P) := by
  constructor
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨alloc.vec.Vec.deref (vec (q.hosts.map w64)), ?_⟩
    simp only [table, hostsOf, find_self plan_ok.unique hq, true_and]
    have all : ∀ g ∈ P, ulist (vec (g.hosts.map w64)).val = g.hosts ∧
        (vec (g.hosts.map w64)).val.length < 2 ^ 32 := by decide +kernel
    simpa using all q hq
  · intro t
    refine ⟨sorted t, rfl, ?_, fun h => ⟨_, rfl, ?_⟩⟩
    · simpa [sorted] using List.mergeSort_perm t.val (fun a b => decide (a.1.val ≤ b.1.val))
    · simpa using search_ok (alloc.vec.Vec.deref (sorted t)) h

theorem entry_bounds : ∀ g ∈ group :: timers, ∀ h ∈ g.hosts,
    (entryModel P depth g h).1.length ≤ 6 ∧ (entryModel P depth g h).2.length ≤ 4 ∧
    isum (entryModel P depth g h).2 ≤ 151073 := by decide +kernel

theorem bounds {q : Group} (hq : q ∈ group :: timers) (r : Nat)
    (hr : r < q.hosts.length) :
    (entryModel P depth q q.hosts[r]!).1.length + 2 ^ 31 < Usize.max ∧
    (entryModel P depth q q.hosts[r]!).2.length + 2 ^ 31 < Usize.max ∧
    isum (entryModel P depth q q.hosts[r]!).2 ≤ 151073 := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
  obtain ⟨a,b,t⟩ := entry_bounds q hq _ (List.getElem_mem hr)
  have := usize_ge
  exact ⟨by omega, by omega, t⟩

theorem room : ∀ r < C.n,
    (entryModel P depth group group.hosts[r]!).1.length + 2 ^ 31 < Usize.max ∧
    (entryModel P depth group group.hosts[r]!).2.length + 2 ^ 31 < Usize.max := by
  intro r hr
  have b := bounds (q := group) List.mem_cons_self r hr
  exact ⟨b.1,b.2.1⟩

theorem coll_ok : CollOk group C key layout (w64 p.total) := by
  have admitted := shape.admitted (S := w64 p.total) rfl source_count small square
  have setup := NvlsCompiler.setup shape admitted total_bytes rfl (w64 0) (w64 0) (w64 0) (by decide)
  exact collective_ok setup admitted rfl rfl rfl rfl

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
  · intro q hq C' hk
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> cases hk
    exact ⟨_,_,_,lookup,coll_ok⟩

theorem inj : Inj ordOf (KeyOk P) := keyOk_inj groups_ok.ordInj plan_ok.unique

def Ranked : Prop :=
  ∃ R, scenario.compile.entries.ranks table P key.after (alloc.vec.Vec.deref key.sources) = ok R

end NvlsGroups
