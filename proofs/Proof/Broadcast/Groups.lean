import Proof.Broadcast.Capture
import Proof.Broadcast.Conformance
import Proof.Collective.DependencyWitness

/-! The two timers have disjoint hosts. Only rank two consults the
broadcast's entry, while rank one receives both terminal transfers. The
name map and ordinals are shared by all three groups. -/

namespace BroadcastGroups

open Aeneas Aeneas.Std Result Protocols RustEndpoints BroadcastSpec BroadcastCompiler
open CollectiveProof DependencySpec
open CollectiveWitness (w64 w32 w8 vec usize_ge plainTraffic)
open DependencyWitness (names afterOf sorted search search_ok)
open BroadcastWitness (p hosts)

def C : CollectiveSpec.Collective :=
  ⟨.broadcast, p.ranks, p.total, .equalRemainderLast, [], parameters p⟩

def group : Group := ⟨"cast", hosts, ["begin"], .collective C⟩
def start : Group := ⟨"begin", [1], [], .compute⟩
def finish : Group := ⟨"out", [3], ["cast"], .compute⟩
def timers := [start,finish]
def P : Plan := [start,finish,group]

def lane (xs : List Nat) : scenario.compile.broadcast.Channel :=
  ⟨vec (xs.map w32), vec ((List.range p.ranks).map (fun r => w32 (xs.idxOf r)))⟩

def key : CollectiveProof.Key where
  issue_order := w32 0
  algorithm := .Broadcast
  flow_count := w64 p.ranks
  sources := vec (hosts.map w64)
  sinks := vec []
  priority := w8 0
  traffic := { plainTraffic p.total with interval_ns := w64 0 }
  «name» := some "cast"
  after := afterOf group.after
  shape := some (.Broadcast (w32 p.root) (vec (p.rings.map lane)))
  chunk := .EqualRemainderLast
  rendezvous := none

def layout : Layout := ⟨vec [], vec [], vec []⟩

def ordOf (s : String) : U64 := if s = "out" then w64 1 else w64 0

def depth : String → Nat
  | "begin" => 0
  | "out" => 2
  | _ => 1

def OrderedChannel (ring : List Nat) (ch : Channel) : Prop :=
  ch.order.val.map (·.val) = AdmissionSpec.rankOrder hosts ring ∧
    RustBroadcast.broadcast.inverse (alloc.vec.Vec.deref ch.order) = ok (some ch.positions)

private theorem installed (ring : List Nat) (ch : Channel) (perm : ring.Perm hosts)
    (rank : ch.order.val.map (·.val) = AdmissionSpec.rankOrder hosts ring)
    (size : ch.positions.val.length = hosts.length)
    (pos : ∀ r < hosts.length, ch.positions.val[r]!.val = (AdmissionSpec.rankOrder hosts ring).idxOf r) :
    OrderedChannel ring ch := by
  have order : (alloc.vec.Vec.deref ch.order).val.map (·.val) =
      AdmissionSpec.rankOrder hosts ring := by rwa [deref_val]
  obtain ⟨n,out,run⟩ := (inverse_accepted hosts ring (alloc.vec.Vec.deref ch.order)
    (by decide) (by decide) order).mpr perm
  have eq : out = ch.positions := by
    obtain ⟨len,atSlot⟩ := BroadcastProof.inverse_ok run
    apply alloc.vec.Vec.ext
    apply List.ext_getElem (len.trans (n.trans size.symm))
    intro i hi hj
    have h := atSlot i (by omega)
    rw [order,← pos i (by omega), List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hi,Option.getD_some,List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hj,Option.getD_some] at h
    exact UScalar.eq_of_val_eq h
  exact ⟨rank, by rwa [eq] at run⟩

theorem lanes :
    OrderedChannel hosts (lane [0,1,2,3,4]) ∧
    OrderedChannel [5,3,1,0,2] (lane [3,1,2,4,0]) := by
  constructor <;> apply installed <;> decide +kernel

theorem calls : Calls key p (w64 p.total) := by
  refine ⟨w32 p.root,vec (p.rings.map lane),w64 2,rfl,rfl,rfl,?_,
    .inr ⟨(fun bad => by cases bad),rfl,?_⟩⟩
  · exact ((accepted key.flow_count (w64 p.total) (w32 p.root) (w64 2)
      p.rings rfl).mpr (by decide +kernel)).1
  · intro k hk
    change k < 2 at hk
    have cases' : k = 0 ∨ k = 1 := by omega
    rcases cases' with rfl | rfl
    · exact ⟨rfl,rfl,lanes.1.2⟩
    · exact ⟨rfl,rfl,lanes.2.2⟩

theorem shape : Shape p key := Shape.of_calls rfl rfl rfl calls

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
    (entryModel P depth g h).1.length ≤ 1 ∧ (entryModel P depth g h).2.length ≤ 2 ∧
    isum (entryModel P depth g h).2 ≤ 5003 := by decide +kernel

theorem bounds {q : Group} (hq : q ∈ group :: timers) (r : Nat)
    (hr : r < q.hosts.length) :
    (entryModel P depth q q.hosts[r]!).1.length + 2 ^ 31 < Usize.max ∧
    (entryModel P depth q q.hosts[r]!).2.length + 2 ^ 31 < Usize.max ∧
    isum (entryModel P depth q q.hosts[r]!).2 ≤ 5003 := by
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
  have setup := BroadcastCompiler.setup shape admitted total_bytes rfl (w64 0) (w64 0) (w64 0)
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

end BroadcastGroups
