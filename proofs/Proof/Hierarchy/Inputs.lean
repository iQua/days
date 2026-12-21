import Proof.Hierarchy.Groups
import Proof.Recursive.Inputs

/-!
The full 2×4 rail and three explicit sources on a 3×2 rail. Placement
runs after participant resolution and fills the initially zero channel.
The timer inputs use the same plan and ordinal lookup as the hierarchy.
-/

namespace HierarchyGroups

open Aeneas Aeneas.Std Result Protocols RustEndpoints HierarchySpec HierarchyCompiler CollectiveProof
open DependencySpec (Group EntryWaits)
open CollectiveWitness (vec w64 w32 usize_ge)
open RecursiveGroups (timer)
open private RecursiveGroups.complete from Proof.Recursive.Inputs

def Fixture.inventory : Fixture → List Nat
  | .wide => List.range 8
  | .single => List.range 6

def Fixture.tools (c : Fixture) : scenario.compile.admission.Tools Unit :=
  { RecursiveGroups.tools with
    host_count := fun _ => ok (w64 c.inventory.length)
    hosts := fun _ => ok (vec (c.inventory.map w64))
    is_host := fun _ x => ok (decide (x.val ∈ c.inventory)) }

variable (c : Fixture)

theorem tools_ok : ToolsOk c.tools () c.inventory := by
  refine ⟨RecursiveGroups.tools_ok.sorted, RecursiveGroups.tools_ok.seeded, ?_, ?_, ?_,
    RecursiveGroups.tools_ok.distinct, by cases c <;> decide⟩
  · intro n hn; cases Result.ok_injective hn; cases c <;> rfl
  · intro v hv; cases Result.ok_injective hv; cases c <;> rfl
  · intro x b hb; cases Result.ok_injective hb; exact decide_eq_true_eq.to_iff

theorem answers : ToolsAnswer c.tools () c.inventory := by
  refine ⟨RecursiveGroups.answers.sorted, RecursiveGroups.answers.seeded,
    ⟨_, rfl, by cases c <;> rfl⟩, ⟨_, rfl, by cases c <;> rfl⟩, ?_,
    RecursiveGroups.answers.distinct⟩
  intro _; exact ⟨_, rfl, decide_eq_true_eq.to_iff⟩

def Fixture.raw (c : Fixture) :=
  { c.key with shape := some (.Hierarchy { c.grid with channel := w32 0 }) }

def Declared (c : Fixture) : Prop :=
  let k := c.key
  scenario.compile.admission.endpoints k.algorithm k.flow_count
    (some k.sources.slice) none false = ok (.Ok ()) ∧
  scenario.compile.admission.key (k.algorithm, k.flow_count) (k.sources, k.sinks)
    k.priority k.traffic = ok (.Ok ⟨0#u32,k.algorithm,k.flow_count,k.sources,
      k.sinks,k.priority,k.traffic,none,none,none,.EqualRemainderLast⟩) ∧
  scenario.compile.admission.participants c.tools c.raw () = ok (.Ok (),c.raw) ∧
  Calls k c.grid (w32 c.stride) (w64 c.p.total)

theorem declared : Declared c := by
  have h := shape c
  have legal : Sources.Legal c.inventory c.raw.flow_count.val
      (some (ulist c.raw.sources.val)) none := by
    unfold Sources.Legal
    cases c <;> decide +kernel
  have pos : 1 ≤ c.raw.flow_count.val := by cases c <;> decide
  have bound : c.raw.flow_count.val ≤ 2^31 := h.ranks.le.trans (rank_limit h.fits)
  obtain ⟨endpoints,x,run,_⟩ := (Sources.participants_iff (tools_ok c) (answers c)
    c.raw source_only pos bound (some c.raw.sources.slice) none rfl rfl).mpr legal
  have ne : c.raw.sources.val ≠ [] := by
    intro empty
    have len : (ulist c.raw.sources.val).length = c.raw.flow_count.val := legal.2.1
    simp [empty,ulist] at len; omega
  have eq := ((participants_inv c.tools () _ (tools_ok c) c.raw x pos run).2 ne).1
  exact ⟨endpoints, (Sources.key_iff source_only _ _ _ _ _ _).mpr ⟨w64 c.p.total,rfl,rfl⟩,
    by rwa [eq] at run, h.calls (total_bytes c)⟩

def Computed (c : Fixture) (q : Group) (ns : Nat) (before after : alloc.vec.Vec Flow) : Prop :=
  ∃ ent : Nat → core.result.Result Waits scenario.compile.entries.Overflow,
    (∀ r < q.hosts.length, Out ordOf (entryModel c.P depth q q.hosts[r]!) (ent r) ∧
      EntryWaits c.P q.after q.hosts[r]! (entryModel c.P depth q q.hosts[r]!).1
        (entryModel c.P depth q q.hosts[r]!).2 (isum (entryModel c.P depth q q.hosts[r]!).2)) ∧
    scenario.compile.entries.compute c.table before c.P (timer q ns) (ordOf q.name) = ok (.Ok after) ∧
    ComputeRuns (timer q ns) (ordOf q.name) (u32 q.hosts.length) ent 0 before.val (.Ok after.val)

theorem timer_shape {q : Group} (mem : q ∈ c.timers) (ns : Nat) :
    (timer q ns).hosts.val = q.hosts.map w64 ∧
    ulist (timer q ns).hosts.val = q.hosts ∧ afterNamesOf (timer q ns).after = q.after ∧
    q.hosts.Nodup ∧ q.hosts.length ≤ 8 := by
  cases c with
  | wide =>
    change q ∈ [Fixture.wide.start, finish] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact ⟨rfl,rfl,rfl,by decide,by decide⟩
  | single =>
    change q ∈ [Fixture.single.start] at mem
    cases List.mem_singleton.mp mem
    exact ⟨rfl,rfl,rfl,by decide,by decide⟩

theorem compute {q : Group} (mem : q ∈ c.timers) (ns : Nat)
    (before : alloc.vec.Vec Flow) (cap : before.val.length ≤ 72) :
    ∃ after, Computed c q ns before after ∧ after.val.length = before.val.length + q.hosts.length := by
  have hp := timer_mem c q mem
  obtain ⟨_,hostEq,afterEq,nd,len⟩ := timer_shape c mem ns
  have hq : q ∈ c.group :: c.timers := List.mem_cons_of_mem _ mem
  have := usize_ge
  obtain ⟨ent,out,res,run,h⟩ := compute_spec (groups_ok c) (plan_ok c) (inj c) q
    (named_follows c q hp) nd (by omega) (timer q ns) hostEq afterEq (ordOf q.name) before
    (by omega) (fun r hr => ⟨(bounds c hq r hr).1,(bounds c hq r hr).2.1⟩)
  have nh : (timer q ns).hosts.val.length = q.hosts.length := by rw [← hostEq]; simp [ulist]
  obtain ⟨ys,hy,yn⟩ := RecursiveGroups.complete h (by
    intro r hr
    rw [nh] at hr
    have := (bounds c hq r hr).2.2
    obtain ⟨w,hw,_⟩ := (out _ hr).1.1 (by scalar_tac)
    exact ⟨w,hw⟩)
  cases res with
  | Err => cases hy
  | Ok after =>
    cases core.result.Result.Ok.inj hy
    exact ⟨after, ⟨ent,out,run,h⟩, by simpa [nh] using yn⟩

end HierarchyGroups
