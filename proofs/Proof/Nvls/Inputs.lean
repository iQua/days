import Proof.Nvls.Groups
import Proof.Recursive.Inputs

/-! Run the endpoint and participant checks on the key before the
immutable slot vector is installed. Then append each four-host timer
group to its actual prefix using the checked dependency table. -/

namespace NvlsGroups

open Aeneas Aeneas.Std Result Protocols RustEndpoints NvlsSpec NvlsCompiler CollectiveProof
open DependencySpec (Group EntryWaits)
open CollectiveWitness (w64 w32 vec usize_ge)
open NvlsWitness (p a hosts)
open RecursiveGroups (tools tools_ok answers timer)
open private RecursiveGroups.complete from Proof.Recursive.Inputs

def raw : Key := {key with shape := some (.Nvls {plan with slots := vec []})}

def Declared : Prop :=
  scenario.compile.admission.endpoints key.algorithm key.flow_count
    (some key.sources.slice) none false = ok (.Ok ()) ∧
  scenario.compile.admission.key (key.algorithm, key.flow_count) (key.sources, key.sinks)
    key.priority key.traffic = ok (.Ok
      { issue_order := 0#u32, algorithm := key.algorithm, flow_count := key.flow_count
        sources := key.sources, sinks := key.sinks, priority := key.priority, traffic := key.traffic
        «name» := none, after := none, shape := none, chunk := .EqualRemainderLast }) ∧
  scenario.compile.admission.participants tools raw () = ok (.Ok (),raw) ∧
  Produced p a key (w64 p.total) plan (w32 a.width) (w64 a.rate) ∧
  NvlsSpec.placed (ulist key.sources.val) a.width = true ∧ 0 < a.rate

theorem declared : Declared := by
  have other : (algOf key.algorithm).standard = false := rfl
  have legal : Sources.Legal RecursiveWitness.xs raw.flow_count.val
      (some (ulist raw.sources.val)) none := by
    unfold Sources.Legal
    decide +kernel
  have pos : 1 ≤ raw.flow_count.val := by decide
  have bound : raw.flow_count.val ≤ 2^31 := small
  obtain ⟨endpoints,x,run,_⟩ := (Sources.participants_iff tools_ok answers raw other pos bound
    (some raw.sources.slice) none rfl rfl).mpr legal
  have ne : raw.sources.val ≠ [] := by
    intro empty
    have len : (ulist raw.sources.val).length = raw.flow_count.val := legal.2.1
    rw [empty] at len
    change 0 = 4 at len
    contradiction
  have eq := ((participants_inv tools () _ tools_ok raw x pos run).2 ne).1
  exact ⟨endpoints,(Sources.key_iff other _ _ _ _ _ _).mpr ⟨w64 p.total,rfl,rfl⟩,
    by rwa [eq] at run,produced,produced.shape.2⟩

def Computed (q : Group) (ns : Nat) (before after : alloc.vec.Vec Flow) : Prop :=
  ∃ ent : Nat → core.result.Result Waits scenario.compile.entries.Overflow,
    (∀ r < q.hosts.length, Out ordOf (entryModel P depth q q.hosts[r]!) (ent r) ∧
      EntryWaits P q.after q.hosts[r]! (entryModel P depth q q.hosts[r]!).1
        (entryModel P depth q q.hosts[r]!).2 (isum (entryModel P depth q q.hosts[r]!).2)) ∧
    scenario.compile.entries.compute table before P (timer q ns) (ordOf q.name) = ok (.Ok after) ∧
    ComputeRuns (timer q ns) (ordOf q.name) (u32 q.hosts.length) ent 0 before.val (.Ok after.val)

theorem timer_shape {q : Group} (mem : q ∈ timers) (ns : Nat) :
    (timer q ns).hosts.val = q.hosts.map w64 ∧
    ulist (timer q ns).hosts.val = q.hosts ∧ afterNamesOf (timer q ns).after = q.after ∧
    q.hosts.Nodup ∧ q.hosts.length = 4 := by
  simp only [timers,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> exact ⟨rfl,rfl,rfl,by decide,rfl⟩

theorem compute {q : Group} (mem : q ∈ timers) (ns : Nat)
    (before : alloc.vec.Vec Flow) (cap : before.val.length ≤ 32) :
    ∃ after, Computed q ns before after ∧ after.val.length = before.val.length + 4 := by
  obtain ⟨_,hostEq,afterEq,nd,len⟩ := timer_shape mem ns
  have hq : q ∈ group :: timers := List.mem_cons_of_mem _ mem
  have := usize_ge
  obtain ⟨ent,out,res,run,h⟩ := compute_spec groups_ok plan_ok inj q
    (named_follows q (timer_mem q mem)) nd (by omega) (timer q ns) hostEq afterEq (ordOf q.name)
    before (by omega) (fun r hr => ⟨(bounds hq r hr).1,(bounds hq r hr).2.1⟩)
  have nh : (timer q ns).hosts.val.length = q.hosts.length := by rw [← hostEq]; simp [ulist]
  obtain ⟨ys,hy,yn⟩ := RecursiveGroups.complete h (by
    intro r hr
    rw [nh] at hr
    have := (bounds hq r hr).2.2
    obtain ⟨w,hw,_⟩ := (out _ hr).1.1 (by scalar_tac)
    exact ⟨w,hw⟩)
  cases res with
  | Err => cases hy
  | Ok after =>
    cases core.result.Result.Ok.inj hy
    exact ⟨after, ⟨ent,out,run,h⟩, by simpa [nh,len] using yn⟩

end NvlsGroups
