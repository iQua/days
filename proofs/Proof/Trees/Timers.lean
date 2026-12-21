import Proof.Trees.Instances

/-! The two actual compute calls in the tree witness, including the reverse
rank order of 'finish' and all receiver-only exits of the first tree. -/

namespace TreeWitness

open Aeneas Aeneas.Std Result Protocols RustEndpoints CollectiveProof TreeProof TreeGroups
open DependencySpec (Group Follows EntryWaits)
open CollectiveWitness (w64 vec usize_ge)
open DependencyWitness (afterOf)

def timer (q : Group) (ns : Nat) : scenario.compile.ComputeKey :=
  ⟨q.name, vec (q.hosts.map w64), w64 ns, afterOf q.after⟩

def Computed (q : Group) (ns : Nat) (before after : Flows) : Prop :=
  ∃ ent : Entries,
    (∀ r < q.hosts.length, Out ordOf (entryModel P depth q q.hosts[r]!) (ent r) ∧
      EntryWaits P q.after q.hosts[r]! (entryModel P depth q q.hosts[r]!).1
        (entryModel P depth q q.hosts[r]!).2 (isum (entryModel P depth q q.hosts[r]!).2)) ∧
    scenario.compile.entries.compute table before P (timer q ns) (ordOf q.name) = ok (.Ok after) ∧
    ComputeRuns (timer q ns) (ordOf q.name) (u32 q.hosts.length) ent 0 before.val (.Ok after.val)

private theorem timer_bounds : ∀ q ∈ [finish,start], ∀ h ∈ q.hosts,
    (entryModel P depth q h).1.length ≤ 5 ∧ (entryModel P depth q h).2.length ≤ 2 ∧
    isum (entryModel P depth q h).2 ≤ 2001 := by decide +kernel

private theorem complete {ent : Entries} {ck : scenario.compile.ComputeKey}
    {id : U64} {n : U32} {i : Nat} {xs : List Flow} {res}
    (run : ComputeRuns ck id n ent i xs res)
    (succ : ∀ r < ck.hosts.val.length, ∃ w, ent r = .Ok w) :
    ∃ ys, res = .Ok ys ∧ ys.length = xs.length + (ck.hosts.val.length - i) := by
  induction run with
  | done h => exact ⟨_, rfl, by omega⟩
  | err hr he =>
    obtain ⟨w, hw⟩ := succ _ hr
    rw [he] at hw; cases hw
  | step hr _ _ ih =>
    obtain ⟨ys, hy, len⟩ := ih
    exact ⟨ys, hy, by simp only [List.length_append, List.length_singleton] at len; omega⟩

theorem compute {q : Group} (mem : q ∈ [finish,start]) (ns : Nat)
    (before : Flows) (cap : before.val.length ≤ 45) :
    ∃ after, Computed q ns before after ∧ after.val.length = before.val.length + 5 := by
  have hp : q ∈ P := by simp [P] at mem ⊢; grind
  have eq : ulist (timer q ns).hosts.val = q.hosts ∧ afterNamesOf (timer q ns).after = q.after ∧
      q.hosts.Nodup ∧ q.hosts.length = 5 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact ⟨rfl,rfl,by decide,rfl⟩
  obtain ⟨hostEq, afterEq, nd, len⟩ := eq
  have bounds : ∀ r < q.hosts.length,
      (entryModel P depth q q.hosts[r]!).1.length + 2^31 < Usize.max ∧
      (entryModel P depth q q.hosts[r]!).2.length + 2^31 < Usize.max ∧
      isum (entryModel P depth q q.hosts[r]!).2 ≤ 2001 := by
    intro r hr
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
    obtain ⟨a,b,t⟩ := timer_bounds q mem _ (List.getElem_mem hr)
    have := usize_ge
    exact ⟨by omega, by omega, t⟩
  have := usize_ge
  obtain ⟨ent,out,res,run,h⟩ := compute_spec groups_ok plan_ok inj q (follows _ hp) nd
    (by omega) (timer q ns) hostEq afterEq (ordOf q.name) before (by omega)
    (fun r hr => ⟨(bounds r hr).1,(bounds r hr).2.1⟩)
  have nh : (timer q ns).hosts.val.length = q.hosts.length := by rw [← hostEq]; simp [ulist]
  obtain ⟨ys,hy,yn⟩ := complete h (by
    intro r hr
    rw [nh] at hr
    have := (bounds r hr).2.2
    obtain ⟨w,hw,_⟩ := (out _ hr).1.1 (by scalar_tac)
    exact ⟨w,hw⟩)
  cases res with
  | Err => cases hy
  | Ok after =>
    cases core.result.Result.Ok.inj hy
    exact ⟨after, ⟨ent,out,run,h⟩, by simpa [nh,len] using yn⟩

end TreeWitness
