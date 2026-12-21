import Proof.Broadcast.Ids
import Proof.Broadcast.Inputs
import Proof.Recursive.Timers
import Proof.Recursive.Chain

/-! Append the two one-host timer flows after the transfer prefix and
thread the same join table through all four identity resolutions. The
terminal inbound list appends exactly the observed two-word run. -/

namespace BroadcastGroups

open Aeneas Aeneas.Std Result Protocols RustEndpoints CollectiveProof
open DependencySpec (Group)
open CollectiveWitness (w64 usize_ge)
open BroadcastWitness (captured TimerTable)
open RecursiveGroups (timer backing backing_eq)
open TreeProof (JoinTable)
open private RecursiveGroups.compact_call RecursiveGroups.produced from Proof.Recursive.Timers

def Resolved (ks : PKeys) (xs : List Nat) (j out : JoinTable) : Prop :=
  ∃ pred, scenario.compile.identities.resolve ids () ks j = ok (.Ok pred,out) ∧
    FlowSpec.Stored ((keysOf ks).map idFn) (fvals j.val) (predOf pred) (fvals out.val) ∧
    FlowSpec.Ascending ((keysOf ks).map idFn) xs

private theorem resolve {ks : PKeys} {xs : List Nat} (compact : keysOf ks = [] → ks = .None)
    (hk : ∀ k ∈ keysOf ks, known k) (short : (keysOf ks).length ≤ 2)
    (order : FlowSpec.Ascending ((keysOf ks).map idFn) xs)
    (j : JoinTable) (room : j.val.length ≤ 2) :
    ∃ out, Resolved ks xs j out ∧ fvals out.val = fvals j.val ++ backing xs := by
  have keys : predKeys ks = keysOf ks := by cases ks <;> rfl
  have many : ∀ v, ks = .Many v → v.val ≠ [] := by
    intro v hv empty
    subst ks
    cases compact empty
  have := usize_ge
  obtain ⟨r,out,run,store,success⟩ := resolve_spec ids () ids_ok ks
    (by rw [keys]; exact hk) many j (by rw [keys]; omega)
  obtain ⟨pred,rfl⟩ := success (by scalar_tac) (by rw [keys]; scalar_tac)
  have good := store pred rfl
  rw [keys] at good
  exact ⟨out,⟨pred,run,good,order⟩,backing_eq good order⟩

structure TimerRun (q : Group) (host ns base : Nat) (entry : Nat → BroadcastWitness.Waits)
    (before after : Flows) (j out : JoinTable) : Prop where
  initial : before.val.length = base
  call : Computed q ns before after
  size : after.val.length = base + 1
  retained : ∀ i < before.val.length, after.val[i]? = before.val[i]?
  lookup :
    let k : SKey := .Compute (ordOf q.name) (u32 0)
    let row := RecursiveWitness.timer q.hosts (ordOf q.name).val ns base entry 0 host
    known k ∧ ids.id () k = ok (idOf k) ∧ idFn k = base ∧
      captured.rows[idFn k]? = some row ∧
      ∃ w mid, after.val[idFn k]? = some (computeFlow (timer q ns) (ordOf q.name)
          (u32 q.hosts.length) (u32 0) (w64 host) w) ∧
        (∀ a ∈ keysOf w.1 ++ keysOf w.2.1, known a) ∧
        Resolved w.1 row.acks j mid ∧ Resolved w.2.1 row.inbound mid out ∧
        w.2.2.val = row.progress.headD 0 ∧ TreeProof.Accounted idFn total
          (keysOf w.2.1) w.2.2.val

private theorem append {q : Group} {host ns base : Nat}
    {entry : Nat → BroadcastWitness.Waits} {before : Flows} {j : JoinTable}
    (mem : q ∈ timers) (source : q.hosts[0]? = some host) (initial : before.val.length = base)
    (cap : base ≤ 9) (empty : fvals j.val = []) (index : TimerIds q base)
    (wait : Aligned q entry) (acks : (entry host).1 = [])
    (lookup : TimerTable captured.rows q.hosts (ordOf q.name).val ns base entry) :
    ∃ after out, TimerRun q host ns base entry before after j out ∧
      fvals out.val = backing (entry host).2.1 := by
  obtain ⟨after,call,size⟩ := compute mem ns before (by omega)
  have ⟨ent,results,computeRun,run⟩ := call
  obtain ⟨pre,more⟩ := RecursiveGroups.produced run after.val rfl
  obtain ⟨hr,eq⟩ := List.getElem?_eq_some_iff.mp source
  obtain ⟨hk,ix⟩ := index 0 (List.mem_range.mpr hr)
  have hh := List.mem_of_getElem? source
  have hq := List.mem_cons_of_mem group mem
  obtain ⟨hosts,_,_,_,len⟩ := timer_shape mem ns
  obtain ⟨w,entw,hw⟩ := more 0 (by rw [hosts,List.length_map]; exact hr) le_rfl
  have typed := (results 0 hr).1
  rw [entw,List.getElem!_eq_getElem?_getD,source,Option.getD_some] at typed
  obtain ⟨loc,inc,sz⟩ := TreeProof.out_ok typed
  obtain ⟨ack,inb,demand⟩ := wait host hh
  obtain ⟨s,t,_⟩ := entry_bounds q hq host hh
  simp only [Nat.sub_zero,Nat.add_zero,initial,hosts,List.getElem_map,eq] at hw
  have small : (timer q ns).hosts.val.length ≤ 8 := by rw [hosts,List.length_map,len]; decide
  have compact : TreeProof.CompactEntry w :=
    RecursiveGroups.compact_call computeRun small base (by omega) _ hw _ rfl
  have covered : ∀ k ∈ keysOf w.1 ++ keysOf w.2.1, known k := by
    rw [loc,inc]; exact entries_known q hq host hh
  rw [← loc] at ack
  rw [← inc] at inb
  obtain ⟨mid,localRun,noAppend⟩ := resolve compact.1
    (fun k h => covered k (List.mem_append_left _ h))
    (by rw [loc,List.length_map]; omega) ack j (by
      have := congrArg List.length empty; simp only [fvals,List.length_map,List.length_nil] at this; omega)
  rw [empty,acks] at noAppend
  change fvals mid.val = [] at noAppend
  obtain ⟨out,incoming,words⟩ := resolve compact.2
    (fun k h => covered k (List.mem_append_right _ h))
    (by rw [inc,List.length_map,List.length_map]; exact t) inb mid (by
      have := congrArg List.length noAppend; simp only [fvals,List.length_map,List.length_nil] at this; omega)
  refine ⟨after,out,⟨initial,call,by omega,pre,hk,?_,ix,?_,w,mid,?_,covered,
    localRun,incoming,sz.trans demand,?_⟩,?_⟩
  · simp [ids, show scenario.compile.StageKey.Compute (ordOf q.name) (u32 0) ∈ canonical from hk]
  · rw [ix]; exact lookup 0 host source
  · rw [ix]; exact hw
  · rw [inc,sz]
    refine ⟨inbound_nodup q hq host hh,?_⟩
    simp only [List.map_map, Function.comp_def, isum]
    exact congrArg List.sum (List.map_congr_left (bytes q hq host hh))
  · rw [noAppend,List.nil_append] at words
    exact words

structure Timed (before : Flows) (j : JoinTable) (words : List Nat) : Prop where
  initial : before.val.length = 8
  calls : ∃ a b mid out, TimerRun start 1 2000 8 beginEntry before a j mid ∧
    TimerRun finish 3 1000 9 outEntry a b mid out ∧
    b.val.length = captured.rows.length ∧ fvals out.val = words ∧
    (∀ i < before.val.length, b.val[i]? = before.val[i]?)

theorem timed (before : Flows) (h : before.val.length = 8)
    (j : JoinTable) (empty : fvals j.val = []) : Timed before j [0,6] := by
  obtain ⟨a,mid,ha,first⟩ := append (q := start) (ns := 2000) (host := 1)
    (by simp [timers]) rfl h (by decide) empty begin_ids begin_waits rfl
    BroadcastWitness.begin_table
  obtain ⟨b,out,hb,last⟩ := append (q := finish) (ns := 1000) (host := 3) (base := 9)
    (by simp [timers]) rfl ha.size (by decide) (j := mid) first out_ids out_waits
    (congrArg Prod.fst BroadcastWitness.terminal) BroadcastWitness.out_table
  rw [outEntry,BroadcastWitness.terminal] at last
  refine ⟨h,a,b,mid,out,ha,hb,hb.size.trans BroadcastWitness.size.symm,last,?_⟩
  intro i hi
  rw [hb.retained i (by rw [ha.size]; omega),ha.retained i hi]

end BroadcastGroups
