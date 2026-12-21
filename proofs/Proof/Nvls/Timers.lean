import Proof.Nvls.Ids
import Proof.Nvls.Inputs
import Proof.Recursive.Timers
import Proof.Recursive.Chain

/-!
Append the two external compute groups after the 28 private NVLS slots.
Resolve the local and incoming dependencies in order for all eight timers.
The initial timers add no words. The final four consume the same result
at every rank, with 8, 4, 4 and 8 stored words respectively.
-/

namespace NvlsGroups

open Aeneas Aeneas.Std Result Protocols RustEndpoints CollectiveProof
open DependencySpec (Group)
open CollectiveWitness (w64 usize_ge)
open NvlsWitness (p a hosts enter captured expectedJoins TimerTable)
open RecursiveGroups (timer backing backing_eq)
open TreeProof (JoinTable)
open private RecursiveGroups.compact_call RecursiveGroups.produced from Proof.Recursive.Timers

def Resolved (ks : PKeys) (xs : List Nat) (j out : JoinTable) : Prop :=
  ∃ pred, scenario.compile.identities.resolve ids () ks j = ok (.Ok pred,out) ∧
    FlowSpec.Stored ((keysOf ks).map idFn) (fvals j.val) (predOf pred) (fvals out.val) ∧
    FlowSpec.Ascending ((keysOf ks).map idFn) xs

private theorem resolve {ks : PKeys} {xs : List Nat} (compact : keysOf ks = [] → ks = .None)
    (hk : ∀ k ∈ keysOf ks, known k) (short : (keysOf ks).length ≤ 6)
    (order : FlowSpec.Ascending ((keysOf ks).map idFn) xs)
    (j : JoinTable) (room : j.val.length ≤ 42) :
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

def timerWords (entry : Nat → NvlsWitness.Waits) (r : Nat) :=
  backing (entry r).1 ++ backing (entry r).2.1

def TimedHost (q : Group) (ns base : Nat) (entry : Nat → NvlsWitness.Waits)
    (after : Flows) (r : Nat) (j out : JoinTable) : Prop :=
  let k : SKey := .Compute (ordOf q.name) (u32 r)
  let row := RecursiveWitness.timer q.hosts (ordOf q.name).val ns base entry r r
  q.hosts[r]? = some r ∧ known k ∧ ids.id () k = ok (idOf k) ∧ idFn k = base + r ∧
    captured.rows[idFn k]? = some row ∧
    ∃ w mid, after.val[idFn k]? = some (computeFlow (timer q ns) (ordOf q.name)
        (u32 q.hosts.length) (u32 r) (w64 r) w) ∧
      (∀ k ∈ keysOf w.1 ++ keysOf w.2.1, known k) ∧
      Resolved w.1 row.acks j mid ∧ Resolved w.2.1 row.inbound mid out ∧
      w.2.2.val = row.progress.headD 0 ∧ TreeProof.Accounted idFn total (keysOf w.2.1) w.2.2.val

inductive TimedRanks (q : Group) (ns base : Nat) (entry : Nat → NvlsWitness.Waits)
    (after : Flows) : List Nat → JoinTable → JoinTable → Prop
  | nil (j) : TimedRanks q ns base entry after [] j j
  | cons {r rs j mid out}
      (item : TimedHost q ns base entry after r j mid)
      (tail : TimedRanks q ns base entry after rs mid out) :
      TimedRanks q ns base entry after (r :: rs) j out

structure TimerRun (q : Group) (ns base : Nat) (entry : Nat → NvlsWitness.Waits)
    (before after : Flows) (j out : JoinTable) : Prop where
  initial : before.val.length = base
  call : Computed q ns before after
  size : after.val.length = base + 4
  retained : ∀ i < before.val.length, after.val[i]? = before.val[i]?
  lookup : TimedRanks q ns base entry after q.hosts j out

private theorem timer_order : ∀ q ∈ timers, ∀ r ∈ q.hosts,
    q.hosts[r]? = some r := by decide +kernel

private theorem extend {q : Group} {ns base : Nat} {entry : Nat → NvlsWitness.Waits}
    {after : Flows}
    (one : ∀ r ∈ q.hosts, ∀ j : JoinTable, j.val.length ≤ 36 →
      ∃ out, TimedHost q ns base entry after r j out ∧
        fvals out.val = fvals j.val ++ timerWords entry r) :
    ∀ rs : List Nat, rs ⊆ q.hosts → ∀ j : JoinTable,
      j.val.length + (rs.flatMap (timerWords entry)).length ≤ 36 →
      ∃ out, TimedRanks q ns base entry after rs j out ∧
        fvals out.val = fvals j.val ++ rs.flatMap (timerWords entry) := by
  intro rs
  induction rs with
  | nil => exact fun _ j _ => ⟨j,.nil j,by simp⟩
  | cons r rs ih =>
    intro sub j room
    rw [List.flatMap_cons,List.length_append] at room
    obtain ⟨mid,head,eq⟩ := one r (sub List.mem_cons_self) j (by omega)
    have n := congrArg List.length eq
    simp only [fvals,List.length_append,List.length_map] at n
    obtain ⟨out,tail,last⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h)) mid (by omega)
    exact ⟨out,.cons head tail,by rw [last,eq,List.flatMap_cons,List.append_assoc]⟩

private theorem append {q : Group} {ns base : Nat} {entry : Nat → NvlsWitness.Waits}
    {before : Flows} {j : JoinTable} (mem : q ∈ timers)
    (initial : before.val.length = base) (cap : base ≤ 32)
    (index : TimerIds q base) (wait : Aligned q entry)
    (lookup : TimerTable captured.rows q.hosts (ordOf q.name).val ns base entry)
    (room : j.val.length + (q.hosts.flatMap (timerWords entry)).length ≤ 36) :
    ∃ after out, TimerRun q ns base entry before after j out ∧
      fvals out.val = fvals j.val ++ q.hosts.flatMap (timerWords entry) := by
  obtain ⟨after,call,size⟩ := compute mem ns before (by omega)
  have ⟨ent,results,computeRun,run⟩ := call
  obtain ⟨pre,more⟩ := RecursiveGroups.produced run after.val rfl
  suffices one : ∀ r ∈ q.hosts, ∀ j : JoinTable, j.val.length ≤ 36 →
      ∃ out, TimedHost q ns base entry after r j out ∧
        fvals out.val = fvals j.val ++ timerWords entry r by
    obtain ⟨out,chain,last⟩ := extend one q.hosts (List.Subset.refl _) j room
    exact ⟨after,out,⟨initial,call,by omega,pre,chain⟩,last⟩
  intro r hh start bound
  have source := timer_order q mem r hh
  obtain ⟨hr,eq⟩ := List.getElem?_eq_some_iff.mp source
  obtain ⟨hk,ix⟩ := index r (List.mem_range.mpr hr)
  have hq := List.mem_cons_of_mem group mem
  obtain ⟨sources,_,_,_,len⟩ := timer_shape mem ns
  obtain ⟨w,entw,hw⟩ := more r (by rw [sources,List.length_map]; exact hr) (Nat.zero_le _)
  have typed := (results r hr).1
  rw [entw,List.getElem!_eq_getElem?_getD,source,Option.getD_some] at typed
  obtain ⟨loc,inc,sz⟩ := TreeProof.out_ok typed
  obtain ⟨ack,inb,demand⟩ := wait r hh
  obtain ⟨s,t,_⟩ := entry_bounds q hq r hh
  simp only [Nat.sub_zero,initial,sources,List.getElem_map,eq] at hw
  have small : (timer q ns).hosts.val.length ≤ 8 := by rw [sources,List.length_map,len]; decide
  have compact : TreeProof.CompactEntry w :=
    RecursiveGroups.compact_call computeRun small (base + r) (by omega) _ hw _ rfl
  have covered : ∀ k ∈ keysOf w.1 ++ keysOf w.2.1, known k := by
    rw [loc,inc]; exact entries_known q hq r hh
  rw [← loc] at ack
  rw [← inc] at inb
  obtain ⟨mid,localRun,localWords⟩ := resolve compact.1
    (fun k h => covered k (List.mem_append_left _ h))
    (by rw [loc,List.length_map]; exact s) ack start (by omega)
  have short : mid.val.length ≤ 42 := by
    obtain ⟨_,_,stored,_⟩ := localRun
    have n := CollectiveProof.stored_length stored
    simp only [fvals,List.length_map,loc] at n
    omega
  obtain ⟨out,incoming,words⟩ := resolve compact.2
    (fun k h => covered k (List.mem_append_right _ h))
    (by rw [inc,List.length_map,List.length_map]; omega) inb mid short
  refine ⟨out,⟨source,hk,?_,ix,?_,w,mid,?_,covered,localRun,incoming,sz.trans demand,?_⟩,?_⟩
  · simp [ids, show scenario.compile.StageKey.Compute (ordOf q.name) (u32 r) ∈ canonical from hk]
  · rw [ix]; exact lookup r r source
  · rw [ix]; exact hw
  · rw [inc,sz]
    refine ⟨inbound_nodup q hq r hh,?_⟩
    simp only [List.map_map, Function.comp_def, isum]
    exact congrArg List.sum (List.map_congr_left (bytes q hq r hh))
  · rw [words,localWords,List.append_assoc]
    rfl

def privateWords := (NvlsWitness.stages p a hosts enter).flatMap NvlsWitness.rowWords

structure Timed (before : Flows) (j : JoinTable) (words : List Nat) : Prop where
  initial : before.val.length = 28
  prefixWords : fvals j.val = privateWords
  calls : ∃ first last mid out,
    TimerRun start 2000 28 beginEntry before first j mid ∧
    TimerRun finish 1000 32 outEntry first last mid out ∧
    last.val.length = captured.rows.length ∧ fvals out.val = words ∧
    ∀ i < before.val.length, last.val[i]? = before.val[i]?

theorem timed (before : Flows) (h : before.val.length = 28)
    (j : JoinTable) (prefixWords : fvals j.val = privateWords) :
    Timed before j expectedJoins := by
  have n : j.val.length = 12 := by
    have eq := congrArg List.length prefixWords
    rw [fvals,List.length_map] at eq
    exact eq.trans (by decide +kernel)
  obtain ⟨first,mid,hf,ws⟩ := append (q := start) (ns := 2000) (j := j)
    (by simp [timers]) h (by decide) begin_ids begin_waits NvlsWitness.begin_table
    (by rw [n]; decide +kernel)
  have m : mid.val.length = 12 := by
    have eq := congrArg List.length ws
    simp only [fvals,List.length_map,List.length_append,n] at eq
    exact eq.trans (by decide +kernel)
  obtain ⟨last,out,hl,ws'⟩ := append (q := finish) (ns := 1000) (j := mid) (base := 32)
    (by simp [timers]) hf.size (by decide) out_ids out_waits NvlsWitness.out_table
    (by rw [m]; decide +kernel)
  refine ⟨h,prefixWords,first,last,mid,out,hf,hl,hl.size.trans NvlsWitness.size.symm,?_,?_⟩
  · rw [ws',ws,prefixWords]
    decide +kernel
  · intro i hi
    rw [hl.retained i (by rw [hf.size]; omega),hf.retained i hi]

end NvlsGroups
