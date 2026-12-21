import Proof.Hierarchy.Ids
import Proof.Hierarchy.Inputs
import Proof.Recursive.Timers

/-!
The timer blocks follow the transfer prefix. Each lookup retains the
host, duration, both inline waits and their byte counter. A named
hierarchy supplies the terminal pair to the "out" block.
-/

namespace HierarchyGroups

open Aeneas Aeneas.Std Result Protocols RustEndpoints CollectiveProof
open DependencySpec (Group)
open CollectiveWitness (w64)
open HierarchyWitness (TimerTable)
open RecursiveGroups (timer InlineFor)
open private RecursiveGroups.compact_call RecursiveGroups.inline_of_short
  RecursiveGroups.produced from Proof.Recursive.Timers

structure TimerRun (c : Fixture) (q : Group) (ns base : Nat)
    (entry : Nat → HierarchyWitness.Waits) (before after : Flows) : Prop where
  initial : before.val.length = base
  call : Computed c q ns before after
  size : after.val.length = base + q.hosts.length
  retained : ∀ j < before.val.length, after.val[j]? = before.val[j]?
  lookup : ∀ r host, q.hosts[r]? = some host →
    let k : SKey := .Compute (ordOf q.name) (u32 r)
    let row := RecursiveWitness.timer q.hosts (ordOf q.name).val ns base entry r host
    c.known k ∧ c.ids.id () k = ok (c.idOf k) ∧ c.idFn k = base + r ∧
      c.capture.rows[c.idFn k]? = some row ∧
      ∃ w, after.val[c.idFn k]? = some (computeFlow (timer q ns) (ordOf q.name)
          (u32 q.hosts.length) (u32 r) (w64 host) w) ∧
        (∀ a ∈ keysOf w.1 ++ keysOf w.2.1, c.known a) ∧
        FlowSpec.Ascending ((keysOf w.1).map c.idFn) row.acks ∧
        FlowSpec.Ascending ((keysOf w.2.1).map c.idFn) row.inbound ∧
        InlineFor c.ids w.1 row.acks ∧ InlineFor c.ids w.2.1 row.inbound ∧
        w.2.2.val = row.progress.headD 0 ∧ TreeProof.Accounted c.idFn c.total
          (keysOf w.2.1) w.2.2.val

private theorem append (c : Fixture) {q : Group} {ns base : Nat}
    {entry : Nat → HierarchyWitness.Waits} {before : Flows}
    (mem : q ∈ c.timers) (initial : before.val.length = base) (cap : base ≤ 72)
    (index : TimerIds c q base) (wait : Aligned c q entry)
    (lookup : TimerTable c.capture.rows q.hosts (ordOf q.name).val ns base entry) :
    ∃ after, TimerRun c q ns base entry before after := by
  obtain ⟨after,call,size⟩ := compute c mem ns before (by omega)
  have ⟨ent,out,computeRun,run⟩ := call
  obtain ⟨pre,more⟩ := RecursiveGroups.produced run after.val rfl
  refine ⟨after, initial, call, by omega, pre, ?_⟩
  intro r host h
  obtain ⟨hr,eq⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨hk,ix⟩ := index r (List.mem_range.mpr hr)
  have hh := List.mem_of_getElem? h
  have hq := List.mem_cons_of_mem c.group mem
  obtain ⟨hosts,_,_,_,len⟩ := timer_shape c mem ns
  obtain ⟨w,entw,hw⟩ := more r (by rw [hosts,List.length_map]; exact hr) (Nat.zero_le _)
  have typed := (out r hr).1
  rw [entw,List.getElem!_eq_getElem?_getD,h,Option.getD_some] at typed
  obtain ⟨loc,inc,sz⟩ := TreeProof.out_ok typed
  obtain ⟨ack,inb,demand⟩ := wait host hh
  obtain ⟨s,t,_⟩ := entry_bounds c q hq host hh
  simp only [Nat.sub_zero, initial, hosts, List.getElem_map,eq] at hw
  have small : (timer q ns).hosts.val.length ≤ 8 := by rw [hosts,List.length_map]; exact len
  have compact : TreeProof.CompactEntry w :=
    RecursiveGroups.compact_call computeRun small (base + r) (by omega) _ hw _ rfl
  have covered : ∀ k ∈ keysOf w.1 ++ keysOf w.2.1, c.known k := by
    rw [loc,inc]; exact entries_known c q hq host hh
  rw [← loc] at ack
  rw [← inc] at inb
  refine ⟨hk, ?_, ix, ?_, w, ?_, covered, ack, inb, ?_, ?_, sz.trans demand, ?_⟩
  · simp [Fixture.ids, show scenario.compile.StageKey.Compute (ordOf q.name) (u32 r)
      ∈ c.canonical from hk]
  · rw [ix]; exact lookup r host h
  · rw [ix]; exact hw
  · exact RecursiveGroups.inline_of_short (ids_ok c) compact.1 (fun k h => covered k (List.mem_append_left _ h))
      (by rw [loc,List.length_map]; exact s) ack
  · exact RecursiveGroups.inline_of_short (ids_ok c) compact.2 (fun k h => covered k (List.mem_append_right _ h))
      (by rw [inc,List.length_map,List.length_map]; exact t) inb
  · rw [inc,sz]
    constructor
    · generalize (entryModel c.P depth q host).2 = ls at t ⊢
      match ls with
      | [] => simp
      | [_] => simp
      | _ :: _ :: _ => simp at t
    · simp only [List.map_map, Function.comp_def, isum]
      exact congrArg List.sum (List.map_congr_left (bytes c q hq host hh))

structure Timed (c : Fixture) (before : Flows) : Prop where
  initial : before.val.length = c.p.count
  calls : ∃ a b, TimerRun c c.start 2000 c.p.count beginEntry before a ∧
    (match c with
     | .wide => TimerRun .wide finish 1000 72 outEntry a b
     | .single => a = b) ∧
    b.val.length = c.capture.rows.length ∧ (∀ j < before.val.length, b.val[j]? = before.val[j]?)

theorem timed (c : Fixture) (before : Flows) (h : before.val.length = c.p.count) :
    Timed c before := by
  obtain ⟨a,ha⟩ := append c (q := c.start) (ns := 2000)
    (by cases c <;> simp [Fixture.timers]) h (by cases c <;> decide) (begin_ids c) (begin_waits c)
    (by cases c; exact HierarchyWitness.wide_begin; exact HierarchyWitness.single_begin)
  cases c with
  | single =>
    exact ⟨h,a,a,ha,rfl,ha.size,ha.retained⟩
  | wide =>
    obtain ⟨b,hb⟩ := append .wide (q := finish) (ns := 1000) (base := 72)
      (by simp [Fixture.timers]) ha.size (by decide) out_ids out_waits HierarchyWitness.wide_out
    refine ⟨h,a,b,ha,hb,hb.size,?_⟩
    intro j hj
    rw [hb.retained j (by rw [ha.size]; omega), ha.retained j hj]

end HierarchyGroups
