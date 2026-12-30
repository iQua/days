import Proof.Broadcast.Conformance
import Proof.Broadcast.Ids
import Proof.Broadcast.ReadBack
import Proof.Recursive.Chain

/-!
Record the emitted rows in order. A later append to the joins does not
change an earlier lookup. Only the terminal timer needs a run in the
table, so no broadcast record changes its length.
-/

namespace BroadcastGroups

open Aeneas Aeneas.Std Result Protocols RustEndpoints BroadcastSpec BroadcastCompiler CollectiveProof
open BroadcastProof (stageOf)
open BroadcastWitness (Row p hosts enter captured flowId roleOf)
open CollectiveWitness (w64)
open RecursiveCompiler (Stored Identity Dependencies Reads flowKey ascending_unique)
open RecursiveGroups (transport amount backing backing_eq)
open TreeProof (JoinTable Scanned toRun)
open StageRelease (members)

variable {ent : Entries} {e : Edge} {f : Flow}

theorem prerequisites (he : e ∈ edges p) :
    let w := BroadcastWitness.waits p e (enter (hosts.getD e.rank 0))
    let keys := required P depth ordOf group p stamp e
    FlowSpec.Ascending (keys.1.map idFn) w.1 ∧ FlowSpec.Ascending (keys.2.map idFn) w.2.1 ∧
      demand P depth group p e = w.2.2 ∧ (w.1.isEmpty && w.2.1.isEmpty) = false := by
  dsimp only [BroadcastWitness.waits,required,demand]
  cases prev : e.wait p with
  | none =>
    have root : e.rank = p.root := received_none.mp prev
    rw [root]
    exact ⟨(waits 1 (by decide)).1,(waits 1 (by decide)).2.1,(waits 1 (by decide)).2.2,rfl⟩
  | some prior =>
    have hp := wait_mem shape.valid he prev
    simp [FlowSpec.Ascending,ids_stage _ hp,wait_chunk shape.valid he prev]

def rowOf (n : Nat) (f : Flow) (i : Identity) (d : Dependencies) (t : List Nat) : Row :=
  let acks := members t (toRun d.local)
  let inbound := members t (toRun d.inbound)
  let routed := f.source.val / 2 != f.target.val / 2
  let size := amount f.traffic.termination
  let carrier := if routed then [transport f.traffic.kind,size,f.traffic.packet_size_bytes.val]
    else [3,size,1,HierarchyWitness.lane size]
  ⟨roleOf (forImport i),
    [n,f.source.val,f.target.val,f.source.val,f.target.val,f.priority.val,0,routed.toNat],
    carrier,acks,inbound,[d.inbound_predecessor_bytes.val,d.inbound_bytes_received.val,
      d.local_completed.val,(acks.isEmpty && inbound.isEmpty).toNat]⟩

private theorem source_at (r : Nat) (hr : r < p.ranks) :
    key.sources.val[r]!.val = hosts.getD r 0 := by
  have src : ulist key.sources.val = hosts := coll_ok.hosts
  rw [← hosts_length,← src,ulist,List.length_map] at hr
  rw [← src,ulist,List.getD_eq_getElem _ _ (by simpa using hr),List.getElem_map,
    List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hr,Option.getD_some]

theorem fields (he : e ∈ edges p) (emit : Emitted p key (w64 p.total) stamp ent e f) :
    f.source.val = hosts.getD e.rank 0 ∧ f.target.val = hosts.getD (e.target p) 0 ∧
    f.priority.val = 0 ∧ transport f.traffic.kind = 0 ∧
    amount f.traffic.termination = (e.chunk p).2 ∧ f.traffic.packet_size_bytes.val = 500 := by
  obtain ⟨_,_,_,_,_,_,_,n,rfl⟩ := emit
  exact ⟨source_at _ (mem_edges.mp he).2.1,source_at _ (target_lt shape.valid he),
    rfl,rfl,n,rfl⟩

theorem observed_row (he : e ∈ edges p) (emit : Emitted p key (w64 p.total) stamp ent e f)
    {w : Waits} {j out : JoinTable} {i : Identity} {d : Dependencies}
    (role : forImport i = stageOf p stamp.collective_id e) (stored : Stored idFn w j out d)
    {t : List Nat}
    (read : Reads idFn (required P depth ordOf group p stamp e).1
      (required P depth ordOf group p stamp e).2 (demand P depth group p e) t d) :
    let n := idFn (stageKey stamp e)
    captured.rows[n]? = some (rowOf n f i d t) := by
  obtain ⟨src,dst,prio,kind,amt,pkt⟩ := fields he emit
  obtain ⟨ha,hi,hn,held⟩ := prerequisites he
  have acks := ascending_unique read.1 ha
  have inbound := ascending_unique read.2.1 hi
  dsimp only
  rw [ids_stage _ he,BroadcastWitness.table _ he]
  have roleEq := BroadcastWitness.observed_role shape.valid he hosts enter
  change forImport i = stageOf p 0#u64 e at role
  simp only [rowOf,role,← roleEq,acks,inbound,read.2.2,hn,stored.2.1,stored.2.2.1,held,
    prio,kind,amt,pkt]
  rw [src,dst]
  rfl

theorem inline_words (he : e ∈ edges p) (hw : Exact P depth ordOf group p ent)
    {w : Waits} (wait : WaitsAre stamp ent (stage p e) w)
    {j out : JoinTable} {d : Dependencies} (stored : Stored idFn w j out d) :
    fvals out.val = fvals j.val := by
  obtain ⟨_,_,_,mid,l,i⟩ := stored
  obtain ⟨h1,h2,_⟩ := required_keys hw he wait
  obtain ⟨loc,ins,_⟩ := prerequisites he
  rw [← h1] at loc
  rw [← h2] at ins
  rw [backing_eq i ins,backing_eq l loc]
  by_cases root : hosts[e.rank]?.getD 0 = 1 <;> cases prev : e.wait p <;>
    simp [BroadcastWitness.waits,prev,enter,root,backing]

def RecordedRow (e : Edge) (f : Flow) (j out : JoinTable) : Prop :=
  let k := stageKey stamp e
  known k ∧ ids.id () k = ok (idOf k) ∧ f.key = flowKey k ∧
    ∃ s i d mid, f.collective = some s ∧
      scenario.compile.identities.record ids () s none j = ok (.Ok (i,d),out) ∧
      forImport i = stageOf p stamp.collective_id e ∧
      Scanned d.local j.val.length mid ∧ Scanned d.inbound mid out.val.length ∧
      ∀ suffix, captured.rows[idFn k]? = some (rowOf (idFn k) f i d (fvals out.val ++ suffix))

inductive Chain : List Edge → List Flow → JoinTable → JoinTable → Prop
  | nil (j) : Chain [] [] j j
  | cons {e f es fs j mid out} (record : RecordedRow e f j mid) (tail : Chain es fs mid out) :
      Chain (e::es) (f::fs) j out

theorem chained (hw : Exact P depth ordOf group p ent) {es : List Edge} {fs : List Flow}
    (hs : List.Forall₂ (Compiled P depth ordOf group p key (w64 p.total) stamp ent) es fs)
    (j : JoinTable) (room : j.val.length + 1 ≤ U32.max) :
    ∃ out, Chain es fs j out ∧ fvals out.val = fvals j.val := by
  induction hs generalizing j with
  | nil => exact ⟨j,.nil j,rfl⟩
  | @cons e f es fs pair _ ih =>
    obtain ⟨he,emit,res⟩ := pair
    have unique : ∀ a b, known a → known b → idFn a = idFn b → a = b :=
      fun _ _ ha hb => id_inj ha hb
    obtain ⟨s,w,hs,wait,_,_,i,d,mid,cursor,call,eq,stored,l,r,_,check⟩ :=
      res.fits ids_ok covered unique sizes j room
    have words := inline_words he hw wait stored
    have len := congrArg List.length words
    simp only [fvals,List.length_map] at len
    obtain ⟨out,tail,last⟩ := ih mid (by rwa [len])
    have inside := known_stage e he
    refine ⟨out,.cons ?_ tail,last.trans words⟩
    exact ⟨inside,by simp [ids, show stageKey stamp e ∈ canonical from inside],
      emit.key_eq_flow,s,i,d,cursor,hs,call,eq,l,r,
      fun suffix => observed_row he emit eq stored (check suffix).1⟩

end BroadcastGroups
