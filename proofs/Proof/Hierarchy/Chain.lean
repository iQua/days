import Proof.Hierarchy.Observation
import Proof.Recursive.Chain

/-! Follow the join cursor through a whole ordered image. These two
fixtures use only inline storage for their one- or two-event gates. -/

namespace HierarchyGroups

open Aeneas Aeneas.Std Result Protocols RustEndpoints HierarchySpec HierarchyCompiler CollectiveProof
open HierarchyProof (stageOf)
open CollectiveWitness (w32 w64)
open RecursiveCompiler (Stored Dependencies flowKey)
open RecursiveGroups (backing backing_eq)
open TreeProof (JoinTable Scanned)

variable (c : Fixture) {ent : Entries} {e : Edge}

theorem inline_words (he : e ∈ edges c.p)
    (hw : Exact c.P depth ordOf c.group c.p ent)
    {w : Waits} (wait : WaitsAre c.stamp ent (stage c.p c.stride e) w)
    {j out : JoinTable} {d : Dependencies} (stored : Stored c.idFn w j out d) :
    fvals out.val = fvals j.val := by
  obtain ⟨_,_,_,mid,l,i⟩ := stored
  obtain ⟨h1,h2,_⟩ := required_keys hw he wait
  obtain ⟨loc,ins,_⟩ := prerequisites c he
  rw [← h1] at loc
  rw [← h2] at ins
  rw [backing_eq i ins,backing_eq l loc]
  cases prev : e.waits c.p <;>
    simp [HierarchyWitness.waits,prev,HierarchyWitness.pair,Fixture.entry,
      HierarchyWitness.entry,backing]

def RecordedRow (c : Fixture) (e : Edge) (f : Flow) (j out : JoinTable) : Prop :=
  let k := stageKey c.p c.stride c.stamp e
  c.known k ∧ c.ids.id () k = ok (c.idOf k) ∧ f.key = flowKey k ∧
    ∃ s i d mid, f.collective = some s ∧
      scenario.compile.identities.record c.ids () s none j = ok (.Ok (i,d),out) ∧
      forImport i = stageOf c.p c.stride c.stamp.collective_id e ∧
      Scanned d.local j.val.length mid ∧ Scanned d.inbound mid out.val.length ∧
      ∀ suffix, c.capture.rows[c.idFn k]? =
        some (rowOf c.stride (c.idFn k) f i d (fvals out.val ++ suffix))

inductive Chain (c : Fixture) : List Edge → List Flow → JoinTable → JoinTable → Prop
  | nil (j) : Chain c [] [] j j
  | cons {e f es fs j mid out}
      (record : RecordedRow c e f j mid)
      (tail : Chain c es fs mid out) :
      Chain c (e::es) (f::fs) j out

theorem chained (hw : Exact c.P depth ordOf c.group c.p ent) {es : List Edge} {fs : List Flow}
    (hs : List.Forall₂ (Compiled c.P depth ordOf c.group c.p c.key (w64 c.p.total)
      c.grid (w32 c.stride) c.stamp ent) es fs)
    (j : JoinTable) (room : j.val.length + 2 ≤ U32.max) :
    ∃ out, Chain c es fs j out ∧ fvals out.val = fvals j.val := by
  induction hs generalizing j with
  | nil => exact ⟨j,.nil j,rfl⟩
  | @cons e f es fs pair _ ih =>
    obtain ⟨he,emit,res⟩ := pair
    have unique : ∀ a b, c.known a → c.known b → c.idFn a = c.idFn b → a = b :=
      fun _ _ ha hb => id_inj c ha hb
    have cover := covered c
    have amounts := sizes c
    rw [← stride_val c] at cover amounts
    obtain ⟨s,w,hs,wait,_,_,i,d,mid,cursor,call,eq,stored,l,r,_,check⟩ :=
      res.fits (ids_ok c) cover unique amounts j room
    rw [stride_val c] at wait emit eq check
    have words := inline_words c he hw wait stored
    have len := congrArg List.length words
    simp only [fvals,List.length_map] at len
    obtain ⟨out,tail,last⟩ := ih mid (by rwa [len])
    have inside := known_stage c e he
    refine ⟨out,.cons ?_ tail,last.trans words⟩
    exact ⟨inside,by simp [Fixture.ids, show stageKey c.p c.stride c.stamp e ∈ c.canonical from inside],
      emit.key_eq_flow,s,i,d,cursor,hs,call,eq,l,r,
      fun suffix => observed_row c he emit eq stored (check suffix).1⟩

end HierarchyGroups
