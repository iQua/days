import Proof.Nvls.Fields
import Proof.Nvls.Keys
import Proof.Recursive.Conformance

/-! Every output flow retains the logical position used for resolution.
A head's timer resolves the same ordered pair of runs as a wire. On
overflow the refusal identifies the first run that did not fit and any
preceding successful append. -/

namespace NvlsCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints NvlsSpec CollectiveProof
open DependencySpec (Plan Group nvlsPosition)
open NvlsProof (word32 word32_val stageOf)
open TreeProof (JoinTable)
open RecursiveCompiler (Stored Rejected flowKey)

variable {P : Plan} {ord : String → U64} {depth : String → Nat} {q : Group}
    {p : Profile} {a : Rail} {stamp : Stamp} {ent : Entries} {e : Action} {w : Waits}
    {key : Key} {S : U64} {f : Flow}
    {T : Type} {II : scenario.compile.identities.Ids T} {ids : T}
    {known : SKey → Prop} {limit : Nat} {idf : SKey → Nat}

theorem Emitted.key_eq_flow (hf : Emitted p a key S stamp ent e f) :
    f.key = flowKey (stageKey p a stamp e) := by
  obtain ⟨_,_,row⟩ := hf
  have step (pos : scenario.compile.CollectiveStagePosition)
      (ok : PosIs pos (nvlsPosition p a.width e)) :
      scenario.compile.FlowKey.CollectiveStage stamp.collective stamp.duplicate_ordinal (.Message pos) =
        flowKey (stageKey p a stamp e) := by
    have eq := key_eq (stamp := stamp) (e := e) (a := a) (p := p)
      (actual := .Collective stamp.collective stamp.duplicate_ordinal (.Message pos)) ⟨pos,rfl,ok⟩
    rw [← eq]
    rfl
  cases e with
  | reduce j =>
    obtain ⟨pos,_,_,ok,_,_,rfl⟩ := row
    exact step pos ok
  | send j r | deliver j r =>
    obtain ⟨pos,_,_,ok,_,_,rfl⟩ := row
    exact step pos ok

theorem channel_policy (h : Setup p a key stamp S) :
    policyOf (specOf key S.val (parameters p a)).pattern = .Nvls := by
  simp only [specOf,CollectiveSpec.Collective.pattern,h.op]
  rfl

def Recorded (II : scenario.compile.identities.Ids T) (ids : T) (idf : SKey → Nat)
    (p : Profile) (a : Rail) (stamp : Stamp) (e : Action) (f : Flow) (w : Waits)
    (j : JoinTable) : Prop :=
  ∃ d out, Written II ids p a stamp e f w j out d ∧ Stored idf w j out d

def RecordRefused (II : scenario.compile.identities.Ids T) (ids : T) (idf : SKey → Nat)
    (e : Action) (f : Flow) (w : Waits) (j : JoinTable) : Prop :=
  if e.isTimer then ∃ c, f.compute = some c ∧ TimerRejected II ids idf c j
  else ∃ s, f.collective = some s ∧ Rejected II ids idf s w j

theorem record_outcome (h : Setup p a key stamp S) (he : e ∈ p.actions)
    (hw : Exact P depth ord q p ent) (hf : Emitted p a key S stamp ent e f)
    (hi : IdsOk II ids known idf) (cover : Covers P depth ord q p a stamp known limit)
    (j : JoinTable) (room : j.val.length + (limit + p.ranks) ≤ Usize.max) :
    ∃ w, WaitsFor p a stamp ent e w ∧
      (Recorded II ids idf p a stamp e f w j ∨
        RecordRefused II ids idf e f w j ∧ U32.max < j.val.length + (limit + p.ranks)) := by
  obtain ⟨w,wait,enc⟩ := hf
  have bound := bound_waits he hw cover wait
  refine ⟨w,wait,?_⟩
  by_cases timer : e.isTimer = true
  · rw [ite_eq_left timer] at enc
    obtain ⟨pos,id,dur,_,hid,hd,eq⟩ := enc
    let c := f.compute.get (by rw [eq];rfl)
    have hc : f.compute = some c := by subst f;rfl
    have left : c.local = w.1 := by subst f;rfl
    have right : c.inbound = w.2.1 := by subst f;rfl
    have bytes : c.inbound_predecessor_bytes = w.2.2 := by subst f;rfl
    rcases resolve_timer hi bound left right bytes j room with ⟨d,out,run,stored⟩ | bad
    · refine .inl ⟨d,out,?_,stored⟩
      rw [Written,ite_eq_left timer]
      refine ⟨c,hc,run,?_,left,right,bytes⟩
      subst f
      simp only [c,Option.get_some,as_word64 hid,as_word64 hd]
    · rw [RecordRefused,ite_eq_left timer]
      exact .inr ⟨⟨c,hc,bad.1⟩,bad.2⟩
  · rw [ite_eq_right timer] at enc
    obtain ⟨pos,off,n,⟨ph,ch,r,st⟩,ho,hn,eq⟩ := enc
    let s := f.collective.get (by rw [eq];rfl)
    have hs : f.collective = some s := by subst f;rfl
    have left : s.local = w.1 := by subst f;rfl
    have right : s.inbound = w.2.1 := by subst f;rfl
    have bytes : s.inbound_predecessor_bytes = w.2.2 := by subst f;rfl
    rcases CollectiveStorage.resolve hi bound left right bytes j room with
      ⟨i,d,out,run,hid,stored⟩ | bad
    · refine .inl ⟨d,out,?_,stored⟩
      rw [Written,ite_eq_right timer]
      refine ⟨s,i,hs,run,?_,left,right,bytes⟩
      have width : a.width < 2^32 := by simpa using h.bound 0 (stripes_pos h.valid)
      rw [hid]
      subst f
      simp only [s,forImport,CollectiveStorage.assembled,stageOf,Option.get_some,channel_policy h]
      simp only [h.op,h.chunk,as_word32 ch,as_word32 h.size,as_word64 h.total,as_word32 r,ph,
        as_word32 st,as_word64 ho,as_word64 hn,word32_val width]
      cases e <;> rfl
    · rw [RecordRefused,ite_eq_right timer]
      exact .inr ⟨⟨s,hs,bad.1⟩,bad.2⟩

end NvlsCompiler
