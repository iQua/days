import Proof.Hierarchy.Storage

/-! Resolution of a local reduction uses the compute branch, which calls
the two predecessor resolvers directly. A failed second call preserves the
local append. Both calls use the same identity and capacity contracts as
the ordinary collective record. -/

namespace NvlsCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints CollectiveProof
open RecursiveCompiler (Dependencies Stored)
open TreeProof (BoundEntry JoinTable Overfull)
open scenario.compile (ComputeStageInput)
open scenario.compile.identities (Ids)

variable {T : Type} {II : Ids T} {ids : T} {known : SKey → Prop}
    {limit : Nat} {idf : SKey → Nat} {s : ComputeStageInput} {w : Waits}

def TimerWritten (II : Ids T) (ids : T) (s : ComputeStageInput)
    (j out : JoinTable) (d : Dependencies) : Prop :=
  ∃ mid, scenario.compile.identities.resolve II ids s.local j = ok (.Ok d.local,mid) ∧
    scenario.compile.identities.resolve II ids s.inbound mid = ok (.Ok d.inbound,out)

def TimerRejected (II : Ids T) (ids : T) (idf : SKey → Nat)
    (s : ComputeStageInput) (j : JoinTable) : Prop :=
  ∃ err, (scenario.compile.identities.resolve II ids s.local j = ok (.Err err,j) ∧
    Overfull idf s.local j err) ∨
    (∃ loc mid, scenario.compile.identities.resolve II ids s.local j = ok (.Ok loc,mid) ∧
      FlowSpec.Stored ((keysOf s.local).map idf) (fvals j.val) (predOf loc) (fvals mid.val) ∧
      scenario.compile.identities.resolve II ids s.inbound mid = ok (.Err err,mid) ∧
      Overfull idf s.inbound mid err)

private theorem keys (ks : PKeys) : predKeys ks = keysOf ks := by cases ks <;> rfl

private theorem nonempty {ks : PKeys} (h : keysOf ks = [] → ks = .None)
    (v : alloc.vec.Vec SKey) (he : ks = .Many v) : v.val ≠ [] := by
  subst ks
  intro empty
  cases h empty

theorem resolve_timer (hi : IdsOk II ids known idf) (bound : BoundEntry known limit w)
    (loc : s.local = w.1) (ins : s.inbound = w.2.1) (bytes : s.inbound_predecessor_bytes = w.2.2)
    (j : JoinTable) (room : j.val.length + limit ≤ Usize.max) :
    (∃ d out, TimerWritten II ids s j out d ∧ Stored idf w j out d) ∨
    (TimerRejected II ids idf s j ∧ U32.max < j.val.length + limit) := by
  obtain ⟨⟨a,b⟩,len,known0⟩ := bound
  rw [← loc] at a len known0
  rw [← ins] at b len known0
  have hl : ∀ k ∈ predKeys s.local, known k := by
    rw [keys]; exact fun k h => known0 k (List.mem_append_left _ h)
  have hi' : ∀ k ∈ predKeys s.inbound, known k := by
    rw [keys]; exact fun k h => known0 k (List.mem_append_right _ h)
  obtain ⟨localResult,mid,left,leftStore,leftOk⟩ :=
    resolve_spec II ids hi s.local hl (nonempty a) j (by rw [keys]; omega)
  cases localResult with
  | Err err =>
    obtain ⟨rfl,bad⟩ := (TreeProof.resolve_overfull_iff hi hl).mp left
    refine .inr ⟨⟨err,.inl ⟨left,bad⟩⟩,?_⟩
    by_contra! small
    obtain ⟨_,h⟩ := leftOk (by omega) (by rw [keys]; omega)
    cases h
  | Ok localPred =>
    have stored := leftStore localPred rfl
    rw [keys] at stored
    have le := stored_length stored
    simp only [fvals,List.length_map] at le
    obtain ⟨inResult,out,right,rightStore,rightOk⟩ :=
      resolve_spec II ids hi s.inbound hi' (nonempty b) mid (by rw [keys]; omega)
    cases inResult with
    | Err err =>
      obtain ⟨rfl,bad⟩ := (TreeProof.resolve_overfull_iff hi hi').mp right
      refine .inr ⟨⟨err,.inr ⟨localPred,out,left,stored,right,bad⟩⟩,?_⟩
      by_contra! small
      obtain ⟨_,h⟩ := rightOk (by omega) (by rw [keys]; omega)
      cases h
    | Ok inPred =>
      have received := rightStore inPred rfl
      rw [keys,ins] at received
      rw [loc] at stored
      exact .inl ⟨⟨localPred,inPred,s.inbound_predecessor_bytes,0#u64,0#u32⟩,out,
        ⟨mid,left,right⟩,bytes,rfl,rfl,fvals mid.val,stored,received⟩

end NvlsCompiler
