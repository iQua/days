import Proof.Hierarchy.Storage
import Proof.Broadcast.Validate
import Proof.Broadcast.Keys

/-! Record the flow after sorting it into canonical order. Both appends
and the checked u32 refusal run on the same pre-existing join table. -/

namespace BroadcastCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints BroadcastSpec CollectiveProof
open DependencySpec (Plan Group broadcastPosition)
open BroadcastProof (word32 word64 word32_val word64_val stageOf)
open TreeProof (JoinTable)
open RecursiveCompiler (Identity Input Stored Rejected)

def forImport (s : Identity) : BroadcastProof.Stage :=
  { collective_id := s.collective_id, algorithm := s.algorithm, channel := s.channel
    group_size := s.group_size, declared_total_bytes := s.declared_total_bytes
    rank := s.rank, phase := s.phase, step := s.step
    chunk_policy := s.chunk_policy, channel_policy := s.channel_policy
    chunk_offset_bytes := s.chunk_offset_bytes, chunk_bytes := s.chunk_bytes
    rendezvous := s.rendezvous.map fun tag =>
      { task := tag.task, slots := tag.slots, consumes := tag.consumes
        connection := tag.connection, chunk := tag.chunk } }

def Recorded {T : Type} (II : scenario.compile.identities.Ids T) (ids : T) (idf : SKey → Nat)
    (p : Profile) (stamp : Stamp) (e : Edge) (s : Input) (w : Waits) (j : JoinTable) : Prop :=
  ∃ i d out, scenario.compile.identities.record II ids s none j = ok (.Ok (i,d),out) ∧
    forImport i = stageOf p stamp.collective_id e ∧ Stored idf w j out d

variable {P : Plan} {ord : String → U64} {depth : String → Nat} {q : Group}
    {p : Profile} {stamp : Stamp} {ent : Entries} {e : Edge} {w : Waits}
    {key : Key} {S : U64} {f : Flow}
    {T : Type} {II : scenario.compile.identities.Ids T} {ids : T}
    {known : SKey → Prop} {limit : Nat} {idf : SKey → Nat}

private theorem as_word32 {i : U32} {n : Nat} (h : i.val = n) : i = word32 n :=
  UScalar.eq_of_val_eq (h.trans (word32_val (by scalar_tac)).symm)

private theorem as_word64 {i : U64} {n : Nat} (h : i.val = n) : i = word64 n :=
  UScalar.eq_of_val_eq (h.trans (word64_val (by scalar_tac)).symm)

theorem channel_policy (h : Setup p key stamp S) :
    policyOf (specOf key S.val (parameters p)).pattern = .Broadcast := by
  simp only [specOf, CollectiveSpec.Collective.pattern, h.op]
  rfl

/-- Use precisely the emitted stage. A successful record preserves every word
of its typed edge, including the stripe offset. A rejected record
identifies the first overflowing run and any run appended before that. -/
theorem record_outcome (h : Setup p key stamp S) (he : e ∈ edges p)
    (hw : Exact P depth ord q p ent) (hf : Emitted p key S stamp ent e f)
    (hi : IdsOk II ids known idf) (cover : Covers P depth ord q p stamp known limit)
    (j : JoinTable) (room : j.val.length + max 1 limit ≤ Usize.max) :
    ∃ s w, f.collective = some s ∧ WaitsAre stamp ent (stage p e) w ∧
      s.local = w.1 ∧ s.inbound = w.2.1 ∧
      (Recorded II ids idf p stamp e s w j ∨
        Rejected II ids idf s w j ∧ U32.max < j.val.length + max 1 limit) := by
  obtain ⟨w,wait,enc⟩ := hf
  obtain ⟨pos,off,n,⟨ph,ch,r,st⟩,ho,hn,eq⟩ := enc
  let s := f.collective.get (by rw [eq]; rfl)
  have hs : f.collective = some s := by subst f; rfl
  have loc : s.local = w.1 := by subst f; rfl
  have ins : s.inbound = w.2.1 := by subst f; rfl
  refine ⟨s,w,hs,wait,loc,ins,?_⟩
  have size : s.inbound_predecessor_bytes = w.2.2 := by subst f; rfl
  rcases CollectiveStorage.resolve hi (bound_waits h.valid he hw cover wait) loc ins size j room
    with ⟨ident,deps,out,run,hid,stored⟩ | bad
  · refine .inl ⟨ident,deps,out,run,?_,stored⟩
    rw [hid]
    subst f
    simp only [s, forImport, CollectiveStorage.assembled, stageOf, Option.get_some, channel_policy h]
    simp only [stage, broadcastPosition,
      h.op, h.chunk, as_word32 ch, as_word32 h.size, as_word64 h.total, as_word32 r, ph,
      as_word32 st, as_word64 ho, as_word64 hn]
    rfl
  · exact .inr bad

end BroadcastCompiler
