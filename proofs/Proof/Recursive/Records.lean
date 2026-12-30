import Proof.Recursive.Keys

/-! Record the flow after sorting it into canonical order. Both appends
and the checked u32 refusal run on the same pre-existing join table. -/

namespace RecursiveCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints RecursiveSpec CollectiveProof
open DependencySpec (Plan Group recursivePosition)
open RecursiveWitness (word32 word64 word32_val word64_val stageOf)
open TreeProof (Overfull JoinTable)

abbrev Identity := days_executor.image.CollectiveStageIdentity
abbrev Dependencies := days_executor.image.StageDependencies
abbrev Input := scenario.compile.CollectiveStageInput

def forImport (s : Identity) : RecursiveProof.Stage :=
  { collective_id := s.collective_id, algorithm := s.algorithm, channel := s.channel
    group_size := s.group_size, declared_total_bytes := s.declared_total_bytes
    rank := s.rank, phase := s.phase, step := s.step
    chunk_policy := s.chunk_policy, channel_policy := s.channel_policy
    chunk_offset_bytes := s.chunk_offset_bytes, chunk_bytes := s.chunk_bytes
    rendezvous := s.rendezvous.map fun tag =>
      { task := tag.task, slots := tag.slots, consumes := tag.consumes
        connection := tag.connection, chunk := tag.chunk } }

def Stored (idf : SKey → Nat) (w : Waits) (j out : JoinTable) (d : Dependencies) : Prop :=
  d.inbound_predecessor_bytes = w.2.2 ∧ d.inbound_bytes_received.val = 0 ∧
    d.local_completed.val = 0 ∧
    ∃ mid, FlowSpec.Stored ((keysOf w.1).map idf) (fvals j.val) (predOf d.local) mid ∧
      FlowSpec.Stored ((keysOf w.2.1).map idf) mid (predOf d.inbound) (fvals out.val)

def Recorded {T : Type} (II : scenario.compile.identities.Ids T) (ids : T) (idf : SKey → Nat)
    (p : Profile) (stamp : Stamp) (e : Edge) (s : Input) (w : Waits) (j : JoinTable) : Prop :=
  ∃ i d out, scenario.compile.identities.record II ids s none j = ok (.Ok (i,d),out) ∧
    forImport i = stageOf p stamp.collective_id e ∧ Stored idf w j out d

def Rejected {T : Type} (II : scenario.compile.identities.Ids T) (ids : T)
    (idf : SKey → Nat) (s : Input) (w : Waits) (j : JoinTable) : Prop :=
  ∃ err out, scenario.compile.identities.record II ids s none j = ok (.Err err,out) ∧
    ((out = j ∧ Overfull idf w.1 j err) ∨
      (∃ loc, scenario.compile.identities.resolve II ids w.1 j = ok (.Ok loc,out) ∧
        FlowSpec.Stored ((keysOf w.1).map idf) (fvals j.val) (predOf loc) (fvals out.val) ∧
        Overfull idf w.2.1 out err))

variable {P : Plan} {ord : String → U64} {depth : String → Nat} {q : Group}
    {p : Profile} {stamp : Stamp} {ent : Entries} {e : Edge} {w : Waits}
    {key : Key} {k : U32} {v : RecursiveProof.Slots} {S : U64} {f : Flow}
    {T : Type} {II : scenario.compile.identities.Ids T} {ids : T}
    {known : SKey → Prop} {limit : Nat} {idf : SKey → Nat}

private theorem as_word32 {i : U32} {n : Nat} (h : i.val = n) : i = word32 n :=
  UScalar.eq_of_val_eq (h.trans (word32_val (by scalar_tac)).symm)

private theorem as_word64 {i : U64} {n : Nat} (h : i.val = n) : i = word64 n :=
  UScalar.eq_of_val_eq (h.trans (word64_val (by scalar_tac)).symm)

theorem channel_policy (h : Setup p key k v stamp S) :
    policyOf (specOf key S.val []).pattern = .Recursive := by
  simp only [specOf, CollectiveSpec.Collective.pattern, h.op]
  cases p.op <;> rfl

private theorem pred_eq (ks : PKeys) : predKeys ks = keysOf ks := by cases ks <;> rfl

/-- Use precisely the emitted stage. A successful record preserves every word
of its typed edge, including the rank-dependent offset. A rejected record
identifies the first overflowing run and any run appended before that. -/
theorem record_outcome (h : Setup p key k v stamp S) (he : e ∈ edges p)
    (hw : Exact P depth ord q p ent) (hf : Emitted p key S stamp ent e f)
    (hi : IdsOk II ids known idf) (cover : Covers P depth ord q p stamp known limit)
    (j : JoinTable) (room : j.val.length + max 2 limit ≤ Usize.max) :
    ∃ s w, f.collective = some s ∧ WaitsAre stamp ent (stage p e) w ∧
      s.local = w.1 ∧ s.inbound = w.2.1 ∧
      (Recorded II ids idf p stamp e s w j ∨
        Rejected II ids idf s w j ∧ U32.max < j.val.length + max 2 limit) := by
  obtain ⟨w,wait,enc⟩ := hf
  obtain ⟨⟨a,b⟩,len,known0⟩ := bound_waits h.fits he hw cover wait
  obtain ⟨pos,off,n,⟨ph,ch,r,st⟩,ho,hn,eq⟩ := enc
  let s := f.collective.get (by rw [eq]; rfl)
  have hs : f.collective = some s := by subst f; rfl
  have loc : s.local = w.1 := by subst f; rfl
  have ins : s.inbound = w.2.1 := by subst f; rfl
  refine ⟨s,w,hs,wait,loc,ins,?_⟩
  have known' : ∀ k ∈ predKeys s.local ++ predKeys s.inbound, known k := by
    rw [loc, ins, pred_eq, pred_eq]; exact known0
  have many : ∀ ks, s.local = .Many ks ∨ s.inbound = .Many ks → ks.val ≠ [] := by
    rw [loc, ins]
    rintro ks (eq|eq) nil
    · have he := a (by rw [eq]; exact nil)
      rw [eq] at he; cases he
    · have he := b (by rw [eq]; exact nil)
      rw [eq] at he; cases he
  have space : j.val.length + (predKeys s.local).length + (predKeys s.inbound).length ≤
      j.val.length + max 2 limit := by rw [loc, ins, pred_eq, pred_eq]; omega
  obtain ⟨res, out, run, post⟩ := record_spec II ids hi s none known' many j (space.trans room)
  cases res with
  | Ok data =>
    obtain ⟨ident,deps⟩ := data
    obtain ⟨plain,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16⟩ := post ident deps rfl
    rw [loc, ins, pred_eq, pred_eq] at h16
    refine .inl ⟨ident,deps,out,run,?_,?_,h14,h15,h16⟩
    · unfold forImport
      rw [plain,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
      subst f
      simp only [s, stageOf, Option.get_some, channel_policy h]
      simp only [stage, recursivePosition,
        h.op, h.chunk, as_word32 ch, as_word32 h.size, as_word64 h.total, as_word32 r, ph,
        as_word32 st, as_word64 ho, as_word64 hn]
      cases e.gather <;> rfl
    · rw [h13]; subst f; rfl
  | Err err =>
    refine .inr ⟨⟨err,out,run,?_⟩,?_⟩
    · rw [← loc, ← ins]
      exact TreeProof.record_failure hi known' many j (space.trans room) run
    · by_contra! small
      obtain ⟨_,_,_,okRun⟩ := TreeProof.record_fits hi s known' many j (space.trans small)
      rw [okRun] at run
      cases Result.ok_injective run

end RecursiveCompiler
