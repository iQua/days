import Proof.Recursive.Activation

/-! Each pair of an abstract edge and a concrete flow retains its meaning
under the final ID assignment. The prefix of the join table can belong to
unrelated groups and the release check allows any subsequent appends. -/

namespace RecursiveCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints RecursiveSpec CollectiveProof
open DependencySpec (Plan Group)
open TreeProof (JoinTable Scanned)

variable {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ord : String → U64} {depth : String → Nat} {q : Group}
    {p : Profile} {stamp : Stamp} {ent : Entries} {e : Edge}
    {key : Key} {k : U32} {v : RecursiveProof.Slots} {S : U64} {f : Flow}
    {T : Type} {II : scenario.compile.identities.Ids T} {ids : T}
    {known : SKey → Prop} {limit : Nat} {idf : SKey → Nat} {total : Nat → Nat}

def CheckedRecord {T : Type} (II : scenario.compile.identities.Ids T) (ids : T)
    (idf : SKey → Nat) (total : Nat → Nat)
    (P : Plan) (depth : String → Nat) (ord : String → U64) (q : Group)
    (p : Profile) (k : U32) (v : RecursiveProof.Slots) (stamp : Stamp) (e : Edge)
    (s : Input) (w : Waits) (j : JoinTable) : Prop :=
  ∃ i d out mid,
    scenario.compile.identities.record II ids s none j = ok (.Ok (i,d),out) ∧
    forImport i = RecursiveWitness.stageOf p stamp.collective_id e ∧ Stored idf w j out d ∧
    Scanned d.local j.val.length mid ∧ Scanned d.inbound mid out.val.length ∧
    (∀ fabric, RecursiveProof.Passed k v
      { RecursiveWitness.indexed p q.hosts stamp.collective_id fabric e with stage := forImport i }) ∧
    ∀ suffix, let keys := required P depth ord q p stamp e
      Activated idf total keys.1 keys.2 (demand P depth q p e) (fvals out.val ++ suffix) d

def Resolved (P : Plan) (depth : String → Nat) (ord : String → U64) (q : Group)
    (p : Profile) (k : U32) (v : RecursiveProof.Slots) (stamp : Stamp)
    (ent : Entries) (e : Edge) (f : Flow) : Prop :=
  ∀ {T : Type} {II : scenario.compile.identities.Ids T} {ids : T} {known : SKey → Prop}
    {idf : SKey → Nat} {limit : Nat} {total : Nat → Nat},
    IdsOk II ids known idf → Covers P depth ord q p stamp known limit →
    (∀ a b, known a → known b → idf a = idf b → a = b) →
    Sizes P depth ord q p stamp idf total →
    ∀ j : JoinTable, j.val.length + max 2 limit ≤ Usize.max →
      ∃ s w, f.collective = some s ∧ WaitsAre stamp ent (stage p e) w ∧
        s.local = w.1 ∧ s.inbound = w.2.1 ∧
        (CheckedRecord II ids idf total P depth ord q p k v stamp e s w j ∨
          Rejected II ids idf s w j ∧ U32.max < j.val.length + max 2 limit)

theorem recheck (hG : GroupsOk GI groups P ord) (hP : PlanOk P depth)
    (h : Setup p key k v stamp S) (he : e ∈ edges p)
    (hw : Exact P depth ord q p ent) (hf : Emitted p key S stamp ent e f) :
    Resolved P depth ord q p k v stamp ent e f := by
  intro T II ids known idf limit total hi cover unique sizes j room
  obtain ⟨s,w,hs,wait,hl,hin,ok⟩ := record_outcome h he hw hf hi cover j room
  refine ⟨s,w,hs,wait,hl,hin,?_⟩
  rcases ok with ⟨i,d,out,run,eq,stored⟩ | bad
  · have sum := accounted hG hP hw cover unique sizes h.fits he
    obtain ⟨mid,a,b⟩ := stored_scans stored
    exact .inl ⟨i,d,out,mid,run,eq,stored,a,b,stored_passes h he eq q.hosts,
      activated hw he wait sum stored⟩
  · exact .inr bad

theorem Resolved.fits (ok : Resolved P depth ord q p k v stamp ent e f)
    (hi : IdsOk II ids known idf) (cover : Covers P depth ord q p stamp known limit)
    (unique : ∀ a b, known a → known b → idf a = idf b → a = b)
    (sizes : Sizes P depth ord q p stamp idf total)
    (j : JoinTable) (room : j.val.length + max 2 limit ≤ U32.max) :
    ∃ s w, f.collective = some s ∧ WaitsAre stamp ent (stage p e) w ∧
      s.local = w.1 ∧ s.inbound = w.2.1 ∧
      CheckedRecord II ids idf total P depth ord q p k v stamp e s w j := by
  obtain ⟨s,w,hs,hw,hl,hr,res⟩ := ok hi cover unique sizes j
    (room.trans (by scalar_tac))
  exact ⟨s,w,hs,hw,hl,hr,res.resolve_right (fun bad => (Nat.not_lt.mpr room) bad.2)⟩

def Compiled (P : Plan) (depth : String → Nat) (ord : String → U64) (q : Group)
    (p : Profile) (key : Key) (S : U64) (k : U32) (v : RecursiveProof.Slots) (stamp : Stamp)
    (ent : Entries) (e : Edge) (f : Flow) : Prop :=
  e ∈ edges p ∧ Emitted p key S stamp ent e f ∧ Resolved P depth ord q p k v stamp ent e f

theorem recheck_all (hG : GroupsOk GI groups P ord) (hP : PlanOk P depth)
    (h : Setup p key k v stamp S) (hw : Exact P depth ord q p ent)
    {es : List Edge} {fs : List Flow} (inside : es ⊆ edges p)
    (paired : List.Forall₂ (Emitted p key S stamp ent) es fs) :
    List.Forall₂ (Compiled P depth ord q p key S k v stamp ent) es fs := by
  induction paired with
  | nil => exact .nil
  | cons h1 _ ih =>
    have mem := inside List.mem_cons_self
    exact .cons ⟨mem,h1,recheck hG hP h mem hw h1⟩ (ih (fun _ a => inside (List.mem_cons_of_mem _ a)))

end RecursiveCompiler
