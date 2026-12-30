import Proof.Broadcast.Index
import Proof.Broadcast.Records

/-! Each pair of an abstract edge and a concrete flow retains its meaning
under the final ID assignment. The prefix of the join table can belong to
unrelated groups and the release check allows any subsequent appends. -/

namespace BroadcastCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints BroadcastSpec CollectiveProof
open DependencySpec (Plan Group)
open TreeProof (JoinTable Scanned)
open RecursiveCompiler (Input Identity Dependencies Stored Rejected Activated stored_scans)
open BroadcastProof (stageOf stageOf_matches Index IndexedRow Matching Waiting Passed
  word32 word32_val word64_val)
open BroadcastWitness (indexed indexedRows indexed_matches indexed_edge)

variable {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ord : String → U64} {depth : String → Nat} {q : Group}
    {p : Profile} {stamp : Stamp} {ent : Entries} {e : Edge}
    {key : Key} {S : U64} {f : Flow}
    {T : Type} {II : scenario.compile.identities.Ids T} {ids : T}
    {known : SKey → Prop} {limit : Nat} {idf : SKey → Nat} {total : Nat → Nat}

/-- The surrounding position table supplies the already resolved predecessor.
The checked protocol fields are taken from the actual stored identity. -/
def Imports (p : Profile) (id : U64) (e : Edge) (i : Identity) : Prop :=
  ∀ (a : Index) (x : IndexedRow) (channels previous : U32),
    a.id = id → x.stage = forImport i → p.rings.length = a.channels.val →
    channels.val = a.channels.val → previous ≠ x.stage.channel →
    (∀ g, e.wait p = some g → Waiting id x g) →
    Matching p id x ∧ Passed channels previous x

theorem stored_passes (h : Shape p key) (he : e ∈ edges p)
    {i : Identity} (eq : forImport i = stageOf p stamp.collective_id e) :
    Imports p stamp.collective_id e i := by
  intro a x channels previous label read len size fresh prior
  have same : x.stage = stageOf p stamp.collective_id e := read.trans eq
  have row := stageOf_matches h.valid he stamp.collective_id
  have edge : x.edge = e := by rw [BroadcastProof.IndexedRow.edge,same,row.decoded]
  have ok : Matching p stamp.collective_id x :=
    ⟨by rw [edge,same]; exact row, by rw [edge]; exact prior⟩
  exact ⟨ok, BroadcastProof.Matching.passed (a := a) h.valid (by rw [label]; exact ok)
    len size fresh⟩

/-- Rebuild the relay lookup from this schedule. Only the fresh channel
tag, the same condition as in the step scan, is needed from the prefix. -/
def Indexed (p : Profile) (hosts : List Nat) (id : U64) (e : Edge) (i : Identity) : Prop :=
  ∀ fabric count previous, previous ≠ word32 e.channel →
    Passed (word32 p.rings.length) previous
      { indexed p hosts id fabric count e with stage := forImport i }

theorem Imports.indexed_passes (h : p.valid = true) (he : e ∈ edges p)
    {id : U64} {i : Identity} (eq : forImport i = stageOf p id e)
    (checks : Imports p id e i) (hosts : List Nat) :
    Indexed p hosts id e i := by
  intro fabric count previous fresh
  have len := channel_bound h
  have width := word64_val (by omega : p.rings.length < 2^64)
  have prior := (indexed_matches (hosts := hosts) (id := id) (fabric := fabric)
    (entryCount := count) h he).waits
  rw [indexed_edge h he] at prior
  rw [eq]
  exact (checks (indexedRows p hosts id fabric count) (indexed p hosts id fabric count e)
    (word32 p.rings.length) previous rfl eq.symm width.symm
    ((word32_val len).trans width.symm) fresh prior).2

def CheckedRecord {T : Type} (II : scenario.compile.identities.Ids T) (ids : T)
    (idf : SKey → Nat) (total : Nat → Nat)
    (P : Plan) (depth : String → Nat) (ord : String → U64) (q : Group)
    (p : Profile) (stamp : Stamp) (e : Edge)
    (s : Input) (w : Waits) (j : JoinTable) : Prop :=
  ∃ i d out mid,
    scenario.compile.identities.record II ids s none j = ok (.Ok (i,d),out) ∧
    forImport i = stageOf p stamp.collective_id e ∧ Stored idf w j out d ∧
    Scanned d.local j.val.length mid ∧ Scanned d.inbound mid out.val.length ∧
    (Imports p stamp.collective_id e i ∧ Indexed p q.hosts stamp.collective_id e i) ∧
    ∀ suffix, let keys := required P depth ord q p stamp e
      Activated idf total keys.1 keys.2 (demand P depth q p e) (fvals out.val ++ suffix) d

def Resolved (P : Plan) (depth : String → Nat) (ord : String → U64) (q : Group)
    (p : Profile) (stamp : Stamp)
    (ent : Entries) (e : Edge) (f : Flow) : Prop :=
  ∀ {T : Type} {II : scenario.compile.identities.Ids T} {ids : T} {known : SKey → Prop}
    {idf : SKey → Nat} {limit : Nat} {total : Nat → Nat},
    IdsOk II ids known idf → Covers P depth ord q p stamp known limit →
    (∀ a b, known a → known b → idf a = idf b → a = b) →
    Sizes P depth ord q p stamp idf total →
    ∀ j : JoinTable, j.val.length + max 1 limit ≤ Usize.max →
      ∃ s w, f.collective = some s ∧ WaitsAre stamp ent (stage p e) w ∧
        s.local = w.1 ∧ s.inbound = w.2.1 ∧
        (CheckedRecord II ids idf total P depth ord q p stamp e s w j ∨
          Rejected II ids idf s w j ∧ U32.max < j.val.length + max 1 limit)

theorem recheck (hG : GroupsOk GI groups P ord) (hP : PlanOk P depth)
    (h : Setup p key stamp S) (he : e ∈ edges p)
    (hw : Exact P depth ord q p ent) (hf : Emitted p key S stamp ent e f) :
    Resolved P depth ord q p stamp ent e f := by
  intro T II ids known idf limit total hi cover unique sizes j room
  obtain ⟨s,w,hs,wait,hl,hin,ok⟩ := record_outcome h he hw hf hi cover j room
  refine ⟨s,w,hs,wait,hl,hin,?_⟩
  rcases ok with ⟨i,d,out,run,eq,stored⟩ | bad
  · have sum := accounted hG hP hw cover unique sizes h.valid he
    obtain ⟨mid,a,b⟩ := stored_scans stored
    obtain ⟨l,i',n⟩ := required_keys hw he wait
    have checks := stored_passes h.toShape he eq
    exact .inl ⟨i,d,out,mid,run,eq,stored,a,b,
      ⟨checks, Imports.indexed_passes h.valid he eq checks q.hosts⟩,
      CollectiveStorage.activate l i' n sum stored⟩
  · exact .inr bad

theorem Resolved.fits (ok : Resolved P depth ord q p stamp ent e f)
    (hi : IdsOk II ids known idf) (cover : Covers P depth ord q p stamp known limit)
    (unique : ∀ a b, known a → known b → idf a = idf b → a = b)
    (sizes : Sizes P depth ord q p stamp idf total)
    (j : JoinTable) (room : j.val.length + max 1 limit ≤ U32.max) :
    ∃ s w, f.collective = some s ∧ WaitsAre stamp ent (stage p e) w ∧
      s.local = w.1 ∧ s.inbound = w.2.1 ∧
      CheckedRecord II ids idf total P depth ord q p stamp e s w j := by
  obtain ⟨s,w,hs,hw,hl,hr,res⟩ := ok hi cover unique sizes j
    (room.trans (by scalar_tac))
  exact ⟨s,w,hs,hw,hl,hr,res.resolve_right (fun bad => (Nat.not_lt.mpr room) bad.2)⟩

def Compiled (P : Plan) (depth : String → Nat) (ord : String → U64) (q : Group)
    (p : Profile) (key : Key) (S : U64) (stamp : Stamp)
    (ent : Entries) (e : Edge) (f : Flow) : Prop :=
  e ∈ edges p ∧ Emitted p key S stamp ent e f ∧ Resolved P depth ord q p stamp ent e f

theorem recheck_all (hG : GroupsOk GI groups P ord) (hP : PlanOk P depth)
    (h : Setup p key stamp S) (hw : Exact P depth ord q p ent)
    {es : List Edge} {fs : List Flow} (inside : es ⊆ edges p)
    (paired : List.Forall₂ (Emitted p key S stamp ent) es fs) :
    List.Forall₂ (Compiled P depth ord q p key S stamp ent) es fs := by
  induction paired with
  | nil => exact .nil
  | cons h1 _ ih =>
    have mem := inside List.mem_cons_self
    exact .cons ⟨mem,h1,recheck hG hP h mem hw h1⟩ (ih (fun _ a => inside (List.mem_cons_of_mem _ a)))

end BroadcastCompiler
