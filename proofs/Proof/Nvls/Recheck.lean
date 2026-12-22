import Proof.Nvls.Records
import Proof.Nvls.Account

/-!
The real two-run append and its checked refusal at any position in
the join table. Successful records are dense in the table and expose
the required activation predicate after all later appends.
-/

namespace NvlsCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints NvlsSpec CollectiveProof
open DependencySpec (Plan Group)
open TreeProof (JoinTable Scanned)
open RecursiveCompiler (Stored Activated stored_scans)

variable {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ord : String → U64} {depth : String → Nat} {q : Group}
    {p : Profile} {a : Rail} {stamp : Stamp} {ent : Entries} {e : Action}
    {key : Key} {S : U64} {f : Flow}
    {T : Type} {II : scenario.compile.identities.Ids T} {ids : T}
    {known : SKey → Prop} {limit : Nat} {idf : SKey → Nat} {total : Nat → Nat}

def CheckedRecord (II : scenario.compile.identities.Ids T) (ids : T)
    (idf : SKey → Nat) (total : Nat → Nat)
    (P : Plan) (depth : String → Nat) (ord : String → U64) (q : Group)
    (p : Profile) (a : Rail) (stamp : Stamp) (e : Action)
    (f : Flow) (w : Waits) (j : JoinTable) : Prop :=
  ∃ d out mid, Written II ids p a stamp e f w j out d ∧ Stored idf w j out d ∧
    Scanned d.local j.val.length mid ∧ Scanned d.inbound mid out.val.length ∧
    ∀ suffix, let keys := required P depth ord q p a stamp e
      Activated idf total keys.1 keys.2 (demand P depth q p e) (fvals out.val ++ suffix) d

def Resolved (P : Plan) (depth : String → Nat) (ord : String → U64) (q : Group)
    (p : Profile) (a : Rail) (stamp : Stamp) (ent : Entries) (e : Action) (f : Flow) : Prop :=
  ∀ {T : Type} {II : scenario.compile.identities.Ids T} {ids : T} {known : SKey → Prop}
    {idf : SKey → Nat} {limit : Nat} {total : Nat → Nat},
    IdsOk II ids known idf → Covers P depth ord q p a stamp known limit →
    (∀ x y, known x → known y → idf x = idf y → x = y) →
    Sizes P depth ord q p a stamp idf total →
    ∀ j : JoinTable, j.val.length + (limit + p.ranks) ≤ Usize.max →
      ∃ w, WaitsFor p a stamp ent e w ∧
        (CheckedRecord II ids idf total P depth ord q p a stamp e f w j ∨
          RecordRefused II ids idf e f w j ∧ U32.max < j.val.length + (limit + p.ranks))

theorem recheck (hG : GroupsOk GI groups P ord) (hP : PlanOk P depth)
    (h : Setup p a key stamp S) (he : e ∈ p.actions)
    (hw : Exact P depth ord q p ent) (hf : Emitted p a key S stamp ent e f) :
    Resolved P depth ord q p a stamp ent e f := by
  intro T II ids known idf limit total hi cover unique sizes j room
  obtain ⟨w,wait,success | refused⟩ := record_outcome h he hw hf hi cover j room
  · obtain ⟨d,out,written,stored⟩ := success
    have sum := accounted hG hP hw cover unique sizes h.toShape he
    obtain ⟨mid,left,right⟩ := stored_scans stored
    obtain ⟨l,i,n⟩ := required_keys hw he wait
    exact ⟨w,wait,.inl ⟨d,out,mid,written,stored,left,right,
      CollectiveStorage.activate l i n sum stored⟩⟩
  · exact ⟨w,wait,.inr refused⟩

theorem Resolved.fits (ok : Resolved P depth ord q p a stamp ent e f)
    (hi : IdsOk II ids known idf) (cover : Covers P depth ord q p a stamp known limit)
    (unique : ∀ x y, known x → known y → idf x = idf y → x = y)
    (sizes : Sizes P depth ord q p a stamp idf total)
    (j : JoinTable) (room : j.val.length + (limit + p.ranks) ≤ U32.max) :
    ∃ w, WaitsFor p a stamp ent e w ∧ CheckedRecord II ids idf total P depth ord q p a stamp e f w j := by
  obtain ⟨w,wait,res⟩ := ok hi cover unique sizes j (room.trans (by scalar_tac))
  exact ⟨w,wait,res.resolve_right (fun bad => (Nat.not_lt.mpr room) bad.2)⟩

def Compiled (P : Plan) (depth : String → Nat) (ord : String → U64) (q : Group)
    (p : Profile) (a : Rail) (key : Key) (S : U64) (stamp : Stamp)
    (ent : Entries) (e : Action) (f : Flow) : Prop :=
  e ∈ p.actions ∧ Emitted p a key S stamp ent e f ∧ Resolved P depth ord q p a stamp ent e f

theorem recheck_all (hG : GroupsOk GI groups P ord) (hP : PlanOk P depth)
    (h : Setup p a key stamp S) (hw : Exact P depth ord q p ent)
    {es : List Action} {fs : List Flow} (inside : es ⊆ p.actions)
    (paired : List.Forall₂ (Emitted p a key S stamp ent) es fs) :
    List.Forall₂ (Compiled P depth ord q p a key S stamp ent) es fs := by
  induction paired with
  | nil => exact .nil
  | cons h1 _ ih =>
    have mem := inside List.mem_cons_self
    exact .cons ⟨mem,h1,recheck hG hP h mem hw h1⟩ (ih (fun _ x => inside (List.mem_cons_of_mem _ x)))

end NvlsCompiler
