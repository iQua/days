import Proof.Trees.Groups
import Proof.Trees.Conformance
import Proof.Trees.Observe

/-! Apply the shipped functions to both declarations in the real-run fixture.
The entry and identity tables are instantiated separately, so this also checks
that their key spaces agree. -/

namespace TreeWitness

open Aeneas Aeneas.Std Result Protocols RustEndpoints TreeSpec CollectiveProof TreeProof
open TreeGroups
open DependencySpec (Group Follows EntryWaits)
open CollectiveWitness (w64 w32 vec usize_ge)
open DependencyWitness (afterOf)

variable {p : Profile} {q : Group} {key : Key} {c : U32} {bs : alloc.vec.Vec Branch}
  {C : CollectiveSpec.Collective} {S : U64}
  {II : scenario.compile.identities.Ids Unit} {known : SKey → Prop} {idf : SKey → Nat}

def Placed (p : Profile) (key : Key) (bs : alloc.vec.Vec Branch) : Prop :=
  ∃ heads pair, RustTrees.trees.heads singletonNodes key.sources.slice () = ok (some heads, ()) ∧
    heads.val.map (·.val) = p.heads ∧
    RustTrees.trees.pair (UScalar.cast .U32 key.flow_count) heads.slice = ok (some pair) ∧
    bs.val = pair.val.map asBranch

private theorem place (h : Shape p key c bs) (nd : (key.sources.val.map (·.val)).Nodup)
    (hp : profile (key.sources.val.map (·.val)) p.channels p.total = some p)
    (len : bs.val.length = 2 * p.ranks) : Placed p key bs := by
  have hr : (UScalar.cast .U32 key.flow_count).val = p.ranks := by
    have := (bounds h.fits).2.2.2.2.2.2.1
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [h.ranks]; scalar_tac), h.ranks]
  obtain ⟨heads,_,pair,hh,hv,hrun,hb⟩ :=
    singleton_pair_refines (hosts := key.sources.slice) nd hp hr
  exact ⟨heads, pair, hh, hv, hrun, pair_unique h len hb⟩

theorem odd_placed : Placed odd oddKey oddBranches := place odd_shape (by decide +kernel) rfl rfl
theorem even_placed : Placed even evenKey evenBranches := place even_shape (by decide +kernel) rfl rfl

def KnownAt (known : SKey → Prop) (q : Group) : Prop :=
  ∀ h ∈ q.hosts, ∀ k ∈ (entryModel P depth q h).1.map (toR ordOf) ++
    ((entryModel P depth q h).2.map Prod.fst).map (toR ordOf), known k

def Built (II : scenario.compile.identities.Ids Unit) (idf : SKey → Nat)
    (q : Group) (p : Profile) (key : Key) (S : U64) (o : U64) (before after : Flows) : Prop :=
  ∃ count ent more, scenario.compile.stages.collective_stage_count key layout = ok count ∧
    count.val = (edges p).length ∧ ExactEntries P depth ordOf q p ent ∧
    scenario.compile.identities.collective table P before key (o,0#u64,o) = ok (.Ok after) ∧
    after.val = before.val ++ more ∧
    List.Forall₂ (fun e f => Emitted p key S (stampOf key o 0#u64 o) ent e f ∧
      ∀ j : JoinTable, j.val.length ≤ 500 →
        Recorded II () idf p (stampOf key o 0#u64 o) ent e f j) (edges p) more

private theorem attach {ent : Entries} {stamp : Stamp}
    (hi : IdsOk II () known idf) (cover : Covers P depth ordOf q p stamp known 7)
    {es : List Edge} {fs : List Flow}
    (run : List.Forall₂ (fun e f => Emitted p key S stamp ent e f ∧
      Resolved P depth ordOf q p stamp ent e f) es fs) :
    List.Forall₂ (fun e f => Emitted p key S stamp ent e f ∧
      ∀ j : JoinTable, j.val.length ≤ 500 → Recorded II () idf p stamp ent e f j) es fs := by
  induction run with
  | nil => exact .nil
  | cons head _ ih =>
    exact .cons ⟨head.1, fun j hj => (head.2 hi cover j).1 (by scalar_tac)⟩ ih

/-- Both the final receiver waits and the compute waits are resolved through the
same table. The witness has at most ten keys per stage, hence 500 slots suffice. -/
theorem build (hq : q ∈ [named,anon]) (follow : Follows P q) (hnd : q.hosts.Nodup)
    (kind : q.kind = .collective (specOf key S.val (p.channels :: p.heads)))
    (hco : CollOk q C key layout S) (h : Shape p key c bs)
    (ht : S.val = p.total) (hc : key.chunk = .EqualRemainderLast)
    (small : ∀ e ∈ edges p, gateDemand P depth q p e < 2^64) (room : Room q C)
    (o : U64) (lookup : table.collective P o = ok (key, layout))
    (hi : IdsOk II () known idf) (hknown : KnownAt known q)
    (internal : ∀ e ∈ edges p, known (stageKey (stampOf key o 0#u64 o) p e))
    (before : Flows) (cap : before.val.length + (edges p).length ≤ Usize.max) :
    ∃ after, Built II idf q p key S o before after ∧
      after.val.length = before.val.length + (edges p).length := by
  have nr : C.n = p.ranks := by rw [hco.spec]; exact h.ranks
  have hl := hco.admitted.sources.trans h.ranks
  have sq := hco.admitted.square
  rw [h.ranks] at sq
  unfold Room at room
  rw [nr] at room
  obtain ⟨cnt,_,ent,count,n,_,_,_,hw,run⟩ :=
    conformance groups_ok plan_ok follow hnd kind h hco.admitted.bytes ht hc hl sq
      hco.hosts hco.after rfl rfl o 0#u64 o lookup room before cap
  rcases run with ⟨_,pre,e,post,eq,_,over⟩ | ⟨_,after,more,ok,append,len,outputs⟩
  · exact False.elim ((Nat.not_le.mpr (small e (by rw [eq]; simp))) over)
  have cover : Covers P depth ordOf q p (stampOf key o 0#u64 o) known 7 := by
    refine ⟨internal,?_⟩
    intro r hr
    have hr' : r < q.hosts.length := by rw [collOk_len hco,nr]; exact hr
    have mem : q.hosts[r]! ∈ q.hosts := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hr', Option.getD_some]
      exact List.getElem_mem hr'
    obtain ⟨a,b,_⟩ := entry_bounds q hq _ mem
    exact ⟨by omega, hknown _ mem⟩
  exact ⟨after, ⟨cnt,ent,more,count,n,hw,ok,append,attach hi cover outputs⟩,by rwa [n] at len⟩

end TreeWitness
