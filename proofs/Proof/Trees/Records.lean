import Proof.Trees.Rooted
import Proof.Collective.Joins

/-! Canonical stage identities and the two ordered predecessor runs in the image. -/

namespace TreeProof
open Aeneas Aeneas.Std Result Protocols RustEndpoints TreeSpec CollectiveProof
open DependencySpec (treePosition)

variable {p : Profile} {key : Key} {S : U64} {stamp : Stamp} {ent : Entries} {e : Edge}

/-- Neither the cyclic step nor any field conversion loses a bit of the identity. -/
theorem stageKey_injective (hv : p.Valid) (hf : p.fits = true) (he : e ∈ edges p)
    {g : Edge} (hg : g ∈ edges p) (same : stageKey stamp p e = stageKey stamp p g) : e = g := by
  obtain ⟨_,_,_,_,_,_,hr,hc⟩ := bounds hf
  have narrow : ∀ a b : Nat, a < 2^32 → b < 2^32 → u32 a = u32 b → a = b := by
    intro a b ha hb h
    rw [← u32_val a ha, ← u32_val b hb, h]
  have ek := (mem_edges.mp he).1
  have gk := (mem_edges.mp hg).1
  have er := (endpoints hv he).1
  have gr := (endpoints hv hg).1
  have es := (step_bounds hv he).2.1
  have gs := (step_bounds hv hg).2.1
  simp only [stageKey, treePosition, scenario.compile.StageKey.Collective.injEq,
    scenario.compile.rendezvous.StagePlace.Message.injEq,
    scenario.compile.CollectiveStagePosition.mk.injEq, true_and] at same
  obtain ⟨ph, ch, r, s⟩ := same
  refine position_injective hv he hg ?_ (narrow _ _ (by omega) (by omega) ch)
    (narrow _ _ (by omega) (by omega) r) (narrow _ _ (by omega) (by omega) s)
  cases a : e.down <;> cases b : g.down <;> simp [a,b,phaseOf] at ph ⊢

def CompactEntry (w : Waits) : Prop :=
  (keysOf w.1 = [] → w.1 = .None) ∧ (keysOf w.2.1 = [] → w.2.1 = .None)

def BoundEntry (known : SKey → Prop) (limit : Nat) (w : Waits) : Prop :=
  CompactEntry w ∧ (keysOf w.1).length + (keysOf w.2.1).length ≤ limit ∧
    ∀ k ∈ keysOf w.1 ++ keysOf w.2.1, known k

private theorem keys (pk : PKeys) : predKeys pk = keysOf pk := by cases pk <;> rfl

private theorem nonempty {pk : PKeys} (h : keysOf pk = [] → pk = .None)
    {ks : alloc.vec.Vec SKey} (he : pk = .Many ks) : ks.val ≠ [] := by
  subst pk
  intro eq
  cases h eq

/-- Resolve the populated part of the three-slot gate. Every extra key is a
strict predecessor of this edge and belongs to the very same expansion. -/
theorem bound_waits {known : SKey → Prop} {limit : Nat} (hv : p.Valid)
    (he : e ∈ edges p) (internal : ∀ g ∈ edges p, known (stageKey stamp p g))
    (initial : ∀ r < p.ranks, ∀ w, ent r = .Ok w → BoundEntry known limit w)
    {w : Waits} (hw : WaitsFor stamp p ent () e (.Ok w)) :
    BoundEntry known (limit + 3) w := by
  let start := if e.entry p then ent (e.source p) else .Ok (.None, .None, 0#u64)
  have pre : ∀ w, start = .Ok w → BoundEntry known limit w := by
    unfold start
    split
    · exact initial _ (endpoints hv he).1
    · intro w eq; cases eq; simp [BoundEntry, CompactEntry, keysOf]
  unfold WaitsFor at hw
  generalize h0 : (if e.entry p then ent (e.source p) else .Ok (.None, .None, 0#u64)) = v at hw
  cases v with
  | Err err => cases hw
  | Ok old =>
    obtain ⟨a, b, t⟩ := old
    obtain ⟨⟨ha,hb⟩,len,known0⟩ := pre _ h0
    simp only [Joined] at hw
    cases hj : e.join p t.val with
    | none => rw [hj] at hw; cases hw
    | some n =>
      rw [hj] at hw
      obtain ⟨ins, total, eq, es, _, unchanged⟩ := hw
      cases eq
      refine ⟨⟨ha, ?_⟩, ?_, ?_⟩
      · intro empty
        have none : keysOf b ++ (e.waits p).map (stageKey stamp p) = [] := es.symm.trans empty
        exact (unchanged none).trans (hb (List.append_eq_nil_iff.mp none).1)
      · have le : (e.waits p).length ≤ 3 := by
          unfold Edge.waits
          split
          · simpa using children_length_le hv e.channel (e.source p)
          · simp
        simp only [es, List.length_append, List.length_map] at len ⊢
        omega
      · simp only [es, ← List.append_assoc]
        intro k hk
        rcases List.mem_append.mp hk with left | right
        · exact known0 k left
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp right
          exact internal g (waits_decrease hv he hg).1

abbrev JoinTable := alloc.vec.Vec days_executor.event.FlowId

variable {T : Type} {II : scenario.compile.identities.Ids T} {ids : T}
    {known : SKey → Prop} {idf : SKey → Nat}

/-- A successful run through both checked index conversions. A join uses
at most the number of keys it resolves, even if a gate names a key twice. -/
theorem record_fits (hi : IdsOk II ids known idf) (s : scenario.compile.CollectiveStageInput)
    (hk : ∀ k ∈ predKeys s.local ++ predKeys s.inbound, known k)
    (hm : ∀ ks, s.local = .Many ks ∨ s.inbound = .Many ks → ks.val ≠ []) (j : JoinTable)
    (room : j.val.length + (predKeys s.local).length + (predKeys s.inbound).length ≤ U32.max) :
    ∃ ident deps out, scenario.compile.identities.record II ids s none j = ok (.Ok (ident,deps),out) := by
  have size : U32.max ≤ Usize.max := by scalar_tac
  obtain ⟨r1, j1, h1, v1, fits⟩ := resolve_spec II ids hi s.local
    (fun k h => hk k (List.mem_append_left _ h)) (fun ks e => hm ks (Or.inl e)) j (by omega)
  obtain ⟨p1, rfl⟩ := fits (by omega) (by omega)
  have len := stored_length (v1 p1 rfl)
  simp only [fvals, List.length_map] at len
  obtain ⟨r2, j2, h2, _, fits'⟩ := resolve_spec II ids hi s.inbound
    (fun k h => hk k (List.mem_append_right _ h)) (fun ks e => hm ks (Or.inr e)) j1 (by omega)
  obtain ⟨p2, rfl⟩ := fits' (by omega) (by omega)
  unfold scenario.compile.identities.record
  simp only [h1, bind_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, h2]
  exact ⟨_,_,_,rfl⟩

/-- The stage fields as seen by all executors. The transport-specific progress
belongs to the common generator, the two join counters start at zero. -/
def Stored (idf : SKey → Nat) (p : Profile) (stamp : Stamp) (e : Edge) (w : Waits)
    (j out : JoinTable) (ident : days_executor.image.CollectiveStageIdentity)
    (deps : days_executor.image.StageDependencies) : Prop :=
  ident.collective_id = stamp.collective_id ∧ ident.algorithm = .TreeAllReduce ∧
  ident.channel.val = e.channel ∧ ident.group_size.val = p.ranks ∧
  ident.declared_total_bytes.val = p.total ∧ ident.rank.val = e.source p ∧
  ident.phase = phaseOf (treePosition p e).phase ∧ ident.step.val = e.step p ∧
  ident.chunk_policy = .EqualRemainderLast ∧ ident.channel_policy = .Tree ∧
  ident.chunk_offset_bytes.val = (e.stripe p).1 ∧ ident.chunk_bytes.val = (e.stripe p).2 ∧
  deps.inbound_predecessor_bytes = w.2.2 ∧ deps.inbound_bytes_received.val = 0 ∧
  deps.local_completed.val = 0 ∧
  ∃ mid, FlowSpec.Stored ((keysOf w.1).map idf) (fvals j.val) (predOf deps.local) mid ∧
    FlowSpec.Stored ((keysOf w.2.1).map idf) mid (predOf deps.inbound) (fvals out.val)

/-- All fields, including the resolved local and inbound identities, for any
emitted edge. Storage may already contain joins from unrelated groups. -/
def Recorded (II : scenario.compile.identities.Ids T) (ids : T) (idf : SKey → Nat)
    (p : Profile) (stamp : Stamp) (ent : Entries) (e : Edge) (f : Flow) (j : JoinTable) : Prop :=
  ∃ s w ident deps out, f.collective = some s ∧ WaitsFor stamp p ent () e (.Ok w) ∧
    scenario.compile.identities.record II ids s none j = ok (.Ok (ident,deps),out) ∧
    Stored idf p stamp e w j out ident deps

set_option maxHeartbeats 800000 in
theorem record_refines {c : U32} {bs : alloc.vec.Vec Branch} {f : Flow} {limit : Nat}
    (h : Setup p key c bs stamp S) (he : e ∈ edges p) (hf : Emitted p key S stamp ent e f)
    (hi : IdsOk II ids known idf)
    (internal : ∀ g ∈ edges p, known (stageKey stamp p g))
    (initial : ∀ r < p.ranks, ∀ w, ent r = .Ok w → BoundEntry known limit w)
    (j : JoinTable) (room : j.val.length + limit + 3 ≤ U32.max) :
    Recorded II ids idf p stamp ent e f j := by
  obtain ⟨w, hw, hm⟩ := hf
  obtain ⟨⟨a,b⟩,len,known0⟩ := bound_waits h.valid he internal initial hw
  have tagged : ∃ s, f.collective = some s ∧ s.collective_id = stamp.collective_id ∧
      s.algorithm = .TreeAllReduce ∧ PosIs s.position (treePosition p e) ∧
      s.group_size.val = p.ranks ∧ s.declared_total_bytes.val = p.total ∧
      s.chunk_policy = .EqualRemainderLast ∧ s.channel_policy = .Tree ∧
      s.chunk_offset_bytes.val = (e.stripe p).1 ∧ s.chunk_bytes.val = (e.stripe p).2 ∧
      s.local = w.1 ∧ s.inbound = w.2.1 ∧ s.inbound_predecessor_bytes = w.2.2 := by
    obtain ⟨pos,off,n,hp,ho,hn,rfl⟩ := hm .entry
    refine ⟨_, rfl, rfl, h.algorithm, hp, h.size, h.total, h.chunk, ?_, ho, hn, rfl, rfl, rfl⟩
    simp only [specOf, CollectiveSpec.Collective.pattern, h.algorithm, algOf, policyOf]
  obtain ⟨s, hs, id, alg, ⟨ph,ch,r,st⟩, n, t, cp, pol, off, bts, loc, ins, total⟩ := tagged
  have hk : ∀ k ∈ predKeys s.local ++ predKeys s.inbound, known k := by
    rw [loc, ins, keys, keys]; exact known0
  have mn : ∀ ks, s.local = .Many ks ∨ s.inbound = .Many ks → ks.val ≠ [] := by
    rw [loc, ins]
    intro ks hh
    exact hh.elim (nonempty a) (nonempty b)
  have space : j.val.length + (predKeys s.local).length + (predKeys s.inbound).length ≤ U32.max := by
    rw [loc, ins, keys, keys]; omega
  obtain ⟨ident, deps, out, recd⟩ := record_fits hi s hk mn j space
  obtain ⟨res, j', run, post⟩ := record_spec II ids hi s none hk mn j (by scalar_tac)
  rw [recd] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  refine ⟨s, w, ident, deps, out, hs, hw, recd, ?_⟩
  obtain ⟨-,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16⟩ := post ident deps rfl
  rw [loc, ins, keys, keys] at h16
  unfold Stored
  rw [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13]
  exact ⟨id,alg,ch,n,t,r,ph,st,cp,pol,off,bts,total,h14,h15,h16⟩

end TreeProof
