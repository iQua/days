import Proof.Collective.AdmissionComplete
import Proof.Trees.Bridge

/-! The ordinary declaration path supplies the source slice to the tree builder.
Both omitted and explicit host lists go through the actual endpoint and participant checks. -/

namespace TreeProof
open Aeneas Aeneas.Std Result Protocols RustEndpoints TreeSpec CollectiveProof

variable {T : Type} {TI : scenario.compile.admission.Tools T} {t : T} {H : List Nat}

/-- With a nonempty domain the only legal list is an ordered set of exactly n
configured hosts. Omitting it selects the configured order. -/
def Legal (H : List Nat) (n : Nat) (src snk : Option (List Nat)) : Prop :=
  snk = none ∧ (src.getD H).length = n ∧ (src.getD H).Nodup ∧ src.getD H ⊆ H

theorem endpoints_iff (n : U64) (c : U32) (S : U64)
    (src snk : Option (Slice U64))
    (hf : RustTrees.trees.fits n c S = ok true) :
    scenario.compile.admission.endpoints .TreeAllReduce n src snk false = ok (.Ok ()) ↔
      listOf snk = none ∧ ∀ xs, listOf src = some xs → xs.length = n.val := by
  rw [fits_refines _ _ _ []] at hf
  obtain ⟨a,_,_,_,_,_,b,_⟩ := bounds (Result.ok_injective hf)
  simp only at a b
  constructor
  · intro h
    have x := (endpoints_inv _ _ _ _ _ (by omega) h).other rfl
    exact ⟨x.1,x.2.2⟩
  · rintro ⟨hs,hl⟩
    apply endpoints_ok _ _ _ _ _ (by omega)
    refine ⟨⟨by omega, by simp [algOf], by simp [algOf]⟩, ⟨?_, by simp [hs]⟩,
      fun _ => ⟨hs, by simp [algOf], hl⟩, ?_, ?_⟩
    · intro h
      have := hl [] h
      simp at this; omega
    all_goals intro h; cases h

/-- This checks the byte-termination constructor used before labels, ordinals
and the tree shape are attached. -/
theorem key_iff (n : U64) (xs ys : alloc.vec.Vec U64) (pr : U8)
    (t : scenario.compile.TrafficKey) (k : Key) :
    scenario.compile.admission.key (.TreeAllReduce,n) (xs,ys) pr t = ok (.Ok k) ↔
    ∃ S, t.termination = .Bytes S ∧
      k = ⟨0#u32,.TreeAllReduce,n,xs,ys,pr,t,none,none,none,.EqualRemainderLast⟩ := by
  constructor
  · intro h
    obtain ⟨s,hs,_,eq⟩ := key_inv _ _ _ _ _ _ _ h
    exact ⟨s,hs,eq⟩
  · rintro ⟨s,hs,rfl⟩
    exact key_ok _ _ _ _ _ _ s hs (by simp [algOf])

theorem participants_iff (sound : ToolsOk TI t H) (complete : ToolsAnswer TI t H)
    (k : Key) (c : U32) (S : U64) (hf : RustTrees.trees.fits k.flow_count c S = ok true)
    (src snk : Option (Slice U64))
    (sources : ulist k.sources.val = (listOf src).getD [])
    (sinks : ulist k.sinks.val = (listOf snk).getD []) :
    (scenario.compile.admission.endpoints .TreeAllReduce k.flow_count src snk false = ok (.Ok ()) ∧
      ∃ x, scenario.compile.admission.participants TI k t = ok (.Ok (), x) ∧
        ulist x.sources.val = (listOf src).getD H) ↔
      Legal H k.flow_count.val (listOf src) (listOf snk) := by
  rw [endpoints_iff _ c S _ _ hf]
  rw [fits_refines _ _ _ []] at hf
  have two := (bounds (Result.ok_injective hf)).1
  simp only at two
  generalize listOf src = xs at *
  generalize listOf snk = ys at *
  cases xs with
  | none =>
    have h0 : k.sources.val = [] := (ulist_eq_nil _).mp sources
    simp only [Legal, Option.getD_none]
    constructor
    · rintro ⟨⟨hn,_⟩,x,run,_⟩
      exact ⟨hn, ((participants_inv TI t H sound k x (by omega) run).1 h0).1,
        sound.nodup, List.Subset.refl _⟩
    · rintro ⟨rfl, nh, _⟩
      obtain ⟨x,run⟩ := participants_ok TI t H complete k (fun _ =>
        ⟨nh, List.ne_nil_of_length_pos (by omega)⟩) (fun h => False.elim (h h0))
      obtain ⟨_,v,w,eq,hosts,_⟩ := (participants_inv TI t H sound k x (by omega) run).1 h0
      exact ⟨⟨rfl,by simp⟩,x,run,by rw [eq]; exact hosts⟩
  | some xs =>
    simp only [Option.getD_some] at sources
    have ne (n : xs.length = k.flow_count.val) : k.sources.val ≠ [] := by
      intro h; rw [h] at sources
      have : xs = [] := sources.symm
      simp [this] at n; omega
    simp only [Legal, Option.getD_some]
    constructor
    · rintro ⟨⟨hn,hl⟩,x,run,_⟩
      have len := hl xs rfl
      obtain ⟨_,sub,_,nd⟩ := (participants_inv TI t H sound k x (by omega) run).2 (ne len)
      rw [sources] at sub nd
      exact ⟨hn, len, nd, fun _ h => sub _ h⟩
    · rintro ⟨rfl,hlen,nd,sub⟩
      have empty := (ulist_eq_nil _).mp sinks
      obtain ⟨x,run⟩ := participants_ok TI t H complete k (fun h => False.elim (ne hlen h)) (by
        intro _
        refine ⟨fun h mem => sub ?_, by simp [empty], by rw [sources]; exact nd⟩
        rw [← sources]
        exact List.mem_map_of_mem mem)
      have eq := ((participants_inv TI t H sound k x (by omega) run).2 (ne hlen)).1
      exact ⟨⟨rfl,by simpa⟩,x,run,by rw [eq]; exact sources⟩

/-- Rank and source-size premises of the common entry theorem. The square
bound is needed only by the common interface for all-to-all. -/
theorem admitted_of_shape {p : Profile} {key : Key} {c : U32} {bs : alloc.vec.Vec Branch}
    (h : Shape p key c bs) {S : U64} (hs : key.traffic.termination = .Bytes S)
    (hl : key.sources.length = p.ranks) (sq : p.ranks * p.ranks ≤ Usize.max) :
    Admitted key S := by
  have small := (bounds h.fits).2.2.2.2.2.2.1
  refine ⟨hs, by rw [h.ranks]; omega, hl.trans h.ranks.symm, ?_, ?_, ?_, ?_, ?_,
    by rw [h.ranks]; exact sq⟩
  all_goals simp [channelsOf, h.shape, h.algorithm, algOf, CollectiveSpec.Algorithm.standard]

end TreeProof
