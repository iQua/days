import Proof.Endpoints.RankRewrite

namespace RankProof

open Aeneas.Std Result alloc.vec
open RustEndpoints.scenario.compile RustEndpoints.scenario.compile.roce_keys
open KeyProof (roceWords explicitKey setKey traffic)

def putExplicit (d : ExplicitFlowKey) (k : TrafficKind) : ExplicitFlowKey :=
  { d with traffic := { d.traffic with kind := k } }

def putSet (d : FlowSetKey) (k : TrafficKind) : FlowSetKey :=
  { d with traffic := { d.traffic with kind := k } }

def putCollective (d : CollectiveKey) (k : TrafficKind) : CollectiveKey :=
  { d with traffic := { d.traffic with kind := k } }

/-- The compiler's three declaration streams share one dense rank table.
Resolving the rewritten declarations gives the original keys, position by position. -/
theorem canonical_refines {T : Type} {ops : TableOps T} {state : T}
    (lib : Library ops state) (recorded : Vec RoceTrafficKey)
    (explicit : Slice ExplicitFlowKey) (sets : Slice FlowSetKey) (collectives : Slice CollectiveKey)
    (validE : ∀ e ∈ explicit.val, (explicitKey recorded.val e).isSome)
    (validS : ∀ s ∈ sets.val, (setKey recorded.val s).isSome)
    (validC : ∀ c ∈ collectives.val, (traffic recorded.val c.traffic).isSome) :
    ∃ sorted es ss cs, canonical ops state recorded explicit sets collectives =
        ok (sorted, es, ss, cs) ∧
      KeyProof.Canonical sorted.val ∧
      es.val.map (explicitKey sorted.val) = explicit.val.map (explicitKey recorded.val) ∧
      ss.val.map (setKey sorted.val) = sets.val.map (setKey recorded.val) ∧
      cs.val.map (fun c => traffic sorted.val c.traffic) =
        collectives.val.map (fun c => traffic recorded.val c.traffic) ∧
      ∃ ranks, RankSpec.Ranking roceWords recorded.val sorted.val ranks ∧
        RankSpec.Rewritten (getSlot ExplicitFlowKey.traffic)
          (fields ExplicitFlowKey.traffic putExplicit) ranks explicit.val es.val ∧
        RankSpec.Rewritten (getSlot FlowSetKey.traffic)
          (fields FlowSetKey.traffic putSet) ranks sets.val ss.val ∧
        RankSpec.Rewritten (getSlot CollectiveKey.traffic)
          (fields CollectiveKey.traffic putCollective) ranks collectives.val cs.val := by
  simp only [explicitKey, Option.isSome_map] at validE
  simp only [setKey, Option.isSome_map] at validS
  simp only [canonical, Vec.is_empty, bind_ok, decide_eq_true_eq]
  by_cases empty : recorded.length = 0
  · rw [ite_eq_left empty]
    have nil : recorded.val = [] := List.length_eq_zero_iff.mp empty
    rw [nil] at validE validS validC
    refine ⟨recorded, explicit, sets, collectives, rfl, ?_, rfl, rfl, rfl, [], ?_,
      no_slots _ _ _ (valid_slots _ _ validE),
      no_slots _ _ _ (valid_slots _ _ validS),
      no_slots _ _ _ (valid_slots _ _ validC)⟩
    · simp [KeyProof.Canonical, nil]
    · rw [nil]
      exact ⟨⟨List.Pairwise.nil, fun _ => Iff.rfl⟩, rfl, by simp⟩
  · rw [ite_eq_right empty]
    obtain ⟨sorted, rank, table, ranking⟩ := ranks_refines lib recorded.deref
    rw [deref_val] at ranking
    obtain ⟨es, runE, mapE, rewrittenE⟩ := rewrite_loop ExplicitFlowKey.traffic putExplicit
      (by intros; rfl) (by intros; rfl) canonical_loop0 canonical_loop0.eq_def
      ranking explicit validE
    obtain ⟨ss, runS, mapS, rewrittenS⟩ := rewrite_loop FlowSetKey.traffic putSet
      (by intros; rfl) (by intros; rfl) canonical_loop1 canonical_loop1.eq_def
      ranking sets validS
    obtain ⟨cs, runC, mapC, rewrittenC⟩ := rewrite_loop CollectiveKey.traffic putCollective
      (by intros; rfl) (by intros; rfl) canonical_loop2 canonical_loop2.eq_def
      ranking collectives validC
    refine ⟨sorted, es, ss, cs, ?_, ranking.ordered, ?_, ?_, ?_,
      _, ranking, rewrittenE, rewrittenS, rewrittenC⟩
    · simp only [table, bind_ok, uncurry, runE, runS, runC]
    · rw [mapE, List.map_map]
      apply List.map_congr_left
      intro e mem
      simp only [Function.comp_apply, explicitKey, rewrite, putExplicit,
        traffic_update ranking _ (validE e mem)]
    · rw [mapS, List.map_map]
      apply List.map_congr_left
      intro s mem
      simp only [Function.comp_apply, setKey, rewrite, putSet,
        traffic_update ranking _ (validS s mem)]
    · rw [mapC, List.map_map]
      apply List.map_congr_left
      intro c mem
      exact traffic_update ranking _ (validC c mem)

end RankProof
