import Proof.Collective.Sources
import Proof.Trees.Bridge

/-! The ordinary declaration path supplies the source slice to the tree builder.
Both omitted and explicit host lists go through the actual endpoint and participant checks. -/

namespace TreeProof
open Aeneas Aeneas.Std Result Protocols RustEndpoints TreeSpec CollectiveProof

variable {T : Type} {TI : scenario.compile.admission.Tools T} {t : T} {H : List Nat}

abbrev Legal := CollectiveProof.Sources.Legal

theorem endpoints_iff (n : U64) (c : U32) (S : U64)
    (src snk : Option (Slice U64))
    (hf : RustTrees.trees.fits n c S = ok true) :
    scenario.compile.admission.endpoints .TreeAllReduce n src snk false = ok (.Ok ()) ↔
      listOf snk = none ∧ ∀ xs, listOf src = some xs → xs.length = n.val := by
  rw [fits_refines _ _ _ []] at hf
  obtain ⟨a,_,_,_,_,_,b,_⟩ := bounds (Result.ok_injective hf)
  simp only at a b
  exact Sources.endpoints_iff rfl n (by omega) (by omega) src snk

/-- This checks the byte-termination constructor used before labels, ordinals
and the tree shape are attached. -/
theorem key_iff (n : U64) (xs ys : alloc.vec.Vec U64) (pr : U8)
    (t : scenario.compile.TrafficKey) (k : Key) :
    scenario.compile.admission.key (.TreeAllReduce,n) (xs,ys) pr t = ok (.Ok k) ↔
    ∃ S, t.termination = .Bytes S ∧
      k = ⟨0#u32,.TreeAllReduce,n,xs,ys,pr,t,none,none,none,.EqualRemainderLast⟩ := by
  exact Sources.key_iff rfl n xs ys pr t k

theorem participants_iff (sound : ToolsOk TI t H) (complete : ToolsAnswer TI t H)
    (k : Key) (c : U32) (S : U64) (hf : RustTrees.trees.fits k.flow_count c S = ok true)
    (src snk : Option (Slice U64))
    (sources : ulist k.sources.val = (listOf src).getD [])
    (sinks : ulist k.sinks.val = (listOf snk).getD []) :
    (scenario.compile.admission.endpoints .TreeAllReduce k.flow_count src snk false = ok (.Ok ()) ∧
      ∃ x, scenario.compile.admission.participants TI k t = ok (.Ok (), x) ∧
        ulist x.sources.val = (listOf src).getD H) ↔
      Legal H k.flow_count.val (listOf src) (listOf snk) := by
  rw [fits_refines _ _ _ []] at hf
  obtain ⟨a,_,_,_,_,_,b,_⟩ := bounds (Result.ok_injective hf)
  simp only at a b
  exact Sources.participants_iff sound complete k rfl (by omega) (by omega) src snk sources sinks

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
