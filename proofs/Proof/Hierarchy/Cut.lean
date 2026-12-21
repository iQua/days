import Proof.Hierarchy.Recheck
import Proof.Recursive.Bounds
import Batteries.Tactic.OpenPrivate

namespace HierarchyCompiler

open Aeneas Aeneas.Std Result Protocols StageRelease HierarchySpec CollectiveProof
open DependencySpec (Group Plan)
open RecursiveCompiler (Dependencies Reads)
open TreeProof (progress toRun)
open private StageBounds.singleton from Proof.Recursive.Bounds

variable {t : List Nat} {finished : Nat → Bool} {frontier total : Nat → Nat}

/-- Even at a dimension change, the counted progress in a checkpoint
must describe exactly the two previous transfers, including their byte
length on the *previous* ring. Each predecessor fits inline. -/
theorem internal_cut {P : Plan} {depth : String → Nat} {ord : String → U64} {q : Group}
    {p : Profile} {stamp : Stamp} {stride : Nat} {a b e : Edge} {idf : SKey → Nat}
    {record : Dependencies} {done : U32} {bytes : U64}
    (internal : e.waits p = some (a,b))
    (read : Reads idf (required P depth ord q p stride stamp e).1
      (required P depth ord q p stride stamp e).2 (demand P depth q p e) t record)
    (cut : Counted t (progress record done bytes) finished frontier total) :
    ∃ x y : U64, toRun record.local = .One x ∧ x.val = idf (stageKey p stride stamp a) ∧
      toRun record.inbound = .One y ∧ y.val = idf (stageKey p stride stamp b) ∧
      done.val = (finished x.val).toNat ∧ bytes.val = frontier y.val ∧
      total y.val = (b.chunk p).2 ∧
      (progress record done bytes).prerequisites_complete =
        ok (finished x.val && decide (frontier y.val = (b.chunk p).2)) := by
  simp only [Reads, required, demand, internal, List.map_cons, List.map_nil] at read
  obtain ⟨x,hx,ex⟩ := StageBounds.singleton cut.localRun read.1
  obtain ⟨y,hy,ey⟩ := StageBounds.singleton cut.inboundRun read.2.1
  have size := cut.required
  have lo := cut.completed
  have inc := cut.received
  have gate := cut.release_refines
  simp only [progress] at hx hy lo inc size gate
  simp only [hx,hy,members,pred,FlowSpec.Pred.members,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Nat.add_zero,List.all_cons,List.all_nil,Bool.and_true] at lo inc size gate
  have chunk := size.symm.trans read.2.2
  refine ⟨x,y,hx,ex,hy,ey,?_,inc,chunk,?_⟩
  · rw [lo]; cases v : finished x.val <;> simp [v]
  · simp only [progress,hx,hy,gate,chunk]

end HierarchyCompiler
