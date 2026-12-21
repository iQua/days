import Proof.Recursive.Declaration

/-! Relate the shape installed on the admitted key to the two successful
calls used by the declaration and placement wrappers. The field assignment
does not assume a correct rank permutation, depth or profile. -/

namespace RecursiveCompiler

open Aeneas Aeneas.Std Result RustEndpoints RecursiveSpec CollectiveProof
open RecursiveProof (Slots algorithm depth_refines slots_refines)

variable {p : Profile} {key : Key} {k : U32} {v : Slots} {S : U64}

theorem Shape.of_calls (op : key.algorithm = algorithm p.op) (ranks : key.flow_count.val = p.ranks)
    (total : S.val = p.total) (layout : key.shape = some (.Recursive k v))
    (depth : RustRecursive.recursive.depth key.flow_count S (p.op == .allReduce) = ok (some k))
    (slots : RustRecursive.recursive.slots (UScalar.cast .U32 key.flow_count) = ok v) :
    Shape p key k v := by
  obtain ⟨out,call,spec⟩ := depth_refines p.op key.flow_count S
  rw [depth,Result.ok.injEq] at call
  rw [← call,Option.map_some,ranks,total,show Profile.mk p.op p.ranks p.total = p from rfl] at spec
  split at spec
  · rename_i fits
    obtain ⟨xs,fill,correct⟩ := slots_refines fits _ (narrow fits ranks)
    rw [slots,Result.ok.injEq] at fill
    exact ⟨fits,op,ranks,Option.some.inj spec,layout,fill.symm ▸ correct⟩
  · contradiction

theorem shape_iff_calls (op : key.algorithm = algorithm p.op) (ranks : key.flow_count.val = p.ranks)
    (total : S.val = p.total) (layout : key.shape = some (.Recursive k v)) :
    Shape p key k v ↔
      RustRecursive.recursive.depth key.flow_count S (p.op == .allReduce) = ok (some k) ∧
      RustRecursive.recursive.slots (UScalar.cast .U32 key.flow_count) = ok v :=
  ⟨fun h => h.calls total, fun h => Shape.of_calls op ranks total layout h.1 h.2⟩

theorem setup_of_calls (op : key.algorithm = algorithm p.op) (ranks : key.flow_count.val = p.ranks)
    (total : S.val = p.total) (layout : key.shape = some (.Recursive k v))
    (depth : RustRecursive.recursive.depth key.flow_count S (p.op == .allReduce) = ok (some k))
    (slots : RustRecursive.recursive.slots (UScalar.cast .U32 key.flow_count) = ok v)
    (bytes : key.traffic.termination = .Bytes S) (sources : key.sources.length = p.ranks)
    (chunk : key.chunk = .EqualRemainderLast) (square : p.ranks * p.ranks ≤ Usize.max)
    (o d i : U64) :
    Admitted key S ∧ Setup p key k v (stampOf key o d i) S := by
  have h := Shape.of_calls op ranks total layout depth slots
  have ad := h.admitted bytes sources square
  exact ⟨ad,setup h ad total chunk o d i⟩

end RecursiveCompiler
