import Proof.QueueHop.Funs
import Proof.Words

namespace QueueHopProof

open Aeneas Aeneas.Std Result RustQueueHop.image
open RustQueueHop.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT (position)

def lookupFlow (im : SimulationImage) (id : U64) : Option FlowDescriptor :=
  im.flows.val[id.val]?.filter (fun f => f.id = id)

def lookupLink (im : SimulationImage) (id : U64) : Option LinkDescriptor :=
  im.links.val[id.val]?.filter (fun l => l.id = id)

def fromNode (im : SimulationImage) (source id : U64) : Bool :=
  (lookupLink im id).any (fun l => l.source = source)

theorem index_value (width : System.Platform.numBits = 64) (id : U64) :
    (UScalar.cast .Usize id).val = id.val := by
  rw [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq, width, Nat.mod_eq_of_lt]
  exact BitVec.isLt id.bv

theorem flow_refines (im : SimulationImage) (id : U64) (width : System.Platform.numBits = 64) :
    RustQueueHop.validate.flow im id = ok (lookupFlow im id) := by
  simp only [RustQueueHop.validate.flow,
    RustQueueHop.Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, lift, bind_ok,
    RustQueueHop.core.result.Result.ok, RustQueueHop.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.slice.Slice.get, alloc.vec.Vec.deref, Slice.from_val, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq, index_value width, lookupFlow]
  cases im.flows.val[id.val]? <;>
    simp [RustQueueHop.core.option.Option.filter, Option.filter,
      RustQueueHop.validate.flow.closure.Insts.CoreOpsFunctionFnOnceTupleShared3Shared1FlowDescriptorBool.call_once,
      RustQueueHop.event.FlowId.Insts.CoreCmpPartialEqFlowId.eq]
  split <;> rfl

theorem link_refines (im : SimulationImage) (id : U64) (width : System.Platform.numBits = 64) :
    RustQueueHop.validate.link im id = ok (lookupLink im id) := by
  simp only [RustQueueHop.validate.link,
    RustQueueHop.Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, lift, bind_ok,
    RustQueueHop.core.result.Result.ok, RustQueueHop.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.slice.Slice.get, alloc.vec.Vec.deref, Slice.from_val, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq, index_value width, lookupLink]
  cases im.links.val[id.val]? <;>
    simp [RustQueueHop.core.option.Option.filter, Option.filter,
      RustQueueHop.validate.link.closure.Insts.CoreOpsFunctionFnOnceTupleShared3Shared1LinkDescriptorBool.call_once,
      RustQueueHop.event.LinkId.Insts.CoreCmpPartialEqLinkId.eq]
  split <;> rfl

private theorem scan {T P : Type} (test : core.ops.function.FnMut P T Bool) (pred : P)
    (f : T → Bool) (xs : List T) (start : Usize) (bound : start.val + xs.length ≤ Usize.max)
    (law : ∀ x ∈ xs, test.call_mut pred x = ok (f x, pred)) :
    ∃ hit, RustQueueHop.findPosition test pred start xs = ok hit ∧
      hit.map (·.val) = (xs.findIdx? f).map (start.val + ·) := by
  induction xs generalizing start with
  | nil => exact ⟨none, by rw [RustQueueHop.findPosition], rfl⟩
  | cons x xs ih =>
    rw [RustQueueHop.findPosition, law x (by simp), bind_ok, List.findIdx?_cons]
    cases h : f x with
    | true => exact ⟨some start, rfl, by simp⟩
    | false =>
      rw [List.length_cons] at bound
      obtain ⟨j, add, val⟩ := Protocols.success (Usize.add_spec (x := start) (y := 1#usize)
        (by rw [show (1#usize).val = 1 from rfl]; omega))
      rw [show (1#usize).val = 1 from rfl] at val
      obtain ⟨hit, run, offset⟩ := ih j (by omega) (fun y hy => law y (List.mem_cons_of_mem _ hy))
      refine ⟨hit, ?_, ?_⟩
      · simp [add, run]
      · rw [offset]
        simp [val, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

/-- A pure predicate gives the first matching offset. The iterator has
    consumed that element, or the entire slice on a miss. -/
theorem position_refines {T P : Type} (test : core.ops.function.FnMut P T Bool) (pred : P)
    (f : T → Bool) (s : Slice T) (law : ∀ x ∈ s.val, test.call_mut pred x = ok (f x, pred)) :
    ∃ hit, position test ⟨s, 0⟩ pred =
        ok (hit, ⟨s, ((s.val.findIdx? f).map (· + 1)).getD s.val.length⟩) ∧
      hit.map (·.val) = s.val.findIdx? f := by
  obtain ⟨hit, run, result⟩ := scan test pred f s.val 0#usize
    (by rw [show (0#usize).val = 0 from rfl, Nat.zero_add]; exact s.property) law
  have slots : hit.map (·.val) = s.val.findIdx? f := by
    cases h : s.val.findIdx? f <;>
      simpa [show (0#usize).val = 0 from rfl, h] using result
  refine ⟨hit, ?_, slots⟩
  simp [position, run, ← slots, Function.comp_def]

/-- Includes absent and mismatched link IDs and repeated sources. The
    search stops at the earliest valid outgoing link for this LP. -/
theorem outgoing_index_refines (im : SimulationImage) (route : Slice U64) (source : U64)
    (width : System.Platform.numBits = 64) :
    ∃ i, RustQueueHop.validate.route_outgoing_index im route source = ok i ∧
      i.map (·.val) = route.val.findIdx? (fromNode im source) := by
  let test := RustQueueHop.validate.route_outgoing_index.closure.Insts.CoreOpsFunctionFnMutTupleShared2LinkIdBool
  have law (id : U64) (_ : id ∈ route.val) :
      test.call_mut (im, source) id = ok (fromNode im source id, (im, source)) := by
    change (do
      let found ← RustQueueHop.validate.link im id
      let b ← core.option.Option.is_some_and
        RustQueueHop.validate.route_outgoing_index.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared5LinkDescriptorBool
        found source
      ok (b, im, source)) = _
    rw [link_refines im id width, bind_tc_ok, fromNode]
    cases lookupLink im id <;>
      simp [core.option.Option.is_some_and,
        RustQueueHop.validate.route_outgoing_index.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared5LinkDescriptorBool.call_once,
        RustQueueHop.event.NodeId.Insts.CoreCmpPartialEqNodeId.eq]
  obtain ⟨i, run, val⟩ := position_refines test (im, source) (fromNode im source) route law
  refine ⟨i, ?_, val⟩
  simp +zetaDelta only [RustQueueHop.validate.route_outgoing_index, core.slice.Slice.iter,
    bind_ok, run]
  rfl

end QueueHopProof
