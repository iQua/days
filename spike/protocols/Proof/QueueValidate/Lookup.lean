import Proof.QueueValidate.Funs
import Proof.Words

namespace QueueValidateProof

open Aeneas Aeneas.Std Result
open RustQueueValidate.image

/-- The validator requires strictly increasing payload IDs before using
    binary_search_by_key. This makes the result independent of probe order. -/
def Ordered (xs : List PacketDescriptor) : Prop :=
  xs.Pairwise fun p q => p.id.val < q.id.val

def lookup (xs : List PacketDescriptor) (id : U64) : Option PacketDescriptor :=
  xs.find? fun p => p.id.val = id.val

def insertion (xs : List PacketDescriptor) (id : U64) : Nat :=
  xs.findIdx fun p => id.val ≤ p.id.val

abbrev SearchResult := core.result.Result Usize Usize

def ValidSearch (xs : List PacketDescriptor) (id : U64) (start : Nat) :
    SearchResult → Prop
  | .Ok i => i.val = start + insertion xs id ∧
    ∃ p, lookup xs id = some p ∧ xs[insertion xs id]? = some p
  | .Err i => i.val = start + insertion xs id ∧ lookup xs id = none

private abbrev key :=
  RustQueueValidate.validate.packet.closure.Insts.CoreOpsFunctionFnMutTupleShared1PacketDescriptorPayloadId

private abbrev ord := RustQueueValidate.event.PayloadId.Insts.CoreCmpOrd

private theorem search (xs : List PacketDescriptor) (id : U64) (start : Usize)
    (sorted : Ordered xs) (bound : start.val + xs.length ≤ Usize.max) :
    ∃ ans, RustQueueValidate.lowerBound key ord id () start xs = ok ans ∧
      ValidSearch xs id start.val ans := by
  induction xs generalizing start with
  | nil =>
    refine ⟨.Err start, ?_, ?_⟩
    · rw [RustQueueValidate.lowerBound]
    · simp [ValidSearch, insertion, lookup]
  | cons x xs ih =>
    obtain ⟨above, rest⟩ := List.pairwise_cons.mp sorted
    rw [RustQueueValidate.lowerBound]
    simp [RustQueueValidate.validate.packet.closure.Insts.CoreOpsFunctionFnMutTupleShared1PacketDescriptorPayloadId.call_mut,
      RustQueueValidate.event.PayloadId.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdU64.cmp]
    rcases lt_trichotomy x.id.val id.val with lt | eq | gt
    · rw [List.length_cons] at bound
      obtain ⟨j, increment, hj⟩ := Protocols.success (Usize.add_spec (x := start) (y := 1#usize)
        (by rw [show (1#usize).val = 1 from rfl]; omega))
      rw [show (1#usize).val = 1 from rfl] at hj
      obtain ⟨ans, run, valid⟩ := ih j rest (by omega)
      refine ⟨ans, ?_, ?_⟩
      · simp [Nat.compare_eq_lt.mpr lt, increment, run]
      · cases ans <;>
          simp [ValidSearch, insertion, lookup, List.findIdx_cons, lt.ne, Nat.not_le.mpr lt,
            hj, Nat.add_assoc, Nat.add_comm 1] at valid ⊢ <;> exact valid
    · refine ⟨.Ok start, ?_, ?_⟩
      · simp [eq]
      · simp [ValidSearch, insertion, lookup, List.findIdx_cons, eq]
    · refine ⟨.Err start, ?_, ?_⟩
      · simp [Nat.compare_eq_gt.mpr gt]
      · refine ⟨by simp [insertion, List.findIdx_cons, gt.le], ?_⟩
        apply List.find?_eq_none.mpr
        intro y hy
        rcases List.mem_cons.mp hy with same | tail
        · subst y; simpa using gt.ne'
        · simpa using (lt_trans gt (above y tail)).ne'

theorem search_refines (slice : Slice PacketDescriptor) (id : U64) (sorted : Ordered slice.val) :
    ∃ ans, RustQueueValidate.core.slice.Slice.binary_search_by_key key ord slice id () = ok ans ∧
      ValidSearch slice.val id 0 ans := by
  exact search slice.val id 0#usize sorted (by
    rw [show (0#usize).val = 0 from rfl, Nat.zero_add]; exact slice.property)

theorem packet_refines (im : SimulationImage) (id : U64) (sorted : Ordered im.initial_packets.val) :
    RustQueueValidate.validate.packet im id = ok (lookup im.initial_packets.val id) := by
  have same : im.initial_packets.deref.val = im.initial_packets.val := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]
  obtain ⟨ans, run, valid⟩ := search_refines im.initial_packets.deref id (by rwa [same])
  rw [same] at valid
  simp only [RustQueueValidate.validate.packet, run, bind_ok]
  cases ans with
  | Err i =>
    rw [valid.2]
    simp [RustQueueValidate.core.result.Result.ok, core.option.Option.map]
  | Ok i =>
    obtain ⟨hi, p, found, atIndex⟩ := valid
    rw [Nat.zero_add] at hi
    rw [← hi] at atIndex
    rw [found]
    change im.initial_packets.slice.val[i.val]? = some p at atIndex
    simp [RustQueueValidate.core.result.Result.ok, core.option.Option.map,
      RustQueueValidate.validate.packet.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeShared1PacketDescriptor.call_once,
      alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize, atIndex]

theorem lookup_mem (xs : List PacketDescriptor) (p : PacketDescriptor)
    (sorted : Ordered xs) (mem : p ∈ xs) : lookup xs p.id = some p := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨above, rest⟩ := List.pairwise_cons.mp sorted
    rcases List.mem_cons.mp mem with first | tail
    · subst x
      simp [lookup]
    · have lt := above p tail
      simpa [lookup, lt.ne] using ih rest tail

end QueueValidateProof
