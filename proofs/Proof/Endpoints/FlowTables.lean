import Proof.Endpoints.FlowRows
import Proof.Endpoints.KeyNext

namespace FlowProof

open Aeneas Aeneas.Std Result alloc.vec RustEndpoints.scenario.compile
  RustEndpoints.scenario.compile.flow_sets RustEndpoints.topos.build
  EndpointProof KeyProof FlowSpec

/-- Contracts of slice sorting, binary search and vector reservation. Sorting
uses the native comparisons. Reservation leaves the contents unchanged and
can fail, even on a small request. A successful one has room for every push. -/
structure Library {T : Type} (ops : Tables T) (tables : T) : Prop where
  explicit : ∀ keys, ∃ sorted, ops.sort_explicit tables keys = ok sorted ∧
    sorted.val.Perm keys.val ∧ SortedBy ExplicitFlowKey.Insts.CoreCmpOrd.cmp sorted.val
  sets : ∀ keys, ∃ sorted, ops.sort_sets tables keys = ok sorted ∧
    sorted.val.Perm keys.val ∧ SortedBy FlowSetKey.Insts.CoreCmpOrd.cmp sorted.val
  hosts : ∀ ids, ∃ sorted, ops.sort_hosts tables ids = ok sorted ∧
    (names sorted.val).Perm (names ids.val) ∧ (names sorted.val).Pairwise (· ≤ ·)
  contains : ∀ ids : Slice Usize, (names ids.val).Pairwise (· < ·) →
    ∀ host, ops.contains tables ids host = ok (decide (host.val ∈ names ids.val))
  reserve : ∀ flows count, (ops.reserve tables flows count = ok (.Ok (), flows) ∧
    flows.length + count.val ≤ Usize.max) ∨
    ∃ error, ops.reserve tables flows count = ok (.Err error, flows)

/-- Resource refusals are backed by an actual failed reservation. -/
inductive Unavailable {T : Type} (ops : Tables T) (tables : T) : FlowError → Prop where
  | table {n error} : ops.reserve tables (Vec.new FlowInput) n =
      ok (.Err error, Vec.new FlowInput) → Unavailable ops tables (.Table error)
  | expansion {v n error} : ops.reserve tables v n = ok (.Err error, v) →
      Unavailable ops tables (.Expansion error)

def Attached (ids : List Nat) (k : ExplicitKey) : Prop :=
  k.source ∈ ids ∧ k.target ∈ ids

/-- The reported explicit key is the first one with an unconfigured endpoint. -/
def Missing (ids : List Nat) (keys : List ExplicitKey) (e : FlowError) : Prop :=
  ∃ before k after x y, keys = before ++ k :: after ∧
    (∀ j ∈ before, Attached ids j) ∧ ¬Attached ids k ∧
    e = .MissingHost x y ∧ x.val = k.source ∧ y.val = k.target

end FlowProof
