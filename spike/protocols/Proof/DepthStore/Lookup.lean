module
public import Proof.DepthStore.Funs
@[expose] public section

namespace DepthStoreProof
open Aeneas.Std Result RustDepthStore.packet_store

/-- Model the finite Small slice traversal at packet_store.rs:250.
    The predicate and returned cursor environment are extracted. -/
def findSmall {V : Type} (r : Resident V) : U64 → List V → Result (Option V)
  | _, [] => ok none
  | id, p :: rest => do
    let (hit, next) ←
      PacketStore.get.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared2VBool.call_mut r id p
    if hit then ok (some p) else findSmall r next rest

theorem findSmall_exact {V : Type} (r : Resident V) (key : V → U64) (id : U64)
    (xs : List V) (payload : ∀ p ∈ xs, r.payload p = ok (key p)) :
    findSmall r id xs = ok (xs.find? fun p => key p = id) := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.forall_mem_cons] at payload
    by_cases hit : key p = id <;>
      simp [findSmall, PacketStore.get.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared2VBool.call_mut,
        RustDepthStore.event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq,
        payload.1, hit, ih payload.2]

end DepthStoreProof
