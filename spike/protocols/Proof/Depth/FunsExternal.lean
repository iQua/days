module
public import Proof.Depth.Types
public import Proof.DepthStore.Lookup
@[expose] public section

namespace RustDepth

open Aeneas.Std

/-- Transparent boundary at packet_store.rs:248–253. Aeneas cannot
    translate slice::Iter::find's lifetime constraints. Model the enum
    dispatch and the Small traversal. Reuse the extracted Small predicate
    and the actual Slab::get implementation for the Large case. -/
def packet_store.PacketStore.get {V : Type} (r : packet_store.Resident V)
    (store : packet_store.PacketStore V) (id : event.PayloadId) : Result (Option V) :=
  match store with
  | .Small v => DepthStoreProof.findSmall ⟨r.payload⟩ id v.val
  | .Large s => RustDepthStore.packet_store.Slab.get s id

end RustDepth
