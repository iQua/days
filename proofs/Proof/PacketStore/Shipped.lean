import Proof.PacketStore.Residency

/-! # The shipped store's map

`PacketStore<ResidentPacket>` is the store every residency step runs on. A small store is the
association list; a larger one is the slab behind the open-addressing index. Its view
(`storeView`) reads the list, or the slot of the occupied bucket that holds the payload.
`ShippedStoreIsMap` says some invariant holds of the new store and makes the shipped store a
finite map by payload (`StoreOps`); `Store.shipped_store_is_map` proves it. Given it, the
residency theorems hold for the shipped steps on every store state meeting that invariant. -/

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

/-- The shipped `Store` instance. -/
abbrev shippedStore :=
  packet_store.PacketStoreResidentPacket.Insts.Days_executorScalarResidencyStore

/-- A bucket that indexes a packet. -/
def occupied (b : packet_store.Bucket) : Bool := b.slot.val != 4294967295

/-- The slab's map: the packet in the slot of the occupied bucket holding the payload. -/
def slabMap {V : Type} (s : packet_store.Slab V) : StoreSpec.Map V := fun k =>
  match s.buckets.val.find? (fun b => occupied b && b.payload.val == k) with
  | some b =>
    match s.slots.val[b.slot.val]? with
    | some (.Full v) => some v
    | _ => none
  | none => none

/-- The shipped store's map. -/
def storeView : packet_store.PacketStore scalar.ResidentPacket →
    StoreSpec.Map scalar.ResidentPacket
  | .Small l => lookup payloadOf l.val
  | .Large s => slabMap s

/-- Room for one more payload: at most `2^30` packets, the store's own limit (`Slab::grow`), so
that index sizes and their doubling stay machine words. -/
def storeRoom : packet_store.PacketStore scalar.ResidentPacket → Prop
  | .Small _ => True
  | .Large s => s.len.val < 2 ^ 30

/-- The empty store. -/
theorem new_store :
    packet_store.PacketStore.new residentInst copyInst = ok (.Small (alloc.vec.Vec.new _)) ∧
    storeView (.Small (alloc.vec.Vec.new _)) = StoreSpec.Map.empty := by
  refine ⟨rfl, ?_⟩
  funext k; simp [storeView, lookup, StoreSpec.Map.empty]

/-- The shipped store is a finite map by payload (proved in `Store.lean`). -/
def ShippedStoreIsMap : Prop :=
  ∃ inv : packet_store.PacketStore scalar.ResidentPacket → Prop,
    inv (.Small (alloc.vec.Vec.new _)) ∧ StoreOps shippedStore storeView inv storeRoom

/-- Given the obligation, the four shipped steps refine the specification on every state
meeting its invariant, starting with the new store. -/
theorem shipped_refines (h : ShippedStoreIsMap) :
    ∃ inv : packet_store.PacketStore scalar.ResidentPacket → Prop,
      inv (.Small (alloc.vec.Vec.new _)) ∧ ∀ t, inv t →
        (∀ node payload, Refines storeView inv node payload t id
          (StoreSpec.start (specOf storeView t) payload.val)
          (scalar.residency.start shippedStore t node payload)) ∧
        (∀ node payload partitioned, Refines storeView inv node payload t (sent (storeView t payload.val))
          (StoreSpec.finish (specOf storeView t) payload.val partitioned)
          (scalar.residency.finish shippedStore t node payload partitioned)) ∧
        (∀ node payload partitioned, Refines storeView inv node payload t id
          ((StoreSpec.drop (specOf storeView t) payload.val partitioned).map fun m => ((), m))
          (scalar.residency.terminal shippedStore t payload)) ∧
        (∀ node packet time, (storeView t packet.id.val = none → storeRoom t) →
          Refines storeView inv node packet.id t id
            ((StoreSpec.enter (specOf storeView t) packet.id.val packet
              (time.map (·.val))).map fun m => ((), m))
            (scalar.residency.enter shippedStore t packet time)) := by
  obtain ⟨inv, init, S⟩ := h
  exact ⟨inv, init, fun t it =>
    ⟨fun node payload => start_refines S t it node payload,
     fun node payload partitioned => finish_refines S t it node payload partitioned,
     fun node payload partitioned => terminal_refines S t it payload node partitioned,
     fun node packet time fits => enter_refines S t it packet time node fits⟩⟩

end StoreProof
