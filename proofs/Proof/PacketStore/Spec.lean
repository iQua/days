import Proof.Queue.Spec

/-!
# The packets resident at one queue owner

A Days queue owner (the Scalar run, or one CPU LP) keeps its resident packets by payload
identity. This file states what that store and the residency steps over it do. It is written
from the sources below, not from the Rust.

* **The map.** The store replaces a `BTreeMap` and must answer as one. The Rust standard
  library documents its operations (`alloc/src/collections/btree/map.rs` of the pinned
  toolchain, Rust 1.100.1): `get` "Returns a reference to the value corresponding to the key";
  `contains_key` "Returns `true` if the map contains a value for the specified key"; `get_mut`
  "Returns a mutable reference to the value corresponding to the key"; `insert`: "If the map
  did not have this key present, `None` is returned. If the map did have this key present, the
  value is updated, and the old value is returned"; `remove` "Removes a key from the map,
  returning the value at the key if the key was previously in the map".
* **Residency.** `QueueSpec.Resident` (`Proof/Queue/Spec.lean`): a resident packet counts the
  transmissions of it in progress and whether it is terminal. It is released once it is
  terminal and no transmission of it is in progress; a partitioned owner releases a packet
  once it leaves, since its next hop owns a copy. Days `reference/output.mdx`, "state.txt": a
  run returns the "packets that are still needed"; each partition of a run on several GPUs
  (`run/several-gpus.mdx`) returns its own resident packets.

## Differences from the standard

* Keys are payload identities, and each stored packet carries its own: a packet is stored
  under its payload, and a write through `get_mut` keeps it.
* A packet entering residency whose payload is already resident is an error, not a
  replacement.
* Release removes the packet from the store. A step that fails leaves the store unchanged.
* The transmission count is a 64-bit word. A start that would exceed `2^64 − 1` is an error.
* A store holds at most `2^30` packets: its index stops growing at `2^31` buckets, and its slab
  numbers slots in 32 bits.
-/

namespace StoreSpec

/-! ## The map -/

/-- A finite map from payload identity to value. -/
abbrev Map (α : Type) := Nat → Option α

def Map.empty {α : Type} : Map α := fun _ => none

def Map.put {α : Type} (m : Map α) (k : Nat) (v : α) : Map α :=
  fun q => if q = k then some v else m q

def Map.erase {α : Type} (m : Map α) (k : Nat) : Map α :=
  fun q => if q = k then none else m q

/-- `insert`: the value the key had, and the map with the key's new value. -/
def Map.insert {α : Type} (m : Map α) (k : Nat) (v : α) : Option α × Map α :=
  (m k, m.put k v)

/-- `remove`: the value the key had, and the map without the key. -/
def Map.remove {α : Type} (m : Map α) (k : Nat) : Option α × Map α :=
  (m k, m.erase k)

/-! ## Residency -/

/-- A resident packet: its descriptor and source time, carried unchanged, and its
bookkeeping. -/
structure Entry (D : Type) where
  descriptor : D
  sourceTime : Option Nat
  resident : QueueSpec.Resident

inductive Error
  /-- No packet with this payload is resident. -/
  | unknown
  /-- A packet with this payload is already resident. -/
  | duplicate
  /-- The transmission count has no successor word. -/
  | overflow
  /-- A completion without a transmission in progress. -/
  | unexpected
  deriving DecidableEq, Repr

/-- A packet becomes resident with no transmission in progress and not terminal. -/
def enter {D : Type} (m : Map (Entry D)) (k : Nat) (d : D) (time : Option Nat) :
    Except Error (Map (Entry D)) :=
  match m k with
  | some _ => .error .duplicate
  | none => .ok (m.put k ⟨d, time, ⟨0, false⟩⟩)

/-- After a step the entry stays, or it is released. -/
def settle {D : Type} (m : Map (Entry D)) (k : Nat) (e : Entry D) (partitioned : Bool) :
    Map (Entry D) :=
  if e.resident.released partitioned then m.erase k else m.put k e

/-- A transmission starts: one more in progress, and the descriptor it sends. -/
def start {D : Type} (m : Map (Entry D)) (k : Nat) : Except Error (D × Map (Entry D)) :=
  match m k with
  | none => .error .unknown
  | some e =>
    if QueueSpec.maxWord < e.resident.transmitters + 1 then .error .overflow
    else .ok (e.descriptor, m.put k { e with resident := e.resident.start })

/-- A transmission completes: the descriptor it sent. The owner may release the packet. -/
def finish {D : Type} (m : Map (Entry D)) (k : Nat) (partitioned : Bool) :
    Except Error (D × Map (Entry D)) :=
  match m k with
  | none => .error .unknown
  | some e =>
    match e.resident.finish with
    | none => .error .unexpected
    | some r => .ok (e.descriptor, settle m k { e with resident := r } partitioned)

/-- A drop or delivery makes the packet terminal. The owner may release it. -/
def drop {D : Type} (m : Map (Entry D)) (k : Nat) (partitioned : Bool) :
    Except Error (Map (Entry D)) :=
  match m k with
  | none => .error .unknown
  | some e => .ok (settle m k { e with resident := e.resident.drop } partitioned)

/-- A message to another owner takes the packet: the descriptor that it carries. The sender
keeps the entry only while it transmits the packet, or if the packet is pinned. -/
def handOver {D : Type} (m : Map (Entry D)) (k : Nat) (pinned : Bool) :
    Except Error (D × Map (Entry D)) :=
  match m k with
  | none => .error .unknown
  | some e => .ok (e.descriptor, if e.resident.transmitters = 0 ∧ pinned = false then m.erase k else m)

end StoreSpec
