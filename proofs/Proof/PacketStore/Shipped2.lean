import Proof.PacketStore.Sequence

/-! # The residency steps on the shipped store, and a witness

The residency theorems transport to the shipped store in one line each, through
`packet_store_ops`. `Witness.applies` instantiates `shipped_eq_reference` on a sequence of
the kind a source produces: twenty consecutive payloads of one host in a 1,280-node image
(`PayloadId::from_node_sequence`), which promotes the store to the slab at the seventeenth,
then a transmission start and completion on each of two packets, a drop, and removals that
shift probe runs. -/

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

theorem shipped_start (t : packet_store.PacketStore scalar.ResidentPacket)
    (it : StoreInv payloadOf t) (node : event.NodeId) (payload : event.PayloadId) :
    Refines storeView (StoreInv payloadOf) node payload t id
      (StoreSpec.start (specOf storeView t) payload.val)
      (scalar.residency.start shippedStore t node payload) :=
  start_refines packet_store_ops t it node payload

theorem shipped_finish (t : packet_store.PacketStore scalar.ResidentPacket)
    (it : StoreInv payloadOf t) (node : event.NodeId) (payload : event.PayloadId)
    (partitioned : Bool) :
    Refines storeView (StoreInv payloadOf) node payload t (sent (storeView t payload.val))
      (StoreSpec.finish (specOf storeView t) payload.val partitioned)
      (scalar.residency.finish shippedStore t node payload partitioned) :=
  finish_refines packet_store_ops t it node payload partitioned

theorem shipped_terminal (t : packet_store.PacketStore scalar.ResidentPacket)
    (it : StoreInv payloadOf t) (node : event.NodeId) (payload : event.PayloadId)
    (partitioned : Bool) :
    Refines storeView (StoreInv payloadOf) node payload t id
      ((StoreSpec.drop (specOf storeView t) payload.val partitioned).map fun m => ((), m))
      (scalar.residency.terminal shippedStore t payload) :=
  terminal_refines packet_store_ops t it payload node partitioned

theorem shipped_hand_over (t : packet_store.PacketStore scalar.ResidentPacket)
    (it : StoreInv payloadOf t) (node : event.NodeId) (payload : event.PayloadId)
    (pinned : Bool) :
    Refines storeView (StoreInv payloadOf) node payload t id
      (StoreSpec.handOver (specOf storeView t) payload.val pinned)
      (scalar.residency.hand_over shippedStore t payload pinned) :=
  hand_over_refines packet_store_ops t it payload node pinned

theorem shipped_enter (t : packet_store.PacketStore scalar.ResidentPacket)
    (it : StoreInv payloadOf t) (packet : image.PacketDescriptor) (time : Option U64)
    (node : event.NodeId) (fits : storeView t packet.id.val = none → storeRoom t) :
    Refines storeView (StoreInv payloadOf) node packet.id t id
      ((StoreSpec.enter (specOf storeView t) packet.id.val packet (time.map (·.val))).map
        fun m => ((), m))
      (scalar.residency.enter shippedStore t packet time) :=
  enter_refines packet_store_ops t it packet time node fits

/-- **A returned insertion had room**: the premise `room` of `packet_store_ops.insert`. -/
theorem shipped_insert_room (t : packet_store.PacketStore scalar.ResidentPacket)
    (it : StoreInv payloadOf t) (r : scalar.ResidentPacket)
    {out : Option scalar.ResidentPacket × packet_store.PacketStore scalar.ResidentPacket}
    (ran : shippedStore.insert t r = ok out) :
    storeView t r.descriptor.id.val = none → storeRoom t := by
  rw [storeView_eq, storeRoom_eq]
  exact store_insert_room residentInst copyInst payloadOf reads t it r ran

/-- **A shipped insertion that returned is the map's**, with no premise on the number of
packets: it answers the packet it replaces, keeps the invariant and stores the packet. -/
theorem shipped_insert_returned (t : packet_store.PacketStore scalar.ResidentPacket)
    (it : StoreInv payloadOf t) (r : scalar.ResidentPacket) {o : Option scalar.ResidentPacket}
    {t' : packet_store.PacketStore scalar.ResidentPacket}
    (ran : shippedStore.insert t r = ok (o, t')) :
    o = storeView t r.descriptor.id.val ∧ StoreInv payloadOf t' ∧
      storeView t' = (storeView t).put r.descriptor.id.val r := by
  obtain ⟨t'', run, keeps, view⟩ :=
    packet_store_ops.insert t r it (shipped_insert_room t it r ran)
  have same := ran.symm.trans run
  simp only [ok.injEq, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  exact ⟨rfl, keeps, view⟩

/-- The same for `enter`: a call that returned had the room that `shipped_enter` asks for. -/
theorem shipped_enter_room (t : packet_store.PacketStore scalar.ResidentPacket)
    (it : StoreInv payloadOf t) (packet : image.PacketDescriptor) (time : Option U64)
    {out : core.result.Result Unit scalar.ExecutionError ×
      packet_store.PacketStore scalar.ResidentPacket}
    (ran : scalar.residency.enter shippedStore t packet time = ok out) :
    storeView t packet.id.val = none → storeRoom t := by
  intro absent
  unfold scalar.residency.enter at ran
  obtain ⟨held, has, ran⟩ := returned ran
  have free : held = false := by
    have := has.symm.trans (packet_store_ops.contains t packet.id it)
    rw [absent] at this
    simpa using this
  subst free
  simp only [Bool.false_eq_true, ite_false] at ran
  obtain ⟨_, call, -⟩ := returned ran
  exact shipped_insert_room t it _ call absent

/-- An `enter` that returned refines its specification, with no premise on the number of
packets. -/
theorem shipped_enter_returned (t : packet_store.PacketStore scalar.ResidentPacket)
    (it : StoreInv payloadOf t) (packet : image.PacketDescriptor) (time : Option U64)
    (node : event.NodeId) {out : core.result.Result Unit scalar.ExecutionError ×
      packet_store.PacketStore scalar.ResidentPacket}
    (ran : scalar.residency.enter shippedStore t packet time = ok out) :
    Refines storeView (StoreInv payloadOf) node packet.id t id
      ((StoreSpec.enter (specOf storeView t) packet.id.val packet (time.map (·.val))).map
        fun m => ((), m))
      (scalar.residency.enter shippedStore t packet time) :=
  shipped_enter t it packet time node (shipped_enter_room t it packet time ran)

namespace Witness

/-- A 64-bit word. -/
def word (n : Nat) : U64 := ⟨BitVec.ofNat _ n⟩

/-- A data packet of payload `id`, as `residency::enter` makes it. -/
def packet (id : Nat) : scalar.ResidentPacket :=
  { descriptor := { id := word id, flow := 7#u64, size_bytes := 1000#u64, ecn_marked := false, kind := .Data }
    source_time_ns := none
    transmitters := 0#u64
    before_trim := 0#u32
    terminal := false }

/-- Payload `sequence` of host 5 in a 1,280-node image. -/
def payload (sequence : Nat) : event.PayloadId := word (sequence * 1280 + 5)

def started (r : scalar.ResidentPacket) : scalar.ResidentPacket :=
  { r with transmitters := 1#u64 }

def idle (r : scalar.ResidentPacket) : scalar.ResidentPacket :=
  { r with transmitters := 0#u64 }

def dropped (r : scalar.ResidentPacket) : scalar.ResidentPacket := { r with terminal := true }

def ops : List Op :=
  (List.range 20).map (fun s => Op.insert (packet (s * 1280 + 5))) ++
    [.update (payload 3) started, .update (payload 3) idle, .remove (payload 3),
     .update (payload 17) started, .update (payload 17) idle, .update (payload 17) dropped,
     .remove (payload 17), .remove (payload 0), .contains (payload 0), .contains (payload 19),
     .remove (payload 19), .insert (packet (20 * 1280 + 5))]

theorem keeps : ∀ op ∈ ops, Keeps op := by
  intro op h
  simp only [ops, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.mem_nil_iff, or_false] at h
  rcases h with ⟨s, -, rfl⟩ | h
  · trivial
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | trivial | (intro r; rfl)

theorem few : inserts ops < 2 ^ 30 := by decide

/-- The witness: on this sequence the shipped store and the association list answer alike,
and both answer as the finite map. -/
theorem applies :
    ∃ t a, run shippedStore ops (.Small (alloc.vec.Vec.new _)) =
        ok ((specRun ops StoreSpec.Map.empty).1, t) ∧
      run assocStore ops (alloc.vec.Vec.new _) = ok ((specRun ops StoreSpec.Map.empty).1, a) ∧
      storeView t = lookup payloadOf a.val :=
  let ⟨t, a, h1, h2, h3, _⟩ := shipped_eq_reference ops keeps few
  ⟨t, a, h1, h2, h3⟩

end Witness

end StoreProof
