import Proof.Dispatch.SwitchRemote

/-! # The decision about an arrival is not vacuous

At an idle, empty FIFO port that does not trim (`low`) a packet joins and wakes the port. At a port whose queue is full it
is dropped and counted. The incoming link of a sprayed packet is the one before the egress link
on its own path, not on the route of its flow. -/

namespace DispatchProof.SwitchArrive.Witness

open Aeneas Aeneas.Std RustTime DaysExecutor FelProof.Live Model SwitchArm SwitchReady

/-- Packet 0 has 1500 bytes. Packet 10 has 64. -/
def big : RustTime.image.PacketDescriptor := ⟨0#u64, 0#u64, 1500#u64, false, .Data⟩
def small : RustTime.image.PacketDescriptor := ⟨10#u64, 1#u64, 64#u64, false, .Data⟩

theorem joins {kept : Kept} {q : RustTime.image.SwitchQueueState} {v : alloc.vec.Vec U64} {a : Raw} {seq : U64}
    {link : event.LinkId} (one : kept.queues = [q]) (fifo : q.scheduler = .Fifo) (tail : q.drop_mark = .TailDrop)
    (room : q.queue_capacity_packets = 1#u64) (out : q.egress_link = some link) (bytes : kept.bytes = some v)
    (empty : v.val = [0#u64]) (none' : kept.arrived = 0#u64) (low : trimOf q.pfc = none) :
    (arrival kept false true [] (some (none, small)) a seq).map (fun l => (l.place, l.wake, l.rows.length)) =
      some (some 0, true, 1) := by
  have count : U64.checked_add 0#u64 1#u64 = some 1#u64 := by rfl
  have charge : U64.checked_add 0#u64 64#u64 = some 64#u64 := by rfl
  have high : SwitchArm.headers kept = 0 := by
    have : Completion.high q.pfc = [] := by
      cases p : q.pfc with
      | none => rfl
      | some c => cases c <;> simp_all [trimOf, Completion.high]
    simp [SwitchArm.headers, one, this]
  simp [arrival, arrivalAt, gate, behind, high, low, one, bytes, empty, none', count, decidesAt, tail, room, QueueRole.policyOf, QueueSpec.Policy.decide,
    QueueSpec.tailDrop, QueueSpec.maxWord, QueueSpec.word, QueueRole.onEntry, QueueRole.markPoint, QueueRole.packetOf, QueueSpec.kept, joined, fifo, small, charge, out]

theorem overflows {kept : Kept} {q : RustTime.image.SwitchQueueState} {v : alloc.vec.Vec U64} {a : Raw} {seq : U64}
    (one : kept.queues = [q]) (tail : q.drop_mark = .TailDrop) (full : q.queue_capacity_packets = 1#u64)
    (bytes : kept.bytes = some v) (waits : v.val = [1500#u64]) (none' : kept.arrived = 1#u64)
    (none'' : kept.dropped = 0#u64) (low : trimOf q.pfc = none) :
    (arrival kept true false [some (none, big)] (some (none, small)) a seq).map
      (fun l => (l.place, l.rest.dropped, l.rows.length)) = some (none, 1#u64, 0) := by
  have count : U64.checked_add 1#u64 1#u64 = some 2#u64 := by rfl
  have lost : U64.checked_add 0#u64 1#u64 = some 1#u64 := by rfl
  have high : SwitchArm.headers kept = 0 := by
    have : Completion.high q.pfc = [] := by
      cases p : q.pfc with
      | none => rfl
      | some c => cases c <;> simp_all [trimOf, Completion.high]
    simp [SwitchArm.headers, one, this]
  simp [arrival, arrivalAt, gate, behind, high, low, one, bytes, waits, none', none'', count, lost, decidesAt, tail, full, QueueRole.policyOf,
    QueueSpec.Policy.decide, QueueSpec.tailDrop, QueueSpec.maxWord, QueueSpec.word, QueueRole.onEntry, QueueRole.markPoint, QueueRole.packetOf, QueueSpec.kept, small]

/-- The route of the flow leads over the links 5 and 2, the sprayed path over 7, 1 and 2. -/
def path : spray.DecodedPath := { links := Array.make 6#usize [7#u64, 1#u64, 2#u64, 0#u64, 0#u64, 0#u64], len := 3#u8 }

theorem routed {net : RustTime.image.SimulationImage} {node : event.NodeId} {f : RustTime.image.FlowDescriptor}
    (route : f.route.val = [5#u64, 2#u64, 9#u64]) : enteredOver net none node (some 2#u64) f .Data = some 5#u64 := by
  have ahead : HostArm.forward .Data = true := by rfl
  simp [enteredOver, ahead, route, List.idxOf, List.findIdx, List.findIdx.go]

theorem sprayed {net : RustTime.image.SimulationImage} {node : event.NodeId} {f : RustTime.image.FlowDescriptor} :
    enteredOver net (some path) node (some 2#u64) f .Data = some 1#u64 := by
  simp [enteredOver, path, Array.make, List.idxOf, List.findIdx, List.findIdx.go]

end DispatchProof.SwitchArrive.Witness
