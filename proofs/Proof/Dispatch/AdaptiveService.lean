import Proof.Dispatch.AdaptiveRead
import Proof.Dispatch.LinkCopy
import Proof.Queue.Arrival

/-! # The packet counted by a switch until its completion

Even if a downstream queue has already shortened the shared descriptor,
the bytes charged to this port are those of its outstanding transmission.
SavedCopies is the scalar history invariant for the overlap. -/

namespace DispatchProof.AdaptiveArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec AdaptiveProof Completion SwitchArm
open StoreProof (StoreInv payloadOf storeView store_get residentInst copyInst reads)

def enqueued (x : State) (id : event.PayloadId) : Option QueueSpec.Packet :=
  (packets x id.val).map fun e => QueueRole.packetOf e.descriptor

def inFlight (x : State) (id : event.PayloadId) : Option QueueSpec.Packet :=
  (packets x id.val).map fun e => QueueRole.packetOf (transmitted x id.val e.descriptor)

/-- The queue and its reservation are local. The LP owns the two
    counters, which are not inputs to the routing decision. -/
def view (x : State) (s : image.SwitchState) (q : image.SwitchQueueState) : QueueSpec.Port :=
  ⟨(waitingPackets q).filterMap (enqueued x), q.in_service.bind (inFlight x),
    q.tx_ready_pending, s.dropped_packets.val, s.departed_packets.val⟩

variable {S : StateFamily} {im : SimulationImage S} {s : MachineState S} {x : State}
  {id : event.PayloadId} {l : event.LinkId} {n : U64}

theorem sent_size (store : StoreInv payloadOf x.packets) (copies : SavedCopies im x s)
    (read : scalar.adaptive.TransitionState.sent_bytes x (some l) id = ok (.Ok n)) :
    ∃ p, inFlight x id = some p ∧ p.bytes = n.val := by
  unfold scalar.adaptive.TransitionState.sent_bytes at read
  rw [store_get residentInst copyInst payloadOf reads _ store id, bind_ok] at read
  have map : StoreProof.storeMap payloadOf x.packets = storeView x.packets := by cases x.packets <;> rfl
  rw [map] at read
  cases found : storeView x.packets id.val with
  | none =>
    rw [found] at read
    cases same read
  | some r =>
    have entry : packets x id.val = some (StoreProof.entryOf r) := by
      simp [packets, StoreProof.specOf, found]
    refine ⟨_, by rw [inFlight, entry]; rfl, ?_⟩
    change (transmitted x id.val r.descriptor).size_bytes.val = _
    rw [found] at read
    unfold transmitted
    rw [found]
    by_cases trimmed : r.before_trim = 0#u32
    · simp only [trimmed, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at read
      cases same read
      cases k : r.descriptor.kind <;> simp [StoreProof.sent, k, trimmed]
    obtain ⟨one, ⟨h, kind⟩, _⟩ := copies.single _ _ entry (by simp [saved, found, trimmed])
    have single : r.transmitters = 1#u64 := UScalar.eq_of_val_eq one
    have shortened : r.descriptor.kind = .RoceTrimmed h := kind
    simp only [bne_iff_ne.mpr trimmed, ↓reduceIte, lift, bind_ok, single] at read
    obtain ⟨_, _, read⟩ := bound read
    obtain ⟨_, _, read⟩ := bound read
    obtain ⟨_, _, read⟩ := bound read
    cases same read
    simp [StoreProof.sent, shortened, trimmed]

theorem Sent.busy {sw : image.SwitchState} {q : image.SwitchQueueState}
    (sent : Sent x l q n) (store : StoreInv payloadOf x.packets) (copies : SavedCopies im x s) :
    ((view x sw q).busy.map (·.bytes)).getD 0 = n.val := by
  unfold Sent at sent
  cases busy : q.in_service <;> simp only [busy] at sent
  · simp [view, busy, sent]
  · obtain ⟨p, found, size⟩ := sent_size store copies sent
    simp [view, busy, found, size]

end DispatchProof.AdaptiveArm
