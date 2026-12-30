import Proof.Trim.Switch

/-! The service adapter for the high FIFO. The queue written back has
the old scheduler, including all counters, the old data deque and the
new high FIFO. The data charge in the transition state is untouched. -/

namespace TrimProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar

/-- The same next service for every data discipline. The caller supplies
the port reads and the successful residency and routing operations. -/
theorem high_service (spray : Bool) (s : TransitionState) (e : Event) (port : switch.SwitchPort)
    (ss : SwitchState) (queue : SwitchQueueState) (q : trim.TrimQueueState)
    (setSwitch : SwitchState → alloc.vec.Vec SwitchState)
    (setQueue : SwitchQueueState → alloc.vec.Vec SwitchQueueState)
    (pkt : PacketDescriptor) (packets : packet_store.PacketStore ResidentPacket)
    (p : TrimSpec.Port) (x : TrimSpec.Packet) (rest : List TrimSpec.Packet)
    (discipline : List TrimSpec.Packet → Option Nat)
    (switchAt : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice SwitchState)
        s.switch_states port.state_slot = ok (ss, setSwitch))
    (queueAt : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice SwitchQueueState)
        ss.queues port.queue_slot = ok (queue, setQueue))
    (side : Option SackPort) (mode : queue.pfc = withTrim side q) (free : queue.in_service = none)
    (start : scalar.residency.start
        packet_store.PacketStoreResidentPacket.Insts.Days_executorScalarResidencyStore
        s.packets e.target pkt.id = ok (.Ok pkt, packets))
    (held : Holds q p) (idle : p.busy = none) (first : p.high = x :: rest)
    (id : pkt.id.val = x.payload) (size : pkt.size_bytes.val = x.bytes) :
    ∃ q' p', trim.next_high q = ok (some pkt.id) ∧
      TrimSpec.serve discipline p = some (p', some x) ∧ Holds q' p' ∧ q'.config = q.config ∧
      let active := { queue with pfc := withTrim side q', in_service := some pkt.id, tx_ready_pending := false }
      let next := { s with switch_states := setSwitch { ss with queues := setQueue active }, packets }
      ∀ route, scalar.TransitionState.packet_step spray next pkt port.egress_link = ok (.Ok route) →
        scalar.switch.TransitionState.serve_high spray s e port pkt.id =
          ok (.Ok ⟨pkt, route.target, (none, none), none⟩, next) := by
  obtain ⟨head, q', p', peek, named, pop, service, holds, cfg⟩ :=
    serve_high discipline q p x rest pkt.size_bytes held idle first size
  have same : head = pkt.id := UScalar.eq_of_val_eq (named.trans id.symm)
  subst head
  refine ⟨q', p', peek, service, holds, cfg, ?_⟩
  obtain ⟨put, readTrim, writeTrim⟩ := trim_mut_eq side q
  intro active next route step
  dsimp only [next, active] at step ⊢
  simp only [scalar.switch.TransitionState.serve_high, switchAt, queueAt, bind_ok, uncurry,
    pfc.egress.claim, free, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
    ite_false, core.result.Result.Insts.CoreOpsTry.branch, start, mode, readTrim, pop, writeTrim]
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq, PayloadId.Insts.CoreCmpPartialEqPayloadId.eq,
    step]

end TrimProof
