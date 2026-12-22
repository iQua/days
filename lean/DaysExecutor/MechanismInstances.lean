import DaysExecutor.WireWitness
import DaysExecutor.TimerWitness

namespace DaysExecutor

/-!
Facts of the model about the mechanisms of Days: where their events stand in the canonical order,
which role handles them, how a packet carries a mark or a control frame, and which events share a
queue conflict class.

The state of a mechanism is private to its handler, so this library does not define the DRR and WRR
counters, the ECN ramp, the credit of a rate source or the paused priorities of PFC. The shipped
Rust handlers are proved in `proofs/Proof/`: `RoundRobin` (DRR and WRR), `Queue` (tail drop and
the ECN ramp), `Source` (rate sources) and `Pfc`. `first_run` in
`proofs/Proof/Dispatch/Complete.lean` proves that a run of the shipped Scalar engine is an
execution of this model with these handlers, if the run has no per-packet spraying and no Swift.
-/

@[simp] theorem markEcn_is_marked (packet : PacketDescriptor) :
    packet.markEcn.ecnMarked = true := rfl

/-- ECN marking has no packet-size, identity, flow, or payload-kind timing effect. -/
theorem markEcn_preserves_timing_fields (packet : PacketDescriptor) :
    packet.markEcn.id = packet.id ∧
      packet.markEcn.flow = packet.flow ∧
      packet.markEcn.sizeBytes = packet.sizeBytes ∧
      packet.markEcn.kind = packet.kind := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Typed PFC reverse-channel descriptor; PFC is a packet payload, not an event kind. -/
def pfcPacketDescriptor
    (payload : PayloadId)
    (flow : FlowId)
    (sizeBytes : Nat)
    (header : PfcHeader) : PacketDescriptor :=
  { id := payload
    flow
    sizeBytes
    ecnMarked := false
    kind := .pfc header }

@[simp] theorem pfcPacketDescriptor_kind payload flow sizeBytes header :
    (pfcPacketDescriptor payload flow sizeBytes header).kind = .pfc header := rfl

/-- Every declared packet channel remains an ordinary `RemoteArrival`, including PFC control. -/
theorem declared_channel_uses_remoteArrival
    {image : SimulationImage State}
    (hchannels : ChannelsReferenceDirectedLinks image)
    {channel : RemoteChannel}
    (hchannel : channel ∈ image.channels) :
    channel.eventKind = .remoteArrival := by
  rcases hchannels channel hchannel with ⟨_, _, _, _, hkind⟩
  exact hkind

/-- Only hosts handle pacing timers. They use the fallback heap in phase 1. -/
theorem pacingTimer_structural_obligations :
    eventPhase .pacingTimer = 1 ∧
      eventFelClass .pacingTimer = .fallbackHeap ∧
      roleSupports .host .pacingTimer ∧
      ¬ roleSupports .switch .pacingTimer := by
  exact ⟨rfl, rfl, trivial, id⟩

/-- DRR arrival, service start, and completion stay in one conservative queue conflict class. -/
theorem drr_queueMutationConflictCoverage :
    fifoQueueConflictClass .remoteArrival = fifoQueueConflictClass .txReady ∧
      fifoQueueConflictClass .txReady = fifoQueueConflictClass .txComplete := by
  exact ⟨rfl, rfl⟩

/-- WRR arrival, service start and completion share a queue conflict class. -/
theorem wrr_queueMutationConflictCoverage :
    fifoQueueConflictClass .remoteArrival = fifoQueueConflictClass .txReady ∧
      fifoQueueConflictClass .txReady = fifoQueueConflictClass .txComplete := by
  exact ⟨rfl, rfl⟩

/-- RED/ECN enqueue mutation conflicts with service selection at the same queue LP. -/
theorem dropMark_enqueue_conflicts_with_serviceStart :
    fifoQueueConflictClass .remoteArrival = fifoQueueConflictClass .txReady := rfl

/-- A PFC pause/resume arrival conflicts with service eligibility at the gated egress LP. -/
theorem pfc_pauseArrival_conflicts_with_serviceStart :
    fifoQueueConflictClass .remoteArrival = fifoQueueConflictClass .txReady := rfl

namespace DeliveryProbe

/-!
Direct child-contract checks using the times and origin sequences from
`pfc_compiled_executor_accept.csv:24,31,70–71` and
`collective_operations_rail_a2a_ungated_executor_accept.csv:2,26`. LPs are renumbered for this
five-node fixture. LPs 3 and 4 are sibling ports. Both monitor link 1, and LP 4 owns its
reverse link. Only the state and result projections read by these contracts are exercised.
-/

private def sender : NodeDescriptor := ⟨0, .host, 0⟩
private def controller : NodeDescriptor := ⟨3, .switch, 1⟩
private def reverseLink : LinkDescriptor := ⟨2, 4, 2, 8_000_000_000, 0⟩
private def control : RemoteChannel := ⟨3, 2, 2, .remoteArrival, 64, .pfc 1⟩
private def lane : RemoteChannel := ⟨0, 1, 0, .remoteArrival, 133, .stageNotify⟩
private def service : RemoteChannel := ⟨3, 1, 3, .remoteArrival, 1000, .service⟩

private def packet (id : PayloadId) : PacketDescriptor :=
  match id with
  | 0 => ⟨id, 0, 8000, false, .stageNotify⟩
  | 15 => ⟨id, 2, 0, false, .data⟩
  | 48 | 53 => pfcPacketDescriptor id 1 64 ⟨1, 3, true⟩
  | 113 | 123 | 133 => pfcPacketDescriptor id 1 64 ⟨1, 3, false⟩
  | _ => ⟨id, 1, 1000, false, .data⟩

private def image : SimulationImage (fun _ => Unit) :=
  { stopTimeNs := 14000
    nodes := [sender, ⟨1, .host, 1⟩, ⟨2, .switch, 0⟩, controller, ⟨4, .switch, 2⟩]
    stateArena := fun _ => []
    links := [⟨0, 0, 1, 800_000_000_000, 0⟩, ⟨1, 2, 4, 8_000_000_000, 0⟩,
      reverseLink, ⟨3, 3, 1, 8_000_000_000, 0⟩]
    channels := [service, control, { control with source := 4 }, lane,
      ⟨4, 2, 2, .remoteArrival, 1, .service⟩]
    initialEvents := []
    packetIdentity := fun id => (packet id).identity
    initialPacketStore := fun _ => []
    initialNextOriginSeq := fun _ => 0
    payloadBytes := fun id => (packet id).sizeBytes
    physicalSwitch := fun id => if id = 4 then 3 else id
    pfcIngress := fun node id => if node = 3 ∧ id = 5 then some (1, 3) else none
    notifyFlows := [⟨0, 0, 1, 8000⟩] }

/-- Two controllers and ordinary service can share a reverse link and target. -/
theorem sibling_reverse_control :
    control.source ≠ reverseLink.source ∧ UniqueChannelRoutes image ∧
      ChannelsReferenceDirectedLinks image := by
  unfold UniqueChannelRoutes ChannelsReferenceDirectedLinks
  decide

/-- Notify flows may share a host pair, but Rust counts every direct channel on that pair,
even service on a different link (`search` in `executor/src/validate/channel.rs`). -/
theorem notify_pair_uses_exactly_one_lane :
    let direct : RemoteChannel := ⟨0, 1, 4, .remoteArrival, 1, .service⟩
    let pair := { image with links := ⟨4, 0, 1, 8_000_000_000, 0⟩ :: image.links }
    UniqueChannelRoutes { pair with notifyFlows := ⟨2, 0, 1, 4000⟩ :: pair.notifyFlows } ∧
    ¬ UniqueChannelRoutes { pair with channels := direct :: pair.channels } ∧
    ¬ UniqueChannelRoutes { pair with channels := [direct] } ∧
    ¬ UniqueChannelRoutes { pair with channels := [] } := by
  unfold UniqueChannelRoutes
  decide

private def result (kind : NodeKind) (children : List Event)
    (queue : List PayloadId := []) (decisions : List ServiceDecision := []) :
    TransitionResult (fun _ => Unit) kind :=
  { nextState := { privateState := (), serviceQueue := queue,
                   committedService := decisions.map ServiceDecision.packet }
    children, decisions
    packetReferenceIncrements := [], packetReferenceConsumptions := []
    summaryDelta := RunSummary.zero, observedPackets := [], arrivals := [], departures := [] }

private def admission : Event := ⟨⟨5000, 0, 2, 11⟩, 3, .remoteArrival, 5, false⟩
private def pause : Event := ⟨⟨5064, 0, 3, 9⟩, 2, .remoteArrival, 48, false⟩
private def timer : Event := ⟨⟨2001, 1, 0, 4⟩, 0, .pacingTimer, 0, false⟩
private def notify : Event := ⟨⟨2134, 0, 0, 18⟩, 1, .remoteArrival, 0, false⟩
private def ready : Event := ⟨⟨12064, 2, 3, 23⟩, 3, .txReady, 10, false⟩
private def resume : Event := ⟨⟨12128, 0, 3, 24⟩, 2, .remoteArrival, 123, false⟩
private def completion : Event := ⟨⟨13064, 1, 3, 25⟩, 3, .txComplete, 5, false⟩
private def arrival : Event := ⟨⟨13064, 0, 3, 26⟩, 1, .remoteArrival, 5, false⟩

/-- A switch admission can emit PAUSE without a service decision. -/
theorem pause_without_service :
    let r := result .switch [pause] [5]
    ServiceDecisionChildrenMatch image r ∧ OutOfBandChildrenValid image controller admission r ∧
      RemoteChildrenCertified image controller admission r := by
  unfold controller
  decide

/-- The StageNotify lane adds 133 ns, even though serializing 8000 bytes would take only 80 ns. -/
theorem notify_without_service :
    let r := result .host [notify]
    ServiceDecisionChildrenMatch image r ∧ OutOfBandChildrenValid image sender timer r ∧
      RemoteChildrenCertified image sender timer r := by
  unfold sender
  decide

/-- RESUME precedes the selected packet's service pair (`publish` in
`executor/src/scalar/pfc/egress.rs`).
The ready token names packet 10 while packet 5 is the selected packet. -/
theorem resume_with_service :
    let r := result .switch [resume, completion, arrival] [] [⟨3, ready.key, 5, true⟩]
    ServiceDecisionChildrenMatch image r ∧ OutOfBandChildrenValid image controller ready r ∧
      RemoteChildrenCertified image controller ready r := by
  unfold controller
  decide

private def rekey (e : Event) (seq : Nat) : Event :=
  { e with key := { e.key with originSeq := seq } }

/-- All three orders allocate contiguous keys and the PFC payload matching its
own sequence. Only RESUME, completion, arrival uses the switch's actual order
(`publish` in `executor/src/scalar/pfc/egress.rs`, `deliver` in
`executor/src/scalar/pfc/threshold.rs`). -/
theorem resume_order :
    let ordered := result .switch [resume, completion, arrival] [] [⟨3, ready.key, 5, true⟩]
    let late := { ordered with children := [rekey completion 24, rekey arrival 25,
      { rekey resume 26 with payload := 133 }] }
    let swapped := { ordered with children := [resume, rekey arrival 25, rekey completion 26] }
    ChildrenUseOriginSequence 3 24 ordered.children ∧
    ChildrenUseOriginSequence 3 24 late.children ∧
    ChildrenUseOriginSequence 3 24 swapped.children ∧
    OutOfBandChildrenValid image controller ready ordered ∧
    ServiceDecisionChildrenMatch image late ∧ RemoteChildrenCertified image controller ready late ∧
    ¬ OutOfBandChildrenValid image controller ready late ∧
    ¬ OutOfBandChildrenValid image controller ready swapped := by
  unfold controller
  refine ⟨?_, ?_, ?_, by decide⟩ <;>
    simp [ChildrenUseOriginSequence, result, rekey, resume, completion, arrival]

/-- PAUSE precedes the optional local wakeup (`publish` in
`executor/src/scalar/pfc/egress.rs`). StageNotify precedes a released compute timer
(`host_notify_timer` in `executor/src/scalar/host.rs`). -/
theorem control_before_local_successor :
    let wake : Event := ⟨⟨5000, 2, 3, 10⟩, 3, .txReady, 5, false⟩
    let compute : Event := ⟨⟨2401, 1, 0, 19⟩, 0, .pacingTimer, 15, false⟩
    let ordered := result .switch [pause, wake] [5]
    let late := result .switch [rekey wake 9, { rekey pause 10 with payload := 53 }] [5]
    let released := result .host [notify, compute]
    let reversed := result .host [rekey compute 18, rekey notify 19]
    ChildrenUseOriginSequence 3 9 ordered.children ∧
    ChildrenUseOriginSequence 3 9 late.children ∧
    ChildrenUseOriginSequence 0 18 released.children ∧
    ChildrenUseOriginSequence 0 18 reversed.children ∧
    OutOfBandChildrenValid image controller admission ordered ∧
    RemoteChildrenCertified image controller admission late ∧
    ¬ OutOfBandChildrenValid image controller admission late ∧
    OutOfBandChildrenValid image sender timer released ∧
    RemoteChildrenCertified image sender timer reversed ∧
    ¬ OutOfBandChildrenValid image sender timer reversed := by
  unfold controller sender
  refine ⟨?_, ?_, ?_, ?_, by decide⟩ <;>
    simp [ChildrenUseOriginSequence, result, rekey, pause, notify]

/-- The imported key 22 fits below cursor 24. Payload 123 belongs to switch 3
at sequence 24, so the same cursor fails. Raising it or using the old ID 113
restores the reservation. A pin at a different LP reserves its ID too
(`owned` and `origin` in `executor/src/validate/pfc/reserve.rs`). -/
theorem imported_payload_reservation :
    let imported := fun p =>
      let prior : Event := ⟨⟨12127, 0, 3, 22⟩, 2, .remoteArrival, p, false⟩
      { image with initialEvents := [ready, prior], initialNextOriginSeq := fun _ => 24
                   initialPacketStore := fun n =>
                     if n = 2 then [⟨image.packetIdentity p, [.pendingEvent prior.key]⟩] else [] }
    let r := result .switch [resume, completion, arrival] [] [⟨3, ready.key, 5, true⟩]
    let collision := imported resume.payload
    InitialOriginSequencesReserved (imported 113) ∧
    InitialOriginSequencesReserved { collision with initialNextOriginSeq := fun _ => 25 } ∧
    OutOfBandChildrenValid collision controller ready r ∧
    RemoteChildrenCertified collision controller ready r ∧
    ¬ InitialOriginSequencesReserved collision ∧
    ¬ InitialOriginSequencesReserved
      { imported 113 with pinnedPayloads := fun n => if n = 2 then [128] else [] } := by
  unfold InitialOriginSequencesReserved controller
  decide

/-- Each rejected mutation has a matching valid control. The sibling lane,
PAUSE without service and the notify delay must themselves be accepted. -/
theorem invalid_controls_rejected :
    ChannelLinkValid image control reverseLink ∧
    ¬ ChannelLinkValid { image with physicalSwitch := id } control reverseLink ∧
    ¬ ChannelLinkValid image { control with target := 1 } reverseLink ∧
    UniqueChannelRoutes image ∧
    ¬ UniqueChannelRoutes { image with channels := [service, service] } ∧
    ¬ UniqueChannelRoutes { image with channels := service :: image.channels } ∧
    OutOfBandChildrenValid image controller admission (result .switch [pause] [5]) ∧
    ¬ OutOfBandChildrenValid image controller admission (result .switch [pause]) ∧
    ServiceDecisionChildrenMatch image (result .switch [pause] [5]) ∧
    ¬ ServiceDecisionChildrenMatch image (result .switch [arrival]) ∧
    OutOfBandChildrenValid image sender timer (result .host [notify]) ∧
    ¬ OutOfBandChildrenValid image sender timer (result .host [{ notify with target := 2 }]) ∧
    RemoteChildrenCertified image sender timer (result .host [notify]) ∧
    ¬ RemoteChildrenCertified image sender timer
      (result .host [{ notify with key := { notify.key with timeNs := 2135 } }]) := by
  unfold UniqueChannelRoutes controller sender
  decide

end DeliveryProbe

end DaysExecutor
