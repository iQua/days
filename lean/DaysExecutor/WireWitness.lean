import DaysExecutor.ScalarMaterialization

namespace DaysExecutor

/-- A genuine remote child is transported with the selected payload's bit,
including when the ready token names a different packet. -/
theorem RemoteEnvelope.service_mark_iff
    {image : SimulationImage State} {node : NodeDescriptor} {event : Event}
    {before : RoleState State node.kind} {result : TransitionResult State node.kind}
    (h : WireEffectsValid image node event before result)
    {envelope : RemoteEnvelope} (hcoherent : envelope.Coherent image)
    (hchild : envelope.event ∈ result.children) (hremote : envelope.event.kind = .remoteArrival) :
    envelope.packet.ecnMarked = true ↔ envelope.event.payload ∈ before.marked := by
  rw [hcoherent, PacketIdentity.ecnMarked_toDescriptor]
  exact h.service_snapshot hchild (.inr hremote)

/-- A remote service copies exactly the selected payload's service-time
bit, including a new CE decision at this port. -/
theorem RemoteEnvelope.service_mark_iff_of_wireStep
    {image : SimulationImage State} {node : NodeDescriptor} {event : Event}
    {before : RoleState State node.kind} {result : TransitionResult State node.kind}
    (h : WireStepValid image node event before result)
    {envelope : RemoteEnvelope} (hcoherent : envelope.Coherent image)
    (hchild : envelope.event ∈ result.children) (hremote : envelope.event.kind = .remoteArrival) :
    envelope.packet.ecnMarked = true ↔ envelope.event.payload ∈ before.marked ∨
      MarkableDeparture image node event before result envelope.event.payload ∧
      envelope.event.payload ∈ result.nextState.marked := by
  exact (RemoteEnvelope.service_mark_iff h.1 hcoherent hchild hremote).trans
    (serviceSnapshot_marked_iff _)

namespace WireProbe

/-!
`aqm_roce_acks_compiled_executor_accept.csv:32,96` shows payload 50 entering
LP 9 clear at 47000 ns, then LP 3 marked at 87000 ns. The rows give the two arrival
keys, size and CE decisions. We project the intervening service of this packet,
omitting other traffic. We deliberately use a different wakeup ID to check
selection independence. The second hop to a terminal host is illustrative.
-/

private abbrev Ports : StateFamily := fun _ => Unit
private def port : NodeDescriptor := ⟨9, .switch, 0⟩
private def downstream : NodeDescriptor := ⟨3, .switch, 1⟩
private def receiver : NodeDescriptor := ⟨4, .host, 0⟩
private def packet (p : PayloadId) : PacketIdentity := ⟨p, 1, 1000, .data⟩
private def data := (packet 50).toDescriptor false
private def image : SimulationImage Ports :=
  { stopTimeNs := 95000, nodes := [port, downstream, receiver]
    stateArena := fun _ => [], links := [], channels := [], initialEvents := []
    packetIdentity := packet, initialPacketStore := fun _ => []
    initialNextOriginSeq := fun _ => 0, payloadBytes := fun _ => 1000 }

private def empty {kind : NodeKind} : RoleState Ports kind := ⟨(), [], [], []⟩
private def queued : RoleState Ports .switch := ⟨(), [50], [], [50]⟩
private def busy : RoleState Ports .switch := ⟨(), [], [50], [50]⟩
private def ingress : Event := ⟨⟨47000, 0, 8, 11⟩, 9, .remoteArrival, 50, false⟩
private def wakeup : Event := ⟨⟨79000, 2, 9, 21⟩, 9, .txReady, 49, false⟩
private def complete : Event := ⟨⟨87000, 1, 9, 22⟩, 9, .txComplete, 50, true⟩
private def forwarded : Event := ⟨⟨87000, 0, 9, 23⟩, 3, .remoteArrival, 50, true⟩
private def envelope : RemoteEnvelope := ⟨9, forwarded, data.markEcn⟩

private def receive (node : NodeDescriptor) (e : Event) (next : RoleState Ports node.kind)
    (how : ArrivalDisposition) (trimBytes : Nat := 64) : TransitionResult Ports node.kind :=
  { nextState := next, children := [], decisions := []
    packetReferenceIncrements := stateReferenceIncrements image node empty next
    packetReferenceConsumptions := eventPacketReferences image e
    observedPackets := [data.markEcn], departures := []
    arrivals := [⟨e.key, ⟨50, e.key.timeNs, how⟩⟩]
    summaryDelta := match how with
      | .delivered => { RunSummary.zero with receivedPackets := 1, receivedBytes := data.sizeBytes }
      | .admitted => { RunSummary.zero with admittedPackets := 1, admittedBytes := data.sizeBytes }
      | .dropped => { RunSummary.zero with droppedPackets := 1, droppedBytes := data.sizeBytes }
      | .feedback => { RunSummary.zero with feedbackPackets := 1, feedbackBytes := data.sizeBytes }
      | .trimmed =>
        if node.kind = .switch then
          { RunSummary.zero with admittedPackets := 1, admittedBytes := min trimBytes data.sizeBytes }
        else RunSummary.zero }

example : (receive port ingress queued .trimmed).summaryDelta.admittedBytes = 64 ∧
    (receive receiver forwarded empty .trimmed).summaryDelta = RunSummary.zero := by decide

private def admission := receive port ingress queued .admitted
private def reception := receive downstream forwarded queued .admitted

private def transmit (node : NodeDescriptor) (ready done arrival : Event)
    (before next : RoleState Ports node.kind) : TransitionResult Ports node.kind :=
  { nextState := next, children := [done, arrival]
    decisions := [⟨node.id, ready.key, 50, true⟩]
    packetReferenceIncrements := stateReferenceIncrements image node before next
    packetReferenceConsumptions :=
      eventPacketReferences image ready ++ stateReferenceConsumptions image node before next
    summaryDelta := RunSummary.zero, observedPackets := [], arrivals := [], departures := [] }

private def service := transmit port wakeup complete forwarded queued busy
private def nextReady : Event := ⟨⟨87000, 2, 3, 8⟩, 3, .txReady, 50, false⟩
private def nextDone : Event := ⟨⟨95000, 1, 3, 9⟩, 3, .txComplete, 50, true⟩
private def delivered : Event := ⟨⟨95000, 0, 3, 10⟩, 4, .remoteArrival, 50, true⟩
private def nextService := transmit downstream nextReady nextDone delivered queued busy
private def delivery := receive receiver delivered empty .delivered

/-- The wire path, from setting CE through service and actual envelope transfer
to the next switch, another service, and a terminal observation. -/
theorem marked_then_delivered :
    WireEffectsValid image port ingress empty admission ∧
    WireEffectsValid image port wakeup admission.nextState service ∧
    ServiceDecisionChildrenMatch image service ∧
    wakeup.payload ≠ forwarded.payload ∧
    linkArrivalTimeNs ⟨0, 9, 3, 1_000_000_000, 0⟩ wakeup.key.timeNs data.sizeBytes =
      forwarded.key.timeNs ∧
    RemoteEnvelopesFromStore image port.id
      (holdEmittedChildReferences image port.id service.children [])
      (remoteChildren port.id service.children) [envelope] ∧
    WireEffectsValid image downstream envelope.event empty reception ∧
    WireEffectsValid image downstream nextReady reception.nextState nextService ∧
    ServiceDecisionChildrenMatch image nextService ∧
    WireEffectsValid image receiver delivered empty delivery ∧
    canonicalizeDescriptors ([data] ++ admission.observedPackets ++
      reception.observedPackets ++ delivery.observedPackets) = [data.markEcn] ∧
    canonicalizeDescriptors [data.markEcn, data] = [data.markEcn] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, by decide⟩
  rw [show remoteChildren port.id service.children = [forwarded] by decide]
  simp only [RemoteEnvelopesFromStore, RemoteEnvelope.Coherent]
  decide

/-- CE cannot disappear in the next queue, in the envelope or on delivery,
and a receiving host has no permission to set CE on data. -/
theorem illegal_ce_changes_rejected :
    ¬ WireEffectsValid image port ingress empty
        { admission with arrivals := [⟨ingress.key, ⟨50, 47000, .dropped⟩⟩] } ∧
    ¬ WireEffectsValid image downstream forwarded empty
        { reception with nextState := { queued with marked := [] } } ∧
    ¬ WireEffectsValid image port wakeup queued
        { service with children := [complete, { forwarded with ecnMarked := false }] } ∧
    ¬ RemoteEnvelope.Coherent image { envelope with packet := data } ∧
    ¬ WireEffectsValid image receiver delivered empty { delivery with observedPackets := [data] } ∧
    ¬ WireEffectsValid image receiver { delivered with ecnMarked := false } empty delivery ∧
    ¬ EventMarkValid image { wakeup with ecnMarked := true } := by
  unfold RemoteEnvelope.Coherent EventMarkValid service port
  decide

/-- Payload 60 is the receiver's acknowledgment, on flow 1 or on another flow. -/
private def replies (flow : FlowId) : SimulationImage Ports :=
  { image with packetIdentity := fun p => if p = 60 then ⟨60, flow, 40, .feedback⟩ else packet p }

/-- The LP receives `delivered` and queues packet 60, marked. -/
private def reply (node : NodeDescriptor) (flow : FlowId) (ce : Bool) :
    TransitionResult Ports node.kind :=
  { delivery with
    nextState := ⟨(), [60], [], [60]⟩
    observedPackets := [{ data with ecnMarked := ce }, ⟨60, flow, 40, true, .feedback⟩]
    packetReferenceIncrements := [], packetReferenceConsumptions := [], children := []
    decisions := [], arrivals := [], departures := [], summaryDelta := RunSummary.zero }

/-- A host echoes the mark of the data it receives (RFC 8257 §3.2). It cannot
echo a mark the data lacks, echo on another flow, or mark an acknowledgment it
already holds. A switch neither echoes nor
marks an acknowledgment. -/
theorem echo_is_not_congestion :
    WireEffectsValid (replies 1) receiver delivered empty (reply receiver 1 true) ∧
    ¬ WireEffectsValid (replies 1) receiver { delivered with ecnMarked := false } empty
        (reply receiver 1 false) ∧
    ¬ WireEffectsValid (replies 2) receiver delivered empty (reply receiver 2 true) ∧
    ¬ WireEffectsValid (replies 1) receiver delivered ⟨(), [60], [], []⟩ (reply receiver 1 true) ∧
    ¬ WireEffectsValid (replies 1) downstream { delivered with target := 3 } empty
        (reply downstream 1 true) ∧
    ¬ WireEffectsValid (replies 1) port { ingress with payload := 60 } empty
        { admission with nextState := ⟨(), [60], [], [60]⟩
                         observedPackets := [⟨60, 1, 40, true, .feedback⟩] } := by
  decide

/-- At import, a remote arrival and its transmission completion must agree.
A ready token alone cannot supply the mark. -/
theorem initial_siblings :
    let imported := { image with
      initialEvents := [forwarded, complete, wakeup]
      initialCE := fun id => id == 50 }
    InitialMarksValid imported ∧
      ¬ InitialMarksValid { imported with
        initialEvents := [forwarded, { complete with ecnMarked := false }] } := by
  constructor
  · unfold InitialMarksValid EventMarkValid LocalMarksValid
    exact ⟨by decide, (fun kind => by cases kind <;> decide), by decide⟩
  · intro h
    exact (by decide : true ≠ false) (h.siblings (first := forwarded)
      (second := { complete with ecnMarked := false }) (by decide) (by decide)
      rfl rfl rfl)

/-- A live CE-marked copy wins over the shorter unacknowledged suffix. When
the wire copy has gone, the suffix alone is clear. A retry uses its own ID. -/
theorem retransmission_keeps_identity :
    let suffix := { data.identity with sizeBytes := 600 }
    let retry := { suffix with id := 51 }
    data.markEcn.identity = data.identity ∧
      residentDescriptors [data.identity] [50] [suffix] = [data.markEcn] ∧
      residentDescriptors [] [50] [suffix] = [suffix.toDescriptor false] ∧
      residentDescriptors [data.identity, retry] [50] [suffix] =
        [data.markEcn, retry.toDescriptor false] ∧
      canonicalizeDescriptors [data, retry.toDescriptor false, data.markEcn] =
        [data.markEcn, retry.toDescriptor false] := by
  decide

private def snapshot (pending : List Event) : MachineState Ports :=
  { localState := fun _ => empty
    packetStore := fun n => installChildDescriptorsFor image n.id pending []
    pending, summary := RunSummary.zero, observedPackets := [], departures := [], arrivals := []
    nextOriginSeq := fun _ => 0, allocatedKeys := [], emissions := [] }

private def tcpImage (segments : List TcpSegment) : SimulationImage Ports :=
  { image with
    tcpAttempt := fun _ => some 0
    tcpSegments := fun n _ => if n.id = 4 then segments else [] }

private def token := { wakeup with payload := 50 }

private local instance (k : NodeKind) (e : EventKind) : Decidable (roleSupports k e) := by
  cases k <;> cases e <;> unfold roleSupports <;> infer_instance

/-- At the 5 ns stop in the two-host projection of `ready_token_and_remote_arrival_image` in
`executor/tests/safe_horizon_rounds.rs`, move the wakeup to
6 ns. In Scalar, delivery at 4 ns consumes the last physical copy of packet 0. The
pending owner survives and the observation keeps its CE bit. -/
theorem delivered_before_wakeup (ce : Bool) :
    let source : NodeDescriptor := ⟨0, .host, 0⟩
    let sink : NodeDescriptor := ⟨1, .host, 1⟩
    let arrived : Event := ⟨⟨4, 0, 0, 1⟩, 1, .remoteArrival, 0, ce⟩
    let wake : Event := ⟨⟨6, 2, 0, 2⟩, 0, .txReady, 0, false⟩
    let p : PayloadId → PacketIdentity := fun id => ⟨id, 0, 1, .data⟩
    let im := { image with
      nodes := [source, sink], stopTimeNs := 5, initialEvents := [arrived, wake]
      initialNextOriginSeq := fun n => if n = 0 then 3 else 0
      packetIdentity := p, payloadBytes := fun _ => 1, initialCE := fun id => id == 0 && ce }
    let start := { snapshot im.initialEvents with
      localState := fun n => { empty with serviceQueue := if n = source then [2] else [] }
      nextOriginSeq := im.initialNextOriginSeq, allocatedKeys := im.initialEvents.map Event.key
      packetStore := fun n => installChildDescriptorsFor im n.id im.initialEvents
        (if n = source then [⟨p 2, [.queueEntry 0 2]⟩] else []) }
    let receipt : TransitionResult Ports .host :=
      { nextState := empty, children := [], decisions := [], departures := []
        packetReferenceIncrements := [], packetReferenceConsumptions := eventPacketReferences im arrived
        summaryDelta := { RunSummary.zero with receivedPackets := 1, receivedBytes := 1 }
        observedPackets := [(p 0).toDescriptor ce], arrivals := [⟨arrived.key, ⟨0, 4, .delivered⟩⟩] }
    let cut := materializeScalarResult im sink arrived receipt start
    let view := projectRunResult im cut
    MachineWellFormed im start ∧ WireEffectsValid im sink arrived empty receipt ∧
      MachineWellFormed im cut ∧
      (projectRunResult im start).residentPackets =
        [(p 0).toDescriptor ce, (p 2).toDescriptor false] ∧
      (cut.packetStore source).map PacketStoreEntry.descriptor = [p 0, p 2] ∧
      view.pendingEvents = [wake] ∧ view.observedPackets = [(p 0).toDescriptor ce] ∧
      view.residentPackets = [(p 2).toDescriptor false] := by
  cases ce <;> refine ⟨?_, by decide, ?_, by decide⟩
  all_goals
    unfold MachineWellFormed CanonicalPending DescriptorStoreCoherent DescriptorStoreSorted
    decide

/-- Add an unarmed imported timeout to the same two-host cut. At 5 ns the
modeled source holds IDs 0 and 2. Scalar exports only the queued packet 2
for either CE value (`terminal` in `executor/src/scalar/residency.rs`, `resumable_packets` in
`executor/src/scalar.rs`). -/
theorem imported_timeout_after_delivery (ce : Bool) :
    let arrived : Event := ⟨⟨4, 0, 0, 1⟩, 1, .remoteArrival, 0, ce⟩
    let wake : Event := ⟨⟨6, 2, 0, 2⟩, 0, .txReady, 0, false⟩
    let timeout : Event := ⟨⟨7, 1, 0, 3⟩, 0, .retransmissionTimeout, 0, false⟩
    let p : PayloadId → PacketIdentity := fun id => ⟨id, 0, 1, .data⟩
    let im := { image with
      nodes := [⟨0, .host, 0⟩, ⟨1, .host, 1⟩], stopTimeNs := 5
      initialEvents := [arrived, wake, timeout]
      initialNextOriginSeq := fun n => if n = 0 then 4 else 0
      packetIdentity := p, payloadBytes := fun _ => 1, initialCE := fun id => id == 0 && ce }
    InitialKeysCanonical im ∧ InitialOriginSequencesReserved im ∧
      pendingOwnedReferencesFor im 0 [wake, timeout] = [ownedEventReference im wake] ∧
      gatherResidents im im.initialEvents [p 0, p 2, p 0] [2] [] [] =
        [(p 0).toDescriptor ce, (p 2).toDescriptor false] ∧
      gatherResidents im [wake, timeout] [p 0, p 2] [2] [] [] = [(p 2).toDescriptor false] := by
  unfold InitialKeysCanonical InitialOriginSequencesReserved
  cases ce <;> decide

/-- The same non-TCP ID can be retained independently of a wakeup by an
import pin or by a real placement. A pacer's payload also stays resident. -/
theorem independent_packet_holds :
    let pinned := { image with
      pinnedPayloads := fun n => if n = 9 then [50] else []
      initialCE := fun p => p == 50 }
    let tick : Event := ⟨⟨79000, 1, 4, 21⟩, 4, .pacingTimer, 50, false⟩
    (projectRunResult image (snapshot [token])).residentPackets = [] ∧
      (projectRunResult pinned (snapshot [token])).residentPackets = [data.markEcn] ∧
      (projectRunResult image (snapshot [token, forwarded])).residentPackets = [data.markEcn] ∧
      (projectRunResult image (snapshot [tick])).residentPackets = [data] := by
  decide

/-- A pending wakeup does not list its packet. Only a live copy or an unacknowledged segment
does (`resumable_packets` in `executor/src/scalar.rs`). -/
theorem wakeup_lists_nothing :
    let suffix := { packet 50 with sizeBytes := 600 }
    let matching := tcpImage [⟨400, suffix⟩]
    (projectRunResult matching (snapshot [token])).residentPackets = [suffix.toDescriptor false] ∧
      (projectRunResult (tcpImage []) (snapshot [token])).residentPackets = [] ∧
      (projectRunResult matching (snapshot [token, forwarded])).residentPackets = [data.markEcn] := by
  decide

/-- An imported orphan is still resident with its initial CE, even with
no temporary packet holders (`share_all` in `executor/src/cpu/start.rs`). -/
theorem marked_orphan :
    let imported := { image with
      pinnedPayloads := fun n => if n = 9 then [50] else []
      initialCE := fun p => p == 50 }
    (projectRunResult imported (snapshot [])).residentPackets = [data.markEcn] := by
  decide

end WireProbe

end DaysExecutor
