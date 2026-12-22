import DaysExecutor.Transition

namespace DaysExecutor

/-- A received copy brings its own bit. A ready token names a wakeup, so it
does not contribute its payload's CE to the packet the scheduler selects
(`host_service` in `executor/src/scalar/host.rs`, `serve` in
`executor/src/scalar/switch.rs`). -/
def incomingMark (event : Event) (before : RoleState State kind) (p : PayloadId) : Bool :=
  before.marked.contains p || (event.payload == p && event.ecnMarked)

/-- Only a data packet admitted to the receiving switch may acquire CE.
This constrains the effect of the AQM decision, independently of which
policy chooses it (`decide` in `executor/src/scalar/queue.rs`, `decided` in
`executor/src/scalar/record.rs`). -/
def MarkableAdmission (image : SimulationImage State) (node : NodeDescriptor)
    (event : Event) (result : TransitionResult State node.kind) (p : PayloadId) : Prop :=
  node.kind = .switch ∧ event.kind = .remoteArrival ∧ event.payload = p ∧
    (image.packetIdentity p).kind = .data ∧ p ∈ result.nextState.serviceQueue ∧
    (∀ record ∈ result.arrivals, record.arrival.disposition = .admitted)

/-- The echo of a DCTCP receiver (RFC 8257 §3.2): a host that receives a marked
data packet creates, in the same event, a new feedback packet of the same flow
with the bit set (`reply` in `executor/src/scalar/tcp.rs`). It is not a congestion mark:
`MarkableAdmission` covers data at a switch only, and this covers feedback at a
host only. It permits the echo; that DCTCP requires it belongs to the TCP row. -/
def EchoedMark (image : SimulationImage State) (node : NodeDescriptor)
    (event : Event) (before : RoleState State node.kind) (result : TransitionResult State node.kind) (p : PayloadId) : Prop :=
  node.kind = .host ∧ event.kind = .remoteArrival ∧ event.ecnMarked = true ∧
    (image.packetIdentity event.payload).kind = .data ∧
    (image.packetIdentity p).kind = .feedback ∧
    (image.packetIdentity p).flow = (image.packetIdentity event.payload).flow ∧
    p ∉ before.wireCopies ∧ p ∈ result.nextState.serviceQueue

/-- A completion and a service arrival carry the selected packet's snapshot.
PFC and StageNotify packets have no mark. A timer never inherits
one, even when it shares a payload ID with a marked wire attempt
(`host_tx_ready` in `executor/src/scalar/host.rs`, `launch` in
`executor/src/scalar/switch.rs`, `RemoteEnvelope` in `executor/src/cpu.rs`). -/
def emittedMark (before : RoleState State kind) (child : Event) : Bool :=
  (child.kind == .remoteArrival || child.kind == .txComplete) &&
    before.marked.contains child.payload

/-- One local contribution to the Full observation map, before the global
payload-wise OR (`observe` in `executor/src/scalar/record.rs`, `install_local_result` in
`executor/src/cpu.rs`).
A simultaneous upstream completion can still have the pre-hop snapshot. -/
def observedMark (event : Event) (before after : RoleState State kind)
    (p : PayloadId) : Bool :=
  incomingMark event before p || after.marked.contains p

/-- Check the packet path at the point a handler result is applied. A mark
can be removed from local state only when the wire copy leaves that LP. -/
def WireEffectsValid (image : SimulationImage State) (node : NodeDescriptor)
    (event : Event) (before : RoleState State node.kind)
    (result : TransitionResult State node.kind) : Prop :=
  EventMarkValid image event ∧
    (event.kind = .txComplete → event.ecnMarked = before.marked.contains event.payload) ∧
    LocalMarksValid image before ∧
    LocalMarksValid image result.nextState ∧
    (∀ p ∈ result.nextState.wireCopies, incomingMark event before p = true →
      p ∈ result.nextState.marked) ∧
    (∀ p ∈ result.nextState.marked, incomingMark event before p = true ∨
      MarkableAdmission image node event result p ∨ EchoedMark image node event before result p) ∧
    (∀ child ∈ result.children, child.ecnMarked = emittedMark before child) ∧
    (∀ packet ∈ result.observedPackets,
      packet.ecnMarked = observedMark event before result.nextState packet.id)

instance (image : SimulationImage State) (node : NodeDescriptor) (event : Event)
    (result : TransitionResult State node.kind) (p : PayloadId) :
    Decidable (MarkableAdmission image node event result p) := by
  unfold MarkableAdmission; infer_instance

instance (image : SimulationImage State) (node : NodeDescriptor) (event : Event)
    (before : RoleState State node.kind) (result : TransitionResult State node.kind)
    (p : PayloadId) : Decidable (EchoedMark image node event before result p) := by
  unfold EchoedMark; infer_instance

instance (image : SimulationImage State) (node : NodeDescriptor) (event : Event)
    (before : RoleState State node.kind) (result : TransitionResult State node.kind) :
    Decidable (WireEffectsValid image node event before result) := by
  unfold WireEffectsValid EventMarkValid LocalMarksValid
  infer_instance

/-- The default unmarked case used by the existing concrete scheduler instances. -/
theorem WireEffectsValid.unmarked {image : SimulationImage State} {node : NodeDescriptor}
    {event : Event} {before : RoleState State node.kind} {result : TransitionResult State node.kind}
    (he : event.ecnMarked = false) (hb : before.marked = []) (ha : result.nextState.marked = [])
    (hc : ∀ child ∈ result.children, child.ecnMarked = false)
    (ho : ∀ packet ∈ result.observedPackets, packet.ecnMarked = false) :
    WireEffectsValid image node event before result := by
  simp [WireEffectsValid, EventMarkValid, LocalMarksValid, incomingMark, emittedMark, observedMark,
    he, hb, ha]
  exact ⟨hc, ho⟩

namespace WireEffectsValid

variable {image : SimulationImage State} {node : NodeDescriptor} {event : Event}
    {before : RoleState State node.kind} {result : TransitionResult State node.kind}
    {p : PayloadId}

/-- Any resident copy retains its bit across a queue mutation or commitment.
The same holds for a just-received copy that enters the queue. -/
theorem retained (h : WireEffectsValid image node event before result)
    (hmem : p ∈ result.nextState.wireCopies)
    (hce : p ∈ before.marked ∨ event.payload = p ∧ event.ecnMarked = true) :
    p ∈ result.nextState.marked := by
  apply h.2.2.2.2.1 p hmem
  simpa [incomingMark] using hce

/-- A mark that did not come in is a switch's congestion mark or a host's echo. -/
theorem new_mark (h : WireEffectsValid image node event before result)
    (hmem : p ∈ result.nextState.marked) (hf : incomingMark event before p = false) :
    MarkableAdmission image node event result p ∨ EchoedMark image node event before result p :=
  (h.2.2.2.2.2.1 p hmem).resolve_left (by simp [hf])

/-- A new transmission attempt cannot copy CE from a sender seed. TCP and RoCE
allocate new IDs even for retransmissions (`Source::data` in `executor/src/scalar/tcp.rs`,
`data` in `executor/src/scalar/qp.rs`).
Only data is meant: a new DCTCP acknowledgment can be marked (`EchoedMark`). -/
theorem fresh_unmarked (h : WireEffectsValid image node event before result)
    (data : (image.packetIdentity p).kind = .data)
    (hf : p ∉ before.marked) (hne : event.payload ≠ p) :
    p ∉ result.nextState.marked ∧
      ∀ packet ∈ result.observedPackets, packet.id = p → packet.ecnMarked = false := by
  have incoming : incomingMark event before p = false := by simp [incomingMark, hf, hne]
  have clear : p ∉ result.nextState.marked := by
    intro hm
    rcases h.new_mark hm incoming with mark | echo
    · exact hne mark.2.2.1
    · exact absurd (data.symm.trans echo.2.2.2.2.1) (by decide)
  refine ⟨clear, ?_⟩
  intro packet hm hp
  rw [h.2.2.2.2.2.2.2 packet hm, observedMark, hp, incoming]
  simp [clear]

/-- The selected wire copy, independent of the ready token, controls both outputs. -/
theorem service_snapshot (h : WireEffectsValid image node event before result)
    {child : Event} (hc : child ∈ result.children)
    (hk : child.kind = .txComplete ∨ child.kind = .remoteArrival) :
    child.ecnMarked = true ↔ child.payload ∈ before.marked := by
  rw [h.2.2.2.2.2.2.1 child hc]
  rcases hk with hk | hk <;> simp [emittedMark, hk]

/-- Even after a terminal delivery releases the last owner, a Full observation
of the received payload must retain the received mark. -/
theorem delivery_marked (h : WireEffectsValid image node event before result)
    (he : event.ecnMarked = true) {packet : PacketDescriptor}
    (hm : packet ∈ result.observedPackets) (hid : packet.id = event.payload) :
    packet.ecnMarked = true := by
  rw [h.2.2.2.2.2.2.2 packet hm]
  simp [observedMark, incomingMark, he, hid]

end WireEffectsValid

end DaysExecutor
