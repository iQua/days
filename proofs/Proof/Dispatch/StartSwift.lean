import Proof.Dispatch.StartArms
import Proof.Dispatch.FalconData
import Proof.Dispatch.SwiftPaces
import Proof.Dispatch.SwiftTokens

/-! # The start of a run with Swift

The Swift arms of a host ask three things of a run.

* The host store has the delay tables of the Swift pairs (`Still.scaled`). The start proves it (`built_lists`,
  [SwiftStore.lean](SwiftStore.lean)), and no call writes these tables (`Still.lists`).
* The packet of each drain timer is a timer packet (`Passed.drain_tokens`).
* Each timer packet is loaded, and is one of RoCE or Swift (`Launch.swift_loaded`). -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly
open HostArm (kindOf states DrainTokens AckTokens receiversOf)

variable {HeapT M A Y : Type} [Ord M] {im : Image} {l : Launch HeapT M A Y} {mode : scalar.ObservationMode} {x : State}

/-- **The validator found the packet of each drain timer** (`validate_receiver_drain`). -/
def Drained (im : Image) : Prop :=
  ∀ h ∈ im.host_states.val, ∀ r ∈ (receiversOf h).swift,
    ∃ d ∈ im.initial_packets.val, d.id = r.drain_timer_payload ∧ d.kind = .SwiftDrainTimer

/-- **The packet of each drain timer of the image is a timer packet.** -/
theorem Drained.known {via : Wiring.Choices} (drained : Drained l.im) (p : Passed l.im via) (start : Starts l.im mode l.x)
    (whole : ∀ t : SwitchArm.Facts, l.fits t → t.kind ≠ .roceTrimmed) :
    ∀ h ∈ l.im.host_states.val, ∀ r ∈ (receiversOf h).swift,
      (l.setting.image.packetIdentity r.drain_timer_payload.val).kind = .rocePacingTimer := by
  intro h host r mem
  obtain ⟨d, declared, id, kind⟩ := drained h host r mem
  have ticks : kindOf d.kind = .rocePacingTimer := by rw [kind]; rfl
  have known := (p.imports (sides := l.sides) (SPRAY := l.SPRAY) (facts := l.fits) start whole (log := l.log)).packets d
    (Senders.token_imported declared ticks)
  rw [← id]
  rw [originalOf_intact (by rw [ticks]; decide)] at known
  exact (congrArg DaysExecutor.PacketIdentity.kind known).trans ticks

/-- **`DrainTokens` of the run.** No call changes the packet that a receiver has for its timer. -/
theorem Passed.drain_tokens {via : Wiring.Choices} (p : Passed l.im via) (start : Starts l.im mode l.x) (drained : Drained l.im)
    (whole : ∀ t : SwitchArm.Facts, l.fits t → t.kind ≠ .roceTrimmed)
    {reached : Reached HostArm.Kept} (still : ∀ {x m}, reached x m → HostArm.Still l.im x) :
    DrainTokens l.setting.image reached := by
  intro x m slot s there host r mem
  have same := congrArg (·[slot]?) (still there).replies
  simp only [HostArm.others, List.getElem?_map, List.getElem?_mapIdx, host, Option.map_some] at same
  obtain ⟨s0, first, eq⟩ := Option.map_eq_some_iff.mp same.symm
  have eq : (receiversOf s0).swift.map (·.drain_timer_payload) = (receiversOf s).swift.map (·.drain_timer_payload) :=
    congrArg (·.2.1) eq
  obtain ⟨r0, inside, eq'⟩ := List.mem_map.mp (eq ▸ List.mem_map_of_mem mem :
    r.drain_timer_payload ∈ (receiversOf s0).swift.map (·.drain_timer_payload))
  exact eq' ▸ drained.known p start whole s0 (List.mem_of_getElem? first) r0 inside

/-- **The validator found the packet of each Falcon ACK timer** (`validate::falcon::ack_token`). -/
def Acked (im : Image) : Prop :=
  ∀ h ∈ im.host_states.val, ∀ r ∈ (receiversOf h).falcon,
    ∃ d ∈ im.initial_packets.val, d.id = r.2.ack_timer_payload ∧ d.kind = .FalconAckTimer

/-- **The packet of each Falcon ACK timer of the image is a timer packet.** -/
theorem Acked.known {via : Wiring.Choices} (acked : Acked l.im) (p : Passed l.im via) (start : Starts l.im mode l.x)
    (whole : ∀ t : SwitchArm.Facts, l.fits t → t.kind ≠ .roceTrimmed) :
    ∀ h ∈ l.im.host_states.val, ∀ r ∈ (receiversOf h).falcon,
      (l.setting.image.packetIdentity r.2.ack_timer_payload.val).kind = .rocePacingTimer := by
  intro h host r mem
  obtain ⟨d, declared, id, kind⟩ := acked h host r mem
  have ticks : kindOf d.kind = .rocePacingTimer := by rw [kind]; rfl
  have known := (p.imports (sides := l.sides) (SPRAY := l.SPRAY) (facts := l.fits) start whole (log := l.log)).packets d
    (Senders.token_imported declared ticks)
  rw [← id]
  rw [originalOf_intact (by rw [ticks]; decide)] at known
  exact (congrArg DaysExecutor.PacketIdentity.kind known).trans ticks

/-- **`AckTokens` of the run.** No call changes the packet that a receiver has for its timer. -/
theorem Passed.ack_tokens {via : Wiring.Choices} (p : Passed l.im via) (start : Starts l.im mode l.x) (acked : Acked l.im)
    (whole : ∀ t : SwitchArm.Facts, l.fits t → t.kind ≠ .roceTrimmed)
    {reached : Reached HostArm.Kept} (still : ∀ {x m}, reached x m → HostArm.Still l.im x) :
    AckTokens l.setting.image reached := by
  intro x m slot s there host r mem
  have same := congrArg (·[slot]?) (still there).replies
  simp only [HostArm.others, List.getElem?_map, List.getElem?_mapIdx, host, Option.map_some] at same
  obtain ⟨s0, first, eq⟩ := Option.map_eq_some_iff.mp same.symm
  have eq : (receiversOf s0).falcon.map (·.2.ack_timer_payload) = (receiversOf s).falcon.map (·.2.ack_timer_payload) :=
    congrArg (·.2.2) eq
  obtain ⟨r0, inside, eq'⟩ := List.mem_map.mp (eq ▸ List.mem_map_of_mem mem :
    r.2.ack_timer_payload ∈ (receiversOf s0).falcon.map (·.2.ack_timer_payload))
  exact eq' ▸ acked.known p start whole s0 (List.mem_of_getElem? first) r0 inside

/-- The packets that carry a timer in a run with Swift: the tokens of a RoCE and of a Swift
    pair, the packet of a drain timer, and the packet of BBR's departure events. -/
def Swiftly (kind : image.PacketKind) : Prop :=
  kind = .RocePacingTimer ∨ kind = .SwiftPacingTimer ∨ kind = .SwiftDrainTimer ∨
    kind = .FalconPacingTimer ∨ kind = .FalconAckTimer ∨ kind = .TcpPacingTimer

omit [Ord M] in
/-- **The run starts with each timer packet**, one of RoCE or Swift. `plain` says that an image
    with Swift has no token of HPCC. -/
theorem Launch.swift_loaded (start : Starts l.im mode l.x) (fits : l.fits = Edges.Fits l.im)
    (plain : ∀ d ∈ l.im.initial_packets.val, d.kind ≠ .HpccPacingTimer) (p : Nat)
    (token : (l.setting.image.packetIdentity p).kind = .rocePacingTimer) :
    ∃ u, l.setting.values.loaded p = some u ∧ Swiftly u.2.kind := by
  refine start.tokens (Launch.unmade fits) (fun d mem is => ?_) p token
  have other := plain d mem
  cases kind : d.kind <;> simp_all [kindOf, Swiftly]

omit [Ord M] in
/-- The validator found the precise token of each Falcon handle, and the
    initial store contains that same descriptor. -/
theorem Launch.falcon_pins (start : Starts l.im mode l.x) (tokens : Tokens l.im) :
    HostArm.FalconPins l.im l.setting.values.loaded := by
  intro s host g gen h kind
  obtain ⟨d, mem, id, _, tag, pin⟩ :=
    tokens s host g gen h.pacing_timer_payload (by simp [tokenOf, kind])
  obtain ⟨e, stored, rfl⟩ := start.stored (Senders.token_imported mem tag)
  obtain ⟨_, _, live⟩ := start.entry stored
  refine ⟨(e.sourceTime, e.descriptor), ?_, pin h kind⟩
  rw [← id]
  change content l.x e.descriptor.id.val = _
  simp [content, stored, live]

end DispatchProof.Start
