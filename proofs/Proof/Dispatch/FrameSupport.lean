import Proof.Dispatch.HostBuilds
import Proof.Dispatch.Scope

/-! # The two uses of sender history at a wake

A Falcon call builds a packet from the sender table. It may also replace a
live deadline. Other senders leave the timer buffer empty on this path.
The queue owner still has to find the requested event before removal. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm ServiceProof Sizes

variable {image : SimulationImage (family (Role Kept))} {net : RustTime.image.SimulationImage}
  {marks : Mark} {cut : Option Nat} {before : MachineState (family (Role Kept))}
  {s : RustTime.image.HostState} {g : RustTime.image.FlowGeneratorState} {a : Raw} {slot : Nat} {place : Usize}

/-- Obligations for the sender at this position, in the state before the wake. -/
structure FrameSupport (image : SimulationImage (family (Role Kept))) (net : RustTime.image.SimulationImage)
    (before : MachineState (family (Role Kept))) (slot : Nat) (a : Raw) (marks : Mark)
    (s : RustTime.image.HostState) (place : Usize) (g : RustTime.image.FlowGeneratorState) : Prop where
  prepare : ∀ {class' blank out link count token o port cursor},
    Placement net { s with tx_ready_pending := false } a.target a place class' blank out link g count token o port cursor →
      scalar.card.waits g = ok true → Submitted net { s with tx_ready_pending := false } a class' link g count o
  timer : ∀ {class' link count token o port} {write : U64 → RustTime.image.PacketDescriptor → RustTime.image.PacketDescriptor}
      {seq target front due dest next : U64},
    let mid : NodeDescriptor := ⟨a.target.val, .host, slot⟩
    let input := before.localState mid
    let D := Shipment.draft o write input.privateState.rest a place link token port target
    Sending net (erase s) a place class' link g count token o port →
    (∀ t, o.new.deadline = some t → a.key.time_ns.val < t.val) →
    (write a.key.time_ns o.packet).id = o.packet.id →
    (image.packetIdentity o.packet.id.val).kind = .data → (image.packetIdentity o.packet.id.val).flow = g.flow.val →
    o.packet.id.val ∉ input.wireCopies →
    TimerAction image mid (project marks a) input (built image (n := mid) a seq.val input.privateState
      input.serviceQueue input.marked D (servicePair (D.service a front) due dest next))

def Supported (image : SimulationImage (family (Role Kept))) (net : RustTime.image.SimulationImage)
    (marks : Mark) (cut : Option Nat) (before : MachineState (family (Role Kept))) : Prop :=
  ∀ {slot : Nat} {a : Raw} {s : RustTime.image.HostState} {place : Usize} {g : RustTime.image.FlowGeneratorState},
    let mid : NodeDescriptor := ⟨a.target.val, .host, slot⟩
    mid ∈ image.nodes → a.kind = .TxReady →
    IsLeastEligible (FelSpec.Eligible image.stopTimeNs cut) (project marks a) before.pending →
    (before.localState mid).privateState.rest.state = erase s →
    s.generators.val[place.val]? = some g →
    (∃ h₀ ∈ net.host_states.val, ∃ g₀ ∈ h₀.generators.val, fixedOf g₀ = fixedOf g) →
    ∀ h, g.kind = .Falcon h → FrameSupport image net before slot a marks s place g

theorem Supported.ordinary (other : ∀ h ∈ net.host_states.val, ∀ g ∈ h.generators.val, ∀ handle, g.kind ≠ .Falcon handle) :
    Supported image net marks cut before := by
  rintro slot a s place g mid _ _ _ _ _ ⟨h₀, host, g₀, gen, eq⟩ h kind
  have same : (fixedOf g₀).2.isFalcon = true := by rw [eq]; simp [fixedOf, kind, Transport.isFalcon]
  cases src : g₀.kind <;> simp [fixedOf, src, Transport.isFalcon] at same
  exact (other h₀ host g₀ gen _ src).elim

/-- A frame runs in phase two. A timer in phase one must have a strictly later time,
    by the key check on the actual timer batch. -/
theorem sent_later {seq front : U64} {blank mid : Children} {rows : List Recorded}
    {token : event.PayloadId} {tick deadline : Option U64} (phase : a.key.phase.val = 2)
    (batch : Batch a seq blank rows front mid)
    (wires : rows.map Recorded.wire = emits a seq.val (asks a.target token tick deadline)) :
    ∀ t, deadline = some t → a.key.time_ns.val < t.val := by
  rintro t rfl
  let child : Event := ⟨⟨t.val, eventPhase .retransmissionTimeout, a.target.val, seq.val + tick.toList.length⟩,
    a.target.val, .retransmissionTimeout, token.val, false⟩
  have mem : child ∈ ((rows.map Recorded.wire).filter fun c => c.kind == .retransmissionTimeout) := by
    rw [wires, asked_timer]
    exact List.mem_singleton_self _
  obtain ⟨r, belongs, eq⟩ := List.mem_map.mp (List.mem_filter.mp mem).1
  have lt : ∀ (rows : List Recorded) (k : Nat), Keys a k rows → ∀ r ∈ rows, EventProof.key a.key < r.wire.key := by
    intro rows
    induction rows with
    | nil => simp
    | cons head tail ih =>
      intro k keys r mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact keys.1.2.2.2
      · exact ih _ keys.2 r mem
  have later := lt rows _ (batch_result batch).1 r belongs
  rw [eq] at later
  change (EventProof.key a.key).lexLT child.key at later
  simp only [EventKey.lexLT, EventProof.key, child, phase, eventPhase] at later
  omega

theorem Shipment.matches (o : Shipment) (marks : Mark) (a : Raw) (token : event.PayloadId) :
    Request (o.request a.target token) (project marks a) (o.superseded.map fun t => ⟨.roce token.val, t.val⟩) := by
  unfold Shipment.request
  cases o.superseded <;> simp [Request, MatchesRequest, TimerToken.payload, project, wire]

end DispatchProof.HostArm
