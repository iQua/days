import Proof.Dispatch.OnSpec.HostService
import Proof.Dispatch.OnSpec.HostTurn
import Proof.Dispatch.SwiftStamp

/-! # The transmitter of a host in a run with Swift

The card picks a sender or the queue as in a run without Swift. A Swift packet that leaves then gets its departure time (`Stamps`), as
`Swift/Spec.lean` says: `T1` in data, and the time that an answer waited at the receiver. No concrete case is checked. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open SwiftProof (feedbackHeaderOf dataHeaderOf ackMetaValidNat)

/-- What the specification makes of a header: the new one, or the old one if it refuses. A stamped header is refused. -/
def stampedBy {H : Type} (old : H) : Except SwiftSpec.Refusal H → H
  | .ok new => new
  | .error _ => old

/-- **The packet `d'` is `d` with the departure time of the specification.** Only Swift data or the reply of Swift or Falcon changes. For
    an answer this holds if the reserved bits of the header are zero, as the receiver makes them. -/
def Stamps (now : U64) (d d' : image.PacketDescriptor) : Prop :=
  d'.id = d.id ∧ d'.flow = d.flow ∧ d'.size_bytes = d.size_bytes ∧ d'.ecn_marked = d.ecn_marked ∧
    (∀ h, d.kind = .SwiftData h → ∃ h', d'.kind = .SwiftData h' ∧
      dataHeaderOf h' = stampedBy (dataHeaderOf h) (SwiftSpec.stampDataDeparture (dataHeaderOf h) now.val)) ∧
    (∀ said h, Into.SwiftSays d.kind said h → ∃ h', Into.SwiftSays d'.kind said h' ∧ (ackMetaValidNat h.meta.val = true →
      ackMetaValidNat h'.meta.val = true ∧ feedbackHeaderOf said h' = stampedBy (feedbackHeaderOf said h) (SwiftSpec.stampFeedbackDeparture (feedbackHeaderOf said h) now.val))) ∧
    (∀ said h, Into.FalconSays d.kind said h → d'.kind = departedAt now d.kind) ∧
    ((∀ h, d.kind ≠ .SwiftData h) → (∀ said h, ¬Into.SwiftSays d.kind said h) → (∀ said h, ¬Into.FalconSays d.kind said h) → d' = d)

/-- The stamp of an answer. -/
private theorem feedback_stamp (said : swift.SwiftFeedbackKind) {h : image.SwiftAckHeader} {now : U64} :
    ∃ h', (match (swift.stamp_feedback_departure h now).match with | .ok (.Ok h') => h' | _ => h) = h' ∧ (ackMetaValidNat h.meta.val = true →
      ackMetaValidNat h'.meta.val = true ∧
      feedbackHeaderOf said h' = stampedBy (feedbackHeaderOf said h) (SwiftSpec.stampFeedbackDeparture (feedbackHeaderOf said h) now.val)) := by
  refine ⟨_, rfl, fun valid => ?_⟩
  have shared : RustSwift.swift.stamp_feedback_departure = swift.stamp_feedback_departure := by with_unfolding_all rfl
  have spec := SwiftProof.stamp_feedback_departure_refines said h now
  rw [ite_eq_left valid, shared] at spec
  obtain ⟨r, run, spec⟩ := spec
  rw [run]
  split at spec
  · rename_i h' _ is; exact ⟨spec.1, by rw [is]; exact spec.2⟩
  · rename_i is; exact ⟨valid, by rw [is]; rfl⟩
  · exact spec.elim

/-- The stamp of the engine is the one of the specification. -/
theorem stamps (now : U64) (d : image.PacketDescriptor) : Stamps now d (HostArm.stamped now d) := by
  obtain ⟨id, flow, size, ecn, kind⟩ := d
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun _ _ _ => rfl, ?_⟩
  · rintro h rfl
    have shared : RustSwift.swift.stamp_data_departure = swift.stamp_data_departure := by with_unfolding_all rfl
    obtain ⟨r, run, spec⟩ := SwiftProof.stamp_data_departure_refines h now
    rw [shared] at run
    simp only [HostArm.stamped, departedAt, run]
    split at spec
    · rename_i h' _ is; exact ⟨h', rfl, by rw [is]; exact spec⟩
    · rename_i is; exact ⟨h, rfl, by rw [is]; rfl⟩
    · exact spec.elim
  · intro said h spoken
    obtain ⟨h', run, spec⟩ := feedback_stamp said (h := h) (now := now)
    refine ⟨h', ?_, spec⟩
    cases kind <;> cases said <;> first
      | exact spoken.elim
      | (cases (show _ = h from spoken)
         simp only [HostArm.stamped, departedAt]
         rw [← run]
         split <;> simp_all [Into.SwiftSays])
  · intro noData noAnswer noFalcon
    cases kind with
    | SwiftData h => exact absurd rfl (noData h)
    | FalconAck h => exact absurd rfl (noFalcon .Ack h)
    | FalconExtendedAck h => exact absurd rfl (noFalcon .ExtendedAck h)
    | FalconNack h => exact absurd rfl (noFalcon .Nack h)
    | SwiftAck h => exact absurd rfl (noAnswer .Ack h)
    | SwiftNack h => exact absurd rfl (noAnswer .Nack h)
    | SwiftResourceNack h => exact absurd rfl (noAnswer .ResourceNack h)
    | _ => rfl

/-- **`write` gives each packet that leaves the departure time of the specification.** -/
def Stamping (write : U64 → image.PacketDescriptor → image.PacketDescriptor) : Prop := ∀ now d, Stamps now d (write now d)

/-- **The packet in service has the departure time of the specification** if it is a Swift packet. `d` is the packet before it left. -/
def Timestamped (a : Raw) (res : TransitionResult Rows .host) : Prop :=
  ∃ (time : Option Nat) (d d' : image.PacketDescriptor), res.nextState.privateState.serving = [some (time, d')] ∧ Stamps a.key.time_ns d d'

variable {HeapT M A Y : Type}

/-- **What a host sends from its queue in a run with Swift**: the first packet whose class is not paused, with its departure time. -/
def SwiftSends (r : Setting HeapT M A Y) (a : Raw) (seq : U64) (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  ∃ write, Stamping write ∧ HostSends r (writing write r.port) a seq input res

/-- **A turn at the card in a run with Swift**: the next packet of the sender that the card takes, with its departure time. -/
def SwiftTurns (r : Setting HeapT M A Y) (a : Raw) (seq : U64) (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  ∃ write, Stamping write ∧ HostTurns r write a seq input res

variable {r : Setting HeapT M A Y} {a : Raw} {seq : U64} {input : RoleState Rows .host} {res : TransitionResult Rows .host}

theorem SwiftSends.timestamped (row : SwiftSends r a seq input res) : Timestamped a res := by
  obtain ⟨write, stamps, i, _, _, _, _, _, _, _, departs, _⟩ := row
  obtain ⟨s, _, _, _, leaves, state, _⟩ := departs
  obtain ⟨time, packet, here, _⟩ := leaves.packet
  let d := nsccWrite (selectiveOn r.net) a.key.time_ns packet
  refine ⟨time, d, write a.key.time_ns d, ?_, stamps _ _⟩
  rw [state]
  change (r.port.sends .host input.privateState.waiting[i]?.toList a).map
    (·.map fun s => (s.1, write a.key.time_ns s.2)) = _
  rw [here]; rfl

theorem SwiftTurns.timestamped (row : SwiftTurns r a seq input res) : Timestamped a res := by
  obtain ⟨write, stamps, _, _, _, _, _, _, o, _, _, _, turn, _⟩ := row
  exact ⟨_, o.packet, _, by rw [turn.state.2], stamps _ _⟩

end DispatchProof.OnSpec
