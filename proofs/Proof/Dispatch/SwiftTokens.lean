import Proof.Dispatch.SwiftRoutes
import Proof.Dispatch.TimeoutRoute

/-! # The packet of a timer in a run with Swift

A timer of a queue pair carries the packet that was loaded for it at the start. In a run with Swift
this may be a packet of RoCE, a Swift sender or receiver timer, or one of the two
Falcon timers. No call changes it. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

/-- The packet of a timer of a queue pair or of a Swift receiver, in a run without HPCC. -/
def SwiftToken (k : RustTime.image.PacketKind) : Prop :=
  k = .SwiftPacingTimer ∨ k = .SwiftDrainTimer ∨ Token false k ∨ k = .FalconPacingTimer ∨ k = .FalconAckTimer

/-- A timer identified by its immutable loaded packet. -/
def TimedBy (image : SimulationImage (family (Role Kept))) (loaded : Nat → Option Content)
    (kind : RustTime.image.PacketKind) (a : Raw) : Prop :=
  Ticks image a ∧ ∃ u, loaded a.payload.val = some u ∧ u.2.kind = kind

def FalconTimed (image : SimulationImage (family (Role Kept))) (loaded : Nat → Option Content) (a : Raw) : Prop :=
  TimedBy image loaded .FalconPacingTimer a ∨ TimedBy image loaded .FalconAckTimer a

def FalconPins (net : RustTime.image.SimulationImage) (loaded : Nat → Option Content) : Prop :=
  ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val, ∀ h, g.kind = .Falcon h →
    ∃ u, loaded h.pacing_timer_payload.val = some u ∧ u.2.kind = .FalconPacingTimer

/-- **Each timer packet is loaded at the start.** -/
def SwiftLoaded (image : SimulationImage (family (Role Kept))) (loaded : Nat → Option Content) : Prop :=
  ∀ p, (image.packetIdentity p).kind = .rocePacingTimer → ∃ u, loaded p = some u ∧ SwiftToken u.2.kind

/-- **A timer packet stays as it was loaded.** `away` says that it has no course. -/
theorem SwiftLoaded.token {image : SimulationImage (family (Role Kept))} {A Y : Type} {d : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop} {SPRAY : Bool}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {arm : model.TransitionHandler}
    {body : Body (family (Role Kept))} {course : Course} {reached : Reached Kept} (start : SwiftLoaded image fix.loaded)
    (away : ∀ p, (image.packetIdentity p).kind = .rocePacingTimer → course p = [])
    (run : InRun d image (reads SPRAY net fits payloads) course fix arm body reached) {x : Rust}
    {s : MachineState (family (Role Kept))} (there : reached x s) {p : Nat}
    (ticks : (image.packetIdentity p).kind = .rocePacingTimer) :
    ∃ u e, fix.loaded p = some u ∧ packets x p = some e ∧ e.descriptor = u.2 ∧ SwiftToken u.2.kind := by
  obtain ⟨u, loaded, kind⟩ := start p ticks
  have now := run.tokens there p u loaded (away p ticks) (by rw [ticks]; simp [Deferred])
  obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp now
  split at is <;> cases is
  exact ⟨_, e, loaded, stored, rfl, kind⟩

end DispatchProof.HostArm
