import Proof.Dispatch.PairSpares
import Proof.Dispatch.TimeoutRoute

/-! # The arm of the ticks of queue pairs

`queue_pair_ticks` is the arm of the pacing timer for the calls whose packet is the token of a queue pair, for Go-back-N,
selective repeat, HPCC and Swift. `routed` says that the call runs `host_pair_tick` for the flow of the token. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Alarm

variable {sentBits : SentBits}

/-- **The ticks of the queue pairs.** `listed` says that the image's packet table holds what the run fixed, so a stored token
    has the image's flow. -/
theorem queue_pair_ticks {image : SimulationImage (family (Role Kept))} {A Y : Type} {d : Driver A Rust Y}
    {SPRAY : Bool} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image) (distinct : ∀ p, (course p).Nodup) (validTokens : Tokens image net)
    (routed : ∀ {x y s node a old out}, reached x s →
      IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project fix.marks a) s.pending →
      a.kind = .PacingTimer → Real (hostStorage sentBits) x → (descriptor node).kind = .host →
      d.ops.dispatch_into x node .HostPacingTimer a old = ok (.Ok (), y, out) →
      ∃ blank e, blank.val = [] ∧ packets x a.payload.val = some e ∧ kindOf e.descriptor.kind = .rocePacingTimer ∧
        (∀ h ∈ net.host_states.val, ∀ g ∈ h.generators.val, g.flow = e.descriptor.flow →
          ∀ handle, g.kind = .Falcon handle → handle.pacing_timer_payload ≠ a.payload) ∧
        scalar.host.pair.TransitionState.host_pair_tick x node a e.descriptor.flow blank = ok (.Ok (), y, out))
    (listed : Listed image fix.identity)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostPacingTimer
      (Alarms image (Renews (tokenFlow image) tickQp)) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    Arm buf image (Alarms image (Renews (tokenFlow image) tickQp)) fix.marks .HostPacingTimer := by
  refine timer_arm (.inl ⟨rfl, rfl⟩) owned ids oracle distinct validTokens (fun {x _ _ _ a _ _} there live due real host owner ran => ?_)
    (fun still => renewed_of still tick_spares tick_pair) run buf held rest'
  obtain ⟨blank, e, empty, stored, token, ordinary, ran⟩ := routed there live due real host ran
  have named : image.packetIdentity a.payload.val =
      ⟨a.payload.val, e.descriptor.flow.val, e.descriptor.size_bytes.val, kindOf e.descriptor.kind⟩ :=
    listed.packet (run.known there _ (factsOf e.descriptor) (by
      have plain : (factsOf e.descriptor).kind ≠ .roceTrimmed := by
        change kindOf e.descriptor.kind ≠ _
        rw [token]; decide
      change (packets x _).map (fun e => (factsOf e.descriptor).original net) = _
      rw [stored, Option.map_some, SwitchArm.Facts.intact plain]))
  have still := run.still there
  exact ⟨blank, empty, by rw [named]; exact token,
    pair_tick_rung real (still.image.symm ▸ still) owner (by unfold tokenFlow; rw [named]) (by rw [still.image]; exact ordinary) ran⟩

/-- What the scheduling results need of this arm. -/
theorem ticks_lawful {image : SimulationImage (family (Role Kept))} {choice : Choice (family (Role Kept))} {flowOf : Raw → Nat}
    (machine : MachineState (family (Role Kept))) : Lawful image choice (Alarms image (Renews flowOf tickQp)) :=
  alarms_lawful (Renews.once (qp := tickQp) tickQp_unique) machine

end DispatchProof.HostArm
