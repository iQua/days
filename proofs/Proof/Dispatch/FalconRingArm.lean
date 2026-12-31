import Proof.Dispatch.FalconExpiry
import Proof.Dispatch.SwiftTokens
import Proof.Dispatch.HostCase

/-! # Both alarms of a Falcon sender in a mixed run

The dispatcher reads the immutable token of the flow. The induction on
the prefix supplies the endpoint and the deadline at that event. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Alarm

variable {sentBits : SentBits} {image : SimulationImage (family (Role Kept))}

def AlarmSupport (image : SimulationImage (family (Role Kept))) (net : RustTime.image.SimulationImage)
    (marks : Mark) (loaded : Nat → Option Content) (cut : Option Nat) (before : MachineState (family (Role Kept))) : Prop :=
  ∀ {slot : Nat} {a : Raw} {state : RustTime.image.HostState} {g : RustTime.image.FlowGeneratorState} {u},
    let mid : NodeDescriptor := ⟨a.target.val, .host, slot⟩
    mid ∈ image.nodes →
    IsLeastEligible (FelSpec.Eligible image.stopTimeNs cut) (project marks a) before.pending →
    loaded a.payload.val = some u → u.2.kind = .FalconPacingTimer →
    (before.localState mid).privateState.rest.state = erase state →
    g ∈ state.generators.val → g.flow = u.2.flow →
    ∃ h s, g.kind = .Falcon h ∧ FalconProof.senderAt state.swift_receivers g.flow = some s ∧
      (Idle g → FalconCovered s) ∧ Deadline s h.timer_ns a.key.time_ns.val net.stop_time_ns.val

def FalconRings (image : SimulationImage (family (Role Kept))) : Body (family (Role Kept)) :=
  Alarms image (falconRings (tokenFlow image))

theorem falcon_rings_lawful {choice : Choice (family (Role Kept))} (machine : MachineState (family (Role Kept))) :
    Lawful image choice (FalconRings image) :=
  alarms_lawful falconRings.once machine

theorem falcon_rings_arm {h : model.TransitionHandler} {timer : event.EventKind}
    (timed : PairTimer h timer) {A Y : Type} {d outer : Driver A Rust Y}
    {SPRAY TRIM : Bool} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    {scope : MachineState (family (Role Kept)) → Prop}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (distinct : ∀ p, (course p).Nodup) (tokens : Tokens image net)
    (stop : image.stopTimeNs = net.stop_time_ns.val)
    (enters : Into.Enters outer (Into.swiftly SPRAY TRIM))
    (select : ∀ {x n a old y out}, d.ops.dispatch_into x n h a old = ok (.Ok (), y, out) →
      TimedBy image fix.loaded .FalconPacingTimer a ∧ outer.ops.dispatch_into x n h a old = ok (.Ok (), y, out))
    (start : SwiftLoaded image fix.loaded)
    (away : ∀ p, (image.packetIdentity p).kind = .rocePacingTimer → course p = [])
    (listed : Listed image fix.identity)
    (support : ∀ {s}, scope s → AlarmSupport image net fix.marks fix.loaded d.cut s)
    (run : InRun d image (reads SPRAY net fits payloads) course fix h (FalconRings image) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesFrom buf image (FalconRings image) fix.marks h scope := by
  refine ring_handles timed owned ids distinct ?_ run buf held rest'
  intro x y s n a old out prior there live due real mem host arena owner ran
  obtain ⟨⟨ticks, u, loaded, k⟩, sent⟩ := select ran
  obtain ⟨_, e, loaded', stored, eq, _⟩ := start.token away run there ticks
  cases loaded.symm.trans loaded'
  have kind' : e.descriptor.kind = .FalconPacingTimer := by rw [eq, k]
  have named : e.descriptor.flow.val = tokenFlow image a := by
    have packetId := listed.packet (run.known there a.payload.val (factsOf e.descriptor) (by
      have plain : (factsOf e.descriptor).kind ≠ .roceTrimmed := by
        change kindOf e.descriptor.kind ≠ _
        rw [kind']; decide
      change (packets x _).map (fun e => (factsOf e.descriptor).original net) = _
      rw [stored, Option.map_some, SwitchArm.Facts.intact plain]))
    unfold tokenFlow
    rw [packetId]; rfl
  have still := run.still there
  have order : a.key.time_ns.val ≤ x.image.stop_time_ns.val := by rw [still.image, ← stop]; exact live.2.1.1
  have hosted := hosted_by host.symm
  have before : AlarmReady x n e.descriptor.flow a := by
    intro state g at' gen flow
    have member : (⟨a.target.val, .host, n.state_slot.val⟩ : NodeDescriptor) ∈ image.nodes := by
      simpa [descriptor, role, hosted, owner] using mem
    rw [still.image]
    refine support prior member live loaded k ?_ gen (flow.trans (congrArg (·.flow) eq))
    have oldRow : (hosts sentBits x)[n.state_slot.val]? = some (lender sentBits x n.state_slot.val state) := by
      rw [hosts, List.getElem?_mapIdx, at']; rfl
    rw [arena _ member _ oldRow]; rfl
  have done' : DoesRing sentBits (falconRings (tokenFlow image)) x y n a (alloc.vec.Vec.new _) out := by
    rcases timed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact falcon_tick_rung real (still.image.symm ▸ still) owner named due order before
        (Into.falcon_pacing enters hosted due real.store stored kind' sent)
    · exact falcon_expiry_rung real (still.image.symm ▸ still) owner stored named due order before
        (Into.falcon_timeout enters hosted due real.store stored kind' sent)
  obtain ⟨R, N, ops, token, seq, E, step⟩ := done'
  have renewed := falconRings.renewed step
  refine ⟨_, rfl, ticks, R, N, ops, token, seq, E, step, renewed, ?_⟩
  intro p hp
  exact tokens.wake still E.old renewed.fixed p (falconRings.wakes step p hp)

end DispatchProof.HostArm
