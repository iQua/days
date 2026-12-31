import Proof.Dispatch.FalconAckTurn
import Proof.Dispatch.SwiftTokens
import Proof.Dispatch.SwiftRoutes

/-! # The pacing arm for the ACK token -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open CardProof (ran)

abbrev FalconAcks (image : SimulationImage (family (Role Kept))) := Queues image (falconAck image)

theorem falcon_ack_arm {sentBits : SentBits} {image : SimulationImage (family (Role Kept))}
    {A Y : Type} {d outer : Driver A Rust Y}
    {SPRAY TRIM : Bool} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    {scope : MachineState (family (Role Kept)) → Prop}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image) (distinct : ∀ p, (course p).Nodup)
    (listed : Listed image fix.identity) (returns : Returns image net fix.identity course)
    (stop : image.stopTimeNs = net.stop_time_ns.val)
    (enters : Into.Enters outer (Into.swiftly SPRAY TRIM))
    (select : ∀ {x n a old y out}, d.ops.dispatch_into x n .HostPacingTimer a old = ok (.Ok (), y, out) →
      TimedBy image fix.loaded .FalconAckTimer a ∧ outer.ops.dispatch_into x n .HostPacingTimer a old = ok (.Ok (), y, out))
    (start : SwiftLoaded image fix.loaded)
    (away : ∀ p, (image.packetIdentity p).kind = .rocePacingTimer → course p = [])
    (sprayer : Sprayer SPRAY net) (solo : OneSender net)
    (starts : ∀ {x s h} {m : NodeDescriptor} {p f}, reached x s → m ∈ image.nodes → m.kind = .host →
      (states x.hosts)[m.stateSlot]? = some h → fix.identity p = some f → Deferred f.kind →
      TcpTimeout.sends h f.flow = true → m.id ∈ course p)
    (support : ∀ {s}, scope s → AckSupport image net s)
    (filled : ∀ {x s}, reached x s → Filled sentBits image x)
    (sized : ∀ t, Edges.Fits net t → fits t)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostPacingTimer (FalconAcks image) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesFrom buf image (FalconAcks image) fix.marks .HostPacingTimer scope := by
  refine turn_handles (SPRAY := SPRAY) (scope := scope) owned ids oracle distinct listed returns.nodes solo starts ?_
    filled sized run buf held rest'
  intro x y s n a old out h prior there called kindA real own here local' older _ news bare
  obtain ⟨⟨ticks, u, load, k⟩, sent⟩ := select called.ran
  obtain ⟨_, e, load', stored, eq, _⟩ := start.token away run there ticks
  cases load.symm.trans load'
  have kind' : e.descriptor.kind = .FalconAckTimer := by rw [eq, k]
  have identity := listed.packet (t := factsOf e.descriptor)
    (run.known there a.payload.val _ (identity_whole stored (by rw [kind']; decide)))
  have host := hosted_by (Prod.mk.inj called.role).1
  have member : (⟨a.target.val, .host, n.state_slot.val⟩ : NodeDescriptor) ∈ image.nodes := by
    simpa [descriptor, role, host, own] using called.node
  have origin : ∀ r, FalconProof.receiverAt h.swift_receivers e.descriptor.flow = some r →
      AckOrigin net a.target.val e.descriptor.flow r := by
    intro r found
    apply support prior _ _ member
    rw [local']
    exact (receiverAt_withoutBitmaps _ _).trans found
  have still := run.still there
  have small : a.target.val < x.image.nodes.val.length := by
    rw [still.image, returns.nodes]
    exact returns.small _ member
  have time : a.key.time_ns.val ≤ net.stop_time_ns.val := by rw [← stop]; exact called.least.2.1.1
  obtain ⟨h', ack, due, eff, does, ⟨f, at', target⟩, meets⟩ :=
    ack_result real host own here still (sprayer.steers still) small stored kind' time origin bare
      (Into.falcon_ack_due enters host kindA real.store stored kind' sent)
  refine ⟨_, h', none, _, none, true, ackBits ack, rfl, ?_, eff.turn here still.choosing small older stored kind',
    ?_, ⟨e.descriptor.flow, _, _, by rw [identity]; rfl, does, rfl⟩, does.renewed⟩
  · rw [ack_ids]
    intro p inside d read
    obtain ⟨q, mem, rfl⟩ := ack_id.mp inside
    have fresh := (eff.port.stock.fresh _ (ack_member.mpr ⟨q, mem, rfl⟩)).2
    cases Option.some.inj (read.symm.trans fresh)
    exact meets _ mem
  · rw [ack_ids]
    intro _ p inside
    obtain ⟨q, mem, rfl⟩ := ack_id.mp inside
    have fresh := (eff.port.stock.fresh _ (ack_member.mpr ⟨q, mem, rfl⟩)).2
    obtain ⟨home, num, _⟩ := eff.numbered small mem
    have fields := eff.fields q mem
    rw [← target]
    exact returns.starts (news home num fresh (meets q mem)) fields.replies.fields.1 (by
      change flowOf net q.packet.flow = _
      rw [fields.sent, at'])

end DispatchProof.HostArm
