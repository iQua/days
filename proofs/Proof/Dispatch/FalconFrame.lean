import Proof.Dispatch.HostDraft
import Proof.Dispatch.FalconSettled

/-! # A Falcon frame at the card

Expose the actual endpoint and the values returned by the allocator,
`on_frame` and `settle`. Erasing the shared bitmap table commutes with
this call, as do disabling tracing and omitting the RoCE rows. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open CardProof (ran)

variable {c : scalar.host.pair.Context} {link : image.LinkDescriptor}
  {g : image.FlowGeneratorState} {h : image.FalconHandle} {o : Shipment}
  {sel : Option roce_selective.HostSelectiveRoceState} {ends : Option image.SwiftHostReceivers}
  {next sourced : U64} {rows rows' : scalar.host.RoceRows}

def Shipment.posts (o : Shipment) : scalar.qp.Timers := ⟨o.superseded, o.new.deadline, o.new.tick⟩

/-- All the facts that hold without the specification's history of the sender. -/
structure FalconFrame (c : scalar.host.pair.Context) (link : image.LinkDescriptor)
    (sel : Option roce_selective.HostSelectiveRoceState) (ends : Option image.SwiftHostReceivers)
    (next sourced : U64) (g : image.FlowGeneratorState) (h : image.FalconHandle) (o : Shipment) : Prop where
  privateCall : Frames c link sel (withoutBitmaps ends) next sourced g o.visible
  separate : o.new.selective = sel
  numbered : Numbered c.node c.node_count next o.packet.id o.next
  emits : ∃ s s' sent h' loaded,
    PutTx g.flow s s' ends o.ends ∧
    falcon.on_frame s c.parent.key.time_ns = ok (.Ok sent, s') ∧
    o.packet = ⟨o.packet.id, g.flow, sent.bytes, false, .FalconData sent.header⟩ ∧
    loaded.flow = g.flow ∧ loaded.kind = g.kind ∧ loaded.next_emission.status = .Blocked ∧
    FalconSettled loaded { h with pacer_armed := false } s' c.parent.key.time_ns c.stop_time_ns o.posts o.new.generator h'

theorem frame_endpoint (kind : g.kind = .Falcon h) (order : c.parent.key.time_ns.val ≤ c.stop_time_ns.val)
    (run : scalar.host.pair.frame c g (sel, ends) next sourced link rows =
      ok (.Ok o.frame, o.new.generator, (o.new.selective, o.ends), o.next, o.sourced, rows')) :
    FalconFrame c link sel ends next sourced g h o := by
  obtain ⟨⟨g', sel', tick, deadline⟩, packet, next', sourced', ends', sup⟩ := o
  unfold scalar.host.pair.frame at run
  simp only [kind, uncurry, Shipment.frame] at run
  obtain ⟨⟨res, g₁, store, n₁, s₁⟩, framed, run⟩ := ran run
  pass run as both
  obtain ⟨data, ⟨super, timer, tick'⟩⟩ := both
  cases CardProof.same run
  unfold scalar.host.falcon.frame at framed
  dsimp only at framed
  obtain ⟨⟨opt, back⟩, look, framed⟩ := ran framed
  cases opt with
  | none => cases CardProof.same framed
  | some s =>
  obtain ⟨⟨r, sender⟩, built, framed⟩ := ran framed
  cases r with
  | Err e => obtain ⟨_, _, framed⟩ := ran framed; cases CardProof.same framed
  | Ok sent =>
  obtain ⟨⟨packets, bytes⟩, counted, framed⟩ := ran framed
  obtain ⟨⟨res, n₂, s₂⟩, taken, framed⟩ := ran framed
  pass framed as id
  obtain ⟨⟨next₀, armed⟩, freed, framed⟩ := ran framed
  cases CardProof.same freed
  obtain ⟨res, ends_, framed⟩ := ran framed
  pass framed as end_
  obtain ⟨⟨res, g₂⟩, settled, framed⟩ := ran framed
  pass framed as timers
  cases CardProof.same framed
  have put : PutTx g.flow s sender ends (back (some sender)) := ⟨back, look, rfl⟩
  obtain ⟨h', set⟩ := settled_of order settled
  refine ⟨?_, rfl, swift_allocates _ taken _ rfl, s, sender, sent, h',
    { g with packets_emitted := packets, bytes_emitted := bytes, next_emission := { g.next_emission with status := .Blocked } },
    put, built, rfl, rfl, rfl, rfl, set⟩
  obtain ⟨back', read, same'⟩ := put.private_part.2.2
  refine ⟨⟨none, none⟩, ?_⟩
  simp only [kind] at settled
  simp only [scalar.host.pair.frame, kind, uncurry, untraced, scalar.host.falcon.frame, read,
    bind_ok, built, counted, taken, core.result.Result.Insts.CoreOpsTry.branch, scalar.card.release, ends_,
    settled, Shipment.visible, Shipment.frame, same']

theorem FalconFrame.kept (step : FalconFrame c link sel ends next sourced g h o) :
    bitmapsOf o.ends = bitmapsOf ends ∧ falconReceivers o.ends = falconReceivers ends ∧
      o.ends.map (·.receivers) = ends.map (·.receivers) := by
  obtain ⟨_, _, _, _, _, put, _⟩ := step.emits
  exact ⟨put.private_part.1, put.private_part.2.1, put.changed.2.swift⟩

theorem FalconFrame.advanced (step : FalconFrame c link sel ends next sourced g h o)
    (kind : g.kind = .Falcon h) (waits : scalar.card.waits g = ok true) : Advanced sel g o.new := by
  obtain ⟨_, _, _, h', loaded, _, _, _, flow, type, _, settled⟩ := step.emits
  have eq : fixedOf loaded = fixedOf g := by simp only [fixedOf, flow, type]
  have same : fixedOf o.new.generator = fixedOf g := by
    rw [← eq, fixedOf, fixedOf, settled.flow, settled.kind, type, kind, settled.handle]
  refine ⟨same, by rw [step.separate], by rw [step.separate]; exact fun _ _ => id,
    by simp [Counted, settled.kind], fun idle => ?_⟩
  simp [scalar.card.waits, kind, show g.next_emission.status = .Finished from idle] at waits
  split at waits <;> cases CardProof.same waits

end DispatchProof.HostArm
