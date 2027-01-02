import Proof.Dispatch.OnSpec.PfcStored
import Proof.Dispatch.OnSpec.PfcOfferedPath

/-! # The path of a service in an accepted adaptive image

A service copy using a nonempty static flow route would have needed
a path choice. Its waiting commitment rules out such a missing path. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady ServiceProof ControlFrame
open AdaptivePfcSpec (Site State)
open PfcControl
open PfcControl.SwitchRole (Traffic children)
open RailSpec (Node)
open AdaptiveArm
open scoped HostArm

variable {H M A Y : Type} {r : Setting H M A Y} {plan : spray.SprayImage} {x : Rust}
    {before : MachineState Rows} {e : StoreSpec.Entry image.PacketDescriptor}
    {owner : Nat} {id : event.LinkId} {l : image.LinkDescriptor} {peer : U64}

theorem needed (net : Network r plan) (sync : Synced r.image r.shape x before)
    {p : Nat} (stored : packets x p = some e)
    (lane : (r.image.packetIdentity p).kind.deliveryLane = some .service) :
    HostArm.needsChoice e.descriptor.kind = true ∧ ordinaryReply r.net e.descriptor = false := by
  have trace : r.During x before := sync.valid.2.2.2.2.2.2.2.2.2
  have fitted : Given r.net ((factsOf e.descriptor).original r.net) ∨
      r.fits ((factsOf e.descriptor).original r.net) := (trace.fits _ _ (SwitchArm.identity_of stored)).imp_left And.right
  have plain := required (d := e.descriptor)
    (net.prepared.adaptive plan net.checked.present net.checked.policy).2.2 fitted
  rw [net.fits] at fitted
  have good := eligible net.woven net.checked.present net.checked.policy net.original fitted
  refine ⟨good.service ?_, plain⟩
  rw [net.listed.packet (known_of trace stored), Facts.original_kind] at lane
  split at lane
  · rename_i cut
    unfold SwitchArm.Facts.travels
    rw [cut]; rfl
  · exact lane

theorem service_path (net : Network r plan) (sync : Synced r.image r.shape x before)
    {p : Nat} (stored : packets x p = some e)
    (lane : (r.image.packetIdentity p).kind.deliveryLane = some .service)
    (waits : Trip.Follows (Trip.Shares r.net) (.outgoing owner) (chosenPath true x p) (r.values.chosen p))
    (via : HostArm.pathVia r.net (HostArm.pathsOf r.values.chosen e.descriptor.id) id e.descriptor =
      some (l, peer)) :
    ∃ path, HostArm.pathsOf r.values.chosen e.descriptor.id = some path := by
  have real : Real (hostStorage r.values.sent) x := sync.valid.2.2.1
  have trace : r.During x before := sync.valid.2.2.2.2.2.2.2.2.2
  have still : HostArm.Still r.net x := trace.still
  have identity := stored_id real.store stored
  cases present : HostArm.pathsOf r.values.chosen e.descriptor.id with
  | some path => exact ⟨path, rfl⟩
  | none =>
    rw [present] at via
    obtain ⟨_, f, flow, inside, _⟩ := Wiring.path_trip via
    obtain ⟨mem, own⟩ := Wiring.flow_known flow
    rw [Start.slice_val] at mem
    obtain ⟨s, entry, active⟩ := net.uses f mem (by
      by_cases empty : f.route.val = []
      · exact .inr fun eq => by simp [Wiring.trip, empty, eq] at inside
      · exact .inl empty)
    rw [own] at entry
    obtain ⟨need, required'⟩ := needed net sync stored lane
    have on : HostArm.sprays r.net e.descriptor = true :=
      Start.sprays_iff.mpr ⟨need, plan, s, net.checked.present, entry, active⟩
    obtain ⟨old, new, now, route, agree⟩ := waits
    rw [← identity] at stored now
    obtain ⟨path, rfl, _⟩ := chosen_active stored (still.image ▸ on) (still.image ▸ required') now
    rw [HostArm.pathsOf, identity, route, Option.join_some] at present
    rcases agree with eq | ⟨_, _, _, _, eq, _⟩
    · cases eq.trans present
    · cases eq.symm.trans present

end DispatchProof.OnSpec.Adaptive.Pause
