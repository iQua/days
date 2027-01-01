import Proof.Dispatch.OnSpec.AdaptiveCall
import Proof.Dispatch.OnSpec.AdaptiveTraffic
import Proof.Dispatch.OnSpec.StageWaits

/-! # At the target of an incoming link

The commitment of the preceding LP includes this switch. Thus the
current path actually visits it, even if the final path of the packet
will change farther downstream. -/

namespace DispatchProof.OnSpec.Adaptive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly AdaptiveArm
open HostArm (kindOf Listed pathsOf)
open scoped HostArm

variable {H M A Y : Type} {r : Setting H M A Y} {x : Rust} {s : MachineState Rows} {a : Raw} {mark : Bool}
    {n : image.NodeDescriptor} {plan : spray.SprayImage} {e : StoreSpec.Entry image.PacketDescriptor}

structure Network (r : Setting H M A Y) (plan : spray.SprayImage) : Prop where
  machine : Machine r
  mapped : ∃ t, Mapped r t
  listed : Listed r.image r.values.identity
  switching : PortConfig r
  prepared : Prepared r.net r.fits
  checked : AdaptiveProof.Initial.Passed r.net plan
  uses : UsesFabric r.net plan
  ids : AdaptiveArm.Numbered r.net
  fits : r.fits = Edges.Fits r.net
  original : ∀ q ∈ r.net.initial_packets.val, Eligible q
  ops : ∃ swift, r.d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch false true swift r.TRIM

theorem Network.woven (net : Network r plan) : Woven r.net plan :=
  (net.prepared.adaptive plan net.checked.present net.checked.policy).2.1

theorem Network.on (net : Network r plan) : Routing.adaptive r.net = true :=
  Routing.adaptive_iff.mpr ⟨_, net.checked.present, net.checked.policy⟩

theorem Network.sprayed (net : Network r plan) : r.SPRAY = true := by
  rw [← net.switching.sprayed, net.checked.present]; rfl

structure Incoming (r : Setting H M A Y) (x : Rust) (s : MachineState Rows) (n : image.NodeDescriptor)
    (a : Raw) (mark : Bool) (e : StoreSpec.Entry image.PacketDescriptor) : Prop where
  sync : Synced r.image r.shape x s
  pending : wire a mark ∈ s.pending
  remote : a.kind = .RemoteArrival
  owner : n.id = a.target
  stored : packets x a.payload.val = some e

namespace Incoming

variable (h : Incoming r x s n a mark e) (net : Network r plan)
include h

theorem during : r.During x s := h.sync.valid.2.2.2.2.2.2.2.2.2

theorem real : Real (hostStorage r.values.sent) x := h.sync.valid.2.2.1

theorem named : e.descriptor.id = a.payload := UScalar.eq_of_val_eq (stored_id h.real.store h.stored)

theorem visits : n.id.val ∈ r.course a.payload.val := by
  rw [h.owner]
  exact (h.sync.valid.2.2.2.2.2.1.flying _ h.pending (.inl (congrArg EventProof.kind h.remote))).1

include net

theorem lane (point : Point r.net plan n) :
    kindOf e.descriptor.kind ≠ .stageNotify ∧ kindOf e.descriptor.kind ≠ .rocePacingTimer := by
  obtain ⟨t, mapped⟩ := net.mapped
  have member : descriptor n ∈ r.image.nodes := by
    rw [← net.switching.nodes]; exact List.mem_map_of_mem point.member
  have visits : (descriptor n).id ∈ r.course a.payload.val := h.visits
  rw [mapped.course] at visits
  have road := Wiring.roads mapped.tabled net.machine.ids member (by simp [descriptor, point.switch, role]) visits
  rw [net.listed.packet (known_of h.during h.stored), Facts.original_kind] at road
  split at road
  · rename_i cut
    change kindOf e.descriptor.kind = _ at cut
    rw [cut]; decide
  · exact road

theorem path (point : Point r.net plan n) (travels : (factsOf e.descriptor).travels)
    (active : HostArm.sprays r.net e.descriptor = true) :
    ∃ path, HostArm.decodes true x e.descriptor = ok (some path) ∧ n.id.val ∈ Trip.sources r.net path := by
  obtain ⟨t, mapped⟩ := net.mapped
  have during := h.during
  have serve : (r.image.packetIdentity a.payload.val).kind.deliveryLane = some .service := by
    rw [net.listed.packet (known_of during h.stored), Facts.original_kind]
    split
    · rfl
    · exact travels
  obtain ⟨v, u, now, choice, agree⟩ :=
    during.arrived _ h.pending (congrArg EventProof.kind h.remote) serve
  have facts : r.facts.identity x a.payload.val = some ((factsOf e.descriptor).original r.net) :=
    SwitchArm.identity_of h.stored
  have fitted := (during.fits _ _ facts).imp_left And.right
  have ordinary := required (d := e.descriptor)
    (net.prepared.adaptive plan net.checked.present net.checked.policy).2.2 fitted
  have stored := h.stored
  change chosenPath r.SPRAY x a.payload.val = some v at now
  rw [net.sprayed] at now
  rw [← h.named] at stored now serve
  have all : HostArm.Still r.net x := during.still
  obtain ⟨path, rfl, decoded⟩ := chosen_active stored (all.image ▸ active) (all.image ▸ ordinary) now
  have routes : Trip.Matches (Trip.Shares r.net) (.incoming n.id.val) (some path)
      (pathsOf r.values.chosen e.descriptor.id) := by
    change r.values.chosen a.payload.val = some u at choice
    simp only [h.named, h.owner, pathsOf, choice, Option.join_some]
    exact agree
  have visits := h.visits
  rw [← h.named] at visits
  obtain ⟨_, _, _, _, mem⟩ := point.on_course net.prepared.joining mapped.course serve visits routes
  exact ⟨path, decoded, mem⟩

end Incoming

end DispatchProof.OnSpec.Adaptive
