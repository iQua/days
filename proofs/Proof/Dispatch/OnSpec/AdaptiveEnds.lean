import Proof.Dispatch.AdaptiveBranch
import Proof.Dispatch.OnSpec.AdaptiveLogged

/-! # Following the packet in its own direction

Trimming changes a data descriptor into a header. Its original flow and
direction still determine the very same ordered pair of endpoints. -/

namespace DispatchProof.OnSpec.Adaptive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly AdaptiveArm
open AdaptiveProof (Ends Pending Refined)

variable {H M A Y : Type} {r : Setting H M A Y} {plan : spray.SprayImage} {p : U64}
    {e e' : Ends} {n : image.NodeDescriptor} {x : Rust} {s : MachineState Rows}
    {v : Visit H M Rust} {d : StoreSpec.Entry image.PacketDescriptor} {path : Trip.Path}

/-- The packet identity fixes both leaves and host slots. -/
def EndsFor (r : Setting H M A Y) (plan : spray.SprayImage) (p : event.PayloadId) (e : Ends) : Prop :=
  ∃ packet : image.PacketDescriptor, ∃ f leaf,
    r.values.identity p.val = some ((factsOf packet).original r.net) ∧
    Start.entryOf plan packet.flow = some f ∧
    plan.fabric.host_switch.val[(toSlot f (HostArm.forward packet.kind)).val]? = some leaf ∧
    e = pair plan f packet leaf

private theorem direction (im : image.SimulationImage) (d : image.PacketDescriptor) :
    HostArm.forward d.kind = decide (((factsOf d).original im).kind = .data) := by
  rw [Facts.original_kind]
  change decide (_ ∨ _) = decide ((if HostArm.kindOf d.kind = .roceTrimmed then PacketKind.data else HostArm.kindOf d.kind) = _)
  cases HostArm.kindOf d.kind <;> rfl

theorem EndsFor.unique (one : EndsFor r plan p e) (two : EndsFor r plan p e') : e = e' := by
  obtain ⟨d, f, leaf, known, row, dest, rfl⟩ := one
  obtain ⟨b, g, last, known', row', dest', rfl⟩ := two
  have identity := Option.some.inj (known.symm.trans known')
  have flow : d.flow = b.flow := by
    have eq := congrArg Facts.flow identity
    rw [Facts.original_flow, Facts.original_flow] at eq
    exact eq
  have way : HostArm.forward d.kind = HostArm.forward b.kind := by
    rw [direction r.net d, direction r.net b, identity]
  rw [flow] at row
  cases row.symm.trans row'
  rw [way] at dest
  cases dest.symm.trans dest'
  simp only [pair, way]

/-- A cut need only account for the ranks it supplies. The antecedent
    describes a branch that has not already been passed at that cut. -/
def History (r : Setting H M A Y) (plan : spray.SprayImage) : Prop :=
  ∀ p rank, ⟨p, rank⟩ ∈ plan.packet_choices.val → ∀ ends, EndsFor r plan p ends →
    ∀ slot k, Remaining r p.val k → BranchAt plan.fabric ends slot rank k →
      Pending plan.fabric ends slot rank k

theorem History.empty (none : plan.packet_choices.val = []) : History r plan := by
  intro p rank mem
  simp [none] at mem

/-- The LP index of a real switch read is the index in its live decode. -/
theorem Incoming.position (h : Incoming r x s n v.parent (r.c.marks v.parent) d)
    (net : Network r plan) (point : Point r.net plan n)
    (decode : HostArm.decodes true x d.descriptor = ok (some path)) :
    n.id.val ∈ Trip.sources r.net path ∧ hop r v = (Trip.sources r.net path).idxOf n.id.val := by
  obtain ⟨_, mapped⟩ := net.mapped
  have sprayed := (Bool.and_eq_true _ _).mp (HostArm.decoded_sprays decode)
  have lane := HostArm.choice_lane (Start.sprays_iff.mp sprayed.2).1
  have served : (r.image.packetIdentity v.parent.payload.val).kind.deliveryLane = some .service := by
    rw [net.listed.packet (known_of h.during h.stored), Facts.original_kind]
    split
    · rfl
    · exact lane
  obtain ⟨u, w, now, choice, agree⟩ := h.during.arrived _ h.pending (congrArg EventProof.kind h.remote) served
  change chosenPath r.SPRAY x v.parent.payload.val = some u at now
  rw [net.sprayed, chosenPath, h.stored, Option.bind_some, decode] at now
  obtain rfl : u = some path := Option.some.inj now.symm
  have routes : Trip.Matches (Trip.Shares r.net) (.incoming n.id.val) (some path)
      (HostArm.pathsOf r.values.chosen v.parent.payload) := by
    change r.values.chosen v.parent.payload.val = some w at choice
    simp only [h.owner, HostArm.pathsOf, choice, Option.join_some]
    exact agree
  obtain ⟨z, t, chosen, course, seen⟩ :=
    point.on_course net.prepared.joining mapped.course served h.visits routes
  rw [chosen] at routes
  unfold hop
  rw [← h.owner]
  exact ⟨seen, course_index routes course seen (net.machine.distinct _)⟩

end DispatchProof.OnSpec.Adaptive
