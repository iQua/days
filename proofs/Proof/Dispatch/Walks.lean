import Proof.Dispatch.Covered
import Proof.Dispatch.Edges
import Proof.Dispatch.HostArm

/-! # The validator's walks cover the packets of a run

`Wiring.covered` needs each hop of a packet's route in the validator's notebook.
Here this comes from what the run says of a stored packet: it is a packet of the
image (`Given`), or its maker kept its size (`Edges.Fits`). `Walks` lists the walks of
`validate_packets_and_derive_delays` that this uses. -/

namespace DispatchProof.Wiring

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm

/-- **The validator walked the route of the flow for live packets** of at most `bytes`
    bytes: the forward route for data, else the reverse route. -/
def Walked {T : Type} (n : Notebook T) (last : T) (net : RustTime.image.SimulationImage) (flow : event.FlowId)
    (data : Bool) (bytes : Nat) : Prop :=
  ∀ f, flowOf net flow = some f →
    ∃ (path : Slice event.LinkId) (terminal : event.NodeId) (least : U64) (bounded : Bool)
      (put : core.ops.function.FnMut T (event.LinkId × event.NodeId × U64 × Bool) Unit) (a b : T),
      (path.val, terminal) = trip none f data ∧ least.val ≤ bytes ∧ n.Notes put ∧
      validate.route.delays put net.links.deref path terminal least true bounded a = ok (.Ok (), b) ∧ n.Later b last

/-- **The walks of `validate_packets_and_derive_delays`.** It walks the route of each data
    and feedback packet of the image. For each sender that is not done it walks both
    routes, with the least size of a packet and of an answer. A flow with data in the
    image can also be answered.

    Two limits. The validator asks for a channel only for a packet that an event or a
    queue still holds, so `given` says that the image has no other data or feedback. With
    spraying it notes the hops of all paths of a flow in place of `data`. -/
structure Walks {T : Type} (n : Notebook T) (last : T) (net : RustTime.image.SimulationImage) : Prop where
  given : ∀ q ∈ net.initial_packets.val, (factsOf q).travels →
    Walked n last net q.flow (decide (kindOf q.kind = .data)) q.size_bytes.val
  data : ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val, ¬Idle g →
    Walked n last net g.flow true (fixedOf g).2.least
  answers : ∀ s ∈ net.host_states.val, ∀ row ∈ Edges.replies (receiversOf s) s.roce_selective,
    ((∃ h ∈ net.host_states.val, ∃ g ∈ h.generators.val, g.flow = row.1 ∧ ¬Idle g) ∨
      ∃ q ∈ net.initial_packets.val, q.flow = row.1 ∧ kindOf q.kind = .data) →
    Walked n last net row.1 false row.2.val

theorem Walked.more {T : Type} {n : Notebook T} {last : T} {net : RustTime.image.SimulationImage}
    {flow : event.FlowId} {data : Bool} {a b : Nat} (walked : Walked n last net flow data a) (le : a ≤ b) :
    Walked n last net flow data b := fun f found => by
  obtain ⟨path, terminal, least, bounded, put, s, t, same', small, rest⟩ := walked f found
  exact ⟨path, terminal, least, bounded, put, s, t, same', small.trans le, rest⟩

/-- **A packet of the image, or one that fits, has a walked route.** -/
theorem Walks.of {T : Type} {n : Notebook T} {last : T} {net : RustTime.image.SimulationImage}
    (walks : Walks n last net) {t : SwitchArm.Facts} (travels : t.travels) (is : Given net t ∨ Edges.Fits net t) :
    Walked n last net t.flow (decide (t.kind = .data)) t.size.val := by
  rcases is with ⟨⟨q, mem, rfl⟩, _⟩ | fits
  · exact walks.given q mem travels
  · have fits := fits.2
    dsimp only at fits
    split at fits
    · rename_i kind
      obtain ⟨s, inS, g, inG, own, busy, least⟩ := fits
      have walked := (walks.data s inS g inG busy).more least
      rw [own] at walked
      simpa [kind] using walked
    · rename_i kind
      obtain ⟨cause, ⟨s, inS, row⟩, _⟩ := fits
      have walked := walks.answers s inS _ row (cause.imp_left fun ⟨h, inH, g, inG, own, busy, _⟩ =>
        ⟨h, inH, g, inG, own, busy⟩)
      simpa [kind] using walked
    · rename_i kind
      simp [SwitchArm.Facts.travels, kind, PacketKind.deliveryLane] at travels
    · exact fits.elim
    · unfold SwitchArm.Facts.travels at travels
      cases kind : t.kind <;> simp_all [PacketKind.deliveryLane]

/-- **A declared channel covers each packet that the run has stored.** `sprayed` is for
    packets with a path of their own; without spraying there are none. -/
theorem covered_run {A Y : Type} {d : Driver A Rust Y} {image : SimulationImage (family (Role HostArm.Kept))}
    {net : RustTime.image.SimulationImage} {tables : Tables d image} {via : Choices} {reached : Reached HostArm.Kept}
    {T : Type} {n : Notebook T} {last : T} {identity : Nat → Option SwitchArm.Facts}
    (tabled : Tabled d image net tables) (ledger : Used tables.channels (n.limit last) (n.needed last))
    (walks : Walks n last net) (listed : Listed image identity)
    (stored : ∀ p, Known reached p → ∃ t, identity p = some t ∧ (Given net t ∨ Edges.Fits net t))
    (sprayed : ∀ p : RustTime.image.PacketDescriptor, Known reached p.id.val → Tells image p →
      via p.id ≠ none → Noted net via (n.limit last) (n.needed last) p) :
    Covered image net via (Known reached) := by
  refine covered tabled ledger fun p known tells lane => ?_
  by_cases own : via p.id = none
  · obtain ⟨t, is, fits⟩ := stored _ known
    have packet := listed.packet is
    have flow : t.flow = p.flow := UScalar.eq_of_val_eq (by rw [← tells.flow, packet])
    have size : t.size.val = p.size_bytes.val := by rw [← tells.size, listed.bytes is]
    have data : decide (t.kind = .data) = forward p.kind := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, ← tells.data, packet]
    have walked := walks.of (by unfold Facts.travels; rw [packet] at lane; exact lane) fits
    rw [flow, size, data] at walked
    refine noted (last := last) tabled.rates fun f found => ?_
    rw [own]
    exact walked f found
  · exact sprayed p known tells own

end DispatchProof.Wiring
