import Proof.Dispatch.OnSpec.HostSteps

/-! # What the run says of the packets of the sources

`Whole` and `Announced` are premises of the steps of a host. The first says that a packet that arrives at a constant source has the size of
the source, and the second that the timer of a message inside a server is for a flow of a stage. Both follow from the state of the run
and from the checks of the validator (`whole_packet`, `noticed_timer`). -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly Start

section
variable {net : image.SimulationImage} {slot : Nat} {k : HostArm.Kept} {s₀ : image.HostState}

/-- Data that passed the check has the size of its source. -/
theorem full_size {q : image.PacketDescriptor} {size : U64} (full : validate.source.full_packet q size = ok true) (data : kindOf q.kind = .data) :
    q.size_bytes = size := by
  cases kind : q.kind <;> simp_all [validate.source.full_packet, image.PacketKind.is_data, kindOf]

/-- **A packet that arrives at a constant source without a stage has the size of the source.** -/
theorem ConstantsAll.size (check : ConstantsAll net) (one : OneSender net) (now : OccursAt net slot k)
    (first : net.host_states.val[slot]? = some s₀) {i : Nat} (free : Ungated s₀.stages.val i) {g : image.FlowGeneratorState}
    {c : image.ConstantGenerator} (at' : k.state.generators.val[i]? = some g) (kind : g.kind = .Constant c)
    {packet : image.PacketDescriptor} (told : Given net (factsOf packet) ∨ Edges.Fits net (factsOf packet))
    (data : kindOf packet.kind = .data) (flow : g.flow = packet.flow) : packet.size_bytes = c.packet_size_bytes := by
  have inS := List.mem_of_getElem? first
  have eq := congrArg (·[i]?) (now.fixed first)
  simp only [List.getElem?_map, at', Option.map_some] at eq
  obtain ⟨g₀, at₀, eq⟩ := Option.map_eq_some_iff.mp eq.symm
  have own : g₀.flow = packet.flow := (congrArg Prod.fst eq).trans flow
  have eq := congrArg Prod.snd eq
  simp only [fixedOf, kind] at eq
  cases old : g₀.kind <;> rw [old] at eq <;> try cases eq
  rename_i c₀
  have same : c₀.packet_size_bytes = c.packet_size_bytes := by simp only [Transport.constant.injEq] at eq; exact eq.1
  rw [← same]
  rcases told with ⟨⟨q, inQ, facts⟩, _⟩ | fits
  · rw [← show q.size_bytes = packet.size_bytes from congrArg Facts.size facts]
    exact full_size (check.whole q inQ s₀ inS i g₀ at₀ free c₀ old (own.trans (congrArg Facts.flow facts).symm)) ((congrArg Facts.kind facts).trans data)
  · have sends := fits.2.2
    simp only [factsOf, data] at sends
    obtain ⟨s₁, inS₁, g₁, inG₁, flow₁, _, _, whole⟩ := sends
    obtain rfl := one.single s₁ inS₁ g₁ inG₁ s₀ inS g₀ (List.mem_of_getElem? at₀) (flow₁.trans own.symm)
    exact whole c₀.packet_size_bytes c₀.first_departure_ns (by simp [fixedOf, old])
      (SourceProof.shape_ok c₀ (check.checked s₀ inS i g₁ at₀ free c₀ old).1).2.1

end

/-- The image has no stage message if it has no stages. The validator accepts such a packet only for a stage. -/
def Silent (im : image.SimulationImage) : Prop := ∀ q ∈ im.initial_packets.val, q.kind = .StageNotify → Edges.Noticed im q.flow

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-- Two descriptors with the same facts are both stage messages, or neither is. -/
theorem notice_kind {k : image.PacketKind} : kindOf k = .stageNotify ↔ k = .StageNotify := by
  cases k <;> simp [kindOf]

/-- **What the run says of the packet of a pacing timer.** -/
theorem told_timed (fits : r.fits = Edges.Fits r.net) {x : Rust} {s : MachineState Rows} (sync : Synced r.image r.shape x s) {a : Raw}
    {mark : Bool} (pending : wire a mark ∈ s.pending) (kind : a.kind = .PacingTimer)
    (carries : Deferred (r.image.packetIdentity a.payload.val).kind) {u : Content} (known : r.values.timed a.payload.val = some u) :
    Given r.net (factsOf u.2) ∨ Edges.Fits r.net (factsOf u.2) := by
  obtain ⟨_, _, _, _, inv⟩ := sync
  have during : r.During x s := inv.2.2.2.2.2.2.2
  obtain ⟨c, here, there, _⟩ := during.carries _ pending ⟨congrArg EventProof.kind kind, carries⟩
  cases Option.some.inj (there.symm.trans known)
  obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp here
  split at is
  · cases is
  · obtain rfl := Option.some.inj is
    have := during.fits _ (factsOf e.descriptor) (by change (SwitchArm.packets x _).map _ = _; rw [stored]; rfl)
    have this : Given r.net _ ∨ r.fits _ := this.imp (·.2) id
    rwa [fits] at this

/-- **The image names the flow of the packet of a pacing timer.** -/
theorem timed_flow (listed : Listed r.image r.values.identity) {x : Rust} {s : MachineState Rows} (sync : Synced r.image r.shape x s) {a : Raw}
    {mark : Bool} (pending : wire a mark ∈ s.pending) (kind : a.kind = .PacingTimer)
    (carries : Deferred (r.image.packetIdentity a.payload.val).kind) {u : Content} (known : r.values.timed a.payload.val = some u) :
    u.2.flow.val = tokenFlow r.image a := by
  obtain ⟨_, _, _, _, inv⟩ := sync
  have during : r.During x s := inv.2.2.2.2.2.2.2
  obtain ⟨c, here, there, _⟩ := during.carries _ pending ⟨congrArg EventProof.kind kind, carries⟩
  cases Option.some.inj (there.symm.trans known)
  obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp here
  split at is
  · cases is
  · obtain rfl := Option.some.inj is
    have held : r.facts.identity x a.payload.val = some (factsOf e.descriptor) := by
      change (SwitchArm.packets x a.payload.val).map _ = _; rw [show SwitchArm.packets x a.payload.val = some e from stored]; rfl
    unfold tokenFlow
    rw [listed.packet (identified_iff.mpr ⟨during.known _ _ held, (during.fits _ _ held).imp (·.1) id⟩)]
    rfl

/-- **A packet that arrives at its source is data.** -/
theorem brought_data (listed : Listed r.image r.values.identity) {x : Rust} {s : MachineState Rows} (sync : Synced r.image r.shape x s) {a : Raw}
    {mark : Bool} (pending : wire a mark ∈ s.pending) (kind : a.kind = .PacketArrival) {packet : image.PacketDescriptor}
    (brings : Brings r.values.content a packet) : kindOf packet.kind = .data := by
  obtain ⟨_, _, _, _, inv⟩ := sync
  have during : r.During x s := inv.2.2.2.2.2.2.2
  obtain ⟨_, brought⟩ := brings
  obtain ⟨c, here, there, _⟩ := during.comes _ pending (.inr (congrArg EventProof.kind kind))
  cases Option.some.inj (there.symm.trans brought)
  obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp here
  split at is
  · cases is
  · obtain rfl : e.descriptor = packet := congrArg Prod.snd (Option.some.inj is)
    have data : (r.image.packetIdentity a.payload.val).kind = .data := ((during.begins _ pending).source (congrArg EventProof.kind kind)).1
    have held : r.facts.identity x a.payload.val = some (factsOf e.descriptor) := by
      change (SwitchArm.packets x a.payload.val).map _ = _; rw [show SwitchArm.packets x a.payload.val = some e from stored]; rfl
    rwa [listed.packet (identified_iff.mpr ⟨during.known _ _ held, (during.fits _ _ held).imp (·.1) id⟩)] at data

/-- **A packet that arrives at its source is data**, and the run made it or the image has it. -/
theorem brought_sized (listed : Listed r.image r.values.identity) (fits : r.fits = Edges.Fits r.net)
    {x : Rust} {s : MachineState Rows} (sync : Synced r.image r.shape x s) {a : Raw} {mark : Bool} (pending : wire a mark ∈ s.pending)
    (kind : a.kind = .PacketArrival) {time : Option Nat} {d : image.PacketDescriptor} (came : r.brings a = some (time, d)) :
    kindOf d.kind = .data ∧ (Given r.net (factsOf d) ∨ Edges.Fits r.net (factsOf d)) := by
  obtain ⟨⟨t, packet⟩, is, eq⟩ := Option.map_eq_some_iff.mp came
  cases eq
  have brings : Brings r.values.content a packet := ⟨t, is⟩
  have data := brought_data listed sync pending kind brings
  have made := told fits sync pending (.inr (congrArg EventProof.kind kind)) packet brings
  exact ⟨data, made⟩

/-- **A packet that arrives at a constant source without a stage has the size of the source.** -/
theorem whole_packet {slot : Nat} {k : HostArm.Kept} (check : ConstantsAll r.net) (one : OneSender r.net) (now : OccursAt r.net slot k)
    (listed : Listed r.image r.values.identity) (fits : r.fits = Edges.Fits r.net) {x : Rust} {s : MachineState Rows}
    (sync : Synced r.image r.shape x s) {a : Raw} {mark : Bool} (pending : wire a mark ∈ s.pending) (kind : a.kind = .PacketArrival)
    (time : Option Nat) (d : image.PacketDescriptor) (came : r.brings a = some (time, d)) : Whole k d := by
  intro i g c at' flow is free
  obtain ⟨data, told⟩ := brought_sized listed fits sync pending kind came
  obtain ⟨s₀, first⟩ := now.host
  exact check.size one now first (planned_gate (now.planned first).symm free) at' is told data flow

/-- **The timer of a message in a server is for a stage of a collective.** -/
theorem noticed_timer (fits : r.fits = Edges.Fits r.net) (silent : Silent r.net) {x : Rust} {s : MachineState Rows}
    (sync : Synced r.image r.shape x s) {a : Raw} {mark : Bool} (pending : wire a mark ∈ s.pending) (kind : a.kind = .PacingTimer) :
    Announced r.net r.image r.values.timed a := by
  intro carries u known is
  rcases told_timed fits sync pending kind carries known with ⟨⟨q, inQ, facts⟩, _⟩ | fits
  · rw [← show q.flow = u.2.flow from congrArg Facts.flow facts]
    exact silent q inQ (notice_kind.mp ((congrArg Facts.kind facts).trans (notice_kind.mpr is)))
  · exact fits.noticed (notice_kind.mpr is)

end DispatchProof.OnSpec
