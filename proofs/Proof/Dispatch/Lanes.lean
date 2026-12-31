import Proof.Dispatch.SenderChecks
import Proof.Dispatch.Ways

/-! # The arrivals of an image outside the network, and its inputs

A pending input is data at the source of its flow, so it stands at the start of its
course. A stage notice goes from the source of its flow to the target, and a PFC or
credit frame to the LP that sends on the controlled link. A pending timer carries a
token, or an unmarked packet for later: plain data or a notice.

`Lanes` and `Claims` are facts of an image that the validator accepted. For the inputs and the
notices they are the returns of `validate::senders::input` and `notice`. The packet of a pending timer
passes `compute_token` or `stage_notice`. `Check.token` and `Check.stageNotice` give `Claims` from these.
We assume that `validate_events` and `validate_generators` run these checks for each packet. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec
open Model SwitchArm
open HostArm (kindOf forward linkOf)

variable {im : Image} {via : Wiring.Choices} {bits : SentBits} {c : Caches}
  {net : SimulationImage (family (Role HostArm.Kept))}

/-- **The arrivals outside the network.** `inputs` is about a `PacketArrival`, `notices`
    about a stage notice, whose flow joins two hosts (`validate::channel::off_fabric`), and
    `frames` about a PFC or credit frame, whose controlled link leaves the target. -/
structure Lanes (im : Image) : Prop where
  inputs : ∀ e ∈ im.initial_events.val, e.kind = .PacketArrival → ∃ q ∈ im.initial_packets.val, q.id = e.payload ∧
    ∃ f ∈ im.flows.val, f.id = q.flow ∧ validate.senders.input q f.source e.target = ok true
  notices : ∀ e ∈ im.initial_events.val, Brings e → ∀ q ∈ im.initial_packets.val, q.id = e.payload →
    q.kind = .StageNotify → ∃ f ∈ im.flows.val, f.id = q.flow ∧ validate.channel.off_fabric f = ok true ∧
      ∃ origin, validate.senders.notice f origin e.target = ok true
  frames : ∀ e ∈ im.initial_events.val, Brings e → ∀ q ∈ im.initial_packets.val, q.id = e.payload →
    ∀ h, kindOf q.kind = .pfc h → ∃ (egress : event.LinkId) (l : image.LinkDescriptor),
      egress.val = h.controlledLink ∧ linkOf im egress = some l ∧ l.source = e.target
  /-- A timer token is on no link. -/
  tokens : ∀ e ∈ im.initial_events.val, Brings e → ∀ q ∈ im.initial_packets.val, q.id = e.payload →
    kindOf q.kind ≠ .rocePacingTimer

variable (h : Imports bits im c net)

include h in
/-- The model sees an uncut packet with the kind that it has in the image. -/
theorem Imports.kind {q : Packet} (mem : q ∈ imported im) (uncut : kindOf q.kind ≠ .roceTrimmed) :
    (net.packetIdentity q.id.val).kind = kindOf q.kind := by
  rw [h.packets q mem, originalOf_intact uncut]; rfl

/-- The packet of an arrival is stored. -/
theorem arrival_stored {e : FelProof.Live.Raw} {q : Packet} (me : e ∈ im.initial_events.val) (comes : Brings e)
    (mem : q ∈ im.initial_packets.val) (id : q.id = e.payload) : q ∈ imported im :=
  placed_import mem (id ▸ brought_placed me comes)

include h in
/-- **An arrival outside the network is on its course.** -/
theorem Lanes.course (lanes : Lanes im) (ids : (im.flows.val.map (·.id.val)).Nodup)
    (dense : ∀ j (h : j < im.links.val.length), (im.links.val[j]).id.val = j) :
    ∀ e ∈ im.initial_events.val, Brings e → ∀ q ∈ im.initial_packets.val, q.id = e.payload →
      (kindOf q.kind).deliveryLane ≠ some .service → e.target.val ∈ Wiring.courseOf net im via q.id.val := by
  intro e me comes q mem id lane
  have inside := arrival_stored me comes mem id
  have uncut : kindOf q.kind ≠ .roceTrimmed := fun cut => lane (by rw [cut]; rfl)
  have kind := h.kind inside uncut
  cases k : kindOf q.kind with
  | roceTrimmed => simp [k, PacketKind.deliveryLane] at lane
  | data => simp [k, PacketKind.deliveryLane] at lane
  | feedback => simp [k, PacketKind.deliveryLane] at lane
  | rocePacingTimer => exact absurd k (lanes.tokens e me comes q mem id)
  | pfc header =>
    obtain ⟨egress, l, link, found, source⟩ := lanes.frames e me comes q mem id header k
    rw [← source]
    exact Wiring.frame (by simpa [slice_val] using dense) (kind.trans k) link found
  | stageNotify =>
    obtain ⟨f, mf, flow, apart, _, check⟩ := lanes.notices e me comes q mem id (by
      cases raw : q.kind <;> simp_all [kindOf])
    have ends := (Check.notice check).2
    have next := Wiring.notice (via := via) (by simpa [slice_val] using ids) (by simpa [slice_val] using mf)
      (by rw [h.packets q inside, originalOf_intact uncut]; exact (congrArg UScalar.val flow).symm) (kind.trans k) (flow_apart apart)
    rw [ends]
    obtain ⟨before, after, eq⟩ := next
    rw [← show _ = Wiring.courseOf net im via q.id.val from eq.symm]; simp

include h in
/-- **A pending input starts the course of its packet.** This is the first part of `Begins`. -/
theorem Lanes.begins (lanes : Lanes im) {A X Y : Type} {d : Driver A X Y} {t : Tables d net}
    (tabled : Wiring.Tabled d net im t) (decoded : Wiring.Decoded net im via) :
    ∀ b ∈ net.initialEvents, b.kind = .packetArrival → (net.packetIdentity b.payload).kind = .data ∧
      (Wiring.courseOf net im via b.payload).head? = some b.target := by
  intro b mem kind
  rw [h.events] at mem
  obtain ⟨e, me, rfl⟩ := List.mem_map.mp mem
  have raw : e.kind = .PacketArrival := by
    change EventProof.kind e.kind = _ at kind
    cases k : e.kind <;> simp_all [EventProof.kind]
  obtain ⟨q, mq, id, f, mf, flow, check⟩ := lanes.inputs e me raw
  obtain ⟨data, source⟩ := Check.input check
  change (net.packetIdentity e.payload.val).kind = .data ∧
    (Wiring.courseOf net im via e.payload.val).head? = some e.target.val
  rw [← id]
  have inside := arrival_stored me (.inr raw) mq id
  have uncut : kindOf q.kind ≠ .roceTrimmed := by rw [data]; decide
  have kind := (h.kind inside uncut).trans data
  refine ⟨kind, ?_⟩
  rw [Wiring.origin tabled decoded (by simpa [slice_val] using mf)
    (by rw [h.packets q inside, originalOf_intact uncut]; exact (congrArg UScalar.val flow).symm) (by rw [kind]; rfl), source]
  simp [kind]

/-! ## The packets of pending timers -/

/-- A pending timer carries a queue-pair token, an unmarked compute packet or a stage notice. -/
def Claims (im : Image) : Prop :=
  ∀ e ∈ im.initial_events.val, e.kind = .PacingTimer → ∃ q ∈ im.initial_packets.val, q.id = e.payload ∧
    (kindOf q.kind = .rocePacingTimer ∨ q.ecn_marked = false ∧ (q.kind = .Data ∨ q.kind = .StageNotify))

/-- The packet of a pending timer is stored. -/
theorem carried_stored {q : Packet} (mem : q ∈ im.initial_packets.val)
    (is : kindOf q.kind = .rocePacingTimer ∨ q.kind = .Data ∨ q.kind = .StageNotify) : q ∈ imported im := by
  refine List.mem_filter.mpr ⟨mem, ?_⟩
  cases kind : q.kind <;> simp_all [isTcpData, kindOf]

section Timers

variable (claims : Claims im)

include h claims in
/-- The packet of a booked timer, as the image has it. -/
theorem booked_packet {b : Event} (mem : b ∈ net.initialEvents) (books : Books net b) :
    ∃ q ∈ im.initial_packets.val, q.id.val = b.payload ∧ q.ecn_marked = false ∧ (q.kind = .Data ∨ q.kind = .StageNotify) := by
  obtain ⟨kind, deferred⟩ := books
  rw [h.events] at mem
  obtain ⟨e, me, rfl⟩ := List.mem_map.mp mem
  have raw := timer.mp kind
  obtain ⟨q, mq, id, token | ⟨clean, plain⟩⟩ := claims e me raw
  · change Deferred (net.packetIdentity e.payload.val).kind at deferred
    rw [← id, h.kind (carried_stored mq (.inl token)) (by rw [token]; decide), token] at deferred; rcases deferred with d | d <;> cases d
  · exact ⟨q, mq, congrArg UScalar.val id, clean, plain⟩

include h claims in
/-- **A pending pacing timer carries a token, or a packet for later.** This is the second part of `Begins`. -/
theorem Imports.paces : ∀ b ∈ net.initialEvents, b.kind = .pacingTimer →
    (net.packetIdentity b.payload).kind = .rocePacingTimer ∨ Deferred (net.packetIdentity b.payload).kind := by
  intro b mem kind
  rw [h.events] at mem
  obtain ⟨e, me, rfl⟩ := List.mem_map.mp mem
  obtain ⟨q, mq, id, is⟩ := claims e me (timer.mp kind)
  change (net.packetIdentity e.payload.val).kind = _ ∨ Deferred (net.packetIdentity e.payload.val).kind
  rw [← id, h.kind (carried_stored mq (is.imp_right (·.2))) (by rcases is with k | ⟨_, k | k⟩ <;> rw [k] <;> decide)]
  exact is.imp (fun token => token) fun ⟨_, plain⟩ => by
    rcases plain with kind | kind <;> rw [kind] <;> simp [kindOf, Deferred]

variable {mode : scalar.ObservationMode} {x : State}

include h claims in
/-- **`Stage.start`'s `carries`**: a booked packet is stored, unmarked, and data or a stage message. -/
theorem Starts.carries (start : Starts im mode x) : ∀ b ∈ net.initialEvents, Books net b →
    ∃ u, content x b.payload = some u ∧ ForLater u := by
  intro b mem books
  obtain ⟨q, mq, id, clean, plain⟩ := booked_packet h claims mem books
  have entered : q ∈ imported im := by
    refine List.mem_filter.mpr ⟨mq, ?_⟩
    rcases plain with kind | kind <;> simp [isTcpData, kind]
  obtain ⟨e, stored, same'⟩ := start.stored entered
  rw [← id]
  refine ⟨(e.sourceTime, e.descriptor), ?_, by rw [same']; exact ⟨clean, plain⟩⟩
  simp [content, stored, (start.entry stored).2.2]

include h claims in
/-- **The second half of `Stage.start`'s `blank`**: no LP has a record of a booked packet. -/
theorem Starts.unrecorded (start : Starts im mode x) (tabled : Tabled im)
    (ids : (im.initial_packets.val.map (·.id.val)).Nodup) {m : NodeDescriptor} {p : Nat}
    (has : HostArm.held x m p ≠ SideRecords.empty) : ∀ b ∈ net.initialEvents, Books net b → b.payload ≠ p := by
  intro b mem books same'
  obtain ⟨q, mq, id, _, plain⟩ := booked_packet h claims mem books
  obtain ⟨r, mr, id', tele⟩ := start.recorded tabled has
  obtain rfl := List.inj_on_of_nodup_map ids mq mr (id.trans (same'.trans id'.symm))
  rcases plain with kind | kind <;> simp [telemetry, optioned, kind] at tele

end Timers

end DispatchProof.Start
