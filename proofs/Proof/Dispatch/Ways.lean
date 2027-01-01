import Proof.Dispatch.Begin
import Proof.Dispatch.Wired
import Proof.Hpcc.Admit

/-! # The ways of the packets of an image

The validator looks for each packet of the image on the packet's way: the links
of its decoded path, otherwise of its flow's route. An LP that holds a packet
sends on one of these links, and an arrival is at an LP of the way. From this
follow the parts of `Positions` about courses, and that a waiting packet goes
over links and has its path. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model SwitchArm
open HostArm (kindOf forward decodes sprays decoded_plain)
open Completion (drawnFor choiceAt newest)

variable {im : Image} {course : Course} {via : Wiring.Choices}

/-- The path and the last LP of packet `q`, as `packet_route` and `packet_terminal` or the
    decoded path give them. -/
def Way (im : Image) (via : Option spray.DecodedPath) (q : Packet) (path : Slice event.LinkId)
    (terminal : event.NodeId) : Prop :=
  ∃ f ∈ im.flows.val, f.id = q.flow ∧ validate.packet_terminal f q.kind = ok terminal ∧
    match via with
    | some p => forward q.kind = true ∧ path.val = p.links.val.take p.len.val
    | none => validate.packet_route f q.kind = ok path

/-- **Only a packet with a lane of its own has no way**: a packet with a way goes over links,
    or it is a control frame. -/
theorem Way.lane {v : Option spray.DecodedPath} {q : Packet} {path : Slice event.LinkId}
    {terminal : event.NodeId} (way : Way im v q path terminal) (some' : path.val ≠ []) :
    (kindOf q.kind).deliveryLane = some .service ∨ ∃ h, kindOf q.kind = .pfc h := by
  obtain ⟨f, _, _, _, route⟩ := way
  cases v with
  | some p =>
    have data := route.1
    rw [HostArm.forward_kind] at data
    left; rcases of_decide_eq_true data with kind | kind <;> rw [kind] <;> rfl
  | none =>
    cases kind : q.kind <;> rw [kind] at route <;>
      first
      | exact .inl rfl
      | exact .inr ⟨_, rfl⟩
      | exact absurd (congrArg (·.val) (same route)).symm (by simpa [Array.to_slice, Std.Array.empty] using some')

/-- The way of a packet that goes over links is the trip of `courseOf`. -/
theorem Way.trip {v : Option spray.DecodedPath} {q : Packet} {path : Slice event.LinkId}
    {terminal : event.NodeId} (way : Way im v q path terminal)
    (lane : (kindOf q.kind).deliveryLane = some .service) :
    ∃ f ∈ im.flows.val, f.id = q.flow ∧ Wiring.trip v f (forward q.kind) = (path.val, terminal) := by
  obtain ⟨f, mem, id, last, route⟩ := way
  refine ⟨f, mem, id, ?_⟩
  cases kind : q.kind <;> rw [kind] at last lane <;> cases v <;>
    simp_all [Wiring.trip, HostArm.forward_kind, kindOf, validate.packet_terminal, validate.packet_route,
      PacketKind.deliveryLane, slice_val] <;> (cases route; simp [slice_val])

/-- **What the validator finds on the ways.** `held` is `validate_payload_egress`, `brought` the
    checks of an arrival. `framed` and `served` say that a control frame of the image is in
    flight and that no port sends one. -/
structure Stands (im : Image) (via : Wiring.Choices) : Prop where
  held : ∀ d ∈ im.nodes.val, ∀ x ∈ heldAt im d, ∃ q ∈ im.initial_packets.val, q.id.val = x.1 ∧
    ∃ path terminal step, Way im (via q.id) q path terminal ∧
      validate.placement.leaving im.links.deref path d.id = ok (some step)
  brought : ∀ e ∈ im.initial_events.val, Brings e → ∃ q ∈ im.initial_packets.val, q.id = e.payload ∧
    ((kindOf q.kind).deliveryLane = some .service → ∃ path terminal, Way im (via q.id) q path terminal ∧
      path.val ≠ [] ∧ (e.target = terminal ∨
        ∃ step, validate.placement.leaving im.links.deref path e.target = ok (some step)))
  framed : ∀ q ∈ im.initial_packets.val, (∃ h, kindOf q.kind = .pfc h) →
    ∃ e ∈ im.initial_events.val, e.kind = .RemoteArrival ∧ e.payload = q.id
  served : ∀ e ∈ im.initial_events.val, e.kind = .TxComplete → ∀ q ∈ im.initial_packets.val,
    q.id = e.payload → ∀ h, kindOf q.kind ≠ .pfc h
  raised : Raised im

/-- The course of an imported packet that goes over links is its way. -/
def Follows (im : Image) (via : Wiring.Choices) (course : Course) : Prop :=
  ∀ q ∈ imported im, (kindOf q.kind).deliveryLane = some .service →
    ∀ path terminal, Way im (via q.id) q path terminal → path.val ≠ [] →
      course q.id.val = (Route.lps im.links.deref path.val terminal).map (·.val)

theorem leaving_some {links : Slice image.LinkDescriptor} {path : Slice event.LinkId} {source : event.NodeId}
    {step : Usize} (run : validate.placement.leaving links path source = ok (some step)) : path.val ≠ [] := by
  obtain ⟨id, _, here, _⟩ := Placed.leaving_loop _ rfl run
  intro none
  simp [none] at here

/-- A packet at an LP is on a wire, or it waits in the high FIFO of a switch. -/
theorem held_placed {d : image.NodeDescriptor} {q : Packet} {w : Bool} (own : (q.id.val, w) ∈ heldAt im d) :
    q.id ∈ placed im ∨ ∃ s ∈ im.switch_states.val, ∃ u ∈ s.queues.val, q.id ∈ Completion.high u.pfc := by
  have look {waiting : List event.PayloadId} {busy : Option event.PayloadId}
      (mem : (q.id.val, w) ∈ Owners.held waiting busy) : q.id ∈ port waiting busy := by
    rcases List.mem_append.mp mem with mem | mem <;> obtain ⟨p, mem, same'⟩ := List.mem_map.mp mem <;>
      obtain rfl := UScalar.eq_of_val_eq (congrArg Prod.fst same')
    · exact List.mem_append_left _ mem
    · exact List.mem_append_right _ mem
  obtain ⟨id, kind, slot⟩ := d
  cases kind with
  | Host =>
    change _ ∈ (im.host_states.val[slot.val]?).elim [] Owners.hostHeld at own
    cases here : im.host_states.val[slot.val]? with
    | none => rw [here] at own; exact nomatch own
    | some h =>
      rw [here] at own
      exact .inl <| List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨h, List.mem_of_getElem? here, look own⟩))
  | Switch =>
    change _ ∈ (im.switch_states.val[slot.val]?).elim [] Owners.switchHeld at own
    cases here : im.switch_states.val[slot.val]? with
    | none => rw [here] at own; exact nomatch own
    | some s =>
      rw [here] at own
      obtain ⟨port, mq, own⟩ := List.mem_flatMap.mp own
      rcases List.mem_append.mp (look own) with waits | serves
      · rcases List.mem_append.mp waits with first | plain
        · exact .inr ⟨s, List.mem_of_getElem? here, port, mq, first⟩
        · exact .inl <| List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, List.mem_of_getElem? here,
            List.mem_flatMap.mpr ⟨port, mq, List.mem_append_left _ plain⟩⟩)
      · exact .inl <| List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, List.mem_of_getElem? here,
          List.mem_flatMap.mpr ⟨port, mq, List.mem_append_right _ serves⟩⟩)

/-- **A packet at an LP is imported.** -/
theorem held_import (raised : Raised im) {d : image.NodeDescriptor} {q : Packet} {w : Bool} (mem : q ∈ im.initial_packets.val)
    (own : (q.id.val, w) ∈ heldAt im d) : q ∈ imported im := by
  rcases held_placed own with on | ⟨s, ms, u, mu, first⟩
  · exact placed_import mem on
  · exact List.mem_filter.mpr ⟨mem, by simp [raised s ms u mu q mem first]⟩

section Places

variable (stands : Stands im via) (follows : Follows im via course)
  (outside : ∀ e ∈ im.initial_events.val,
    Owners.Outside (Owners.allHeld im.nodes.val im.host_states.val im.switch_states.val) e)
  (ends : ∀ d ∈ im.nodes.val, ∀ p, (p, false) ∈ heldAt im d → ∃ e ∈ im.initial_events.val,
    e.kind = .TxComplete ∧ e.target.val = d.id.val ∧ e.payload.val = p)

include stands outside ends in
/-- **A held packet goes over links**, from the LP that holds it. -/
theorem Stands.holds {d : image.NodeDescriptor} (own : d ∈ im.nodes.val) {p : Nat} {w : Bool}
    (holds : (p, w) ∈ heldAt im d) :
    ∃ q ∈ im.initial_packets.val, q.id.val = p ∧ (kindOf q.kind).deliveryLane = some .service ∧
      ∃ path terminal step, Way im (via q.id) q path terminal ∧
        validate.placement.leaving im.links.deref path d.id = ok (some step) := by
  obtain ⟨q, mem, id, path, terminal, step, way, leaves⟩ := stands.held d own _ holds
  refine ⟨q, mem, id, ?_, path, terminal, step, way, leaves⟩
  rcases way.lane (leaving_some leaves) with lane | ⟨h, frame⟩
  · exact lane
  · cases w with
    | true =>
      obtain ⟨e, me, kind, same'⟩ := stands.framed q mem ⟨h, frame⟩
      refine absurd holds ?_
      rw [← show q.id.val = p from id, ← same']
      exact not_waiting outside me (.inl kind) own
    | false =>
      obtain ⟨e, me, kind, _, same'⟩ := ends d own p holds
      exact absurd frame (stands.served e me kind q mem (UScalar.eq_of_val_eq (id.trans same'.symm)) h)

include stands follows outside ends in
/-- **An LP that holds a packet is on its course.** -/
theorem Stands.home : ∀ d ∈ im.nodes.val, ∀ y ∈ heldAt im d, d.id.val ∈ course y.1 := by
  rintro d own ⟨p, w⟩ holds
  obtain ⟨q, mem, id, lane, path, terminal, step, way, leaves⟩ := stands.holds outside ends own holds
  change d.id.val ∈ course p
  rw [← id]
  have mem := held_import stands.raised (w := w) mem (by rw [id]; exact holds)
  exact Placed.leaving_on leaves (follows q mem lane path terminal way (leaving_some leaves))

include stands follows in
/-- **An arriving packet is on its course**, if the lanes of notices and frames are. -/
theorem Stands.enters (lanes : ∀ e ∈ im.initial_events.val, Brings e → ∀ q ∈ im.initial_packets.val,
      q.id = e.payload → (kindOf q.kind).deliveryLane ≠ some .service → e.target.val ∈ course q.id.val) :
    ∀ e ∈ im.initial_events.val, Brings e → e.target.val ∈ course e.payload.val := by
  intro e me comes
  obtain ⟨q, mem, id, over⟩ := stands.brought e me comes
  rw [← id]
  by_cases lane : (kindOf q.kind).deliveryLane = some .service
  · obtain ⟨path, terminal, way, some', at'⟩ := over lane
    have here := follows q (placed_import mem (id ▸ brought_placed me comes)) lane path terminal way some'
    rcases at' with last | ⟨step, leaves⟩
    · rw [here, last]; simp [Route.lps]
    · exact Placed.leaving_on leaves here
  · exact lanes e me comes q mem id lane

include stands in
/-- Every packet at an LP or in flight is one of the image. -/
theorem Stands.known (p : Nat) (used : (∃ d ∈ im.nodes.val, ∃ w, (p, w) ∈ heldAt im d) ∨
    (∃ e ∈ im.initial_events.val, Brings e ∧ e.payload.val = p)) : ∃ q ∈ im.initial_packets.val, q.id.val = p := by
  rcases used with ⟨d, own, w, holds⟩ | ⟨e, me, comes, rfl⟩
  · obtain ⟨q, mem, id, _⟩ := stands.held d own _ holds
    exact ⟨q, mem, id⟩
  · obtain ⟨q, mem, id, _⟩ := stands.brought e me comes
    exact ⟨q, mem, congrArg UScalar.val id⟩

end Places

/-! ## The course of a way -/

theorem originalOf_forward (im : Image) (d : Packet) : decide ((originalOf im d).kind = .data) = forward d.kind := by
  rw [HostArm.forward_kind]
  by_cases header : kindOf d.kind = .roceTrimmed
  · rw [originalOf_header header, header]; rfl
  · rw [originalOf_intact header]
    exact decide_eq_decide.mpr ⟨.inl, fun h => h.resolve_right header⟩

theorem originalOf_lane (im : Image) (d : Packet) : (originalOf im d).kind.deliveryLane = (kindOf d.kind).deliveryLane := by
  by_cases header : kindOf d.kind = .roceTrimmed
  · rw [originalOf_header header, header]; rfl
  · rw [originalOf_intact header]; rfl

/-- **`courseOf` follows the ways** of the packets that go over links. -/
theorem follows {bits : SentBits} {c : Caches} {net : SimulationImage (family (Role HostArm.Kept))}
    (h : Imports bits im c net) (ids : (im.flows.val.map (·.id.val)).Nodup) :
    Follows im via (Wiring.courseOf net im via) := by
  intro q mem lane path terminal way some'
  obtain ⟨f, mf, id, trip⟩ := way.trip lane
  have pick : im.flows.deref.val.find? (·.id.val == q.flow.val) = some f := by
    rw [slice_val]
    obtain ⟨g, hit⟩ : ∃ g, im.flows.val.find? (·.id.val == q.flow.val) = some g :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨f, mf, by simp [id]⟩)
    rw [hit, List.inj_on_of_nodup_map ids (List.mem_of_find?_eq_some hit) mf
      ((by simpa using List.find?_some hit : g.id.val = q.flow.val).trans (congrArg UScalar.val id.symm))]
  have data : decide ((net.packetIdentity q.id.val).kind = .data) = forward q.kind := by
    rw [h.packets q mem]; exact originalOf_forward im q
  have flow : (net.packetIdentity q.id.val).flow = q.flow.val := by rw [h.packets q mem]; rfl
  have served : (net.packetIdentity q.id.val).kind.deliveryLane = some .service := by rw [h.packets q mem, originalOf_lane]; exact lane
  rw [Wiring.course_travels served (flow ▸ pick), Wiring.chosen_eq, data, trip]
  simp only [some', ite_false]

/-! ## All positions -/

/-- The validator takes a completion of the image and another event of its packet for one transmission only on
    the packet's way (`same_transmission_siblings`). -/
def Siblings {T : Type} (im : Image) (via : Wiring.Choices) (siblings : core.ops.function.Fn T (Raw × Raw) Bool)
    (s : T) : Prop :=
  ∀ a ∈ im.initial_events.val, a.kind = .TxComplete → ∀ b : Raw, siblings.call s (a, b) = ok true → ∃ q ∈ im.initial_packets.val, q.id = a.payload ∧
    ∃ path terminal, Way im (via q.id) q path terminal ∧
      validate.placement.one_transmission im.links.deref path terminal a b = ok true

/-- **The positions of an accepted image.** -/
theorem Stands.positions {T1 : Type} {siblings : core.ops.function.Fn T1 (Raw × Raw) Bool} {s1 : T1} (stands : Stands im via)
    (follows : Follows im via course) (distinct : ∀ p, (course p).Nodup)
    (outside : ∀ e ∈ im.initial_events.val,
      Owners.Outside (Owners.allHeld im.nodes.val im.host_states.val im.switch_states.val) e)
    (services : Services im)
    (owners : validate.ownership.unique_payloads im.nodes.deref im.host_states.deref im.switch_states.deref
      im.initial_events.deref = ok (.Ok ()))
    (slots : Slots.Exact .Switch im.nodes.val im.switch_states.val.length)
    (places : validate.placement.positions siblings im.initial_events.deref s1 = ok (.Ok ()))
    (dense : ∀ (i : Nat) (d : image.NodeDescriptor), im.nodes.val[i]? = some d → d.id.val = i)
    (declared : ∀ e ∈ im.initial_events.val, e.target.val < im.nodes.val.length) (one : OneQueue im)
    (pairs : Siblings im via siblings s1)
    (lanes : ∀ e ∈ im.initial_events.val, Brings e → ∀ q ∈ im.initial_packets.val,
      q.id = e.payload → (kindOf q.kind).deliveryLane ≠ some .service → e.target.val ∈ course q.id.val)
    (made : ∀ q ∈ im.initial_packets.val, ∀ d ∈ im.nodes.val, d.id.val = q.id.val % im.nodes.val.length →
      q.id.val / im.nodes.val.length < nextId im d) : Positions im course := by
  obtain ⟨serving, served⟩ := completions_match services owners slots dense declared one
  refine ⟨serving, served, completes_once places, arrives_ahead places ?_ distinct,
    stands.home follows outside served, stands.enters follows lanes, stands.known, made⟩
  intro a ma kind b both
  obtain ⟨q, mem, id, path, terminal, way, sent⟩ := pairs a ma kind b both
  have some' : path.val ≠ [] := by
    obtain ⟨step, run⟩ := Placed.transmission_leaves sent
    exact leaving_some run
  refine ⟨path, terminal, sent, ?_⟩
  rw [← id]
  obtain ⟨d, own, target⟩ : ∃ d ∈ im.nodes.val, d.id.val = a.target.val :=
    ⟨_, List.getElem_mem (declared a ma), dense _ _ (List.getElem?_eq_getElem (declared a ma))⟩
  have mem' := held_import stands.raised mem (by rw [id]; exact serving a ma kind d own target)
  refine follows q mem' ?_ path terminal way some'
  rcases way.lane some' with lane | ⟨h, frame⟩
  · exact lane
  · exact absurd frame (stands.served a ma kind q mem id h)

/-! ## Waiting packets -/

variable {mode : scalar.ObservationMode} {x : State}

/-- **What `validate_live_packet_choices` checks**: each packet of a sprayed flow that waits or
    is on a link has its choice, and the engine decodes it. A choice belongs to a packet of such a flow that
    waits, is in service or is on a link, and that is data or an answer (`packet_needs_spray_choice`). -/
structure Decodes (SPRAY : Bool) (im : Image) (x : State) : Prop where
  paths : ∀ q ∈ im.initial_packets.val, ((∃ d ∈ im.nodes.val, (q.id.val, true) ∈ heldAt im d) ∨
      ∃ e ∈ im.initial_events.val, e.kind = .RemoteArrival ∧ e.payload = q.id) →
    (SPRAY && sprays im q) = true → ∃ path, decodes SPRAY x q = ok (some path)
  listed : ∀ plan, im.spray = some plan → ∀ c ∈ plan.packet_choices.val, ∃ q ∈ im.initial_packets.val, q.id = c.payload ∧
    ((∃ d ∈ im.nodes.val, ∃ w, (q.id.val, w) ∈ heldAt im d) ∨
      ∃ e ∈ im.initial_events.val, e.kind = .RemoteArrival ∧ e.payload = q.id) ∧
      (kindOf q.kind).deliveryLane = some .service ∧ sprays im q = true

theorem choices_listed {p : Nat} (l : List spray.SprayPacketChoice) (has : choices l p ≠ none) :
    ∃ c ∈ l, c.payload.val = p := by
  suffices ∀ m : StoreSpec.Map scalar.SprayPacketEntry,
      l.foldl (fun m c => m.put c.payload.val ⟨c.payload, c.value⟩) m p ≠ none → m p ≠ none ∨ ∃ c ∈ l, c.payload.val = p from
    (this _ has).resolve_left (by simp [StoreSpec.Map.empty])
  clear has
  induction l with
  | nil => exact fun _ has => .inl has
  | cons c l ih =>
    intro m has
    rcases ih _ has with old | ⟨d, mem, eq⟩
    · by_cases here : c.payload.val = p
      · exact .inr ⟨c, List.mem_cons_self, here⟩
      · exact .inl (by simpa [StoreSpec.Map.put, Ne.symm here] using old)
    · exact .inr ⟨d, List.mem_cons_of_mem _ mem, eq⟩

/-- Each choice at the start is one that the image lists, for a packet of a sprayed flow in the service lane that waits, is in service or is
    on a link. -/
theorem Starts.listed_choice {SPRAY : Bool} (start : Starts im mode x)
    (few : ∀ plan, im.spray = some plan → plan.packet_choices.val.length ≤ 2 ^ 30) (decoded : Decodes SPRAY im x) {p : Nat} (has : Noted x p) :
    ∃ q ∈ im.initial_packets.val, q.id.val = p ∧ ((∃ d ∈ im.nodes.val, ∃ w, (q.id.val, w) ∈ heldAt im d) ∨
      ∃ e ∈ im.initial_events.val, e.kind = .RemoteArrival ∧ e.payload = q.id) ∧ (kindOf q.kind).deliveryLane = some .service ∧ sprays im q = true := by
  obtain ⟨id, rfl, drawn⟩ := has
  have sprayed := start.sprayed few
  unfold Sprayed at sprayed
  cases plan : im.spray with
  | none => rw [plan] at sprayed; simp [drawnFor, sprayed] at drawn
  | some plan' =>
    rw [plan] at sprayed
    obtain ⟨runtime, there, _, view, gone, _⟩ := sprayed
    simp only [drawnFor, there, Option.bind_some, choiceAt, view] at drawn
    cases entry : choices plan'.packet_choices.val id.val with
    | none => simp [entry, gone, newest] at drawn
    | some _ =>
      obtain ⟨c, mem, eq⟩ := choices_listed _ (by rw [entry]; simp)
      obtain ⟨q, own, same', where', lane⟩ := decoded.listed _ plan c mem
      exact ⟨q, own, (congrArg UScalar.val same').trans eq, where', lane⟩

/-- **`Stage.start`'s `steered`**: a packet with a choice goes over links in the service lane. -/
theorem Starts.steered {SPRAY : Bool} (start : Starts im mode x)
    (few : ∀ plan, im.spray = some plan → plan.packet_choices.val.length ≤ 2 ^ 30) (decoded : Decodes SPRAY im x) (raised : Raised im) {p : Nat} (has : Noted x p) :
    ∃ t, (SwitchArm.packets x p).map (factsOf ·.descriptor) = some t ∧ t.travels := by
  obtain ⟨q, own, rfl, where', lane, _⟩ := start.listed_choice few decoded has
  have placed : q ∈ imported im := by
    rcases where' with ⟨d, _, w, held⟩ | ⟨e, mem, is, eq⟩
    · exact held_import raised own held
    · exact placed_import own (eq ▸ brought_placed mem (.inl is))
  obtain ⟨e, stored, rfl⟩ := start.stored placed
  exact ⟨factsOf e.descriptor, by rw [show SwitchArm.packets x e.descriptor.id.val = some e from stored]; rfl, lane⟩

/-- **`Stage.start`'s `spent`**: no choice was dropped before the start. -/
theorem Starts.unspent (start : Starts im mode x)
    (few : ∀ plan, im.spray = some plan → plan.packet_choices.val.length ≤ 2 ^ 30) (p : Nat) : ¬SwitchArm.Spent x p := by
  rintro ⟨id, _, rt, is, was⟩
  have sprayed := start.sprayed few
  unfold Sprayed at sprayed
  cases plan : im.spray with
  | none => rw [plan] at sprayed; rw [sprayed] at is; cases is
  | some plan' =>
    rw [plan] at sprayed
    obtain ⟨runtime, there, _, _, gone, _⟩ := sprayed
    obtain rfl := Option.some.inj (there.symm.trans is)
    simp [gone, newest] at was

/-- **`Stage.start`'s `noted`**: the choices at the start are those that the image lists, and
    a packet that a source or a pacer brings in is not among them. -/
theorem Starts.noted {SPRAY : Bool} (start : Starts im mode x)
    (few : ∀ plan, im.spray = some plan → plan.packet_choices.val.length ≤ 2 ^ 30) (decoded : Decodes SPRAY im x)
    (outside : ∀ e ∈ im.initial_events.val,
      Owners.Outside (Owners.allHeld im.nodes.val im.host_states.val im.switch_states.val) e)
    {T1 : Type} {siblings : core.ops.function.Fn T1 (event.Event × event.Event) Bool} {s1 : T1}
    (single : Placed.Single siblings s1 im.initial_events.val) {p : Nat} (has : Noted x p) : (∃ q ∈ im.initial_packets.val, q.id.val = p) ∧
      ∀ e ∈ im.initial_events.val, e.kind = .PacketArrival ∨ e.kind = .PacingTimer → e.payload.val ≠ p := by
  obtain ⟨q, own, same', where', _⟩ := start.listed_choice few decoded has
  refine ⟨⟨q, own, same'⟩, fun e me kind eq' => ?_⟩
  rcases where' with ⟨d, md, w, at'⟩ | ⟨b, mb, arrives, eq''⟩
  · exact (outside e me).input kind w (List.mem_flatMap.mpr ⟨d, md, by rw [eq', ← same']; exact at'⟩)
  · have both : e.payload.val = b.payload.val := by rw [eq'', eq', same']
    rcases kind with kind | kind
    · have := single.input e me b mb kind both; rw [arrives] at this; cases this
    · rcases single.timer e me b mb kind both with this | this <;> rw [arrives] at this <;> cases this

/-- A packet that is not sprayed, or whose path the engine decodes, has its path. -/
theorem Starts.path {SPRAY : Bool} (start : Starts im mode x) {p : Nat} {e : StoreSpec.Entry Packet}
    (stored : SwitchArm.packets x p = some e)
    (decoded : (SPRAY && sprays im e.descriptor) = true → ∃ path, decodes SPRAY x e.descriptor = ok (some path)) :
    chosenPath SPRAY x p ≠ none := by
  unfold chosenPath
  rw [stored, Option.bind_some]
  cases plan : SPRAY && sprays im e.descriptor with
  | true =>
    obtain ⟨path, run⟩ := decoded plan
    simp [run]
  | false =>
    have plain : (SPRAY && sprays x.image e.descriptor) = false := by rw [start.image]; exact plan
    simp [decoded_plain plain, plain]

/-- **`Stage.start`'s `arrived`**: a packet that is on a link at the start has its path. -/
theorem Starts.arrived {SPRAY : Bool} {course : Course} (start : Starts im mode x) (positions : Positions im course)
    (decoded : Decodes SPRAY im x) {e : event.Event} (mem : e ∈ im.initial_events.val) (is : e.kind = .RemoteArrival) :
    chosenPath SPRAY x e.payload.val ≠ none := by
  obtain ⟨q, own, id⟩ := positions.known _ (.inr ⟨e, mem, .inl is, rfl⟩)
  have id : q.id = e.payload := UScalar.eq_of_val_eq id
  obtain ⟨f, stored, eq⟩ := start.stored (placed_import own (id ▸ brought_placed mem (.inl is)))
  rw [id] at stored
  subst eq
  exact start.path stored (decoded.paths _ own (.inr ⟨e, mem, is, id.symm⟩))

section Machine

variable {bits : SentBits} {c : Caches} {net : SimulationImage (family (Role HostArm.Kept))}
  {fallback : (n : NodeDescriptor) → RoleState (family (Role HostArm.Kept)) n.kind}

/-- **`Stage.start`'s `waits`**: a waiting packet is stored, goes over links and has its path. -/
theorem Starts.waits {SPRAY : Bool} (start : Starts im mode x) (h : Imports bits im c net)
    (owned : ExactStateOwnership net) (one : OneQueue im) (stands : Stands im via)
    (outside : ∀ e ∈ im.initial_events.val,
      Owners.Outside (Owners.allHeld im.nodes.val im.host_states.val im.switch_states.val) e)
    (ends : ∀ d ∈ im.nodes.val, ∀ p, (p, false) ∈ heldAt im d → ∃ e ∈ im.initial_events.val,
      e.kind = .TxComplete ∧ e.target.val = d.id.val ∧ e.payload.val = p) (decoded : Decodes SPRAY im x) :
    ∀ m ∈ net.nodes, ∀ p ∈ ((prepared net fallback).localState m).serviceQueue,
      (∃ t, (SwitchArm.packets x p).map (factsOf ·.descriptor) = some t ∧ t.travels) ∧ chosenPath SPRAY x p ≠ none := by
  intro m declared p waits
  obtain ⟨d, md, _, _, queue, _⟩ := h.toProjects.opening (fallback := fallback) owned one declared
  have own := (queue p).mp waits
  obtain ⟨q, mem, rfl, lane, _⟩ := stands.holds outside ends md own
  obtain ⟨e, stored, rfl⟩ := start.stored (held_import stands.raised mem own)
  replace stored : SwitchArm.packets x e.descriptor.id.val = some e := stored
  exact ⟨⟨factsOf e.descriptor, by rw [stored]; rfl, lane⟩, start.path stored (decoded.paths _ mem (.inl ⟨d, md, own⟩))⟩

end Machine

/-! ## The telemetry records -/

/-- The packets that carry telemetry. -/
def telemetry : image.PacketKind → Bool
  | .HpccData _ | .HpccAck _ | .HpccNack _ => true
  | _ => false

/-- What the validator checks of one table of telemetry records: it is sorted, and it has exactly
    the records of `expected`, which are HPCC packets of the image at this LP. -/
def Matched (im : Image) (table : Slice hpcc.HpccPacketInt) : Prop :=
  validate.hpcc.live_int_is_sorted table = ok true ∧ ∃ expected : Slice (event.PayloadId × Usize),
    (expected.val.map (·.1)).Nodup ∧ validate.hpcc.live_int_is table expected = ok true ∧ ∀ e ∈ expected.val,
      ∃ q ∈ im.initial_packets.val, q.id = e.1 ∧ telemetry q.kind = true

/-- **A checked table has records of HPCC packets of the image only.** -/
theorem Matched.packet {table : Slice hpcc.HpccPacketInt} (matched : Matched im table) {r : hpcc.HpccPacketInt}
    (mem : r ∈ table.val) : ∃ q ∈ im.initial_packets.val, q.id = r.payload ∧ telemetry q.kind = true := by
  obtain ⟨sorted, expected, nodup, is, each⟩ := matched
  obtain ⟨size, found⟩ := HpccProof.live_int_is_checked is
  obtain ⟨_, run, iff⟩ := HpccProof.live_int_is_sorted_iff table
  cases same (sorted.symm.trans run)
  have order := iff.mp rfl
  have inside : expected.val.map (·.1) ⊆ table.val.map (·.payload) := by
    intro p mem
    obtain ⟨e, me, rfl⟩ := List.mem_map.mp mem
    obtain ⟨_, run, iff⟩ := HpccProof.live_int_matches_iff table e.1 e.2 order
    cases same ((found e me).symm.trans run)
    obtain ⟨r, mr, same', _⟩ := iff.mp rfl
    exact List.mem_map.mpr ⟨r, mr, same'⟩
  have all := (List.subperm_of_subset nodup inside).perm_of_length_le (by simp [size])
  obtain ⟨e, me, same'⟩ := List.mem_map.mp (all.mem_iff.mpr (List.mem_map.mpr ⟨r, mem, rfl⟩))
  obtain ⟨q, mq, id, kind⟩ := each e me
  exact ⟨q, mq, id.trans same', kind⟩

/-- The packets that have a row of SACK blocks. -/
def optioned : image.PacketKind → Bool
  | .TcpSackAck _ | .FalconExtendedAck _ => true
  | _ => false

/-- Each table of telemetry records and of SACK options in the image was checked. -/
structure Tabled (im : Image) : Prop where
  hosts : ∀ s ∈ im.host_states.val, ∃ table, Matched im table ∧ table.val = HostArm.recordsOf s.pfc
  switches : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, ∃ table, Matched im table ∧
    table.val = SwitchArm.recordsOf q.pfc
  /-- A live SACK option at a host is that of a SACK acknowledgment of the image (`validate::sack`). -/
  options : ∀ s ∈ im.host_states.val, ∀ p, replyIn (HostArm.optionsOf s.tcp_receivers) p ≠ none →
    ∃ q ∈ im.initial_packets.val, q.id.val = p ∧ optioned q.kind = true
  /-- A host's Falcon rows belong to checked extended acknowledgments. -/
  bitmaps : ∀ s ∈ im.host_states.val, ∀ p, replyIn (HostArm.bitmapsOf s.swift_receivers) p ≠ none →
    ∃ q ∈ im.initial_packets.val, q.id.val = p ∧ ∃ h, q.kind = .FalconExtendedAck h
  /-- The same at a port of a switch. -/
  ports : ∀ s ∈ im.switch_states.val, ∀ u ∈ s.queues.val, ∀ p, replyIn (SwitchArm.optionsOf u.pfc) p ≠ none →
    ∃ q ∈ im.initial_packets.val, q.id.val = p ∧ optioned q.kind = true

/-- An LP has a telemetry record only of an HPCC packet of the image. -/
theorem Starts.recorded_int (start : Starts im mode x) (tabled : Tabled im) {m : NodeDescriptor} {p : Nat}
    (has : (HostArm.held x m p).1 ≠ none) : ∃ q ∈ im.initial_packets.val, q.id.val = p ∧ telemetry q.kind = true := by
  have packet {table : Slice hpcc.HpccPacketInt} (matched : Matched im table)
      (has : recordIn table.val p ≠ none) : ∃ q ∈ im.initial_packets.val, q.id.val = p ∧ telemetry q.kind = true := by
    obtain ⟨hops, found⟩ := Option.ne_none_iff_exists'.mp has
    obtain ⟨r, found, _⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨q, mq, id, kind⟩ := matched.packet (List.mem_of_find?_eq_some found)
    exact ⟨q, mq, (congrArg UScalar.val id).trans (by simpa using List.find?_some found), kind⟩
  unfold HostArm.held SideRecords.port at has
  split at has
  · cases here : (HostArm.states x.hosts)[m.stateSlot]? with
    | none => simp [here] at has
    | some s =>
      rw [here] at has
      dsimp only [Option.bind_some] at has
      obtain ⟨H, own, copy⟩ := start.host here
      obtain ⟨table, matched, same'⟩ := tabled.hosts H (List.mem_of_getElem? own)
      refine packet matched ?_
      rw [same', ← show s.pfc = H.pfc from congrArg (·.pfc) copy.1]
      exact has
  · cases here : x.switch_states.val[m.stateSlot]? with
    | none => simp [here, SwitchArm.recordsOf, recordIn] at has
    | some s =>
      rw [here] at has
      dsimp only [Option.bind_some] at has
      obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp here
      have count := start.switches.length_eq
      have copy := start.switches.get (count ▸ inside) inside
      have own := List.getElem_mem (count ▸ inside : m.stateSlot < im.switch_states.val.length)
      cases ports : (x.switch_states.val[m.stateSlot]).queues.val with
      | nil => simp [ports, recordsOf, recordIn] at has
      | cons q rest =>
        have queues : List.Forall₂ QueueCopy (im.switch_states.val[m.stateSlot]'(count ▸ inside)).queues.val
          (x.switch_states.val[m.stateSlot]).queues.val := copy.2
        rw [ports] at queues
        cases first : (im.switch_states.val[m.stateSlot]'(count ▸ inside)).queues.val with
        | nil => rw [first] at queues; cases queues
        | cons Q _ =>
          rw [first] at queues
          cases queues with
          | cons one _ =>
          obtain ⟨table, matched, same'⟩ := tabled.switches _ own Q (by rw [first]; exact List.mem_cons_self ..)
          refine packet matched ?_
          rw [same', ← (copied_control Q.pfc).2.2.1, ← one.fields.2.2.2.1]
          simpa [ports] using has

/-- An LP has live SACK blocks only of a SACK acknowledgment of the image. -/
theorem Starts.recorded_option (start : Starts im mode x) (tabled : Tabled im) {m : NodeDescriptor} {p : Nat}
    (has : (HostArm.held x m p).2 ≠ none) : ∃ q ∈ im.initial_packets.val, q.id.val = p ∧ optioned q.kind = true := by
  unfold HostArm.held SideRecords.port at has
  split at has
  · cases here : (HostArm.states x.hosts)[m.stateSlot]? with
    | none => simp [here] at has
    | some s =>
      rw [here] at has
      dsimp only [Option.bind_some] at has
      obtain ⟨H, own, copy⟩ := start.host here
      refine tabled.options H (List.mem_of_getElem? own) p ?_
      rw [← show s.tcp_receivers = H.tcp_receivers from congrArg (·.tcp_receivers) copy.1]
      exact has
  · cases here : x.switch_states.val[m.stateSlot]? with
    | none => simp [here, SwitchArm.optionsOf, replyIn] at has
    | some s =>
      rw [here] at has
      dsimp only [Option.bind_some] at has
      obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp here
      have count := start.switches.length_eq
      have copy := start.switches.get (count ▸ inside) inside
      have own := List.getElem_mem (count ▸ inside : m.stateSlot < im.switch_states.val.length)
      cases ports : (x.switch_states.val[m.stateSlot]).queues.val with
      | nil => simp [ports, SwitchArm.optionsOf, replyIn] at has
      | cons q rest =>
        have queues : List.Forall₂ QueueCopy (im.switch_states.val[m.stateSlot]'(count ▸ inside)).queues.val
          (x.switch_states.val[m.stateSlot]).queues.val := copy.2
        rw [ports] at queues
        cases first : (im.switch_states.val[m.stateSlot]'(count ▸ inside)).queues.val with
        | nil => rw [first] at queues; cases queues
        | cons Q _ =>
          rw [first] at queues
          cases queues with
          | cons one _ =>
          refine tabled.ports _ own Q (by rw [first]; exact List.mem_cons_self ..) p ?_
          rw [← (copied_control Q.pfc).2.2.2, ← one.fields.2.2.2.1]
          simpa [ports] using has

theorem Starts.recorded_bitmap (start : Starts im mode x) (tabled : Tabled im) {m : NodeDescriptor} {p : Nat}
    (has : (HostArm.held x m p).3 ≠ none) : ∃ q ∈ im.initial_packets.val, q.id.val = p ∧ optioned q.kind = true := by
  cases k : m.kind with
  | switch =>
    apply start.recorded_option tabled (m := m)
    simpa only [HostArm.held, k, SideRecords.port] using has
  | host =>
    simp only [HostArm.held, k] at has
    cases here : (HostArm.states x.hosts)[m.stateSlot]? with
    | none => simp [here] at has
    | some s =>
      obtain ⟨H, own, copy⟩ := start.host here
      rw [here, Option.bind_some] at has
      have same : s.swift_receivers = H.swift_receivers := congrArg (·.swift_receivers) copy.1
      obtain ⟨q, mq, key, h, kind⟩ := tabled.bitmaps H (List.mem_of_getElem? own) p (same ▸ has)
      exact ⟨q, mq, key, by rw [kind]; rfl⟩

/-- An LP has a record only of an HPCC packet, a SACK acknowledgment or an extended ACK. -/
theorem Starts.recorded (start : Starts im mode x) (tabled : Tabled im) {m : NodeDescriptor} {p : Nat}
    (has : HostArm.held x m p ≠ SideRecords.empty) : ∃ q ∈ im.initial_packets.val, q.id.val = p ∧
      (((HostArm.held x m p).1 ≠ none ∧ telemetry q.kind = true) ∨ (((HostArm.held x m p).2 ≠ none ∨ (HostArm.held x m p).3 ≠ none) ∧ optioned q.kind = true)) := by
  by_cases first : (HostArm.held x m p).1 ≠ none
  · obtain ⟨q, mq, id, is⟩ := start.recorded_int tabled first
    exact ⟨q, mq, id, .inl ⟨first, is⟩⟩
  · by_cases second : (HostArm.held x m p).2 ≠ none
    · obtain ⟨q, mq, id, is⟩ := start.recorded_option tabled second
      exact ⟨q, mq, id, .inr ⟨.inl second, is⟩⟩
    · have third : (HostArm.held x m p).3 ≠ none :=
        fun eq => has (SideRecords.ext (not_not.mp first) (not_not.mp second) eq)
      obtain ⟨q, mq, id, is⟩ := start.recorded_bitmap tabled third
      exact ⟨q, mq, id, .inr ⟨.inr third, is⟩⟩

end DispatchProof.Start
