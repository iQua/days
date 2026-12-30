import Proof.Accept.Flags
import Proof.Accept.PortRows
import Proof.Dispatch.Lanes
import Proof.Dispatch.Transmission
import Proof.Dispatch.Ways

/-! # What the validator says about the packets on the way

`placement::leaving` checks a packet that an LP holds, and `placement::onward` one that arrives over a link. A control frame arrives on the
lane of its link: `control::record` and `credit::returned` find its monitor, and `Origin` counts its arrivals. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start DispatchProof.SwitchArm
open HostArm (kindOf linkOf forward)

variable {im : Image} {via : Wiring.Choices}

/-- **`placement::onward` accepted each arrival over a link**: with the route or the stored path of its packet, a step to leave from or the
    end of the path. A stage notice and a control frame are on a lane of their own. -/
def Entering (im : Image) (via : Wiring.Choices) : Prop :=
  ∀ e ∈ im.initial_events.val, Brings e → ∃ q ∈ im.initial_packets.val, q.id = e.payload ∧
    (q.kind ≠ .StageNotify → (∀ h, kindOf q.kind ≠ .pfc h) → ∃ path terminal step, Way im (via q.id) q path terminal ∧
      validate.placement.onward im.links.deref path e.target terminal = ok (some step))

/-- **`validate_events` found the origin of each other event at its target.** It treats a retransmission timer apart, because that one has no packet. -/
def Local (im : Image) : Prop :=
  ∀ e ∈ im.initial_events.val, e.kind ≠ .RemoteArrival → e.kind ≠ .RetransmissionTimeout →
    event.NodeId.Insts.CoreCmpPartialEqNodeId.eq e.key.origin_node e.target = ok true

/-- **`routed_arrival_link` found the link that each arrival crossed**: the link on which the route or the stored path leaves the origin leads straight to
    the target. A stage notice and a control frame are on a lane of their own. -/
def Crossed (im : Image) (via : Wiring.Choices) : Prop :=
  ∀ e ∈ im.initial_events.val, e.kind = .RemoteArrival → ∀ q ∈ im.initial_packets.val, q.id = e.payload → q.kind ≠ .StageNotify →
    (∀ h, kindOf q.kind ≠ .pfc h) → ∃ path terminal step, Way im (via q.id) q path terminal ∧
      validate.placement.leaving im.links.deref path e.key.origin_node = ok (some step) ∧
        validate.route.direct_target im.links.deref path step terminal = ok e.target

/-- `LP` receives the frames about the link `id`: it sends on that link. -/
def Controls (im : Image) (id : event.LinkId) (LP : event.NodeId) : Prop := ∃ l, linkOf im id = some l ∧ l.source = LP

/-- **`control::record` or `credit::returned` accepted each arrival of a control frame.** The table of the monitors has the source of the
    controlled link as the target of each lane. -/
def Framing (im : Image) : Prop :=
  ∀ e ∈ im.initial_events.val, e.kind = .RemoteArrival → ∀ q ∈ im.initial_packets.val, q.id = e.payload →
    (∀ h, q.kind = .Pfc h → ∃ (T A : Type) (monitor : core.ops.function.Fn T (event.NodeId × event.NodeId × event.LinkId) (Option image.PfcIngressState))
      (acts : validate.control.Actions A) (t : T) (a a' : A), validate.control.record monitor acts e h t a = ok (.Ok (), a') ∧
        ∀ origin target id m, monitor.call t (origin, target, id) = ok (some m) → Controls im id target) ∧
    ∀ h, q.kind = .CreditReturn h → ∃ (T A : Type) (lane : core.ops.function.Fn T (event.NodeId × event.NodeId × event.LinkId) (Option U32))
      (count : core.ops.function.FnMut A U32 Unit) (t : T) (units units' : U128) (a a' : A),
        validate.credit.returned lane count e.key.origin_node e.target h t units a = ok (true, units', a') ∧
        ∀ origin target id m, lane.call t (origin, target, id) = ok (some m) → Controls im id target

/-- The LPs that sent a packet, as `Origin::note` counts them. -/
def noted (im : Image) (id : event.PayloadId) : Result validate.control.Origin :=
  ((im.initial_events.val.filter fun e => decide (e.kind = .RemoteArrival ∧ e.payload = id)).map (·.key.origin_node)).foldlM
    validate.control.Origin.note .Absent

/-- **Each control frame of the image has one arrival** (`Origin::unique`). -/
def Lone (im : Image) : Prop :=
  ∀ q ∈ im.initial_packets.val, (∃ h, kindOf q.kind = .pfc h) → ∃ origin node, noted im q.id = ok origin ∧ origin.unique = ok (some node)

/-- **`senders::served` accepted the packet of each completion.** -/
def Serving (im : Image) : Prop :=
  ∀ e ∈ im.initial_events.val, e.kind = .TxComplete → ∀ q ∈ im.initial_packets.val, q.id = e.payload → validate.senders.served q = ok true

/-- What the reader of `trim::check_port` says of the packet `id`: it finds the packet in the table of the image and calls `trim::waits`. -/
def waiting (im : Image) (id : event.PayloadId) : Result (Option validate.trim.HighPacket) :=
  match im.initial_packets.val.find? fun q => decide (q.id = id) with
  | some q => validate.trim.waits q
  | none => ok none

/-- **`trim::high` accepted the headers and replies that wait at each port with trimming.** -/
def Queued (im : Image) : Prop :=
  ∀ s ∈ im.switch_states.val, ∀ u ∈ s.queues.val, ∀ port, image.SwitchQueueState.trim_state u = ok (some port) →
    validate.trim.high (reader (waiting im)) port () = ok (.Ok ())

/-- In an image without trimming there is nothing to check. -/
theorem Queued.none (off : ∀ s ∈ im.switch_states.val, ∀ u ∈ s.queues.val, Trims.settings u = .none) : Queued im := by
  intro s ms u mu port state
  have := Trims.trim_state_run state
  rw [off s ms u mu] at this
  exact nomatch this

/-- **No data waits there, and a cut packet has at most the trim size.** -/
theorem Queued.raised (queued : Queued im) (ids : (im.initial_packets.val.map (·.id.val)).Nodup) :
    Raised im ∧ ∀ t ∈ im.switch_states.val, ∀ u ∈ t.queues.val, ∀ c, Trims.settings u = some c → ∀ q ∈ im.initial_packets.val,
      q.id ∈ Completion.high u.pfc → ∀ h, q.kind = .RoceTrimmed h → q.size_bytes.val ≤ c.size_bytes.val := by
  refine PortRows.raised (call := reader (waiting im)) (s := ()) (fun id o run q mq is => ?_) queued
  change waiting im id = ok o at run
  unfold waiting at run
  cases look : im.initial_packets.val.find? fun q => decide (q.id = id) with
  | none => exact absurd is (by simpa using List.find?_eq_none.mp look q mq)
  | some p =>
    rw [look] at run
    obtain rfl := List.inj_on_of_nodup_map ids (List.mem_of_find?_eq_some look) mq
      (by rw [show p.id = id by simpa using List.find?_some look, is])
    exact run

/-- **The checks of the packets at an LP and of the events that bring one in.** `held` is `validate_payload_egress`, and the others are
    `validate_events` and the counts of `Origin`. -/
structure Arrivals (im : Image) (via : Wiring.Choices) : Prop where
  inputs : ∀ e ∈ im.initial_events.val, e.kind = .PacketArrival → ∃ q ∈ im.initial_packets.val, q.id = e.payload ∧
    ∃ f ∈ im.flows.val, f.id = q.flow ∧ validate.senders.input q f.source e.target = ok true
  notices : ∀ e ∈ im.initial_events.val, Brings e → ∀ q ∈ im.initial_packets.val, q.id = e.payload →
    q.kind = .StageNotify → ∃ f ∈ im.flows.val, f.id = q.flow ∧ validate.channel.off_fabric f = ok true ∧
      ∃ origin, validate.senders.notice f origin e.target = ok true
  held : ∀ d ∈ im.nodes.val, ∀ x ∈ heldAt im d, ∃ q ∈ im.initial_packets.val, q.id.val = x.1 ∧
    ∃ path terminal step, Way im (via q.id) q path terminal ∧
      validate.placement.leaving im.links.deref path d.id = ok (some step)
  entering : Entering im via
  local' : Local im
  crossed : Crossed im via
  framing : Framing im
  lone : Lone im
  serving : Serving im
  queued : Queued im

/-! ## What follows -/

/-- A packet has one way. -/
theorem way_once {v : Option spray.DecodedPath} {q : Packet} (flows : (im.flows.val.map (·.id)).Nodup) {path path' : Slice event.LinkId} {terminal terminal' : event.NodeId}
    (a : Way im v q path terminal) (b : Way im v q path' terminal') : path'.val = path.val ∧ terminal' = terminal := by
  obtain ⟨f, mf, id, last, route⟩ := a
  obtain ⟨g, mg, id', last', route'⟩ := b
  obtain rfl := List.inj_on_of_nodup_map flows mf mg (id.trans id'.symm)
  refine ⟨?_, same (last'.symm.trans last)⟩
  cases v with
  | some p => exact route'.2.trans route.2.symm
  | none => exact congrArg (·.val) (same (route'.symm.trans route))

/-- **An event other than an arrival over a link is at the LP that made it.** -/
theorem Local.own (own : Local im) : ∀ e ∈ im.initial_events.val, e.kind ≠ .RemoteArrival → e.kind ≠ .RetransmissionTimeout → e.key.origin_node = e.target := by
  intro e me far timer
  simpa [event.NodeId.Insts.CoreCmpPartialEqNodeId.eq] using own e me far timer

/-- **A packet arrives from the LP before the target on its way.** -/
theorem Crossed.between (crossed : Crossed im via) (flows : (im.flows.val.map (·.id)).Nodup) : ∀ e ∈ im.initial_events.val, e.kind = .RemoteArrival →
    ∀ q ∈ im.initial_packets.val, q.id = e.payload → forward q.kind = true → ∀ path terminal, Way im (via q.id) q path terminal →
      ∃ front back, Route.lps im.links.deref path.val terminal = front ++ e.key.origin_node :: e.target :: back := by
  intro e me kind q mq id onward path terminal way
  rw [HostArm.forward_kind] at onward
  have data := of_decide_eq_true onward
  obtain ⟨path', terminal', step, way', leaves, leads⟩ := crossed e me kind q mq id (fun is => by simp [is, kindOf] at data)
    (fun h is => by simp [is] at data)
  obtain ⟨eq, rfl⟩ := way_once flows way' way
  have shape := Placed.leaving (terminal := terminal) leaves
  have next := Route.direct leads
  cases rest : Route.lps im.links.deref (path'.val.drop (step.val + 1)) terminal with
  | nil => rw [rest] at next; cases next
  | cons first back =>
    rw [rest] at next shape
    obtain rfl := Option.some.inj next
    exact ⟨_, back, eq ▸ shape⟩

theorem onward_sound {links : Slice image.LinkDescriptor} {path : Slice event.LinkId} {node terminal : event.NodeId} {step : Usize}
    (run : validate.placement.onward links path node terminal = ok (some step)) :
    path.val ≠ [] ∧ (node = terminal ∨ ∃ step, validate.placement.leaving links path node = ok (some step)) := by
  unfold validate.placement.onward at run
  simp only [event.NodeId.Insts.CoreCmpPartialEqNodeId.eq, bind_ok, core.slice.Slice.is_empty] at run
  repeat' split at run
  all_goals first
    | exact ⟨leaving_some run, .inr ⟨_, run⟩⟩
    | (refine ⟨fun none => ?_, .inl (by simp_all)⟩; simp_all)

/-- A way that `onward` accepts belongs to a packet that goes over links. -/
theorem onward_kind {v : Option spray.DecodedPath} {q : Packet} {path : Slice event.LinkId} {node terminal : event.NodeId} {step : Usize}
    (way : Way im v q path terminal) (run : validate.placement.onward im.links.deref path node terminal = ok (some step)) :
    kindOf q.kind ≠ .rocePacingTimer := by
  intro kind
  rcases way.lane (onward_sound run).1 with lane | ⟨h, frame⟩
  · rw [kind] at lane; exact nomatch lane
  · rw [kind] at frame; exact nomatch frame

theorem Entering.tokens (enter : Entering im via) (ids : (im.initial_packets.val.map (·.id.val)).Nodup) :
    ∀ e ∈ im.initial_events.val, Brings e → ∀ q ∈ im.initial_packets.val, q.id = e.payload → kindOf q.kind ≠ .rocePacingTimer := by
  intro e me comes q mq id kind
  obtain ⟨q', mq', id', way⟩ := enter e me comes
  obtain rfl := List.inj_on_of_nodup_map ids mq' mq (by rw [id', id])
  obtain ⟨path, terminal, step, way, run⟩ := way (fun is => by rw [is] at kind; exact nomatch kind) (fun h is => by rw [is] at kind; exact nomatch kind)
  exact onward_kind way run kind

theorem Entering.brought (enter : Entering im via) : ∀ e ∈ im.initial_events.val, Brings e → ∃ q ∈ im.initial_packets.val, q.id = e.payload ∧
    ((kindOf q.kind).deliveryLane = some .service → ∃ path terminal, Way im (via q.id) q path terminal ∧
      path.val ≠ [] ∧ (e.target = terminal ∨ ∃ step, validate.placement.leaving im.links.deref path e.target = ok (some step))) := by
  intro e me comes
  obtain ⟨q, mq, id, way⟩ := enter e me comes
  refine ⟨q, mq, id, fun lane => ?_⟩
  obtain ⟨path, terminal, step, way, run⟩ := way (fun is => by rw [is] at lane; exact nomatch lane) (fun h is => by rw [is] at lane; exact nomatch lane)
  exact ⟨path, terminal, way, onward_sound run⟩

theorem Framing.frames (framing : Framing im) (inputs : ∀ e ∈ im.initial_events.val, e.kind = .PacketArrival → ∃ q ∈ im.initial_packets.val,
      q.id = e.payload ∧ ∃ f ∈ im.flows.val, f.id = q.flow ∧ validate.senders.input q f.source e.target = ok true)
    (ids : (im.initial_packets.val.map (·.id.val)).Nodup) :
    ∀ e ∈ im.initial_events.val, Brings e → ∀ q ∈ im.initial_packets.val, q.id = e.payload →
      ∀ h, kindOf q.kind = .pfc h → ∃ (egress : event.LinkId) (l : image.LinkDescriptor),
        egress.val = h.controlledLink ∧ linkOf im egress = some l ∧ l.source = e.target := by
  intro e me comes q mq id h frame
  rcases comes with kind | kind
  · obtain ⟨pause, credit⟩ := framing e me kind q mq id
    cases is : q.kind <;> simp only [is, kindOf, reduceCtorEq, DaysExecutor.PacketKind.pfc.injEq] at frame
    case Pfc header =>
      obtain ⟨T, A, monitor, acts, t, a, a', run, table⟩ := pause header is
      unfold validate.control.record at run
      obtain ⟨o, look, run⟩ := Start.bound run
      cases o with
      | none => exact nomatch Start.same run
      | some m =>
        obtain ⟨l, found, source⟩ := table _ _ _ m look
        exact ⟨_, l, by subst frame; rfl, found, source⟩
    case CreditReturn header =>
      obtain ⟨T, A, lane, count, t, units, units', a, a', run, table⟩ := credit header is
      unfold validate.credit.returned at run
      obtain ⟨o, look, run⟩ := Start.bound run
      cases o with
      | none => exact nomatch Start.same run
      | some m =>
        obtain ⟨l, found, source⟩ := table _ _ _ m look
        exact ⟨_, l, by subst frame; rfl, found, source⟩
  · obtain ⟨q', mq', id', f, _, _, input⟩ := inputs e me kind
    obtain rfl := List.inj_on_of_nodup_map ids mq' mq (by rw [id', id])
    cases is : q'.kind <;> simp only [is, kindOf, reduceCtorEq] at frame <;>
      simp [validate.senders.input, is, image.PacketKind.is_data] at input

theorem Lone.framed (lone : Lone im) : ∀ q ∈ im.initial_packets.val, (∃ h, kindOf q.kind = .pfc h) →
    ∃ e ∈ im.initial_events.val, e.kind = .RemoteArrival ∧ e.payload = q.id := by
  intro q mq frame
  obtain ⟨origin, node, run, unique⟩ := lone q mq frame
  unfold noted at run
  cases all : im.initial_events.val.filter fun e => decide (e.kind = .RemoteArrival ∧ e.payload = q.id) with
  | nil =>
    rw [all] at run
    obtain rfl := Start.same (show ok validate.control.Origin.Absent = ok origin from run)
    exact nomatch Start.same unique
  | cons e rest =>
    have mem : e ∈ im.initial_events.val.filter fun e => decide (e.kind = .RemoteArrival ∧ e.payload = q.id) := by rw [all]; exact List.mem_cons_self
    obtain ⟨me, is⟩ := List.mem_filter.mp mem
    exact ⟨e, me, of_decide_eq_true is⟩

theorem Serving.served (serving : Serving im) : ∀ e ∈ im.initial_events.val, e.kind = .TxComplete → ∀ q ∈ im.initial_packets.val,
    q.id = e.payload → ∀ h, kindOf q.kind ≠ .pfc h := by
  intro e me kind q mq id h frame
  have run := serving e me kind q mq id
  cases is : q.kind <;> simp only [is, kindOf, reduceCtorEq] at frame <;>
    simp [validate.senders.served, is, image.PacketKind.is_control_frame] at run

theorem Arrivals.lanes (a : Arrivals im via) (ids : (im.initial_packets.val.map (·.id.val)).Nodup) : Lanes im where
  inputs := a.inputs
  notices := a.notices
  frames := a.framing.frames a.inputs ids
  tokens := a.entering.tokens ids

theorem Arrivals.stands (a : Arrivals im via) (ids : (im.initial_packets.val.map (·.id.val)).Nodup) : Stands im via where
  raised := (a.queued.raised ids).1
  held := a.held
  brought := a.entering.brought
  framed := a.lone.framed
  served := a.serving.served

/-! ## An image in which no control frame is in flight -/

private theorem entering_of (lanes : Lanes im) (stands : Stands im via) : Entering im via := by
  intro e me comes
  obtain ⟨q, mq, id, way⟩ := stands.brought e me comes
  refine ⟨q, mq, id, fun plain calm => ?_⟩
  have lane : (kindOf q.kind).deliveryLane = some .service := by
    have token := lanes.tokens e me comes q mq id
    cases is : q.kind <;> rw [is] at token calm <;> first
      | rfl
      | exact absurd is plain
      | exact absurd rfl token
      | exact absurd rfl (calm _)
  obtain ⟨path, terminal, way, some', at'⟩ := way lane
  by_cases last : e.target = terminal
  · exact ⟨path, terminal, Slice.len path, way, by
      simpa [validate.placement.onward, event.NodeId.Insts.CoreCmpPartialEqNodeId.eq, last] using fun none => absurd none some'⟩
  · obtain ⟨step, leaves⟩ := at'.resolve_left last
    exact ⟨path, terminal, step, way, by
      simp only [validate.placement.onward, event.NodeId.Insts.CoreCmpPartialEqNodeId.eq, last, decide_false, Bool.false_eq_true, ite_false, bind_ok, leaves]⟩

private theorem calm_rows (calm : ∀ q ∈ im.initial_packets.val, ∀ h, kindOf q.kind ≠ .pfc h) : Framing im ∧ Lone im ∧ Serving im := by
  refine ⟨fun e me _ q mq _ => ⟨fun h is => absurd (by rw [is]; rfl) (calm q mq _), fun h is => absurd (by rw [is]; rfl) (calm q mq _)⟩,
    fun q mq ⟨h, is⟩ => absurd is (calm q mq h), fun e me _ q mq _ => ?_⟩
  have calm := calm q mq
  cases is : q.kind <;> rw [is] at calm <;> first
    | simp [validate.senders.served, is, image.PacketKind.is_control_frame]; done
    | exact absurd rfl (calm _)

/-- The checks, from the facts that the premises of `whole_run` state. -/
theorem arrivals_of (lanes : Lanes im) (stands : Stands im via) (calm : ∀ q ∈ im.initial_packets.val, ∀ h, kindOf q.kind ≠ .pfc h)
    (queued : Queued im) (local' : Local im) (crossed : Crossed im via) : Arrivals im via :=
  have ⟨framing, lone, serving⟩ := calm_rows calm
  { lanes, stands with entering := entering_of lanes stands, framing, lone, serving, queued, local', crossed }

end DispatchProof.Accept
